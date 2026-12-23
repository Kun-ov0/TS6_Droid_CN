package dev.tsdroid.service

import android.app.Notification
import android.app.NotificationChannel
import android.app.NotificationManager
import android.app.PendingIntent
import android.app.Service
import android.content.Context
import android.content.Intent
import android.content.pm.ServiceInfo
import android.content.res.Configuration
import android.net.ConnectivityManager
import android.net.Network
import android.os.Build
import android.os.IBinder
import android.os.PowerManager
import android.os.SystemClock
import android.util.Log
import android.widget.RemoteViews
import android.widget.Toast
import androidx.compose.foundation.background
import androidx.compose.material3.*
import androidx.compose.runtime.*
import androidx.core.app.NotificationCompat
import androidx.core.content.ContextCompat
import androidx.lifecycle.*
import androidx.savedstate.SavedStateRegistry
import androidx.savedstate.SavedStateRegistryController
import androidx.savedstate.SavedStateRegistryOwner
import androidx.savedstate.setViewTreeSavedStateRegistryOwner
import dev.tsdroid.MainActivity
import dev.tsdroid.TsDroidApp
import dev.tsdroid.bridge.AudioBridge
import dev.tsdroid.bridge.AvatarCache
import dev.tsdroid.bridge.TsClient
import dev.tsdroid.bridge.isChannelFull
import dev.tsdroid.data.AwayStatus
import dev.tsdroid.data.BookmarkStore
import dev.tsdroid.data.SessionSnapshot
import dev.tsdroid.data.SessionSnapshotStore
import dev.tsdroid.data.SettingsStore
import dev.tsdroid.data.appLanguage
import dev.tsdroid.data.localized
import dev.tsdroid.han.R
import dev.tslib.Channel
import dev.tslib.ConnectionState
import dev.tslib.Identity
import dev.tslib.User
import java.io.File
import kotlinx.coroutines.CoroutineExceptionHandler
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.cancel
import kotlinx.coroutines.delay
import kotlinx.coroutines.ensureActive
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.flow.first
import kotlinx.coroutines.flow.launchIn
import kotlinx.coroutines.flow.onEach
import kotlinx.coroutines.isActive
import kotlinx.coroutines.launch
import kotlinx.coroutines.withContext

/**
 * State of the automatic reconnection loop, exposed so the UI can stay on the
 * server screen (instead of bouncing the user back) while we retry.
 */
data class ReconnectStatus(
    val active: Boolean = false,
    val attempt: Int = 0,
    val nextRetrySeconds: Int = 0,
)

class TsConnectionService : LifecycleService(), ViewModelStoreOwner, SavedStateRegistryOwner {

    private val serviceViewModelStore = ViewModelStore()
    private val savedStateRegistryController = SavedStateRegistryController.create(this)

    override val viewModelStore: ViewModelStore get() = serviceViewModelStore
    override val savedStateRegistry: SavedStateRegistry get() = savedStateRegistryController.savedStateRegistry

    companion object {
        private const val TAG = "TsConnService"
        private const val NOTIFICATION_ID = 1
        private const val ACTION_DISCONNECT = "com.flammedemon.ts6droid.DISCONNECT"
        private const val ACTION_TOGGLE_MUTE = "com.flammedemon.ts6droid.TOGGLE_MUTE"
        private const val ACTION_TOGGLE_OUTPUT = "com.flammedemon.ts6droid.TOGGLE_OUTPUT"

        /**
         * Start the service in order to rebuild the session stored by [SessionSnapshotStore].
         *
         * Sent by [ConnectionWatchdogReceiver] after a kill or a reboot; it
         * is also what a sticky restart from the system arrives as. Nothing happens without a
         * snapshot, which is what keeps a normal app start from dialling a server on its own.
         */
        const val ACTION_RESUME = "dev.tsdroid.action.RESUME"

        private const val SPEAKER_DELAY_MS = 500L

        /** One "someone is whispering to you" toast per burst, at most this often. */
        private const val WHISPER_NOTIFY_DEBOUNCE_MS = 15_000L

        private const val MIC_WATCHDOG_INTERVAL_MS = 30000L // 30 seconds
        private const val RECONNECT_FIRST_DELAY_MS = 3000L
        private const val RECONNECT_MAX_DELAY_MS = 60000L
        private const val RECONNECT_CHANNEL_RESTORE_DELAY_MS = 1500L

        /** One network handover fires several callbacks; collapse them into one reconnect. */
        private const val NETWORK_SWITCH_DEBOUNCE_MS = 4000L

        /** Poke notifications get unique ids above the fixed connection one. */
        private const val POKE_NOTIFICATION_BASE_ID = 1000

        @Volatile var instance: TsConnectionService? = null
            private set

        /**
         * Asks the service to rebuild the session from disk. Safe to call when the app is in the
         * background — but the platform may still refuse a foreground start, so the caller is told
         * whether the attempt was even made.
         */
        fun requestResume(context: Context): Boolean {
            return try {
                ContextCompat.startForegroundService(
                    context,
                    Intent(context, TsConnectionService::class.java).setAction(ACTION_RESUME),
                )
                true
            } catch (t: Throwable) {
                // Android 12+ throws when the background start is not exempt; the alarm chain will
                // simply try again, so this is a warning and not a failure of the session.
                Log.w(TAG, "Could not start the service to resume the session", t)
                false
            }
        }
    }

    /**
     * Service-scope failures are logged, not fatal.
     *
     * This scope drives a live voice connection. An unhandled
     * exception in a `launch` goes to the thread's crash handler and takes the whole process down. The
     * connection paths handle their own errors; anything that still escapes is a UI-level mistake and
     * must not be allowed to kill the session.
     */
    private val serviceScope = CoroutineScope(
        SupervisorJob() +
            Dispatchers.Main +
            CoroutineExceptionHandler { _, error ->
                Log.e(TAG, "Unhandled failure in the service, keeping the session alive", error)
            },
    )

    val tsClient = TsClient()
    // The connection outlives the server screen, including its microphone gate.
    internal var sessionStatus = AwayStatus.ONLINE
    internal var sessionAwayMessage = ""
    lateinit var audioBridge: AudioBridge
        private set


    private var strings by mutableStateOf<Context>(this)
    /** Speaker currently talking, shown in the notification after [SPEAKER_DELAY_MS] debounce. */
    private var activeSpeakerId: Int? = null
    /** True while the current remote burst is a whisper rather than channel talk. */
    private var activeSpeakerIsWhisper: Boolean = false

    // Debounce for "someone is whispering to you" toasts: one per burst, so a
    // whisper conversation does not spam the screen (the ring carries the state).
    private var lastWhisperNotifyAt = 0L
    

    // Debounce for the active speaker shown in the notification
    private var pendingSpeakerId: Int? = null
    private var pendingSpeakerIsWhisper = false
    private var speakerUpdateJob: kotlinx.coroutines.Job? = null
    
    // Delay mechanism for local user speaking state changes
    private var pendingLocalSpeaking: Boolean? = null
    private var localSpeakingJob: kotlinx.coroutines.Job? = null
    private var delayedLocalSpeaking by mutableStateOf(false)
    
    lateinit var avatarCache: AvatarCache
        private set

    // ── App foreground state (used by background session resume) ──────────────
    private var appInForeground = TsDroidApp.isAppForeground

    private var isIntentionalDisconnect = false
    private var latestStartId = 0
    @Volatile private var isStopping = false
    @Volatile private var restartRequestedWhileStopping = false
    private var wakeLock: PowerManager.WakeLock? = null

    // ── Keep-alive (being killed by the system and coming back) ───────────────
    /** The user's "后台保活" setting; mirror keeps the shortcuts below allocation-free. */
    @Volatile private var keepAliveEnabled = true
    /** Session credentials on disk, so a process that was killed can be rebuilt. */
    private lateinit var sessionStore: SessionSnapshotStore
    private lateinit var keepAliveStats: KeepAliveStats
    private var lastChannelId: Long? = null
    private var channelRestoreJob: Job? = null
    private val isRestoringChannel get() = channelRestoreJob?.isActive == true
    private var manualConnectPending = false
    private var settingsLoaded = false
    @Volatile private var checkpoint: SessionSnapshot? = null
    /** The in-flight background resurrection, if any. */
    private var resumeJob: Job? = null
    /**
     * True while this service is running a session nobody asked for in this process: the microphone
     * foreground-service type may have been refused, and audio capture has to be retried once the
     * user is back in the app.
     */
    @Volatile private var resumedInBackground = false
    /** Types the current foreground notification was posted with; 0 before the first start. */
    @Volatile private var foregroundTypes = 0

    // ── Automatic reconnection ────────────────────────────────────────────────
    private data class SessionParams(
        val address: String,
        val identity: Identity,
        val nickname: String,
        val password: String?,
    )

    /** Credentials of the last successful session, used to re-establish it. */
    @Volatile private var sessionParams: SessionParams? = null
    private var reconnectJob: Job? = null

    /** Cached preference so the disconnect handler can react without suspending. */
    @Volatile private var autoReconnectEnabled = false

    private val _reconnect = MutableStateFlow(ReconnectStatus())
    val reconnectStatus: StateFlow<ReconnectStatus> = _reconnect.asStateFlow()

    // Network-switch handling: reconnect as soon as a usable network appears
    // instead of waiting for the keepalive to time out.
    private var lastNetworkSwitchReconnectAt = 0L
    private val connectivityManager by lazy {
        getSystemService(Context.CONNECTIVITY_SERVICE) as? ConnectivityManager
    }
    private var defaultNetwork: Network? = null
    private val networkCallback = object : ConnectivityManager.NetworkCallback() {
        override fun onAvailable(network: Network) {
            serviceScope.launch {
                val previous = defaultNetwork
                defaultNetwork = network
                // Registration reports the current network too. Only a handover
                // warrants dropping an established socket.
                if (previous != null && previous != network && tsClient.isConnected) {
                    forceImmediateReconnect()
                }
            }
        }
    }

    private fun registerNetworkCallback() {
        try {
            connectivityManager?.registerDefaultNetworkCallback(networkCallback)
        } catch (e: Exception) {
            Log.w(TAG, "Could not monitor the default network", e)
        }
    }

    override fun onCreate() {
        super.onCreate()
        isStopping = false
        restartRequestedWhileStopping = false
        instance = this
        sessionStore = SessionSnapshotStore(applicationContext)
        keepAliveStats = KeepAliveStats(applicationContext)
        Log.d(TAG, "Foreground Service Created")
        var language = appLanguage.current.value
        strings = localized(language)
        appLanguage.current.onEach { next ->
            if (language != next) {
                language = next
                strings = localized(next)
                createNotificationChannel()
                if (tsClient.isConnected || _reconnect.value.active) updateNotification()
            }
        }.launchIn(serviceScope)
        // Created here rather than in Application.onCreate: this service is the only thing that posts
        // on the channel, and creating it on every app start was a binder round trip on the way to the
        // first frame — for users who never connect at all, too.
        createNotificationChannel()
        savedStateRegistryController.performRestore(null)
        avatarCache = AvatarCache(applicationContext.cacheDir)
        audioBridge = AudioBridge(applicationContext, tsClient)
        audioBridge.initialize()
        val settings = SettingsStore(this)
        settings.voiceRoute.onEach { audioBridge.preferRoute(it) }.launchIn(serviceScope)
        kotlinx.coroutines.flow.combine(settings.echoCancellation, settings.noiseSuppression, settings.automaticGain) {
            echo, noise, gain -> AudioBridge.Effects(echo, noise, gain)
        }.onEach { audioBridge.effects = it }.launchIn(serviceScope)
        settings.speechBoost.onEach { audioBridge.speechBoost = it }.launchIn(serviceScope)
        settings.audioGain.onEach { audioBridge.gainFactor = it }.launchIn(serviceScope)
        kotlinx.coroutines.flow.combine(settings.micMode, settings.micGain, settings.vadThresholdDb) {
            mode, gain, threshold -> Triple(mode, gain, threshold)
        }.onEach { (mode, gain, threshold) ->
            audioBridge.configureInput(mode, gain, threshold)
        }.launchIn(serviceScope)
        audioBridge.isMuted.onEach { updateNotification() }.launchIn(serviceScope)
        audioBridge.isOutputMuted.onEach { updateNotification() }.launchIn(serviceScope)


        registerNetworkCallback()

        // Listen for talk status and play per-user mixing. Voice frames no longer
        // arrive here: AudioBridge registers a native AudioSink, and the native
        // side hands each received frame straight to it — that callback is also
        // the only place a whisper frame is distinguishable from channel talk.
        tsClient.events.onEach { event ->
            when (event.type) {
                "command_error" -> if (event.isChannelFull()) {
                    Toast.makeText(strings, R.string.channel_full, Toast.LENGTH_SHORT).show()
                }
                "talk_status_start" -> {
                    val speakerId = (event.data["user_id"] as? Number)?.toInt()
                    val isWhisper = event.data["is_whisper"] as? Boolean ?: false
                    if (speakerId != null) {
                        // Cancel any pending speaker stop
                        speakerUpdateJob?.cancel()
                        pendingSpeakerId = speakerId
                        pendingSpeakerIsWhisper = isWhisper
                        if (isWhisper) maybeNotifyWhisperTalk(speakerId)
                        
                        // Delay speaker update to avoid flickering
                        speakerUpdateJob = serviceScope.launch {
                            delay(SPEAKER_DELAY_MS)
                            // Only update if still the pending speaker
                            if (pendingSpeakerId == speakerId) {
                                activeSpeakerId = speakerId
                                activeSpeakerIsWhisper = pendingSpeakerIsWhisper
                                updateNotification()
                            }
                        }
                    }
                }
                "talk_status_stop" -> {
                    val speakerId = (event.data["user_id"] as? Number)?.toInt()
                    if (speakerId != null && (speakerId == activeSpeakerId || speakerId == pendingSpeakerId)) {
                        pendingSpeakerId = null
                        speakerUpdateJob?.cancel()
                        speakerUpdateJob = serviceScope.launch {
                            delay(SPEAKER_DELAY_MS)
                            if (pendingSpeakerId == null) {
                                activeSpeakerId = null
                                activeSpeakerIsWhisper = false
                                updateNotification()
                            }
                        }
                    }
                }
            }
        }.launchIn(serviceScope)

        tsClient.state.onEach { state ->
            if (state == ConnectionState.CONNECTED) {
                onSessionReady()
            }
            updateNotification()
        }.launchIn(serviceScope)

        tsClient.users.onEach {
            avatarCache.sync(it, tsClient, serviceScope)
            updateNotification()
            if (tsClient.isConnected && !isRestoringChannel &&
                reconnectJob?.isActive != true && resumeJob?.isActive != true
            ) {
                val channel = currentChannelId()
                if (channel != null && channel != lastChannelId) {
                    lastChannelId = channel
                    saveCheckpoint()
                }
            }
        }.launchIn(serviceScope)

        tsClient.channels.onEach {
            updateNotification()
        }.launchIn(serviceScope)

        // Listen to local voice activity and apply delay mechanism
        audioBridge.isLocalVoiceActive.onEach { isSpeaking ->
            // Cancel any pending local speaking state change
            localSpeakingJob?.cancel()
            pendingLocalSpeaking = isSpeaking
            
            // Delay local speaking state update to avoid flickering
            localSpeakingJob = serviceScope.launch {
                delay(SPEAKER_DELAY_MS)
                // Only update if still the pending state
                if (pendingLocalSpeaking == isSpeaking) {
                    delayedLocalSpeaking = isSpeaking
                    updateNotification()
                }
            }
        }.launchIn(serviceScope)

        startMicWatchdog()
        startConnectionWatchdog()
        startKeepAliveHeartbeat()

        // Keep the auto-reconnect preference cached (see maybeStartAutoReconnect).
        BookmarkStore(this).autoReconnect
            .onEach { autoReconnectEnabled = it }
            .launchIn(serviceScope)

        // Same for the keep-alive switch: the shortcuts that decide whether a session may outlive the
        // task card must not suspend, and they run from onTaskRemoved / onStartCommand.
        SettingsStore(this).keepAlive
            .onEach { enabled ->
                settingsLoaded = true
                keepAliveEnabled = enabled
                if (!enabled) {
                    clearRecovery()
                    if (resumeJob?.isActive == true && !tsClient.isConnected) {
                        disconnectAndStop()
                    }
                } else if (tsClient.isConnected) {
                    onSessionReady()
                }
            }
            .launchIn(serviceScope)

        // Surface microphone trouble in the notification while the app is in the background.
        audioBridge.micStatus
            .onEach { if (tsClient.isConnected || _reconnect.value.active) updateNotification() }
            .launchIn(serviceScope)
    }

    private fun startKeepAliveHeartbeat() {
        serviceScope.launch {
            while (isActive) {
                delay(KeepAlivePolicy.HEARTBEAT_INTERVAL_MS)
                if (!keepAliveEnabled || isStopping || !tsClient.isConnected) continue
                keepAliveStats.recordHeartbeat()
                saveCheckpoint()
                KeepAliveScheduler.schedule(applicationContext, KeepAlivePolicy.HEARTBEAT_INTERVAL_MS)
            }
        }
    }

    private fun onSessionReady() {
        if (!keepAliveEnabled || isStopping || sessionParams == null) return
        keepAliveStats.recordHeartbeat()
        keepAliveStats.resetResumeAttempts()
        saveCheckpoint()
        KeepAliveScheduler.schedule(applicationContext, KeepAlivePolicy.HEARTBEAT_INTERVAL_MS)
    }

    private fun saveCheckpoint() {
        val params = sessionParams ?: return
        if (!settingsLoaded || !keepAliveEnabled || isStopping || !tsClient.isConnected) return
        val channel = lastChannelId ?: currentChannelId()
        val previous = checkpoint
        if (previous != null && previous.channelId == channel && sessionStore.exists()) return
        val snapshot = SessionSnapshot(
            params.address, params.nickname, params.password, channel, System.currentTimeMillis(),
        )
        checkpoint = snapshot
        serviceScope.launch(Dispatchers.IO) {
            // A slower older write must never overwrite a channel change or undo a disconnect.
            val saved = sessionStore.save(snapshot) {
                checkpoint === snapshot && keepAliveEnabled && !isStopping && sessionParams === params
            }
            if (!saved) withContext(Dispatchers.Main) {
                if (checkpoint === snapshot) checkpoint = null
            }
        }
    }

    private fun clearRecovery() {
        checkpoint = null
        KeepAliveScheduler.cancel(applicationContext)
        sessionStore.clear()
        keepAliveStats.recordCleanShutdown()
    }

    /** True while this process is doing something with the session that a watchdog must not touch. */
    val isSessionBusy: Boolean
        get() = isStopping || manualConnectPending ||
            tsClient.isConnected ||
            resumeJob?.isActive == true ||
            reconnectJob?.isActive == true

    /**
     * Rebuilds the session recorded by [SessionSnapshotStore].
     *
     * Runs after a process kill (the watchdog alarm) or a reboot (the boot receiver). Two attempts
     * are made here; if both fail the service leaves the retry to the next alarm instead of
     * spinning, which keeps a phone that is simply offline from burning its battery.
     */
    private fun startResume(foreground: Boolean) {
        val snapshot = sessionStore.load()
        if (snapshot == null) {
            finishResumeWithoutSession()
            return
        }
        val attempts = keepAliveStats.resumeAttempts()
        if (attempts >= KeepAlivePolicy.MAX_RESUME_ATTEMPTS) {
            clearRecovery()
            finishResumeWithoutSession()
            return
        }
        // Sticky restarts do not pass through the receiver. Arm the next check
        // before touching DataStore, loading the identity or opening a socket.
        KeepAliveScheduler.schedule(applicationContext, KeepAlivePolicy.retryDelayMs(attempts))
        keepAliveStats.recordResumeAttempt()
        if (!foreground) {
            finishResumeWithoutSession()
            return
        }
        resumedInBackground = !appInForeground
        _reconnect.value = ReconnectStatus(active = true, attempt = 1)
        updateNotification()

        resumeJob = serviceScope.launch {
            var identity: Identity? = null
            var restored = false
            try {
                val enabled = SettingsStore(this@TsConnectionService).keepAlive.first()
                if (!enabled || !keepAliveEnabled) {
                    clearRecovery()
                    return@launch
                }
                settingsLoaded = true
                acquireWakeLock()
                withContext(Dispatchers.IO) {
                    identity = Identity.load(File(filesDir, "identity.ini").absolutePath)
                }
                val key = checkNotNull(identity)
                for (attempt in 1..KeepAlivePolicy.ATTEMPTS_PER_WAKE) {
                    ensureActive()
                    if (isStopping || !keepAliveEnabled) return@launch
                    acquireWakeLock()
                    val failure = connectInternal(
                        snapshot.address, key, snapshot.nickname, snapshot.password, isReconnect = true,
                    )
                    if (failure == null) {
                        ensureActive()
                        sessionParams = SessionParams(snapshot.address, key, snapshot.nickname, snapshot.password)
                        restored = true
                        lastChannelId = snapshot.channelId ?: currentChannelId()
                        keepAliveStats.recordResurrection()
                        restoreChannelAfterReconnect(snapshot.channelId)
                        onSessionReady()
                        _reconnect.value = ReconnectStatus()
                        updateNotification()
                        return@launch
                    }
                    Log.w(TAG, "Session recovery failed (round ${attempts + 1}, attempt $attempt)", failure)
                    if (attempt < KeepAlivePolicy.ATTEMPTS_PER_WAKE) delay(KeepAlivePolicy.ATTEMPT_GAP_MS)
                }
            } finally {
                if (!restored) {
                    identity?.close()
                    // A manual connection may have taken over while we were suspended.
                    if (isActive && !isStopping) {
                        releaseWakeLock()
                        finishResumeWithoutSession()
                    }
                }
            }
        }
    }

    /**
     * Nothing to show and nothing connected: leave the foreground and let the next alarm try again.
     *
     * The snapshot is *not* cleared here — it is the retry's input.
     */
    private fun finishResumeWithoutSession() {
        _reconnect.value = ReconnectStatus()
        updateNotification()
        stopForeground(STOP_FOREGROUND_REMOVE)
        if (latestStartId != 0) stopSelf(latestStartId) else stopSelf()
    }

    /**
     * Watches for an unexpected connection loss and drives the automatic
     * reconnection loop. A mid-session drop used to leave the user sitting in the
     * channel with no audio at all: sendAudio() was silently dropped while the
     * microphone kept working locally, so nothing ever recovered the session.
     */
    private fun startConnectionWatchdog() {
        tsClient.state
            .onEach { state ->
                if (state == ConnectionState.DISCONNECTED) {
                    maybeStartAutoReconnect()
                }
            }
            .launchIn(serviceScope)
    }

    private fun maybeStartAutoReconnect() {
        val params = sessionParams ?: return
        if (isStopping || isIntentionalDisconnect) return
        if (reconnectJob?.isActive == true) return
        if (!autoReconnectEnabled) {
            Log.i(TAG, "Connection lost; automatic reconnection is disabled in settings")
            disconnectAndStop()
            return
        }
        Log.i(TAG, "Connection lost; scheduling automatic reconnection to ${params.address}")
        // Announce synchronously with the state change so the UI keeps the user on
        // the server screen instead of navigating back to the connection screen.
        _reconnect.value = ReconnectStatus(active = true)
        val channelId = currentChannelId() ?: lastChannelId
        reconnectJob = serviceScope.launch { runAutoReconnect(params, channelId) }
    }

    /**
     * A WiFi↔cellular handover kills the UDP session, but the client only notices
     * when its keepalive times out — several seconds of silence. Reconnecting as
     * soon as the platform reports a usable network turns that into a blip.
     */
    private fun forceImmediateReconnect() {
        val params = sessionParams ?: return
        if (isStopping || isIntentionalDisconnect) return
        if (!autoReconnectEnabled) return
        if (reconnectJob?.isActive == true) return
        // A handover fires several callbacks (one per network); collapse them.
        val now = SystemClock.elapsedRealtime()
        if (now - lastNetworkSwitchReconnectAt < NETWORK_SWITCH_DEBOUNCE_MS) return
        lastNetworkSwitchReconnectAt = now

        Log.i(TAG, "Network changed; forcing an immediate reconnect to ${params.address}")
        _reconnect.value = ReconnectStatus(active = true)
        val channelId = currentChannelId() ?: lastChannelId
        // Claim the reconnect job before disconnecting. The state collector then
        // cannot schedule another retry while the native socket is closing.
        reconnectJob = serviceScope.launch {
            withContext(Dispatchers.IO) { runCatching { tsClient.disconnect() } }
            if (!isStopping && sessionParams === params) {
                runAutoReconnect(params, channelId, immediateFirstAttempt = true)
            }
        }
    }

    /**
     * Tell the user that someone opened a whisper at them. Debounced to one
     * toast per burst — an ongoing whisper conversation would otherwise cover
     * the screen; the amber ring carries the continuous state.
     */
    private fun maybeNotifyWhisperTalk(speakerId: Int) {
        val now = System.currentTimeMillis()
        if (now - lastWhisperNotifyAt < WHISPER_NOTIFY_DEBOUNCE_MS) return
        val nickname = tsClient.users.value.find { it.id == speakerId }?.nickname ?: return
        lastWhisperNotifyAt = now
        try {
            Toast.makeText(
                applicationContext,
                strings.getString(R.string.whisper_talk_toast, nickname),
                Toast.LENGTH_SHORT,
            ).show()
        } catch (e: Exception) {
            Log.w(TAG, "Whisper toast failed", e)
        }
    }

    private fun currentChannelId(): Long? {
        val myId = tsClient.clientId ?: return null
        return tsClient.users.value.find { it.id == myId }?.channelId
    }

    /** Put the user back into the channel they were in before the connection dropped. */
    private fun restoreChannelAfterReconnect(channelId: Long?) {
        channelRestoreJob?.cancel()
        if (channelId == null) {
            audioBridge.awaitChannel(waiting = false, confirmed = false)
            return
        }
        channelRestoreJob = serviceScope.launch {
            // Let the new session settle before moving.
            delay(RECONNECT_CHANNEL_RESTORE_DELAY_MS)
            if (!tsClient.isConnected || isStopping) return@launch
            val current = currentChannelId()
            if (current != channelId) {
                Log.i(TAG, "Restoring channel $channelId after reconnect (currently $current)")
                tsClient.moveToChannel(channelId)
                delay(RECONNECT_CHANNEL_RESTORE_DELAY_MS)
            }
            if (tsClient.isConnected) {
                val actual = currentChannelId()
                // Never resume an open mic in a fallback lobby after a failed move.
                audioBridge.awaitChannel(waiting = false, confirmed = actual == channelId)
                lastChannelId = actual ?: channelId
                saveCheckpoint()
            }
        }
    }

    private suspend fun runAutoReconnect(
        params: SessionParams,
        channelId: Long?,
        immediateFirstAttempt: Boolean = false,
    ) {
        Log.i(TAG, "Auto-reconnect loop started (address=${params.address})")
        // Offline: no point capturing, and let the CPU sleep between attempts.
        audioBridge.stopCapture()
        releaseWakeLock()
        var attempt = 0
        var delayMs = RECONNECT_FIRST_DELAY_MS
        try {
            while (true) {
                attempt++
                _reconnect.value = ReconnectStatus(
                    active = true,
                    attempt = attempt,
                    nextRetrySeconds = (delayMs / 1000).toInt(),
                )
                updateNotification()
                // A network handover already told us the old socket is dead, so the
                // first attempt goes out at once; the backoff only applies after a
                // failed try.
                if (attempt > 1 || !immediateFirstAttempt) {
                    delay(delayMs)
                }
                if (isStopping || isIntentionalDisconnect) break

                Log.i(TAG, "Auto-reconnect attempt $attempt to ${params.address}")
                // Keep the CPU awake for the attempt itself; connectInternal releases
                // the lock again if the attempt fails.
                acquireWakeLock()
                val failure = connectInternal(
                    address = params.address,
                    identity = params.identity,
                    nickname = params.nickname,
                    password = params.password,
                    isReconnect = true,
                )
                if (failure == null) {
                    Log.i(TAG, "Auto-reconnect succeeded on attempt $attempt")
                    restoreChannelAfterReconnect(channelId)
                    break
                }
                Log.w(TAG, "Auto-reconnect attempt $attempt failed: ${failure.message}")
                delayMs = (delayMs * 2).coerceAtMost(RECONNECT_MAX_DELAY_MS)
            }
        } finally {
            _reconnect.value = ReconnectStatus()
            reconnectJob = null
            updateNotification()
            Log.i(TAG, "Auto-reconnect loop finished")
        }
    }

    // Microphone watchdog: a connected voice session must always be capturing.
    // If capture ever stops while we are connected (and not on our way out),
    // bring it back instead of leaving the user silently unheard.
    private fun startMicWatchdog() {
        serviceScope.launch {
            while (true) {
                delay(MIC_WATCHDOG_INTERVAL_MS)
                if (isStopping || !tsClient.isConnected) continue
                if (!audioBridge.isCapturing.value && microphoneAllowed()) {
                    Log.w(TAG, "Capture is not running while connected; restarting it")
                    audioBridge.startCapture()
                }
            }
        }
    }

    override fun onStartCommand(intent: Intent?, flags: Int, startId: Int): Int {
        super.onStartCommand(intent, flags, startId)

        latestStartId = startId
        val restoring = intent == null || intent.action == ACTION_RESUME
        if (isStopping) {
            if (intent != null && intent.action == null) restartRequestedWhileStopping = true
            return START_NOT_STICKY
        }

        if (restoring && isSessionBusy) return if (keepAliveEnabled) START_STICKY else START_NOT_STICKY
        val foreground = foregroundTypes != 0 || startServiceForeground()
        if (instance == null) instance = this
        when {
            restoring -> {
                startResume(foreground)
                if (resumeJob == null) return START_NOT_STICKY
            }
            intent?.action == ACTION_DISCONNECT -> {
                disconnect()
                return START_NOT_STICKY
            }
            intent?.action == ACTION_TOGGLE_MUTE -> {
                audioBridge.toggleMute()
                updateNotification()
            }
            intent?.action == ACTION_TOGGLE_OUTPUT -> {
                audioBridge.toggleOutputMute()
                updateNotification()
            }
            else -> manualConnectPending = true
        }

        // Sticky whenever the keep-alive is on: the system asking us back is free recovery, and the
        // null-intent path above decides whether there is anything to rebuild. With the feature off,
        // a killed service stays dead, exactly like before.
        return if (keepAliveEnabled) START_STICKY else START_NOT_STICKY
    }

    /**
     * Binding is not used: the UI reaches this service through [instance] and the state
     * flows exposed by [tsClient]. This override exists only because Service declares
     * onBind abstract, so it deliberately reports that no binder is available.
     */
    override fun onBind(intent: Intent): IBinder? {
        super.onBind(intent)
        return null
    }

    /**
     * Posts the foreground notification, downgrading the service type if the platform insists.
     *
     * Two refusals are expected on a session that was rebuilt without a visible activity:
     *
     *  - Android 14 does not let a foreground service started in the background hold `microphone`;
     *  - Android 15 refuses `mediaPlayback` for a service started from `BOOT_COMPLETED`.
     *
     * Both degrade to a narrower type instead of failing: receiving audio, staying in the channel and
     * reconnecting are worth far more than the microphone type is, and the type is widened again by
     * [onReturnedToForeground] once the user is back on screen. Returns whether the service is
     * foreground now.
     */
    private fun startServiceForeground(): Boolean {
        val notification = buildNotification()
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.Q) {
            return try {
                startForeground(NOTIFICATION_ID, notification)
                foregroundTypes = 0
                true
            } catch (t: Throwable) {
                Log.w(TAG, "Could not start the foreground service", t)
                false
            }
        }

        val full = foregroundServiceType()
        for (candidate in foregroundTypeCandidates(full)) {
            try {
                startForeground(NOTIFICATION_ID, notification, candidate)
                foregroundTypes = candidate
                if (candidate != full) {
                    Log.i(TAG, "Foreground service started with reduced type=$candidate")
                }
                return true
            } catch (t: Throwable) {
                // Deliberately broad: a refused start throws SecurityException on 14 and
                // ForegroundServiceStartNotAllowedException on 12+, and neither is recoverable from
                // the inside.
                Log.w(TAG, "Foreground start refused with type=$candidate", t)
            }
        }
        return false
    }

    /**
     * The type sets to try, widest first.
     *
     * `specialUse` is the one type no platform restriction applies to, which is why it is the last
     * resort rather than the first: the narrower the declaration, the less the system is told about
     * what the process is doing, and the more likely a ROM's cleaner is to help it along.
     */
    private fun foregroundTypeCandidates(full: Int): List<Int> {
        val candidates = mutableListOf(full)
        val withoutMicrophone = full and ServiceInfo.FOREGROUND_SERVICE_TYPE_MICROPHONE.inv()
        if (withoutMicrophone != full) candidates += withoutMicrophone
        val specialUse = ServiceInfo.FOREGROUND_SERVICE_TYPE_SPECIAL_USE
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.UPSIDE_DOWN_CAKE) {
            val minimal = withoutMicrophone and ServiceInfo.FOREGROUND_SERVICE_TYPE_MEDIA_PLAYBACK.inv()
            if (minimal != withoutMicrophone && minimal != 0) candidates += minimal
            if (specialUse != 0 && candidates.none { it == specialUse }) candidates += specialUse
        }
        return candidates.distinct().filter { it != 0 }
    }

    private fun foregroundServiceType(): Int {
        var type = ServiceInfo.FOREGROUND_SERVICE_TYPE_MEDIA_PLAYBACK
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            type = type or ServiceInfo.FOREGROUND_SERVICE_TYPE_MICROPHONE
        }
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.UPSIDE_DOWN_CAKE) {
            type = type or ServiceInfo.FOREGROUND_SERVICE_TYPE_SPECIAL_USE
        }
        return type
    }

    private fun updateNotification() {
        val manager = getSystemService(NotificationManager::class.java)
        manager.notify(NOTIFICATION_ID, buildNotification())
    }

    private fun buildNotification(): Notification {
        val ctx = strings

        val contentIntent = PendingIntent.getActivity(
            this, 0,
            Intent(this, MainActivity::class.java),
            PendingIntent.FLAG_UPDATE_CURRENT or PendingIntent.FLAG_IMMUTABLE,
        )

        val disconnectIntent = PendingIntent.getService(
            this, 1,
            Intent(this, TsConnectionService::class.java).apply { action = ACTION_DISCONNECT },
            PendingIntent.FLAG_UPDATE_CURRENT or PendingIntent.FLAG_IMMUTABLE,
        )

        val muteIntent = PendingIntent.getService(
            this, 2,
            Intent(this, TsConnectionService::class.java).apply { action = ACTION_TOGGLE_MUTE },
            PendingIntent.FLAG_UPDATE_CURRENT or PendingIntent.FLAG_IMMUTABLE,
        )

        val outputIntent = PendingIntent.getService(
            this, 3,
            Intent(this, TsConnectionService::class.java).apply { action = ACTION_TOGGLE_OUTPUT },
            PendingIntent.FLAG_UPDATE_CURRENT or PendingIntent.FLAG_IMMUTABLE,
        )

        val serverName = tsClient.serverInfo.value?.name
        val reconnect = _reconnect.value
        val micMuted = audioBridge.isMuted.value
        val outputMuted = audioBridge.isOutputMuted.value
        val micStatus = audioBridge.micStatus.value

        // Title: which server; while reconnecting the server name may still be known.
        val title = serverName ?: ctx.getString(R.string.app_name)

        // Text: what is happening right now.
        val text = when {
            reconnect.active ->
                ctx.getString(R.string.reconnect_notification, maxOf(reconnect.attempt, 1))
            // A session rebuilt in the background cannot always hold the microphone; say so explicitly.
            resumedInBackground && micStatus != AudioBridge.MicStatus.RUNNING ->
                ctx.getString(R.string.keep_alive_mic_pending)
            micStatus == AudioBridge.MicStatus.UNAVAILABLE ->
                ctx.getString(R.string.mic_unavailable_short)
            else -> buildStatusText(ctx)
        }
        val micLabel = ctx.getString(if (micMuted) R.string.notif_btn_mic_unmute else R.string.notif_btn_mic_mute)
        val outputLabel = ctx.getString(
            if (outputMuted) R.string.notif_btn_output_unmute else R.string.notif_btn_output_mute,
        )

        // 自定义单行布局：小米（澎湃OS）经典样式通知栏只渲染标准视图（高度受限），
        // 媒体卡片（MediaStyle）又带进度条与投屏按钮，因此把三个控制按键做进单行内容里。
        val views = RemoteViews(packageName, R.layout.notification_status)
        views.setImageViewResource(R.id.notif_icon, applicationInfo.icon)
        views.setTextViewText(R.id.notif_title, title)
        views.setTextViewText(R.id.notif_text, text)
        views.setTextViewText(R.id.notif_action_mic, micLabel)
        views.setTextViewText(R.id.notif_action_output, outputLabel)
        views.setTextViewText(R.id.notif_action_disconnect, ctx.getString(R.string.disconnect))
        views.setOnClickPendingIntent(R.id.notif_action_mic, muteIntent)
        views.setOnClickPendingIntent(R.id.notif_action_output, outputIntent)
        views.setOnClickPendingIntent(R.id.notif_action_disconnect, disconnectIntent)

        return NotificationCompat.Builder(this, TsDroidApp.CHANNEL_ID_CONNECTION)
            .setSmallIcon(R.drawable.ic_voice_notification)
            // Title/text 仅作为低性能场景（手环 / AOD）的降级内容，正常渲染走自定义布局
            .setContentTitle(title)
            .setContentText(text)
            .setContent(views)
            .setCustomBigContentView(views)
            .setContentIntent(contentIntent)
            .setOngoing(true)
            .setOnlyAlertOnce(true)
            .setSilent(true)
            .setShowWhen(false)
            .setCategory(NotificationCompat.CATEGORY_SERVICE)
            .setVisibility(NotificationCompat.VISIBILITY_PUBLIC)
            .setForegroundServiceBehavior(NotificationCompat.FOREGROUND_SERVICE_IMMEDIATE)
            .build()
    }

    /** One status line: channel · who is talking · microphone/speaker state. */
    private fun buildStatusText(ctx: Context): String {
        val parts = mutableListOf<String>()

        val channelName = currentChannelId()?.let { channelId ->
            tsClient.channels.value.firstOrNull { it.id == channelId }?.name
        }
        channelName?.let { parts.add(ctx.getString(R.string.notif_status_channel, it)) }

        val myId = tsClient.clientId
        val speakerId = activeSpeakerId
        when {
            speakerId != null && speakerId == myId ->
                parts.add(ctx.getString(R.string.notif_status_you_speaking))
            speakerId != null -> {
                val nickname = tsClient.users.value.find { it.id == speakerId }?.nickname
                if (nickname != null) {
                    parts.add(
                        ctx.getString(
                            if (activeSpeakerIsWhisper) R.string.notif_status_speaking_whisper
                            else R.string.notif_status_speaking,
                            nickname,
                        ),
                    )
                }
            }
            delayedLocalSpeaking -> parts.add(ctx.getString(R.string.notif_status_you_speaking))
        }

        parts.add(
            when {
                audioBridge.isMuted.value -> ctx.getString(R.string.notif_status_mic_muted)
                audioBridge.isOutputMuted.value -> ctx.getString(R.string.notif_status_output_muted)
                else -> ctx.getString(R.string.notif_status_mic_on)
            }
        )
        return parts.joinToString(" · ")
    }

    /**
     * The notification channel this service's foreground notification is posted on.
     *
     * `createNotificationChannel` is idempotent, so this costs nothing after the first start.
     *
     * The channel is `IMPORTANCE_DEFAULT` and silent: a channel's importance cannot be raised once
     * it exists, and the old `IMPORTANCE_LOW` one let some ROMs collapse the notification into
     * nothing — an invisible foreground service is treated as a background process by every "memory
     * cleaner" out there. The old channel is deleted so the list does not show two entries.
     */
    private fun createNotificationChannel() {
        val manager = getSystemService(NotificationManager::class.java)
        val channel = NotificationChannel(
            TsDroidApp.CHANNEL_ID_CONNECTION,
            strings.getString(R.string.channel_connection),
            NotificationManager.IMPORTANCE_DEFAULT,
        ).apply {
            description = strings.getString(R.string.channel_connection_desc)
            setShowBadge(false)
            // Silent: the notification is a status line, not an event.
            setSound(null, null)
            enableVibration(false)
            lockscreenVisibility = Notification.VISIBILITY_PUBLIC
        }
        manager.createNotificationChannel(channel)
        runCatching { manager.deleteNotificationChannel(TsDroidApp.CHANNEL_ID_CONNECTION_LEGACY) }
    }

    /**
     * Whether this process may capture from the microphone right now.
     *
     * Two reasons it may not: the user is in the app with a foreground service that was never given
     * the microphone type (only possible on an old platform), or a background resurrection could not
     * hold the type at all. Either way, opening the record would produce a silent call, so capture is
     * deferred until [onReturnedToForeground] widens the type again.
     */
    private fun microphoneAllowed(): Boolean {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.R) return true
        return (foregroundTypes and ServiceInfo.FOREGROUND_SERVICE_TYPE_MICROPHONE) != 0
    }

    fun hasActiveConnection(address: String? = null): Boolean {
        return !isStopping &&
            tsClient.isConnected &&
            (address == null || tsClient.serverAddress == address)
    }

    suspend fun connect(
        address: String,
        identity: Identity,
        nickname: String,
        password: String?,
        initialChannel: String? = null,
    ): Throwable? {
        if (isStopping) {
            return IllegalStateException("Connection service is still stopping. Please try again.")
        }

        // Retrying with another identity can reuse the service after its notification
        // was removed. Do not leave a successful second attempt without a foreground service.
        if (foregroundTypes == 0 && !startServiceForeground()) {
            manualConnectPending = false
            return IllegalStateException(strings.getString(R.string.error_service_start_failed))
        }
        if (tsClient.isConnected || audioBridge.isCapturing.value) audioBridge.stopCapture()
        WhisperManager.detach()
        sessionStatus = AwayStatus.ONLINE
        sessionAwayMessage = ""
        tsClient.forgetAway()
        audioBridge.setForcedMuted(false)
        manualConnectPending = true
        reconnectJob?.cancel()
        reconnectJob = null
        resumeJob?.cancel()
        resumeJob = null
        channelRestoreJob?.cancel()
        lastChannelId = null
        _reconnect.value = ReconnectStatus()
        sessionParams = null
        clearRecovery()
        resumedInBackground = false
        isIntentionalDisconnect = false
        try {
            val failure = connectInternal(
                address, identity, nickname, password, isReconnect = false, initialChannel = initialChannel,
            )
            if (failure == null && !isStopping) {
                sessionParams = SessionParams(address, identity, nickname, password)
                lastChannelId = currentChannelId()
                onSessionReady()
            }
            return failure
        } finally {
            manualConnectPending = false
        }
    }

    private suspend fun connectInternal(
        address: String,
        identity: Identity,
        nickname: String,
        password: String?,
        isReconnect: Boolean,
        initialChannel: String? = null,
    ): Throwable? {
        return try {
            tsClient.connect(address, identity, nickname, password, initialChannel)
            if (isStopping) throw kotlinx.coroutines.CancellationException("Service stopping")
            acquireWakeLock()
            // Process resurrection has no trustworthy manual mute state. Restore listening
            // only. An in-process reconnect may resume speech once its channel is confirmed.
            val restoredProcess = isReconnect && sessionParams == null
            audioBridge.awaitChannel(waiting = isReconnect, confirmed = !restoredProcess)
            audioBridge.startSession()
            WhisperManager.attach(tsClient, audioBridge)
            if (microphoneAllowed()) {
                audioBridge.startCapture()
            } else {
                // Deliberately not started, rather than started and refused: on Android 14 a
                // foreground service that was rebuilt in the background has no microphone access,
                // and a record that opens into silence looks like a working call to everyone but the
                // people listening. Capture starts in onReturnedToForeground instead.
                Log.i(TAG, "Skipping capture: the background session has no microphone access")
            }
            // Sync initial mute state with server. Forced: a fresh connection
            // starts unmuted server-side even when our local state did not change.
            if (audioBridge.isMuted.value) {
                tsClient.setInputMuted(true, force = true)
            }
            // Start event loop
            tsClient.startEventLoop()
            null
        } catch (e: Throwable) {
            if (e is kotlinx.coroutines.CancellationException) throw e
            Log.e(TAG, "Connection error", e)
            if (isReconnect) {
                // Keep the foreground service (and its retry loop) alive while offline.
                releaseWakeLock()
                audioBridge.stopCapture()
            } else {
                cleanupFailedConnection()
            }
            e
        }
    }

    fun disconnect() {
        disconnectAndStop()
    }

    /**
     * A live voice connection must keep the CPU awake; without it some devices
     * suspend the capture path soon after the screen turns off.
     */
    private fun acquireWakeLock() {
        if (wakeLock?.isHeld == true) return
        try {
            val manager = getSystemService(Context.POWER_SERVICE) as? PowerManager ?: return
            val lock = manager.newWakeLock(PowerManager.PARTIAL_WAKE_LOCK, "TS6Droid:connection")
            lock.setReferenceCounted(false)
            lock.acquire()
            wakeLock = lock
            Log.i(TAG, "Partial wake lock acquired")
        } catch (e: Throwable) {
            Log.w(TAG, "Failed to acquire wake lock", e)
        }
    }

    private fun releaseWakeLock() {
        val lock = wakeLock
        wakeLock = null
        try {
            if (lock?.isHeld == true) lock.release()
        } catch (e: Throwable) {
            Log.w(TAG, "Failed to release wake lock", e)
        }
    }

    private fun disconnectAndStop() {
        if (isStopping) return
        prepareToStop()
        isIntentionalDisconnect = true
        serviceScope.launch(Dispatchers.IO) {
            try {
                tsClient.disconnect()
            } finally {
                withContext(Dispatchers.Main) {
                    finishStopOrRestart()
                }
            }
        }
    }

    private fun prepareToStop() {
        isStopping = true
        reconnectJob?.cancel()
        reconnectJob = null
        resumeJob?.cancel()
        resumeJob = null
        _reconnect.value = ReconnectStatus()
        sessionParams = null
        channelRestoreJob?.cancel()
        lastChannelId = null
        manualConnectPending = false
        clearRecovery()
        resumedInBackground = false
        if (instance == this) {
            instance = null
        }
        unregisterNetworkCallback()
        audioBridge.stopCapture()
        releaseWakeLock()
        WhisperManager.detach()
    }

    private fun unregisterNetworkCallback() {
        defaultNetwork = null
        try {
            connectivityManager?.unregisterNetworkCallback(networkCallback)
        } catch (_: Exception) {
            // Never registered, or the platform already dropped it.
        }
    }

    override fun onDestroy() {
        unregisterNetworkCallback()
        if (instance === this) {
            instance = null
        }
        if (!isStopping && keepAliveEnabled && sessionParams != null && sessionStore.exists()) {
            KeepAliveScheduler.schedule(applicationContext, KeepAlivePolicy.TASK_REMOVED_DELAY_MS)
        }
        isStopping = true
        serviceScope.cancel()
        releaseWakeLock()
        WhisperManager.detach()
        serviceViewModelStore.clear()
        audioBridge.stopCapture()
        // Native disconnect can wait for a server reply. Do not stall the main thread.
        CoroutineScope(Dispatchers.IO).launch {
            runCatching { tsClient.release() }.onFailure { Log.w(TAG, "Client release failed", it) }
            runCatching { audioBridge.release() }.onFailure { Log.w(TAG, "Audio release failed", it) }
        }
        super.onDestroy()
    }

    private fun cleanupFailedConnection() {
        audioBridge.stopCapture()
        releaseWakeLock()
        WhisperManager.detach()
        isStopping = false
        restartRequestedWhileStopping = false
        instance = this
        stopForeground(STOP_FOREGROUND_REMOVE)
        foregroundTypes = 0
    }

    private fun finishStopOrRestart() {
        if (restartRequestedWhileStopping) {
            restartRequestedWhileStopping = false
            isStopping = false
            manualConnectPending = true
            registerNetworkCallback()
            instance = this
            updateNotification()
            return
        }

        stopForeground(STOP_FOREGROUND_REMOVE)
        if (latestStartId != 0) {
            stopSelf(latestStartId)
        } else {
            stopSelf()
        }
    }

    /**
     * Removing the app from the recents screen (or a ROM's "clear all" doing it for the user) must
     * not end a call.
     *
     * It used to: this callback disconnected and stopped the service, which is why a TeamSpeak
     * session could not survive the one gesture every Chinese ROM's memory cleaner is bound to. The
     * session now stays up, and — because some cleaners kill the process a moment after this
     * callback — a short-delay watchdog alarm is armed at the same time. If the process survives it,
     * the alarm is a no-op at worst.
     */
    override fun onTaskRemoved(rootIntent: Intent?) {
        // A session that is merely reconnecting is still the user's session: removing the task must
        // not be the thing that finally ends it.
        val sessionInProgress = !isStopping &&
            (manualConnectPending || tsClient.isConnected || reconnectJob?.isActive == true || resumeJob?.isActive == true)
        if (keepAliveEnabled && sessionInProgress) {
            Log.i(TAG, "Task removed; keeping the session alive and arming the watchdog")
            KeepAliveScheduler.schedule(applicationContext, KeepAlivePolicy.TASK_REMOVED_DELAY_MS)
        } else {
            Log.d(TAG, "Task removed; disconnecting foreground TS session")
            disconnectAndStop()
        }
        super.onTaskRemoved(rootIntent)
    }

    /**
     * Tracks whether the Activity is on screen so background session resume knows whether it was
     * started in the background, and restores full foreground-service types when returning.
     */
    fun setAppInForeground(foreground: Boolean) {
        if (appInForeground == foreground) return
        appInForeground = foreground
        if (foreground) {
            onReturnedToForeground()
        }
    }

    /**
     * The user is back on screen: take the chance to restore what a background start could not.
     *
     * A session resumed from the background may have been posted without the microphone service type
     * (see [startServiceForeground]), and the capture loop may have been refused by the platform. The
     * user being visible is exactly the moment both become allowed again, so the full type is
     * re-declared and the microphone restarted immediately instead of waiting for the watchdog.
     */
    private fun onReturnedToForeground() {
        if (!tsClient.isConnected && resumeJob?.isActive != true && reconnectJob?.isActive != true) return
        resumedInBackground = false
        val full = foregroundServiceType()
        if (foregroundTypes != full) {
            startServiceForeground()
        }
        if (tsClient.isConnected && microphoneAllowed() && !audioBridge.isCapturing.value) {
            serviceScope.launch { audioBridge.startCapture() }
        }
        updateNotification()
    }
}
