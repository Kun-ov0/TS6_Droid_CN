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
import android.net.NetworkRequest
import android.os.Build
import android.os.Bundle
import android.os.IBinder
import android.os.LocaleList
import android.os.PowerManager
import android.os.SystemClock
import android.util.Log
import android.widget.Toast
import android.support.v4.media.session.PlaybackStateCompat
import androidx.media.app.NotificationCompat as MediaNotificationCompat
import android.support.v4.media.session.MediaSessionCompat
import androidx.core.app.NotificationCompat
import androidx.lifecycle.LifecycleService
import dev.tslib.ConnectionState
import dev.tslib.Identity
import dev.tsdroid.MainActivity
import dev.tsdroid.han.R
import dev.tsdroid.TsDroidApp
import dev.tsdroid.bridge.AudioBridge
import dev.tsdroid.bridge.TsClient
import dev.tsdroid.data.BookmarkStore
import dev.tsdroid.data.SettingsStore
import kotlinx.coroutines.CoroutineExceptionHandler
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.cancel
import kotlinx.coroutines.delay
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.flow.first
import kotlinx.coroutines.flow.launchIn
import kotlinx.coroutines.flow.onEach
import kotlinx.coroutines.launch
import kotlinx.coroutines.withContext
import java.util.Locale

/**
 * State of the automatic reconnection loop, exposed so the UI can stay on the
 * server screen (instead of bouncing the user back) while we retry.
 */
data class ReconnectStatus(
    val active: Boolean = false,
    val attempt: Int = 0,
    val nextRetrySeconds: Int = 0,
)

class TsConnectionService : LifecycleService() {

    companion object {
        private const val TAG = "TsConnService"
        private const val NOTIFICATION_ID = 1
        private const val ACTION_DISCONNECT = "com.flammedemon.ts6droid.DISCONNECT"
        private const val ACTION_TOGGLE_MUTE = "com.flammedemon.ts6droid.TOGGLE_MUTE"
        private const val ACTION_TOGGLE_OUTPUT = "com.flammedemon.ts6droid.TOGGLE_OUTPUT"
        private const val SPEAKER_DELAY_MS = 500L

        /** One "someone is whispering to you" toast per burst, at most this often. */
        private const val WHISPER_NOTIFY_DEBOUNCE_MS = 15_000L

        private const val MIC_WATCHDOG_INTERVAL_MS = 30000L // 30 seconds
        private const val RECONNECT_FIRST_DELAY_MS = 3000L
        private const val RECONNECT_MAX_DELAY_MS = 60000L
        private const val RECONNECT_CHANNEL_RESTORE_DELAY_MS = 1500L

        /** One network handover fires several callbacks; collapse them into one reconnect. */
        private const val NETWORK_SWITCH_DEBOUNCE_MS = 4000L

        /** Reconnect at most once per burst of network-change callbacks. */
        private const val NETWORK_RECONNECT_DEBOUNCE_MS = 5_000L

        var instance: TsConnectionService? = null
            private set
    }

    /**
     * Service-scope failures are logged, not fatal.
     *
     * This scope drives a live voice connection. An unhandled exception in a `launch` goes to the
     * thread's crash handler and takes the whole process down — which is how bugs in the old
     * floating window ended a call instead of just mis-drawing a bubble. The connection paths
     * handle their own errors; anything that still escapes is a UI-level mistake and must not be
     * allowed to kill the session.
     */
    private val serviceScope = CoroutineScope(
        SupervisorJob() +
            Dispatchers.Main +
            CoroutineExceptionHandler { _, error ->
                Log.e(TAG, "Unhandled failure in the service, keeping the session alive", error)
            },
    )

    val tsClient = TsClient()
    lateinit var audioBridge: AudioBridge
        private set

    // ── Notification status state ─────────────────────────────────────────────
    /** Name of the channel the local user currently sits in (null when unknown). */
    private var currentChannelName: String? = null
    /** Speaker currently talking, after the [SPEAKER_DELAY_MS] debounce. */
    private var activeSpeakerId: Int? = null
    private var activeSpeakerIsWhisper: Boolean = false
    private var pendingSpeakerId: Int? = null
    private var speakerUpdateJob: Job? = null

    // Debounced local voice activity, so a short burst does not rewrite the
    // notification twice within a blink.
    private var pendingLocalSpeaking: Boolean? = null
    private var localSpeakingJob: Job? = null
    private var delayedLocalSpeaking: Boolean = false

    // Debounce for "someone is whispering to you" toasts: one per burst, so a
    // whisper conversation does not spam the screen.
    private var lastWhisperNotifyAt = 0L

    /**
     * The notification (and, previously, the floating window) must follow the app's chosen
     * language, not the system locale. Rebuilt whenever the language setting changes.
     */
    @Volatile private var localizedContext: Context? = null

    /**
     * 媒体会话：小米（澎湃OS/MIUI）经典样式通知栏只渲染标准视图（高度受限），
     * 标准操作按钮仅大视图可见，唯一例外是媒体通知 —— 系统会把它渲染成媒体卡片，
     * 控制按钮在折叠状态下完整可见。前台通知因此使用 MediaStyle + MediaSession。
     */
    private var mediaSession: MediaSessionCompat? = null

    private var isIntentionalDisconnect = false
    private var latestStartId = 0
    @Volatile private var isStopping = false
    @Volatile private var restartRequestedWhileStopping = false
    private var wakeLock: PowerManager.WakeLock? = null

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
    private val networkCallback = object : ConnectivityManager.NetworkCallback() {
        override fun onAvailable(network: Network) {
            forceImmediateReconnect()
        }
    }

    override fun onCreate() {
        super.onCreate()
        isStopping = false
        restartRequestedWhileStopping = false
        instance = this
        Log.d(TAG, "Foreground Service Created")
        // Created here rather than in Application.onCreate: this service is the only thing that posts
        // on the channel, and creating it on every app start was a binder round trip on the way to the
        // first frame — for users who never connect at all, too.
        createNotificationChannel()
        audioBridge = AudioBridge(applicationContext, tsClient)
        audioBridge.initialize()

        // 媒体样式通知的会话（见 mediaSession 注释）。回调直接执行控制动作：
        // Android 13+ 的媒体卡片按钮来自 PlaybackState 的自定义动作，经回调送达。
        mediaSession = MediaSessionCompat(this, "TS6DroidSession").apply {
            isActive = true
            setCallback(object : MediaSessionCompat.Callback() {
                override fun onCustomAction(action: String?, extras: Bundle?) {
                    when (action) {
                        ACTION_TOGGLE_MUTE -> {
                            audioBridge.toggleMute()
                            updateNotification()
                        }
                        ACTION_TOGGLE_OUTPUT -> {
                            audioBridge.toggleOutputMute()
                            updateNotification()
                        }
                        ACTION_DISCONNECT -> disconnect()
                    }
                }
            })
        }

        // Reconnect the moment the platform hands us a different network. Failure to
        // register is not fatal: the keepalive timeout still recovers the session.
        try {
            connectivityManager?.registerNetworkCallback(
                NetworkRequest.Builder().build(),
                networkCallback,
            )
        } catch (e: Exception) {
            Log.w(TAG, "Network callback registration failed; falling back to timeout reconnect", e)
        }

        // Listen for talk status. Voice frames no longer arrive here: AudioBridge registers a
        // native AudioSink, and the native side hands each received frame straight to it — that
        // callback is also the only place a whisper frame is distinguishable from channel talk.
        // The active speaker is surfaced in the notification.
        tsClient.events.onEach { event ->
            when (event.type) {
                "talk_status_start" -> {
                    val speakerId = (event.data["user_id"] as? Number)?.toInt()
                    val isWhisper = event.data["is_whisper"] as? Boolean ?: false
                    if (speakerId != null) {
                        // Cancel any pending speaker stop
                        speakerUpdateJob?.cancel()
                        pendingSpeakerId = speakerId
                        if (isWhisper) maybeNotifyWhisperTalk(speakerId)

                        // Delay speaker update to avoid notification churn on stutters
                        speakerUpdateJob = serviceScope.launch {
                            delay(SPEAKER_DELAY_MS)
                            if (pendingSpeakerId == speakerId) {
                                activeSpeakerId = speakerId
                                activeSpeakerIsWhisper = isWhisper
                                updateNotification()
                            }
                        }
                    }
                }
                "talk_status_stop" -> {
                    val speakerId = (event.data["user_id"] as? Number)?.toInt()
                    if (speakerId != null && speakerId == activeSpeakerId) {
                        pendingSpeakerId = null
                        speakerUpdateJob?.cancel()
                        speakerUpdateJob = serviceScope.launch {
                            delay(SPEAKER_DELAY_MS)
                            if (pendingSpeakerId == null && activeSpeakerId == speakerId) {
                                activeSpeakerId = null
                                activeSpeakerIsWhisper = false
                                updateNotification()
                            }
                        }
                    }
                }
            }
        }.launchIn(serviceScope)

        tsClient.state.onEach { _ ->
            updateNotification()
        }.launchIn(serviceScope)

        // Member and channel updates change the channel name and the speaker's
        // nickname, both of which the notification shows.
        tsClient.users.onEach { _ ->
            updateNotification()
        }.launchIn(serviceScope)

        tsClient.channels.onEach { _ ->
            updateNotification()
        }.launchIn(serviceScope)

        // The notification follows the app's language (see localizedContext).
        serviceScope.launch {
            SettingsStore(this@TsConnectionService).language.collect { tag ->
                localizedContext = createLocalizedContext(tag)
                updateNotification()
            }
        }

        // Local voice activity ("you are talking") is debounced like the remote speaker.
        audioBridge.isLocalVoiceActive.onEach { isSpeaking ->
            localSpeakingJob?.cancel()
            pendingLocalSpeaking = isSpeaking
            localSpeakingJob = serviceScope.launch {
                delay(SPEAKER_DELAY_MS)
                if (pendingLocalSpeaking == isSpeaking) {
                    delayedLocalSpeaking = isSpeaking
                    updateNotification()
                }
            }
        }.launchIn(serviceScope)

        // Mute switches change the status line.
        audioBridge.isMuted.onEach { _ ->
            updateNotification()
        }.launchIn(serviceScope)

        audioBridge.isOutputMuted.onEach { _ ->
            updateNotification()
        }.launchIn(serviceScope)

        startMicWatchdog()
        startConnectionWatchdog()

        // Keep the auto-reconnect preference cached (see maybeStartAutoReconnect).
        BookmarkStore(this).autoReconnect
            .onEach { autoReconnectEnabled = it }
            .launchIn(serviceScope)

        // Surface microphone trouble in the notification while the app is in the background.
        audioBridge.micStatus
            .onEach { if (tsClient.isConnected || _reconnect.value.active) updateNotification() }
            .launchIn(serviceScope)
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
            return
        }
        Log.i(TAG, "Connection lost; scheduling automatic reconnection to ${params.address}")
        // Announce synchronously with the state change so the UI keeps the user on
        // the server screen instead of navigating back to the connection screen.
        _reconnect.value = ReconnectStatus(active = true)
        val channelId = currentChannelId()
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
        val channelId = currentChannelId()
        serviceScope.launch {
            // Drop the dead socket first so the new attempt is not competing with it.
            // That also flips the state to DISCONNECTED, which normally starts the
            // loop through maybeStartAutoReconnect(); starting it here covers the case
            // where the state did not change because the socket still looked alive.
            runCatching { tsClient.disconnect() }
            if (reconnectJob?.isActive != true) {
                reconnectJob = launch { runAutoReconnect(params, channelId, immediateFirstAttempt = true) }
            }
        }
    }

    /**
     * Tell the user that someone opened a whisper at them. Debounced to one
     * toast per burst — an ongoing whisper conversation would otherwise cover
     * the screen; the notification carries the continuous state.
     */
    private fun maybeNotifyWhisperTalk(speakerId: Int) {
        val now = System.currentTimeMillis()
        if (now - lastWhisperNotifyAt < WHISPER_NOTIFY_DEBOUNCE_MS) return
        val nickname = tsClient.users.value.find { it.id == speakerId }?.nickname ?: return
        lastWhisperNotifyAt = now
        try {
            Toast.makeText(
                applicationContext,
                getString(R.string.whisper_talk_toast, nickname),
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
        if (channelId == null) return
        serviceScope.launch {
            // Let the new session settle before moving.
            delay(RECONNECT_CHANNEL_RESTORE_DELAY_MS)
            if (!tsClient.isConnected || isStopping) return@launch
            val current = currentChannelId()
            if (current != channelId) {
                Log.i(TAG, "Restoring channel $channelId after reconnect (currently $current)")
                tsClient.moveToChannel(channelId)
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
                if (!audioBridge.isCapturing.value) {
                    Log.w(TAG, "Capture is not running while connected; restarting it")
                    audioBridge.startCapture(noiseSuppressionSetting())
                }
            }
        }
    }

    override fun onStartCommand(intent: Intent?, flags: Int, startId: Int): Int {
        super.onStartCommand(intent, flags, startId)
        if (intent == null) {
            Log.d(TAG, "Ignoring sticky restart without an explicit intent")
            stopSelf(startId)
            return START_NOT_STICKY
        }

        latestStartId = startId
        startServiceForeground()

        if (isStopping) {
            if (intent.action != ACTION_DISCONNECT) {
                Log.d(TAG, "Start requested while service is stopping; will reopen after disconnect completes")
                restartRequestedWhileStopping = true
            }
            return START_NOT_STICKY
        }

        if (instance == null) {
            instance = this
        }

        when (intent?.action) {
            ACTION_DISCONNECT -> {
                disconnect()
            }
            ACTION_TOGGLE_MUTE -> {
                audioBridge.toggleMute()
                updateNotification()
            }
            ACTION_TOGGLE_OUTPUT -> {
                audioBridge.toggleOutputMute()
                updateNotification()
            }
        }
        return START_NOT_STICKY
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

    private fun startServiceForeground() {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            startForeground(NOTIFICATION_ID, buildNotification(), foregroundServiceType())
        } else {
            startForeground(NOTIFICATION_ID, buildNotification())
        }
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

    /**
     * 同步媒体卡片状态：连接期间保持 PLAYING，卡片在通知栏中始终"激活"，
     * 三个自定义动作（麦克风 / 扬声器 / 断开）作为卡片按钮常驻显示。
     */
    private fun updateMediaSession() {
        val session = mediaSession ?: return
        val connected = tsClient.isConnected
        val state = PlaybackStateCompat.Builder()
            .setActions(0L)
            .setState(
                if (connected) PlaybackStateCompat.STATE_PLAYING else PlaybackStateCompat.STATE_PAUSED,
                0L, 0f,
            )
            .addCustomAction(
                PlaybackStateCompat.CustomAction.Builder(
                    ACTION_TOGGLE_MUTE,
                    getString(if (audioBridge.isMuted.value) R.string.unmute_mic else R.string.mute_mic),
                    android.R.drawable.ic_btn_speak_now,
                ).build()
            )
            .addCustomAction(
                PlaybackStateCompat.CustomAction.Builder(
                    ACTION_TOGGLE_OUTPUT,
                    getString(if (audioBridge.isOutputMuted.value) R.string.notif_output_on else R.string.notif_output_off),
                    android.R.drawable.ic_lock_silent_mode,
                ).build()
            )
            .addCustomAction(
                PlaybackStateCompat.CustomAction.Builder(
                    ACTION_DISCONNECT,
                    getString(R.string.disconnect),
                    android.R.drawable.ic_menu_close_clear_cancel,
                ).build()
            )
            .build()
        session.setPlaybackState(state)
    }

    private fun createLocalizedContext(languageTag: String): Context {
        val locale = Locale.forLanguageTag(languageTag)
        val configuration = Configuration(resources.configuration)
        configuration.setLocale(locale)
        configuration.setLocales(LocaleList(locale))
        return createConfigurationContext(configuration)
    }

    private fun buildNotification(): Notification {
        val ctx = localizedContext ?: this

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
            micStatus == AudioBridge.MicStatus.UNAVAILABLE ->
                ctx.getString(R.string.mic_unavailable_short)
            else -> buildStatusText(ctx)
        }
        val micLabel = ctx.getString(if (micMuted) R.string.unmute_mic else R.string.mute_mic)
        val outputLabel = ctx.getString(if (outputMuted) R.string.notif_output_on else R.string.notif_output_off)

        // 同步媒体卡片（按钮标签随静音状态变化）
        updateMediaSession()

        // 媒体样式通知：小米（澎湃OS/MIUI）经典样式只渲染标准视图、标准操作按钮
        // 仅大视图可见，唯一例外是媒体通知 —— 系统渲染为媒体卡片，控制按钮在折叠
        // 状态下完整可见。Android 13+ 的卡片按钮来自 PlaybackState 自定义动作
        // （见 updateMediaSession / onCustomAction），addAction 兜底旧版本。
        return NotificationCompat.Builder(this, TsDroidApp.CHANNEL_ID_CONNECTION)
            .setSmallIcon(android.R.drawable.ic_btn_speak_now)
            .setContentTitle(title)
            .setContentText(text)
            .setContentIntent(contentIntent)
            .setOngoing(true)
            .setOnlyAlertOnce(true)
            .addAction(0, micLabel, muteIntent)
            .addAction(0, outputLabel, outputIntent)
            .addAction(0, ctx.getString(R.string.disconnect), disconnectIntent)
            .setStyle(
                MediaNotificationCompat.MediaStyle()
                    .setMediaSession(mediaSession?.sessionToken)
                    .setShowActionsInCompactView(0, 1, 2)
            )
            .build()
    }

    /** One status line: channel · who is talking · microphone/speaker state. */
    private fun buildStatusText(ctx: Context): String {
        val parts = mutableListOf<String>()

        currentChannelName?.let { parts.add(ctx.getString(R.string.notif_status_channel, it)) }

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
     */
    private fun createNotificationChannel() {
        val channel = NotificationChannel(
            TsDroidApp.CHANNEL_ID_CONNECTION,
            getString(R.string.channel_connection),
            NotificationManager.IMPORTANCE_LOW,
        ).apply {
            description = getString(R.string.channel_connection_desc)
        }
        getSystemService(NotificationManager::class.java).createNotificationChannel(channel)
    }

    fun hasActiveConnection(address: String? = null): Boolean {
        return !isStopping &&
            tsClient.isConnected &&
            (address == null || tsClient.serverAddress == address)
    }

    suspend fun connect(address: String, identity: Identity, nickname: String, password: String?): Throwable? {
        if (isStopping) {
            return IllegalStateException("Connection service is still stopping. Please try again.")
        }

        // A manual connection supersedes any pending automatic retry.
        reconnectJob?.cancel()
        reconnectJob = null
        _reconnect.value = ReconnectStatus()
        sessionParams = null

        isIntentionalDisconnect = false
        val failure = connectInternal(address, identity, nickname, password, isReconnect = false)
        if (failure == null) {
            sessionParams = SessionParams(address, identity, nickname, password)
        }
        return failure
    }

    private suspend fun connectInternal(
        address: String,
        identity: Identity,
        nickname: String,
        password: String?,
        isReconnect: Boolean,
    ): Throwable? {
        return try {
            tsClient.connect(address, identity, nickname, password)
            acquireWakeLock()
            audioBridge.startCapture(noiseSuppressionSetting())
            // Sync initial mute state with server. Forced: a fresh connection
            // starts unmuted server-side even when our local state did not change.
            if (audioBridge.isMuted.value) {
                tsClient.setInputMuted(true, force = true)
            }
            // Start event loop
            tsClient.startEventLoop()
            // 密聊 routing: the manager owns the target list and re-applies it to
            // the native client on every connect, so an automatic reconnect does
            // not silently drop the user's whisper list.
            WhisperManager.attach(tsClient, audioBridge)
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

    private suspend fun noiseSuppressionSetting(): Boolean =
        runCatching { SettingsStore(this).noiseSuppression.first() }.getOrDefault(true)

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
        val stopStartId = latestStartId
        prepareToStop()
        isIntentionalDisconnect = true
        serviceScope.launch(Dispatchers.IO) {
            try {
                tsClient.disconnect()
            } finally {
                withContext(Dispatchers.Main) {
                    finishStopOrRestart(stopStartId)
                }
            }
        }
    }

    private fun prepareToStop() {
        isStopping = true
        reconnectJob?.cancel()
        reconnectJob = null
        _reconnect.value = ReconnectStatus()
        sessionParams = null
        if (instance == this) {
            instance = null
        }
        unregisterNetworkCallback()
        audioBridge.stopCapture()
        releaseWakeLock()
        releaseMediaSession()
        WhisperManager.detach()
    }

    private fun releaseMediaSession() {
        mediaSession?.apply {
            isActive = false
            release()
        }
        mediaSession = null
    }

    private fun unregisterNetworkCallback() {
        try {
            connectivityManager?.unregisterNetworkCallback(networkCallback)
        } catch (_: Exception) {
            // Never registered, or the platform already dropped it.
        }
    }

    override fun onDestroy() {
        unregisterNetworkCallback()
        releaseMediaSession()
        serviceScope.cancel()
        super.onDestroy()
    }

    private fun cleanupFailedConnection() {
        audioBridge.stopCapture()
        releaseWakeLock()
        releaseMediaSession()
        WhisperManager.detach()
        isStopping = false
        restartRequestedWhileStopping = false
        instance = this
        stopForeground(STOP_FOREGROUND_REMOVE)
    }

    private fun finishStopOrRestart(stopStartId: Int) {
        if (restartRequestedWhileStopping || latestStartId != stopStartId) {
            restartRequestedWhileStopping = false
            isStopping = false
            instance = this
            updateNotification()
            return
        }

        stopForeground(STOP_FOREGROUND_REMOVE)
        if (stopStartId != 0) {
            stopSelf(stopStartId)
        } else {
            stopSelf()
        }
    }

    override fun onTaskRemoved(rootIntent: Intent?) {
        Log.d(TAG, "Task removed; disconnecting foreground TS session")
        disconnectAndStop()
        super.onTaskRemoved(rootIntent)
    }
}
