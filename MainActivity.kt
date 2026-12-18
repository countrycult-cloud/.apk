package com.example.vhscam

import android.Manifest
import android.annotation.SuppressLint
import android.content.ContentResolver
import android.content.ContentValues
import android.content.Context
import android.content.SharedPreferences
import android.content.pm.ActivityInfo
import android.content.pm.PackageManager
import android.content.res.Configuration
import android.graphics.Bitmap
import android.graphics.Color
import android.graphics.Paint
import android.graphics.Rect
import android.graphics.drawable.GradientDrawable
import android.graphics.drawable.LayerDrawable
import android.hardware.camera2.CameraCharacteristics
import android.hardware.camera2.CameraManager
import android.hardware.camera2.CaptureRequest
import android.media.AudioFormat
import android.media.AudioRecord
import android.media.MediaCodec
import android.media.MediaCodecInfo
import android.media.MediaFormat
import android.media.MediaMuxer
import android.media.MediaRecorder
import android.net.Uri
import android.os.Bundle
import android.os.Environment
import android.os.ParcelFileDescriptor
import android.os.SystemClock
import android.provider.MediaStore
import android.util.Log
import android.util.Range
import android.util.Size
import android.view.Surface
import android.view.Gravity
import android.view.View
import android.view.ViewGroup
import android.view.WindowManager
import android.widget.Button
import android.widget.FrameLayout
import android.widget.ImageView
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.SeekBar
import android.widget.Switch
import android.widget.TextView
import android.widget.Toast
import androidx.activity.ComponentActivity
import androidx.activity.result.contract.ActivityResultContracts
import androidx.camera.camera2.interop.Camera2Interop
import androidx.camera.camera2.interop.ExperimentalCamera2Interop
import androidx.camera.core.CameraSelector
import androidx.camera.core.ImageAnalysis
import androidx.camera.core.ImageCapture
import androidx.camera.core.ImageCaptureException
import androidx.camera.core.ImageProxy
import androidx.camera.core.resolutionselector.AspectRatioStrategy
import androidx.camera.core.resolutionselector.ResolutionSelector
import androidx.camera.core.resolutionselector.ResolutionStrategy
import androidx.camera.lifecycle.ProcessCameraProvider
import androidx.core.content.ContextCompat
import java.text.SimpleDateFormat
import java.util.Date
import java.util.Locale
import java.util.concurrent.CountDownLatch
import java.util.concurrent.Executors
import java.util.concurrent.TimeUnit
import java.util.concurrent.atomic.AtomicInteger
import java.util.concurrent.atomic.AtomicLong
import kotlin.math.max
import kotlin.math.min
import kotlin.math.pow
import kotlin.math.roundToInt

/** Setting keys, defaults and the helpers that turn slider values into real numbers. */
object Cfg {
    const val PHOTO_Q = "photoQ"
    const val JPEG = "jpeg"
    const val PREV_RES = "prevRes"
    const val FPS = "fps"
    const val SHOW_FPS = "showFps"
    const val GRADE = "grade"
    const val CHROMA = "chroma"
    const val LUMA = "luma"
    const val RING = "ring"
    const val NOISE = "noise"
    const val SCAN = "scan"
    const val WOBBLE = "wobble"
    const val BURST = "burst"
    const val DROP = "drop"
    const val BAND = "band"
    const val STRIPE = "stripe"
    const val OSD = "osd"
    const val HL = "hl"
    const val SHARP = "sharp"
    const val FOCUS = "focus"
    const val RATIO = "ratio"
    const val AUTO_RES = "autoRes"
    const val AUDIO = "audio"
    const val MODE = "mode"
    const val LOOK = "look"
    const val STAMP = "stamp"

    val DEFAULTS: Map<String, Int> = mapOf(
        PHOTO_Q to 40, JPEG to 0, PREV_RES to 44, FPS to 30, SHOW_FPS to 0,
        GRADE to 100, CHROMA to 100, LUMA to 100, RING to 100, NOISE to 100, SCAN to 100,
        WOBBLE to 100, BURST to 100, DROP to 100, BAND to 1, STRIPE to 1, OSD to 1, HL to 40, SHARP to 50, FOCUS to 0,
        RATIO to 0, AUTO_RES to 1, AUDIO to 1, MODE to 0, LOOK to 0, STAMP to 0
    )

    /** Settings that belong to a "look" preset. Photo size, preview size and FPS are never touched by presets. */
    val LOOK_KEYS: List<String> = listOf(
        JPEG, GRADE, CHROMA, LUMA, RING, NOISE, SCAN, WOBBLE, BURST, DROP, BAND, STRIPE, OSD, HL, SHARP
    )

    val GLITCH_OFF: Map<String, Int> = mapOf(WOBBLE to 0, BURST to 0, DROP to 0, BAND to 0, STRIPE to 0)

    val SOFT: Map<String, Int> = mapOf(
        GRADE to 80, LUMA to 130, RING to 40, NOISE to 50, SCAN to 70,
        WOBBLE to 40, BURST to 30, DROP to 40
    )

    val REAL: Map<String, Int> = mapOf(
        GRADE to 90, CHROMA to 70, RING to 60, NOISE to 70, SCAN to 100,
        WOBBLE to 60, BURST to 50, DROP to 60, HL to 60, SHARP to 60
    )

    val HARD: Map<String, Int> = mapOf(
        JPEG to 40, GRADE to 150, CHROMA to 150, LUMA to 140, RING to 150, NOISE to 150, SCAN to 130,
        WOBBLE to 150, BURST to 150, DROP to 150
    )

    /** Photo effect resolution in pixels along the long side: 240 (very rough) at 0 up to 1600 at 100. */
    fun photoWidth(q: Int): Int = (240.0 * (1600.0 / 240.0).pow(q / 100.0)).roundToInt()

    val RATIO_NAMES = listOf("4:3", "16:9", "3:2", "1:1")
    val LOOK_NAMES = listOf("VHS", "Камкордер")
    val STAMP_NAMES = listOf("Дата", "Время", "Без штампа")

    /** Width / height of a landscape frame. */
    fun ratio(i: Int): Float = when (i) {
        1 -> 16f / 9f
        2 -> 3f / 2f
        3 -> 1f
        else -> 4f / 3f
    }

    /** Live preview resolution in pixels of width: 160 .. 480. */
    fun previewWidth(q: Int): Int = 160 + 320 * q / 100
}

class MainActivity : ComponentActivity() {

    private lateinit var prefs: SharedPreferences
    private lateinit var imageView: ImageView
    private lateinit var shutter: View
    private lateinit var fpsLabel: TextView
    private lateinit var recLabel: TextView
    private lateinit var flashBtn: TextView
    private lateinit var flipBtn: TextView
    private lateinit var modeBtn: TextView
    private lateinit var lookBtn: TextView
    private lateinit var settingsBtn: TextView
    private lateinit var settingsPanel: FrameLayout
    private lateinit var settingsBody: LinearLayout

    private val analysisExecutor = Executors.newSingleThreadExecutor()
    private val workers = Executors.newFixedThreadPool(3)
    private val photoExecutor = Executors.newSingleThreadExecutor()
    private val recExec = Executors.newSingleThreadExecutor()
    private var imageCapture: ImageCapture? = null
    private val startMs = SystemClock.elapsedRealtime()

    // snapshot of the settings, read by the camera threads
    @Volatile private var params = VhsParams()
    @Volatile private var previewW = 300
    @Volatile private var maxFps = 30
    @Volatile private var jpegAmt = 0
    @Volatile private var ratio = 4f / 3f
    @Volatile private var useBack = true
    @Volatile private var flashOn = false
    @Volatile private var avgMs = 30f
    @Volatile private var camLook = false
    @Volatile private var camStamp = 0
    private var camWarmStarted = false

    // frame pipeline state
    private val inflight = AtomicInteger(0)
    private val seqCounter = AtomicLong(0)
    @Volatile private var lastShown = 0L
    @Volatile private var lastSubmitNs = 0L
    private var shownFrames = 0
    private var fpsTickMs = 0L

    // video recording
    @Volatile private var recorder: Recorder? = null
    @Volatile private var recording = false
    @Volatile private var recStartMs = 0L
    private val recPending = AtomicInteger(0)
    private var recShownSec = -1

    private val requestPermission =
        registerForActivityResult(ActivityResultContracts.RequestPermission()) { granted ->
            if (granted) startCamera() else toast("Нужен доступ к камере")
        }

    private val requestAudio =
        registerForActivityResult(ActivityResultContracts.RequestPermission()) { granted ->
            if (!granted) toast("Без микрофона видео будет без звука")
            beginRecording(granted)
        }

    private fun isLandscape(): Boolean =
        resources.configuration.orientation == Configuration.ORIENTATION_LANDSCAPE

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        prefs = getSharedPreferences("vhscam", Context.MODE_PRIVATE)
        val landscape = isLandscape()

        val root = FrameLayout(this)
        root.setBackgroundColor(Color.BLACK)

        imageView = ImageView(this)
        imageView.scaleType = ImageView.ScaleType.FIT_CENTER
        root.addView(imageView, matchParent())

        // top buttons
        val top = LinearLayout(this)
        top.orientation = LinearLayout.HORIZONTAL
        top.gravity = Gravity.CENTER
        flashBtn = pill("Вспышка: выкл")
        flashBtn.setOnClickListener {
            flashOn = !flashOn
            flashBtn.text = if (flashOn) "Вспышка: вкл" else "Вспышка: выкл"
            imageCapture?.flashMode = if (flashOn) ImageCapture.FLASH_MODE_ON else ImageCapture.FLASH_MODE_OFF
        }
        flipBtn = pill("Камера: задняя")
        flipBtn.setOnClickListener {
            if (recording) return@setOnClickListener
            useBack = !useBack
            flipBtn.text = if (useBack) "Камера: задняя" else "Камера: фронт."
            startCamera()
        }
        settingsBtn = pill("Настройки")
        settingsBtn.setOnClickListener {
            if (recording) return@setOnClickListener
            buildSettings()
            settingsPanel.visibility = View.VISIBLE
        }
        top.addView(flashBtn, pillParams())
        top.addView(flipBtn, pillParams())
        top.addView(settingsBtn, pillParams())
        val topLp = FrameLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.TOP)
        topLp.topMargin = dp(if (landscape) 12 else 36)
        root.addView(top, topLp)

        fpsLabel = TextView(this)
        fpsLabel.setTextColor(Color.rgb(120, 255, 120))
        fpsLabel.textSize = 14f
        fpsLabel.setPadding(dp(8), dp(2), dp(8), dp(2))
        fpsLabel.setBackgroundColor(Color.argb(120, 0, 0, 0))
        val fpsLp = FrameLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.TOP or Gravity.START)
        fpsLp.topMargin = dp(if (landscape) 56 else 92)
        fpsLp.leftMargin = dp(12)
        root.addView(fpsLabel, fpsLp)

        recLabel = TextView(this)
        recLabel.setTextColor(Color.rgb(255, 80, 80))
        recLabel.textSize = 16f
        recLabel.setPadding(dp(8), dp(2), dp(8), dp(2))
        recLabel.setBackgroundColor(Color.argb(120, 0, 0, 0))
        recLabel.visibility = View.GONE
        val recLp = FrameLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.TOP or Gravity.END)
        recLp.topMargin = dp(if (landscape) 56 else 92)
        recLp.rightMargin = dp(12)
        root.addView(recLabel, recLp)

        shutter = View(this)
        shutter.setOnClickListener { onShutter() }
        val size = dp(76)
        val lp = if (landscape) {
            FrameLayout.LayoutParams(size, size, Gravity.END or Gravity.CENTER_VERTICAL).also { it.rightMargin = dp(28) }
        } else {
            FrameLayout.LayoutParams(size, size, Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL).also { it.bottomMargin = dp(40) }
        }
        root.addView(shutter, lp)

        modeBtn = pill("Режим: фото")
        modeBtn.setOnClickListener {
            if (recording) return@setOnClickListener
            put(Cfg.MODE, if (get(Cfg.MODE) == 1) 0 else 1)
            updateModeUi()
        }
        val modeLp = if (landscape) {
            FrameLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.END or Gravity.BOTTOM).also {
                it.rightMargin = dp(12)
                it.bottomMargin = dp(24)
            }
        } else {
            FrameLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.BOTTOM or Gravity.START).also {
                it.leftMargin = dp(16)
                it.bottomMargin = dp(62)
            }
        }
        root.addView(modeBtn, modeLp)

        lookBtn = pill("Вид: VHS")
        lookBtn.setOnClickListener {
            if (recording) return@setOnClickListener
            put(Cfg.LOOK, if (get(Cfg.LOOK) == 1) 0 else 1)
            refresh()
        }
        val lookLp = if (landscape) {
            FrameLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.END or Gravity.BOTTOM).also {
                it.rightMargin = dp(12)
                it.bottomMargin = dp(72)
            }
        } else {
            FrameLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.BOTTOM or Gravity.END).also {
                it.rightMargin = dp(16)
                it.bottomMargin = dp(62)
            }
        }
        root.addView(lookBtn, lookLp)

        // settings panel
        settingsPanel = FrameLayout(this)
        settingsPanel.setBackgroundColor(Color.argb(246, 12, 12, 20))
        settingsPanel.visibility = View.GONE
        settingsPanel.isClickable = true
        val scroll = ScrollView(this)
        settingsBody = LinearLayout(this)
        settingsBody.orientation = LinearLayout.VERTICAL
        settingsBody.setPadding(dp(16), dp(if (landscape) 16 else 44), dp(16), dp(32))
        scroll.addView(settingsBody, ViewGroup.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT))
        settingsPanel.addView(scroll, matchParent())
        root.addView(settingsPanel, matchParent())

        setContentView(root)
        refresh()
        updateModeUi()

        if (ContextCompat.checkSelfPermission(this, Manifest.permission.CAMERA) == PackageManager.PERMISSION_GRANTED) {
            startCamera()
        } else {
            requestPermission.launch(Manifest.permission.CAMERA)
        }
    }

    @Suppress("DEPRECATION")
    override fun onBackPressed() {
        if (settingsPanel.visibility == View.VISIBLE) {
            closeSettings()
        } else {
            super.onBackPressed()
        }
    }

    override fun onStop() {
        super.onStop()
        if (recording) stopRecording()
    }

    // ---------- settings storage ----------

    private fun get(key: String): Int = prefs.getInt(key, Cfg.DEFAULTS.getValue(key))

    private fun put(key: String, value: Int) {
        prefs.edit().putInt(key, value).apply()
    }

    /** Rebuilds the snapshot the camera threads read. Call on the UI thread after any change. */
    private fun refresh() {
        params = VhsParams(
            grade = get(Cfg.GRADE) / 100f,
            chroma = get(Cfg.CHROMA) / 100f,
            luma = get(Cfg.LUMA) / 100f,
            ring = get(Cfg.RING) / 100f,
            noise = get(Cfg.NOISE) / 100f,
            scan = get(Cfg.SCAN) / 100f,
            wobble = get(Cfg.WOBBLE) / 100f,
            burst = get(Cfg.BURST) / 100f,
            drop = get(Cfg.DROP) / 100f,
            band = get(Cfg.BAND) == 1,
            stripe = get(Cfg.STRIPE) == 1,
            osd = get(Cfg.OSD) == 1,
            hl = get(Cfg.HL) / 100f,
            sharp = get(Cfg.SHARP) / 100f
        )
        previewW = Cfg.previewWidth(get(Cfg.PREV_RES))
        maxFps = min(30, get(Cfg.FPS))
        jpegAmt = get(Cfg.JPEG)
        ratio = Cfg.ratio(get(Cfg.RATIO))
        fpsLabel.visibility = if (get(Cfg.SHOW_FPS) == 1) View.VISIBLE else View.GONE
        camLook = get(Cfg.LOOK) == 1
        camStamp = get(Cfg.STAMP)
        lookBtn.text = if (camLook) "Вид: Камкордер" else "Вид: VHS"
        if (camLook && !camWarmStarted) {
            camWarmStarted = true
            workers.execute {
                try {
                    CamcorderFx.warmUp()
                } catch (e: Throwable) {
                    Log.e(TAG, "camcorder warm-up failed", e)
                }
            }
        }
    }

    private fun applyPreset(overrides: Map<String, Int>) {
        val e = prefs.edit()
        for (k in Cfg.LOOK_KEYS) e.putInt(k, Cfg.DEFAULTS.getValue(k))
        for ((k, v) in overrides) e.putInt(k, v)
        e.apply()
        refresh()
        buildSettings()
    }

    /** Changes only the given settings, everything else stays as it is. */
    private fun setKeys(values: Map<String, Int>) {
        val e = prefs.edit()
        for ((k, v) in values) e.putInt(k, v)
        e.apply()
        refresh()
        buildSettings()
    }

    private fun resetAll() {
        val e = prefs.edit()
        for ((k, v) in Cfg.DEFAULTS) e.putInt(k, v)
        e.apply()
        refresh()
        buildSettings()
        updateModeUi()
        startCamera()
    }

    private fun closeSettings() {
        settingsPanel.visibility = View.GONE
    }

    private fun updateModeUi() {
        val video = get(Cfg.MODE) == 1
        modeBtn.text = if (video) "Режим: видео" else "Режим: фото"
        shutter.background = shutterDrawable(video, recording)
        flashBtn.visibility = if (video) View.GONE else View.VISIBLE
    }

    // ---------- settings screen ----------

    private fun buildSettings() {
        val b = settingsBody
        b.removeAllViews()

        val head = LinearLayout(this)
        head.orientation = LinearLayout.HORIZONTAL
        head.gravity = Gravity.CENTER_VERTICAL
        val title = TextView(this)
        title.text = "Настройки"
        title.setTextColor(Color.WHITE)
        title.textSize = 22f
        head.addView(title, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f))
        val close = button("Закрыть") { closeSettings() }
        head.addView(close, LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT))
        b.addView(head, rowParams())

        header("Готовые варианты")
        buttonRow(
            "Эталон" to { applyPreset(emptyMap()) },
            "Реалистичная кассета" to { applyPreset(Cfg.REAL) }
        )
        buttonRow(
            "Без глитчей" to { applyPreset(Cfg.GLITCH_OFF) },
            "Мягкий" to { applyPreset(Cfg.SOFT) },
            "Жёсткий" to { applyPreset(Cfg.HARD) }
        )

        header("Вид камеры")
        hint("«VHS» — прежний эффект. «Камкордер» — оцифрованная домашняя кассета: кадр 720×576 (5:4, всегда горизонтальный), своё зерно, цвет и штамп даты. В этом виде размер превью, качество фото, блочные артефакты, соотношение сторон и ползунки картинки не работают, всё зафиксировано. Работают вспышка, фокус, звук и выбор штампа.")
        choiceRow(Cfg.LOOK, Cfg.LOOK_NAMES)
        hint("Штамп в виде «Камкордер»")
        choiceRow(Cfg.STAMP, Cfg.STAMP_NAMES)

        header("Кадр")
        hint("Соотношение сторон. Кадр всегда поворачивается вместе с телефоном: 4:3 в горизонтали, 3:4 в вертикали.")
        choiceRow(Cfg.RATIO, Cfg.RATIO_NAMES)

        header("Фото")
        slider(Cfg.PHOTO_Q, "Качество фото", 0, 100, { v ->
            Cfg.photoWidth(v).toString() + " px" + if (v == 100) " (макс.)" else ""
        })
        hint("Размер по длинной стороне. Слева совсем шакальное, справа самое чёткое, что тянет эффект (1600 px). Больше не берём, иначе не хватит памяти.")
        slider(Cfg.JPEG, "Блочные артефакты", 0, 100)

        header("Превью, видео и скорость")
        slider(Cfg.PREV_RES, "Разрешение превью и видео", 0, 100, { v -> Cfg.previewWidth(v).toString() + " px" })
        slider(Cfg.FPS, "Максимум FPS", 5, 30, { v -> v.toString() })
        toggle(Cfg.AUTO_RES, "Авто-разрешение: само снижается, если телефон не успевает")
        hint("Потолок 30 кадров. Если превью тормозит, включи авто-разрешение или уменьши разрешение превью. Включи показ FPS, чтобы видеть цифру.")
        toggle(Cfg.SHOW_FPS, "Показывать FPS на экране")
        toggle(Cfg.AUDIO, "Записывать звук с видео")

        header("Фокус")
        slider(Cfg.FOCUS, "Фокус", 0, 100, { v -> focusLabel(v) }, onDone = { startCamera() })
        hint("Авто: телефон сам наводит резкость и размывает фон. Если подвинуть вправо, фокус фиксируется на выбранной дальности, и всё дальше неё остаётся резким, как у камкордера. Близкие предметы при этом будут мягкими. Работает не на всех телефонах.")

        header("Картинка")
        slider(Cfg.GRADE, "Цвет и контраст", 0, 200)
        slider(Cfg.CHROMA, "Смаз цвета", 0, 200)
        slider(Cfg.LUMA, "Мягкость, размытие", 0, 200)
        slider(Cfg.RING, "Перерезкость и ореолы", 0, 200)
        slider(Cfg.NOISE, "Зерно", 0, 200)
        slider(Cfg.SCAN, "Строки", 0, 200)
        slider(Cfg.HL, "Защита светов от пересвета", 0, 100)
        slider(Cfg.SHARP, "Подтяжка резкости (против размытого фона)", 0, 100)

        header("Глитчи и помехи")
        slider(Cfg.WOBBLE, "Дрожание строк", 0, 200)
        slider(Cfg.BURST, "Сбои трекинга, волны", 0, 200)
        slider(Cfg.DROP, "Белые полоски помех", 0, 200)
        toggle(Cfg.BAND, "Помеха и смаз в самом низу кадра")
        toggle(Cfg.STRIPE, "Фиолетовая полоса слева и чёрная справа")
        buttonRow("Убрать все глитчи" to { setKeys(Cfg.GLITCH_OFF) })

        header("Индикация камкордера")
        toggle(Cfg.OSD, "Показывать TBC, LP, счётчик, батарею")

        header("Прочее")
        buttonRow("Сбросить все настройки" to { resetAll() })
    }

    private fun header(text: String) {
        val t = TextView(this)
        t.text = text
        t.setTextColor(Color.rgb(179, 157, 219))
        t.textSize = 17f
        t.setPadding(0, dp(22), 0, dp(4))
        settingsBody.addView(t, rowParams())
    }

    private fun hint(text: String) {
        val t = TextView(this)
        t.text = text
        t.setTextColor(Color.rgb(150, 150, 160))
        t.textSize = 12f
        t.setPadding(0, 0, 0, dp(6))
        settingsBody.addView(t, rowParams())
    }

    private fun slider(
        key: String,
        label: String,
        min: Int,
        max: Int,
        fmt: (Int) -> String = { v -> "$v%" },
        onDone: (() -> Unit)? = null
    ) {
        val col = LinearLayout(this)
        col.orientation = LinearLayout.VERTICAL
        col.setPadding(0, dp(6), 0, dp(2))

        val line = LinearLayout(this)
        line.orientation = LinearLayout.HORIZONTAL
        val name = TextView(this)
        name.text = label
        name.setTextColor(Color.WHITE)
        name.textSize = 15f
        val value = TextView(this)
        value.setTextColor(Color.rgb(179, 157, 219))
        value.textSize = 15f
        value.gravity = Gravity.END
        line.addView(name, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f))
        line.addView(value, LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT))

        val bar = SeekBar(this)
        val cur = get(key).coerceIn(min, max)
        bar.max = max - min
        bar.progress = cur - min
        value.text = fmt(cur)
        bar.setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
            override fun onProgressChanged(seekBar: SeekBar?, progress: Int, fromUser: Boolean) {
                val v = progress + min
                value.text = fmt(v)
                if (fromUser) {
                    put(key, v)
                    refresh()
                }
            }

            override fun onStartTrackingTouch(seekBar: SeekBar?) {}

            override fun onStopTrackingTouch(seekBar: SeekBar?) {
                onDone?.invoke()
            }
        })
        col.addView(line, rowParams())
        col.addView(bar, rowParams())
        settingsBody.addView(col, rowParams())
    }

    private fun toggle(key: String, label: String) {
        val sw = Switch(this)
        sw.text = label
        sw.setTextColor(Color.WHITE)
        sw.textSize = 15f
        sw.isChecked = get(key) == 1
        sw.setPadding(0, dp(10), 0, dp(10))
        sw.setOnCheckedChangeListener { _, checked ->
            put(key, if (checked) 1 else 0)
            refresh()
        }
        settingsBody.addView(sw, rowParams())
    }

    private fun choiceRow(key: String, names: List<String>) {
        val row = LinearLayout(this)
        row.orientation = LinearLayout.HORIZONTAL
        val cur = get(key)
        for (i in names.indices) {
            val label = if (i == cur) "✓ " + names[i] else names[i]
            val bt = button(label) {
                put(key, i)
                refresh()
                buildSettings()
            }
            row.addView(bt, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f))
        }
        settingsBody.addView(row, rowParams())
    }

    private fun button(text: String, onClick: () -> Unit): Button {
        val bt = Button(this)
        bt.text = text
        bt.isAllCaps = false
        bt.textSize = 13f
        bt.setOnClickListener { onClick() }
        return bt
    }

    private fun buttonRow(vararg items: Pair<String, () -> Unit>) {
        val row = LinearLayout(this)
        row.orientation = LinearLayout.HORIZONTAL
        for (item in items) {
            row.addView(button(item.first, item.second), LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f))
        }
        settingsBody.addView(row, rowParams())
    }

    // ---------- camera ----------

    private fun focusDiopters(v: Int): Float = 5f * (100 - v) / 99f

    private fun focusLabel(v: Int): String {
        if (v == 0) return "Авто"
        val d = focusDiopters(v)
        return if (d < 0.1f) "Бесконечность" else String.format(Locale.US, "%.1f м", 1f / d)
    }

    /** Focus distance in diopters for manual focus, or null for auto focus or if the lens cannot do it. */
    private fun manualFocus(): Float? {
        val v = get(Cfg.FOCUS)
        if (v == 0) return null
        try {
            val cm = getSystemService(Context.CAMERA_SERVICE) as CameraManager
            val wantFacing = if (useBack) CameraCharacteristics.LENS_FACING_BACK else CameraCharacteristics.LENS_FACING_FRONT
            for (id in cm.cameraIdList) {
                val ch = cm.getCameraCharacteristics(id)
                if (ch.get(CameraCharacteristics.LENS_FACING) != wantFacing) continue
                val minFocus = ch.get(CameraCharacteristics.LENS_INFO_MINIMUM_FOCUS_DISTANCE) ?: return null
                if (minFocus <= 0f) return null
                return min(focusDiopters(v), minFocus)
            }
        } catch (e: Exception) {
            Log.e(TAG, "focus lookup failed", e)
        }
        return null
    }

    @OptIn(ExperimentalCamera2Interop::class)
    private fun <T> applyInterop(ext: Camera2Interop.Extender<T>, focus: Float?) {
        if (focus != null) {
            ext.setCaptureRequestOption(CaptureRequest.CONTROL_AF_MODE, CaptureRequest.CONTROL_AF_MODE_OFF)
            ext.setCaptureRequestOption(CaptureRequest.LENS_FOCUS_DISTANCE, focus)
        }
    }

    @OptIn(ExperimentalCamera2Interop::class)
    private fun startCamera() {
        val future = ProcessCameraProvider.getInstance(this)
        future.addListener({
            val provider = future.get()

            val ab = ImageAnalysis.Builder()
                .setResolutionSelector(
                    ResolutionSelector.Builder()
                        .setAspectRatioStrategy(AspectRatioStrategy.RATIO_4_3_FALLBACK_AUTO_STRATEGY)
                        .setResolutionStrategy(
                            ResolutionStrategy(Size(640, 480), ResolutionStrategy.FALLBACK_RULE_CLOSEST_HIGHER_THEN_LOWER)
                        )
                        .build()
                )
                .setOutputImageFormat(ImageAnalysis.OUTPUT_IMAGE_FORMAT_RGBA_8888)
                .setBackpressureStrategy(ImageAnalysis.STRATEGY_KEEP_ONLY_LATEST)
            val focus = manualFocus()
            applyInterop(Camera2Interop.Extender(ab), focus)
            val analysis = ab.build()
            analysis.setAnalyzer(analysisExecutor) { image -> analyze(image) }

            val cb = ImageCapture.Builder()
                .setCaptureMode(ImageCapture.CAPTURE_MODE_MINIMIZE_LATENCY)
                .setResolutionSelector(
                    ResolutionSelector.Builder()
                        .setAspectRatioStrategy(AspectRatioStrategy.RATIO_4_3_FALLBACK_AUTO_STRATEGY)
                        .setResolutionStrategy(
                            ResolutionStrategy(Size(2560, 1920), ResolutionStrategy.FALLBACK_RULE_CLOSEST_HIGHER_THEN_LOWER)
                        )
                        .build()
                )
            applyInterop(Camera2Interop.Extender(cb), focus)
            val capture = cb.build()
            capture.flashMode = if (flashOn) ImageCapture.FLASH_MODE_ON else ImageCapture.FLASH_MODE_OFF
            imageCapture = capture

            val selector = if (useBack) CameraSelector.DEFAULT_BACK_CAMERA else CameraSelector.DEFAULT_FRONT_CAMERA
            try {
                provider.unbindAll()
                provider.bindToLifecycle(this, selector, analysis, capture)
            } catch (e: Exception) {
                Log.e(TAG, "bind failed", e)
                toast("Не удалось запустить камеру")
            }
        }, ContextCompat.getMainExecutor(this))
    }

    /** Live preview and video. Frames are handed to a small worker pool so several can be processed at once. */
    private fun analyze(image: ImageProxy) {
        val now = SystemClock.elapsedRealtimeNanos()
        val gap = 1_000_000_000L / max(1, maxFps)
        if (now - lastSubmitNs < gap || inflight.get() >= (if (camLook) 1 else 3)) {
            image.close()
            return
        }
        lastSubmitNs = now
        val bmp: Bitmap? = try {
            image.toBitmap()
        } catch (e: Exception) {
            Log.e(TAG, "frame convert failed", e)
            null
        }
        val rot = image.imageInfo.rotationDegrees
        image.close()
        if (bmp == null) return

        val p = params
        val w = previewW
        val jp = jpegAmt
        val rt = ratio
        val mirror = !useBack
        val cam = camLook
        val camStampMode = camStamp
        val seq = seqCounter.incrementAndGet()
        val isRec = recording
        val sec = if (isRec) ((SystemClock.elapsedRealtime() - recStartMs) / 1000).toInt() else elapsedSec()
        inflight.incrementAndGet()
        workers.execute {
            try {
                val t0 = SystemClock.elapsedRealtime()
                val out = if (cam) {
                    // the camcorder look always renders at 720 x 576 and uses every core for one frame at a time
                    CamcorderFx.apply(CamcorderFx.fit(bmp, rot, mirror), camStampMode, true)
                } else {
                    val small = VhsEffect.fit(bmp, rot, w, mirror, rt)
                    VhsEffect.apply(small, p, sec, false, jp, isRec)
                }
                val dt = (SystemClock.elapsedRealtime() - t0).toFloat()
                avgMs = avgMs * 0.9f + dt * 0.1f
                if (seq > lastShown) {
                    lastShown = seq
                    val rc = recorder
                    if (rc != null && recPending.get() < 3) {
                        recPending.incrementAndGet()
                        recExec.execute {
                            try {
                                rc.offer(out)
                            } finally {
                                recPending.decrementAndGet()
                            }
                        }
                    }
                    runOnUiThread {
                        imageView.setImageBitmap(out)
                        countFrame()
                    }
                }
            } catch (e: Throwable) {
                Log.e(TAG, "frame failed", e)
            } finally {
                inflight.decrementAndGet()
            }
        }
    }

    private fun countFrame() {
        shownFrames++
        val t = SystemClock.elapsedRealtime()
        if (fpsTickMs == 0L) fpsTickMs = t
        if (t - fpsTickMs >= 1000) {
            val fps = shownFrames * 1000 / (t - fpsTickMs)
            fpsLabel.text = "FPS: " + fps.toString() + "  " + (if (camLook) CamcorderFx.W else previewW) + " px"
            shownFrames = 0
            fpsTickMs = t
            if (get(Cfg.AUTO_RES) == 1) {
                val wanted = Cfg.previewWidth(get(Cfg.PREV_RES))
                if (avgMs > 90f && previewW > 160) {
                    previewW = max(160, (previewW * 0.88f).toInt())
                } else if (avgMs < 40f && previewW < wanted) {
                    previewW = min(wanted, (previewW * 1.06f).toInt() + 1)
                }
            }
        }
        if (recording) {
            val s = ((t - recStartMs) / 1000).toInt()
            if (s != recShownSec) {
                recShownSec = s
                recLabel.text = String.format(Locale.US, "● REC %02d:%02d", s / 60, s % 60)
            }
        }
    }

    // ---------- shutter, photo ----------

    private fun onShutter() {
        if (get(Cfg.MODE) == 1) toggleRecording() else takePhoto()
    }

    private fun takePhoto() {
        val capture = imageCapture ?: return
        shutter.isEnabled = false
        val p = params
        val q = get(Cfg.PHOTO_Q)
        val jp = jpegAmt
        val rt = ratio
        val cam = camLook
        val camStampMode = camStamp
        capture.takePicture(photoExecutor, object : ImageCapture.OnImageCapturedCallback() {
            override fun onCaptureSuccess(image: ImageProxy) {
                var bmp: Bitmap? = null
                var rot = 0
                try {
                    bmp = image.toBitmap()
                    rot = image.imageInfo.rotationDegrees
                } catch (e: Throwable) {
                    Log.e(TAG, "photo decode failed", e)
                } finally {
                    image.close()
                }
                if (bmp == null) {
                    toast("Не получилось прочитать снимок")
                    runOnUiThread { shutter.isEnabled = true }
                    return
                }
                try {
                    toast("Обрабатываю фото...")
                    if (cam) {
                        val small = CamcorderFx.fit(bmp, rot, false)
                        bmp.recycle()
                        val fx = CamcorderFx.apply(small, camStampMode, true)
                        saveToGallery(fx, 100)
                        toast("Сохранено в галерею, альбом VHSCam")
                        return
                    }
                    val rw = if (rot % 180 != 0) bmp.height else bmp.width
                    val rh = if (rot % 180 != 0) bmp.width else bmp.height
                    val portrait = rh > rw
                    val longSide = Cfg.photoWidth(q)
                    val tw = if (portrait) max(2, (longSide / rt).roundToInt()) else longSide
                    val small = VhsEffect.fit(bmp, rot, tw, false, rt)
                    bmp.recycle()
                    val fx = VhsEffect.apply(small, p, elapsedSec(), true, jp, false)
                    val ow = max(if (portrait) 1080 else 1440, tw)
                    val out = if (fx.width == ow) {
                        fx
                    } else {
                        Bitmap.createScaledBitmap(fx, ow, (ow.toFloat() * fx.height / fx.width).roundToInt(), true)
                    }
                    saveToGallery(out)
                    toast("Сохранено в галерею, альбом VHSCam")
                } catch (e: Throwable) {
                    Log.e(TAG, "photo failed", e)
                    toast("Не получилось сохранить фото: " + e.javaClass.simpleName)
                } finally {
                    runOnUiThread { shutter.isEnabled = true }
                }
            }

            override fun onError(exception: ImageCaptureException) {
                Log.e(TAG, "capture failed", exception)
                toast("Ошибка съёмки")
                runOnUiThread { shutter.isEnabled = true }
            }
        })
    }

    private fun saveToGallery(bmp: Bitmap, quality: Int = 92) {
        val name = "VHS_" + SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(Date()) + ".jpg"
        val values = ContentValues()
        values.put(MediaStore.Images.Media.DISPLAY_NAME, name)
        values.put(MediaStore.Images.Media.MIME_TYPE, "image/jpeg")
        values.put(MediaStore.Images.Media.RELATIVE_PATH, Environment.DIRECTORY_DCIM + "/VHSCam")
        values.put(MediaStore.Images.Media.IS_PENDING, 1)
        val resolver = contentResolver
        val uri = resolver.insert(MediaStore.Images.Media.EXTERNAL_CONTENT_URI, values)
            ?: throw IllegalStateException("MediaStore insert failed")
        resolver.openOutputStream(uri)?.use { bmp.compress(Bitmap.CompressFormat.JPEG, quality, it) }
        values.clear()
        values.put(MediaStore.Images.Media.IS_PENDING, 0)
        resolver.update(uri, values, null, null)
    }

    // ---------- video ----------

    private fun toggleRecording() {
        if (recording) {
            stopRecording()
            return
        }
        val wantAudio = get(Cfg.AUDIO) == 1
        if (wantAudio && ContextCompat.checkSelfPermission(this, Manifest.permission.RECORD_AUDIO) != PackageManager.PERMISSION_GRANTED) {
            requestAudio.launch(Manifest.permission.RECORD_AUDIO)
        } else {
            beginRecording(wantAudio)
        }
    }

    private fun beginRecording(audio: Boolean) {
        if (recording || recorder != null) return
        shutter.isEnabled = false
        val longSide = 960
        val long = longSide
        val short = (((long / ratio).roundToInt()) / 2) * 2
        val cam = camLook
        val ow = if (cam) CamcorderFx.W else if (isLandscape()) long else short
        val oh = if (cam) CamcorderFx.H else if (isLandscape()) short else long
        val rec = Recorder(contentResolver, ow, oh, audio, if (cam) 14_000_000 else 6_000_000)
        recExec.execute {
            val ok = rec.start()
            runOnUiThread {
                shutter.isEnabled = true
                if (ok) {
                    recStartMs = SystemClock.elapsedRealtime()
                    recShownSec = -1
                    recorder = rec
                    recording = true
                    requestedOrientation = ActivityInfo.SCREEN_ORIENTATION_LOCKED
                    recLabel.text = "● REC 00:00"
                    recLabel.visibility = View.VISIBLE
                    updateModeUi()
                } else {
                    toast("Не удалось начать запись видео")
                }
            }
        }
    }

    private fun stopRecording() {
        val rec = recorder ?: return
        recorder = null
        recording = false
        recLabel.visibility = View.GONE
        requestedOrientation = ActivityInfo.SCREEN_ORIENTATION_UNSPECIFIED
        updateModeUi()
        toast("Сохраняю видео...")
        recExec.execute {
            val ok = rec.stop()
            toast(if (ok) "Видео сохранено в галерею, альбом VHSCam" else "Не получилось сохранить видео")
        }
    }

    // ---------- small view helpers ----------

    private fun shutterDrawable(video: Boolean, rec: Boolean): LayerDrawable {
        val ring = GradientDrawable()
        ring.shape = GradientDrawable.OVAL
        ring.setColor(Color.TRANSPARENT)
        ring.setStroke(dp(4), Color.WHITE)
        val inner = GradientDrawable()
        if (rec) {
            inner.shape = GradientDrawable.RECTANGLE
            inner.cornerRadius = dp(6).toFloat()
        } else {
            inner.shape = GradientDrawable.OVAL
        }
        inner.setColor(if (video) Color.rgb(235, 35, 35) else Color.WHITE)
        val layers = LayerDrawable(arrayOf(ring, inner))
        val inset = if (rec) dp(22) else dp(9)
        layers.setLayerInset(1, inset, inset, inset, inset)
        return layers
    }

    private fun pill(text: String): TextView {
        val t = TextView(this)
        t.text = text
        t.setTextColor(Color.WHITE)
        t.textSize = 13f
        t.gravity = Gravity.CENTER
        t.setPadding(dp(12), dp(8), dp(12), dp(8))
        val bg = GradientDrawable()
        bg.shape = GradientDrawable.RECTANGLE
        bg.cornerRadius = dp(18).toFloat()
        bg.setColor(Color.argb(140, 0, 0, 0))
        t.background = bg
        return t
    }

    private fun pillParams(): LinearLayout.LayoutParams {
        val lp = LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT)
        lp.leftMargin = dp(4)
        lp.rightMargin = dp(4)
        return lp
    }

    private fun matchParent(): ViewGroup.LayoutParams =
        ViewGroup.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT)

    private fun rowParams(): LinearLayout.LayoutParams =
        LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT)

    private fun elapsedSec(): Int = ((SystemClock.elapsedRealtime() - startMs) / 1000).toInt()

    private fun dp(v: Int): Int = (v * resources.displayMetrics.density).toInt()

    private fun toast(msg: String) {
        runOnUiThread { Toast.makeText(this, msg, Toast.LENGTH_SHORT).show() }
    }

    override fun onDestroy() {
        super.onDestroy()
        val rec = recorder
        if (rec != null) {
            recorder = null
            recording = false
            recExec.execute { rec.stop() }
        }
        analysisExecutor.shutdown()
        workers.shutdown()
        photoExecutor.shutdown()
        recExec.shutdown()
    }

    companion object {
        private const val TAG = "VhsCam"
    }
}

/**
 * Writes the processed frames and the microphone into an MP4 in DCIM/VHSCam.
 * Frames are drawn onto the encoder's input surface, so the file contains exactly what the preview shows.
 */
class Recorder(
    private val resolver: ContentResolver,
    private val outW: Int,
    private val outH: Int,
    private var useAudio: Boolean,
    private val videoBitRate: Int = 6_000_000
) {
    private var uri: Uri? = null
    private var pfd: ParcelFileDescriptor? = null
    private var muxer: MediaMuxer? = null
    private var venc: MediaCodec? = null
    private var surface: Surface? = null
    private var aenc: MediaCodec? = null
    private var arec: AudioRecord? = null
    private var vThread: Thread? = null
    private var aThread: Thread? = null

    private val paint = Paint(Paint.FILTER_BITMAP_FLAG)
    private val dst = Rect(0, 0, outW, outH)
    private val startedLatch = CountDownLatch(1)
    private val muxLock = Any()
    private var tracks = 0
    private var needTracks = 1
    private var videoTrack = -1
    private var audioTrack = -1
    @Volatile private var muxerStarted = false
    @Volatile private var stopping = false
    @Volatile private var firstFrameNs = 0L
    @Volatile private var audioStartNs = 0L
    private var recStartNs = 0L

    @SuppressLint("MissingPermission")
    fun start(): Boolean {
        try {
            val name = "VHS_" + SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(Date()) + ".mp4"
            val values = ContentValues()
            values.put(MediaStore.Video.Media.DISPLAY_NAME, name)
            values.put(MediaStore.Video.Media.MIME_TYPE, "video/mp4")
            values.put(MediaStore.Video.Media.RELATIVE_PATH, Environment.DIRECTORY_DCIM + "/VHSCam")
            values.put(MediaStore.Video.Media.IS_PENDING, 1)
            val u = resolver.insert(MediaStore.Video.Media.EXTERNAL_CONTENT_URI, values) ?: return false
            uri = u
            val fd = resolver.openFileDescriptor(u, "rw") ?: return false
            pfd = fd
            muxer = MediaMuxer(fd.fileDescriptor, MediaMuxer.OutputFormat.MUXER_OUTPUT_MPEG_4)

            val fmt = MediaFormat.createVideoFormat(MediaFormat.MIMETYPE_VIDEO_AVC, outW, outH)
            fmt.setInteger(MediaFormat.KEY_COLOR_FORMAT, MediaCodecInfo.CodecCapabilities.COLOR_FormatSurface)
            fmt.setInteger(MediaFormat.KEY_BIT_RATE, videoBitRate)
            fmt.setInteger(MediaFormat.KEY_FRAME_RATE, 30)
            fmt.setInteger(MediaFormat.KEY_I_FRAME_INTERVAL, 1)
            val ve = MediaCodec.createEncoderByType(MediaFormat.MIMETYPE_VIDEO_AVC)
            ve.configure(fmt, null, null, MediaCodec.CONFIGURE_FLAG_ENCODE)
            surface = ve.createInputSurface()
            ve.start()
            venc = ve

            if (useAudio) {
                try {
                    val minBuf = AudioRecord.getMinBufferSize(SR, AudioFormat.CHANNEL_IN_MONO, AudioFormat.ENCODING_PCM_16BIT)
                    val ar = AudioRecord(
                        MediaRecorder.AudioSource.MIC, SR, AudioFormat.CHANNEL_IN_MONO,
                        AudioFormat.ENCODING_PCM_16BIT, max(minBuf, 16384) * 2
                    )
                    if (ar.state != AudioRecord.STATE_INITIALIZED) {
                        ar.release()
                        useAudio = false
                    } else {
                        val af = MediaFormat.createAudioFormat(MediaFormat.MIMETYPE_AUDIO_AAC, SR, 1)
                        af.setInteger(MediaFormat.KEY_AAC_PROFILE, MediaCodecInfo.CodecProfileLevel.AACObjectLC)
                        af.setInteger(MediaFormat.KEY_BIT_RATE, 96_000)
                        af.setInteger(MediaFormat.KEY_MAX_INPUT_SIZE, 16384)
                        val ae = MediaCodec.createEncoderByType(MediaFormat.MIMETYPE_AUDIO_AAC)
                        ae.configure(af, null, null, MediaCodec.CONFIGURE_FLAG_ENCODE)
                        ae.start()
                        aenc = ae
                        arec = ar
                    }
                } catch (e: Exception) {
                    Log.e("VhsCam", "audio setup failed", e)
                    useAudio = false
                    arec?.release()
                    arec = null
                }
            }
            needTracks = if (useAudio) 2 else 1
            recStartNs = System.nanoTime()

            val vt = Thread { videoLoop() }
            vt.start()
            vThread = vt
            if (useAudio) {
                val at = Thread { audioLoop() }
                at.start()
                aThread = at
            }
            return true
        } catch (e: Exception) {
            Log.e("VhsCam", "recorder start failed", e)
            cleanupAfterFailure()
            return false
        }
    }

    /** Draws one processed frame onto the encoder. Called from a single thread. */
    fun offer(bmp: Bitmap) {
        val s = surface ?: return
        if (stopping) return
        try {
            if (firstFrameNs == 0L) firstFrameNs = System.nanoTime()
            val c = s.lockCanvas(null)
            try {
                c.drawBitmap(bmp, null, dst, paint)
            } finally {
                s.unlockCanvasAndPost(c)
            }
        } catch (e: Exception) {
            Log.e("VhsCam", "frame draw failed", e)
        }
    }

    private fun addTrack(video: Boolean, format: MediaFormat) {
        synchronized(muxLock) {
            val m = muxer ?: return
            val t = m.addTrack(format)
            if (video) videoTrack = t else audioTrack = t
            tracks++
            maybeStart()
        }
    }

    private fun maybeStart() {
        if (!muxerStarted && tracks >= needTracks) {
            muxer?.start()
            muxerStarted = true
            startedLatch.countDown()
        }
    }

    private fun dropAudio() {
        synchronized(muxLock) {
            useAudio = false
            needTracks = 1
            if (tracks >= 1) maybeStart()
        }
    }

    private fun writeSample(video: Boolean, buf: java.nio.ByteBuffer, info: MediaCodec.BufferInfo) {
        if (!startedLatch.await(5, TimeUnit.SECONDS)) return
        synchronized(muxLock) {
            if (muxerStarted) {
                val t = if (video) videoTrack else audioTrack
                if (t >= 0) muxer?.writeSampleData(t, buf, info)
            }
        }
    }

    private fun videoLoop() {
        val enc = venc ?: return
        val info = MediaCodec.BufferInfo()
        var firstPts = -1L
        try {
            while (true) {
                val oi = enc.dequeueOutputBuffer(info, 10_000)
                if (oi == MediaCodec.INFO_OUTPUT_FORMAT_CHANGED) {
                    addTrack(true, enc.outputFormat)
                } else if (oi >= 0) {
                    val buf = enc.getOutputBuffer(oi)
                    val eos = (info.flags and MediaCodec.BUFFER_FLAG_END_OF_STREAM) != 0
                    if ((info.flags and MediaCodec.BUFFER_FLAG_CODEC_CONFIG) != 0) info.size = 0
                    if (info.size > 0 && buf != null) {
                        if (firstPts < 0) firstPts = info.presentationTimeUs
                        val offsetUs = max(0L, (firstFrameNs - recStartNs) / 1000)
                        info.presentationTimeUs = info.presentationTimeUs - firstPts + offsetUs
                        buf.position(info.offset)
                        buf.limit(info.offset + info.size)
                        writeSample(true, buf, info)
                    }
                    enc.releaseOutputBuffer(oi, false)
                    if (eos) break
                }
            }
        } catch (e: Exception) {
            Log.e("VhsCam", "video loop failed", e)
        }
    }

    private fun queueAudio(enc: MediaCodec, data: ByteArray, n: Int, ptsUs: Long, eos: Boolean) {
        var tries = 0
        while (tries < 10) {
            val idx = enc.dequeueInputBuffer(20_000)
            if (idx >= 0) {
                val ib = enc.getInputBuffer(idx)
                ib?.clear()
                if (n > 0) ib?.put(data, 0, n)
                enc.queueInputBuffer(idx, 0, n, ptsUs, if (eos) MediaCodec.BUFFER_FLAG_END_OF_STREAM else 0)
                return
            }
            if (!eos) return
            tries++
        }
    }

    private fun drainAudio(enc: MediaCodec, info: MediaCodec.BufferInfo, untilEos: Boolean) {
        var tries = 0
        while (true) {
            val oi = enc.dequeueOutputBuffer(info, if (untilEos) 10_000L else 0L)
            if (oi == MediaCodec.INFO_OUTPUT_FORMAT_CHANGED) {
                addTrack(false, enc.outputFormat)
            } else if (oi >= 0) {
                val buf = enc.getOutputBuffer(oi)
                val eos = (info.flags and MediaCodec.BUFFER_FLAG_END_OF_STREAM) != 0
                if ((info.flags and MediaCodec.BUFFER_FLAG_CODEC_CONFIG) != 0) info.size = 0
                if (info.size > 0 && buf != null) {
                    buf.position(info.offset)
                    buf.limit(info.offset + info.size)
                    writeSample(false, buf, info)
                }
                enc.releaseOutputBuffer(oi, false)
                if (eos) return
            } else if (oi == MediaCodec.INFO_TRY_AGAIN_LATER) {
                if (!untilEos) return
                tries++
                if (tries > 300) return
            }
        }
    }

    private fun audioLoop() {
        val rec = arec ?: return
        val enc = aenc ?: return
        val data = ByteArray(4096)
        val info = MediaCodec.BufferInfo()
        var samples = 0L
        try {
            rec.startRecording()
            audioStartNs = System.nanoTime()
            val offsetUs = max(0L, (audioStartNs - recStartNs) / 1000)
            while (!stopping) {
                val n = rec.read(data, 0, data.size)
                if (n > 0) {
                    queueAudio(enc, data, n, offsetUs + samples * 1_000_000L / SR, false)
                    samples += n / 2
                } else if (n < 0) {
                    break
                }
                drainAudio(enc, info, false)
            }
            queueAudio(enc, data, 0, offsetUs + samples * 1_000_000L / SR, true)
            drainAudio(enc, info, true)
        } catch (e: Exception) {
            Log.e("VhsCam", "audio loop failed", e)
            dropAudio()
        }
    }

    private fun cleanupAfterFailure() {
        try { venc?.release() } catch (e: Exception) { }
        try { aenc?.release() } catch (e: Exception) { }
        try { arec?.release() } catch (e: Exception) { }
        try { surface?.release() } catch (e: Exception) { }
        try { muxer?.release() } catch (e: Exception) { }
        try { pfd?.close() } catch (e: Exception) { }
        val u = uri
        if (u != null) {
            try { resolver.delete(u, null, null) } catch (e: Exception) { }
        }
    }

    /** Finishes the file. Blocks for a moment, so call it off the UI thread. */
    fun stop(): Boolean {
        stopping = true
        try { venc?.signalEndOfInputStream() } catch (e: Exception) { Log.e("VhsCam", "eos failed", e) }
        try { aThread?.join(4000) } catch (e: Exception) { }
        try { vThread?.join(4000) } catch (e: Exception) { }
        try { arec?.stop() } catch (e: Exception) { }
        try { arec?.release() } catch (e: Exception) { }
        try { venc?.stop() } catch (e: Exception) { }
        try { venc?.release() } catch (e: Exception) { }
        try { aenc?.stop() } catch (e: Exception) { }
        try { aenc?.release() } catch (e: Exception) { }
        try { surface?.release() } catch (e: Exception) { }
        var ok = false
        try {
            synchronized(muxLock) {
                if (muxerStarted) {
                    muxer?.stop()
                    ok = true
                }
            }
            muxer?.release()
        } catch (e: Exception) {
            Log.e("VhsCam", "muxer stop failed", e)
            ok = false
        }
        try { pfd?.close() } catch (e: Exception) { }
        val u = uri
        if (u != null) {
            try {
                if (ok) {
                    val v = ContentValues()
                    v.put(MediaStore.Video.Media.IS_PENDING, 0)
                    resolver.update(u, v, null, null)
                } else {
                    resolver.delete(u, null, null)
                }
            } catch (e: Exception) {
                Log.e("VhsCam", "finalize failed", e)
            }
        }
        return ok
    }

    companion object {
        private const val SR = 44100
    }
}
