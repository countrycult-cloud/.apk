package com.example.vhscam

import android.Manifest
import android.content.ContentValues
import android.content.Context
import android.content.SharedPreferences
import android.content.pm.PackageManager
import android.graphics.Bitmap
import android.graphics.Color
import android.graphics.drawable.GradientDrawable
import android.graphics.drawable.LayerDrawable
import android.hardware.camera2.CameraCharacteristics
import android.hardware.camera2.CameraManager
import android.hardware.camera2.CaptureRequest
import android.os.Bundle
import android.os.Environment
import android.os.SystemClock
import android.provider.MediaStore
import android.util.Log
import android.util.Range
import android.util.Size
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
import java.util.concurrent.Executors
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

    val DEFAULTS: Map<String, Int> = mapOf(
        PHOTO_Q to 40, JPEG to 0, PREV_RES to 44, FPS to 30, SHOW_FPS to 0,
        GRADE to 100, CHROMA to 100, LUMA to 100, RING to 100, NOISE to 100, SCAN to 100,
        WOBBLE to 100, BURST to 100, DROP to 100, BAND to 1, STRIPE to 1, OSD to 1, HL to 40, SHARP to 50, FOCUS to 0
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

    /** Photo effect resolution in pixels of width: 240 (very rough) at 0 up to 1440 at 100. */
    fun photoWidth(q: Int): Int = (240.0 * (1440.0 / 240.0).pow(q / 100.0)).roundToInt()

    /** Live preview resolution in pixels of width: 160 .. 480. */
    fun previewWidth(q: Int): Int = 160 + 320 * q / 100
}

class MainActivity : ComponentActivity() {

    private lateinit var prefs: SharedPreferences
    private lateinit var imageView: ImageView
    private lateinit var shutter: View
    private lateinit var fpsLabel: TextView
    private lateinit var flashBtn: TextView
    private lateinit var flipBtn: TextView
    private lateinit var settingsPanel: FrameLayout
    private lateinit var settingsBody: LinearLayout

    private val analysisExecutor = Executors.newSingleThreadExecutor()
    private val workers = Executors.newFixedThreadPool(3)
    private val photoExecutor = Executors.newSingleThreadExecutor()
    private var imageCapture: ImageCapture? = null
    private val startMs = SystemClock.elapsedRealtime()

    // snapshot of the settings, read by the camera threads
    @Volatile private var params = VhsParams()
    @Volatile private var previewW = 300
    @Volatile private var maxFps = 30
    @Volatile private var jpegAmt = 0
    @Volatile private var useBack = true
    @Volatile private var flashOn = false

    // frame pipeline state
    private val inflight = AtomicInteger(0)
    private val seqCounter = AtomicLong(0)
    @Volatile private var lastShown = 0L
    @Volatile private var lastSubmitNs = 0L
    private var shownFrames = 0
    private var fpsTickMs = 0L

    private val requestPermission =
        registerForActivityResult(ActivityResultContracts.RequestPermission()) { granted ->
            if (granted) startCamera() else toast("Нужен доступ к камере")
        }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        prefs = getSharedPreferences("vhscam", Context.MODE_PRIVATE)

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
            useBack = !useBack
            flipBtn.text = if (useBack) "Камера: задняя" else "Камера: фронт."
            startCamera()
        }
        val settingsBtn = pill("Настройки")
        settingsBtn.setOnClickListener {
            buildSettings()
            settingsPanel.visibility = View.VISIBLE
        }
        top.addView(flashBtn, pillParams())
        top.addView(flipBtn, pillParams())
        top.addView(settingsBtn, pillParams())
        val topLp = FrameLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.TOP)
        topLp.topMargin = dp(36)
        root.addView(top, topLp)

        fpsLabel = TextView(this)
        fpsLabel.setTextColor(Color.rgb(120, 255, 120))
        fpsLabel.textSize = 14f
        fpsLabel.setPadding(dp(8), dp(2), dp(8), dp(2))
        fpsLabel.setBackgroundColor(Color.argb(120, 0, 0, 0))
        val fpsLp = FrameLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.TOP or Gravity.START)
        fpsLp.topMargin = dp(92)
        fpsLp.leftMargin = dp(12)
        root.addView(fpsLabel, fpsLp)

        shutter = View(this)
        shutter.background = shutterDrawable()
        shutter.setOnClickListener { takePhoto() }
        val size = dp(76)
        val lp = FrameLayout.LayoutParams(size, size, Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL)
        lp.bottomMargin = dp(40)
        root.addView(shutter, lp)

        // settings panel
        settingsPanel = FrameLayout(this)
        settingsPanel.setBackgroundColor(Color.argb(246, 12, 12, 20))
        settingsPanel.visibility = View.GONE
        settingsPanel.isClickable = true
        val scroll = ScrollView(this)
        settingsBody = LinearLayout(this)
        settingsBody.orientation = LinearLayout.VERTICAL
        settingsBody.setPadding(dp(16), dp(44), dp(16), dp(32))
        scroll.addView(settingsBody, ViewGroup.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT))
        settingsPanel.addView(scroll, matchParent())
        root.addView(settingsPanel, matchParent())

        setContentView(root)
        refresh()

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
        maxFps = get(Cfg.FPS)
        jpegAmt = get(Cfg.JPEG)
        fpsLabel.visibility = if (get(Cfg.SHOW_FPS) == 1) View.VISIBLE else View.GONE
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
        startCamera()
    }

    private fun closeSettings() {
        settingsPanel.visibility = View.GONE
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

        header("Фото")
        slider(Cfg.PHOTO_Q, "Качество фото", 0, 100, { v ->
            Cfg.photoWidth(v).toString() + " px" + if (v == 100) " (макс.)" else ""
        })
        hint("Слева совсем шакальное, справа самое чёткое, что тянет эффект (1440 px по ширине). Больше не берём, иначе не хватит памяти.")
        slider(Cfg.JPEG, "Блочные артефакты", 0, 100)

        header("Превью и скорость")
        slider(Cfg.PREV_RES, "Разрешение превью", 0, 100, { v -> Cfg.previewWidth(v).toString() + " px" })
        slider(Cfg.FPS, "Максимум FPS", 5, 60, { v -> v.toString() }, onDone = { startCamera() })
        hint("Это потолок. Реальный FPS зависит от телефона и разрешения превью. Выше 30 работает только если камера это поддерживает. Включи показ FPS, чтобы видеть цифру.")
        toggle(Cfg.SHOW_FPS, "Показывать FPS на экране")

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
        toggle(Cfg.BAND, "Шумовая полоса снизу")
        toggle(Cfg.STRIPE, "Фиолетовая полоса слева")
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
        bar.max = max - min
        bar.progress = get(key) - min
        value.text = fmt(get(key))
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
    private fun <T> applyInterop(ext: Camera2Interop.Extender<T>, fpsRange: Range<Int>?, focus: Float?) {
        if (fpsRange != null) {
            ext.setCaptureRequestOption(CaptureRequest.CONTROL_AE_TARGET_FPS_RANGE, fpsRange)
        }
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
            val range = if (maxFps > 30) pickFpsRange(maxFps) else null
            applyInterop(Camera2Interop.Extender(ab), range, focus)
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
            applyInterop(Camera2Interop.Extender(cb), null, focus)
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

    /** Picks the fastest camera frame rate range up to [target], or null if nothing faster than 30 exists. */
    private fun pickFpsRange(target: Int): Range<Int>? {
        try {
            val cm = getSystemService(Context.CAMERA_SERVICE) as CameraManager
            val wantFacing = if (useBack) CameraCharacteristics.LENS_FACING_BACK else CameraCharacteristics.LENS_FACING_FRONT
            for (id in cm.cameraIdList) {
                val ch = cm.getCameraCharacteristics(id)
                if (ch.get(CameraCharacteristics.LENS_FACING) != wantFacing) continue
                val ranges = ch.get(CameraCharacteristics.CONTROL_AE_AVAILABLE_TARGET_FPS_RANGES) ?: return null
                var best: Range<Int>? = null
                for (r in ranges) {
                    if (r.upper > target) continue
                    val cur = best
                    if (cur == null || r.upper > cur.upper || (r.upper == cur.upper && r.lower > cur.lower)) best = r
                }
                return if (best != null && best.upper > 30) best else null
            }
        } catch (e: Exception) {
            Log.e(TAG, "fps range lookup failed", e)
        }
        return null
    }

    /** Live preview. Frames are handed to a small worker pool so several can be processed at once. */
    private fun analyze(image: ImageProxy) {
        val now = SystemClock.elapsedRealtimeNanos()
        val gap = 1_000_000_000L / max(1, maxFps)
        if (now - lastSubmitNs < gap || inflight.get() >= 3) {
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
        val mirror = !useBack
        val seq = seqCounter.incrementAndGet()
        val sec = elapsedSec()
        inflight.incrementAndGet()
        workers.execute {
            try {
                val small = VhsEffect.fit(bmp, rot, w, mirror)
                val out = VhsEffect.apply(small, p, sec, false, jp)
                if (seq > lastShown) {
                    lastShown = seq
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
            fpsLabel.text = "FPS: " + (shownFrames * 1000 / (t - fpsTickMs)).toString()
            shownFrames = 0
            fpsTickMs = t
        }
    }

    private fun takePhoto() {
        val capture = imageCapture ?: return
        shutter.isEnabled = false
        val p = params
        val q = get(Cfg.PHOTO_Q)
        val jp = jpegAmt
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
                    val pw = Cfg.photoWidth(q)
                    val small = VhsEffect.fit(bmp, rot, pw, false)
                    bmp.recycle()
                    val fx = VhsEffect.apply(small, p, elapsedSec(), true, jp)
                    val ow = max(1080, pw)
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

    private fun saveToGallery(bmp: Bitmap) {
        val name = "VHS_" + SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(Date()) + ".jpg"
        val values = ContentValues()
        values.put(MediaStore.Images.Media.DISPLAY_NAME, name)
        values.put(MediaStore.Images.Media.MIME_TYPE, "image/jpeg")
        values.put(MediaStore.Images.Media.RELATIVE_PATH, Environment.DIRECTORY_DCIM + "/VHSCam")
        values.put(MediaStore.Images.Media.IS_PENDING, 1)
        val resolver = contentResolver
        val uri = resolver.insert(MediaStore.Images.Media.EXTERNAL_CONTENT_URI, values)
            ?: throw IllegalStateException("MediaStore insert failed")
        resolver.openOutputStream(uri)?.use { bmp.compress(Bitmap.CompressFormat.JPEG, 92, it) }
        values.clear()
        values.put(MediaStore.Images.Media.IS_PENDING, 0)
        resolver.update(uri, values, null, null)
    }

    // ---------- small view helpers ----------

    private fun shutterDrawable(): LayerDrawable {
        val ring = GradientDrawable()
        ring.shape = GradientDrawable.OVAL
        ring.setColor(Color.TRANSPARENT)
        ring.setStroke(dp(4), Color.WHITE)
        val inner = GradientDrawable()
        inner.shape = GradientDrawable.OVAL
        inner.setColor(Color.WHITE)
        val layers = LayerDrawable(arrayOf(ring, inner))
        val inset = dp(9)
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
        analysisExecutor.shutdown()
        workers.shutdown()
        photoExecutor.shutdown()
    }

    companion object {
        private const val TAG = "VhsCam"
    }
}
