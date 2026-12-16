package com.example.vhscam

import android.graphics.Bitmap
import android.graphics.BitmapFactory
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Matrix
import android.graphics.Paint
import android.graphics.Path
import android.graphics.RectF
import android.graphics.Typeface
import java.io.ByteArrayOutputStream
import java.util.Locale
import java.util.stream.IntStream
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.exp
import kotlin.math.floor
import kotlin.math.max
import kotlin.math.min
import kotlin.math.pow
import kotlin.math.roundToInt
import kotlin.math.sin
import kotlin.math.sqrt
import kotlin.math.tanh

/** All strengths: 1.0 is the reference look, 0 is off, above 1 is stronger. */
class VhsParams(
    val grade: Float = 1f,    // colour and contrast
    val chroma: Float = 1f,   // colour smear
    val luma: Float = 1f,     // softness of the picture
    val ring: Float = 1f,     // over-sharpening halos and ghost echo
    val noise: Float = 1f,    // grain
    val scan: Float = 1f,     // interlaced lines
    val wobble: Float = 1f,   // line jitter
    val burst: Float = 1f,    // tracking error waves
    val drop: Float = 1f,     // white dropout dashes
    val band: Boolean = true, // noisy band at the bottom
    val stripe: Boolean = true, // purple stripe on the left edge
    val osd: Boolean = true,  // camcorder on-screen display
    val hl: Float = 0f,       // highlight protection 0..1
    val sharp: Float = 0f     // pulls soft / out of focus detail back, like camcorder edge enhancement
)

/** Small fast random generator, much cheaper than java.util.Random.nextGaussian. */
class FastRng(seed: Long) {
    private var s: Int = (seed xor (seed ushr 32)).toInt().let { if (it == 0) 0x2545F491 else it }

    fun nextInt(): Int {
        var x = s
        x = x xor (x shl 13)
        x = x xor (x ushr 17)
        x = x xor (x shl 5)
        s = x
        return x
    }

    fun nextFloat(): Float = (nextInt() ushr 8) * (1f / 16777216f)

    /** Roughly gaussian, standard deviation 1. */
    fun nextGauss(): Float = (nextFloat() + nextFloat() + nextFloat() - 1.5f) * 2f

    fun nextInt(n: Int): Int = (nextInt() ushr 1) % n
}

/** Pure number crunching, no Android classes, so it can be tested on a normal JVM. */
object VhsCore {

    private val GAMMA = FloatArray(256) { (it / 255.0).pow(0.85).toFloat() }

    private inline fun forRows(h: Int, par: Boolean, crossinline body: (Int) -> Unit) {
        if (par) {
            IntStream.range(0, h).parallel().forEach { y -> body(y) }
        } else {
            for (y in 0 until h) body(y)
        }
    }

    /** [src] and [osd] are ARGB pixels, [osd] is an optional overlay with alpha. Returns ARGB pixels. */
    fun process(src: IntArray, w: Int, h: Int, p: VhsParams, rng: FastRng, osd: IntArray?, par: Boolean): IntArray {
        val n = w * h
        val u = w / 480f

        var r = FloatArray(n)
        var g = FloatArray(n)
        var b = FloatArray(n)
        var sum = 0.0
        for (k in 0 until n) {
            val c = src[k]
            val rr = GAMMA[(c shr 16) and 255]
            val gg = GAMMA[(c shr 8) and 255]
            val bb = GAMMA[c and 255]
            r[k] = rr
            g[k] = gg
            b[k] = bb
            sum += 0.299f * rr + 0.587f * gg + 0.114f * bb
        }
        // camcorder auto exposure
        val mean = (sum / n).toFloat()
        val flick = 1f + rng.nextGauss() * 0.012f * p.noise
        val gain = (0.36f / max(mean, 0.001f)).coerceIn(0.85f, 1.3f - 0.3f * p.hl) * flick
        val knee = 0.6f - 0.3f * p.hl

        // colour grade: purple-blue shadows, toxic greens, saturation, crushed blacks
        val gr = p.grade
        val tintR = 0.06f * gr
        val tintG = 0.04f * gr
        val tintB = 0.15f * gr
        val greenBoost = 1f + 0.06f * gr
        val sat = 1f + 0.45f * gr
        val curveMix = 0.5f * min(gr, 1.5f)
        val blackLift = 0.05f * min(gr, 1.5f)
        for (k in 0 until n) {
            var rr = shoulder(r[k] * gain, knee)
            var gg = shoulder(g[k] * gain, knee)
            var bb = shoulder(b[k] * gain, knee)
            val lum = 0.299f * rr + 0.587f * gg + 0.114f * bb
            val d = 1f - lum
            val sh = d * d
            rr += sh * tintR
            gg = (gg - sh * tintG) * greenBoost
            bb += sh * tintB
            val gray = 0.299f * rr + 0.587f * gg + 0.114f * bb
            rr = gray + (rr - gray) * sat
            gg = gray + (gg - gray) * sat
            bb = gray + (bb - gray) * sat
            r[k] = curve(rr, curveMix, blackLift)
            g[k] = curve(gg, curveMix, blackLift)
            b[k] = curve(bb, curveMix, blackLift)
        }

        // electronic detail enhancement: lifts soft detail so the shot reads as deep focus
        if (p.sharp > 0f) {
            val ys = FloatArray(n)
            for (k in 0 until n) ys[k] = 0.299f * r[k] + 0.587f * g[k] + 0.114f * b[k]
            val yl = blurV(blurH(ys, w, h, 2.2f * u, par), w, h, 2.2f * u, par)
            val amt = 1.1f * p.sharp
            for (k in 0 until n) {
                val d = (ys[k] - yl[k]) * amt
                r[k] = (r[k] + d).coerceIn(0f, 1f)
                g[k] = (g[k] + d).coerceIn(0f, 1f)
                b[k] = (b[k] + d).coerceIn(0f, 1f)
            }
        }

        // camcorder on-screen display, burned in before the "tape"
        if (osd != null) {
            for (k in 0 until n) {
                val c = osd[k]
                val al = c ushr 24
                if (al != 0) {
                    val a = al / 255f
                    r[k] = r[k] * (1f - a) + ((c shr 16) and 255) / 255f * a
                    g[k] = g[k] * (1f - a) + ((c shr 8) and 255) / 255f * a
                    b[k] = b[k] * (1f - a) + (c and 255) / 255f * a
                }
            }
        }

        // line jitter, tracking error waves, head switching at the bottom
        val shifts = FloatArray(h)
        var shifted = false
        if (p.wobble > 0f) {
            val base = gauss1d(FloatArray(h) { rng.nextGauss() }, 7f * u)
            for (y in 0 until h) {
                shifts[y] = base[y] * 3f * u * p.wobble + sin(y / (70f * u) + 1.3f) * 0.9f * u * p.wobble
            }
            shifted = true
        }
        if (p.burst > 0f) {
            repeat(3) {
                val ln = max(4, ((14 + rng.nextInt(26)) * u).roundToInt())
                if (ln < h) {
                    val yb = rng.nextInt(h - ln)
                    val burst = gauss1d(FloatArray(ln) { rng.nextGauss() }, 2f * u)
                    for (j in 0 until ln) shifts[yb + j] += burst[j] * 5f * u * p.burst
                }
            }
            shifted = true
        }
        val hs = max(4, (16f * u).roundToInt())
        if (p.band && hs < h) {
            for (j in 0 until hs) {
                val t = j / (hs - 1f)
                shifts[h - hs + j] += t * t * 18f * u + rng.nextGauss() * 2.5f * u
            }
            shifted = true
        }
        if (shifted) {
            r = shiftRows(r, w, h, shifts, par)
            g = shiftRows(g, w, h, shifts, par)
            b = shiftRows(b, w, h, shifts, par)
        }

        // analog bandwidth: luma and heavily smeared, delayed chroma
        val yy = FloatArray(n)
        val ii = FloatArray(n)
        val qq = FloatArray(n)
        for (k in 0 until n) {
            val rr = r[k]
            val gg = g[k]
            val bb = b[k]
            yy[k] = 0.299f * rr + 0.587f * gg + 0.114f * bb
            ii[k] = 0.596f * rr - 0.274f * gg - 0.322f * bb
            qq[k] = 0.211f * rr - 0.523f * gg + 0.312f * bb
        }
        val yb = blurV(blurH(yy, w, h, 1.35f * u * p.luma, par), w, h, 0.45f * u * p.luma, par)
        val ringing = p.ring > 0f
        val soft = if (ringing) blurV(blurH(yb, w, h, 2.2f * u, par), w, h, 0.4f * u, par) else yb
        val lumaNoise = if (p.noise > 0f) noiseH(rng, w, h, 1.1f * u, par) else null
        val coarseNoise = if (p.noise > 0f) noiseH(rng, w, h, 5f * u, par) else null
        val gd = max(1, (9f * u).roundToInt())
        val ringK = 1.5f * p.ring
        val ghostK = 0.07f * p.ring
        val noiseK = 0.024f * p.noise
        val y2 = FloatArray(n)
        for (y in 0 until h) {
            val base = y * w
            for (x in 0 until w) {
                val k = base + x
                var v = yb[k]
                if (ringing) {
                    v += (yb[k] - soft[k]) * ringK // over-sharpen halos
                    if (x >= gd) v += yb[k - gd] * ghostK // ghost echo
                }
                if (lumaNoise != null) {
                    val c = if (v < 0f) 0f else if (v > 1f) 1f else v
                    v += lumaNoise[k] * noiseK * (1.2f - 0.6f * c)
                    if (coarseNoise != null) v += coarseNoise[k] * 0.010f * p.noise
                }
                y2[k] = v
            }
        }
        val i2 = shiftCols(blurV(blurH(ii, w, h, 5f * u * p.chroma, par), w, h, 1.6f * u * p.chroma, par), w, h, (4f * u * p.chroma).roundToInt())
        val q2 = shiftCols(blurV(blurH(qq, w, h, 6f * u * p.chroma, par), w, h, 1.6f * u * p.chroma, par), w, h, (6f * u * p.chroma).roundToInt())
        val chromaGain = 1f + 0.15f * p.chroma
        for (k in 0 until n) {
            i2[k] *= chromaGain
            q2[k] *= chromaGain
        }
        if (p.noise > 0f) {
            val cnI = noiseH(rng, w, h, 4f * u, par)
            val cnQ = noiseH(rng, w, h, 4f * u, par)
            val ck = 0.02f * p.noise
            for (k in 0 until n) {
                i2[k] += cnI[k] * ck
                q2[k] += cnQ[k] * ck
            }
        }
        for (k in 0 until n) {
            r[k] = max(0f, y2[k] + 0.956f * i2[k] + 0.621f * q2[k])
            g[k] = max(0f, y2[k] - 0.272f * i2[k] - 0.647f * q2[k])
            b[k] = max(0f, y2[k] - 1.106f * i2[k] + 1.703f * q2[k])
        }

        // lens vignette
        if (p.grade > 0f) {
            val vk = 0.18f * min(p.grade, 1.5f)
            for (y in 0 until h) {
                val dy = (y / (h - 1f) - 0.5f) * 2f
                for (x in 0 until w) {
                    val dx = (x / (w - 1f) - 0.5f) * 2f
                    val f = 1f - vk * (dx * dx + dy * dy) * 0.5f
                    val k = y * w + x
                    r[k] *= f
                    g[k] *= f
                    b[k] *= f
                }
            }
        }

        // interlace: the odd field is offset and a bit darker
        if (p.scan > 0f) {
            val wgt = min(0.45f, 0.3f * p.scan)
            val dark = 1f - 0.09f * p.scan
            val bright = 1f + 0.02f * p.scan
            for (y in 0 until h) {
                val base = y * w
                if ((y and 1) == 1) {
                    for (x in w - 1 downTo 1) {
                        val k = base + x
                        r[k] = (r[k - 1] * wgt + r[k] * (1f - wgt)) * dark
                        g[k] = (g[k - 1] * wgt + g[k] * (1f - wgt)) * dark
                        b[k] = (b[k - 1] * wgt + b[k] * (1f - wgt)) * dark
                    }
                    r[base] *= dark
                    g[base] *= dark
                    b[base] *= dark
                } else {
                    for (x in 0 until w) {
                        val k = base + x
                        r[k] *= bright
                        g[k] *= bright
                        b[k] *= bright
                    }
                }
            }
        }

        // tape dropouts: short white dashes
        val drops = (22f * h / 640f * p.drop).roundToInt()
        repeat(drops) {
            val row = if (rng.nextFloat() < 0.35f) {
                min(h - 1, (abs(rng.nextGauss()) * h * 0.55f).toInt())
            } else {
                rng.nextInt(h)
            }
            val xx = rng.nextInt(max(1, w - 10))
            val ll = max(3, ((6 + rng.nextInt(40)) * u).toInt())
            val amt = 0.5f + 0.5f * rng.nextFloat()
            for (x in xx until min(w, xx + ll)) {
                val k = row * w + x
                r[k] = r[k] * (1f - amt) + amt
                g[k] = g[k] * (1f - amt) + amt
                b[k] = b[k] * (1f - amt) + amt
            }
        }

        // head-switching noise band at the bottom
        if (p.band) {
            val bandRows = max(2, hs - 4)
            for (y in max(0, h - bandRows) until h) {
                for (x in 0 until w) {
                    val k = y * w + x
                    val v = (rng.nextFloat() + rng.nextFloat()) * 0.5f
                    r[k] = r[k] * 0.4f + v * 0.6f
                    g[k] = g[k] * 0.4f + v * 0.6f
                    b[k] = b[k] * 0.4f + v * 0.6f
                }
            }
        }

        // purple stripe on the left edge, darker right edge
        if (p.stripe) {
            val sw = max(3, (9f * u).roundToInt())
            val rown = gauss1d(FloatArray(h) { rng.nextGauss() }, 3f * u)
            for (y in 0 until h) {
                val rw = (0.75f + rown[y] * 0.6f).coerceIn(0.25f, 1f)
                for (x in 0 until sw) {
                    val prof = (1f - x.toFloat() / sw).pow(0.7f)
                    val a = prof * rw
                    val k = y * w + x
                    r[k] = r[k] * (1f - a) + 0.62f * a
                    g[k] = g[k] * (1f - a) + 0.08f * a
                    b[k] = b[k] * (1f - a) + 0.72f * a
                }
                val k0 = y * w
                r[k0] *= 0.3f
                g[k0] *= 0.3f
                b[k0] *= 0.3f
                for (x in max(0, w - 3) until w) {
                    val k = y * w + x
                    r[k] *= 0.75f
                    g[k] *= 0.75f
                    b[k] *= 0.75f
                }
            }
        }

        val out = IntArray(n)
        for (k in 0 until n) {
            val ri = (r[k].coerceIn(0f, 1f) * 255f).toInt()
            val gi = (g[k].coerceIn(0f, 1f) * 255f).toInt()
            val bi = (b[k].coerceIn(0f, 1f) * 255f).toInt()
            out[k] = (255 shl 24) or (ri shl 16) or (gi shl 8) or bi
        }
        return out
    }

    // ---------- helpers ----------

    private fun shoulder(x: Float, knee: Float): Float {
        val v = if (x > knee) knee + (1f - knee) * tanh((x - knee) / (1f - knee)) else x
        return if (v < 0f) 0f else if (v > 1f) 1f else v
    }

    private fun curve(x0: Float, mix: Float, lift: Float): Float {
        val x = if (x0 < 0f) 0f else if (x0 > 1f) 1f else x0
        val smooth = x * x * (3f - 2f * x)
        val s = x + (smooth - x) * mix
        val v = (s - lift) / (1f - lift)
        return if (v < 0f) 0f else if (v > 1f) 1f else v
    }

    private fun kernel(sigma: Float): FloatArray? {
        if (sigma < 0.3f) return null
        val rad = max(1, ceil(3f * sigma).toInt())
        val k = FloatArray(2 * rad + 1)
        var s = 0f
        for (i in -rad..rad) {
            val v = exp(-(i * i) / (2f * sigma * sigma))
            k[i + rad] = v
            s += v
        }
        for (i in k.indices) k[i] /= s
        return k
    }

    private fun blurH(a: FloatArray, w: Int, h: Int, sigma: Float, par: Boolean): FloatArray {
        val k = kernel(min(sigma, w / 4f)) ?: return a
        val rad = k.size / 2
        val out = FloatArray(a.size)
        forRows(h, par) { y ->
            val base = y * w
            for (x in 0 until w) {
                var acc = 0f
                if (x >= rad && x < w - rad) {
                    for (j in -rad..rad) acc += a[base + x + j] * k[j + rad]
                } else {
                    for (j in -rad..rad) {
                        var xx = x + j
                        if (xx < 0) xx = 0 else if (xx >= w) xx = w - 1
                        acc += a[base + xx] * k[j + rad]
                    }
                }
                out[base + x] = acc
            }
        }
        return out
    }

    private fun blurV(a: FloatArray, w: Int, h: Int, sigma: Float, par: Boolean): FloatArray {
        val k = kernel(min(sigma, h / 4f)) ?: return a
        val rad = k.size / 2
        val out = FloatArray(a.size)
        forRows(h, par) { y ->
            for (x in 0 until w) {
                var acc = 0f
                for (j in -rad..rad) {
                    var yy = y + j
                    if (yy < 0) yy = 0 else if (yy >= h) yy = h - 1
                    acc += a[yy * w + x] * k[j + rad]
                }
                out[y * w + x] = acc
            }
        }
        return out
    }

    private fun gauss1d(a: FloatArray, sigma: Float): FloatArray {
        val k = kernel(sigma) ?: return a.copyOf()
        val rad = k.size / 2
        val out = FloatArray(a.size)
        for (i in a.indices) {
            var acc = 0f
            for (j in -rad..rad) {
                var ii = i + j
                if (ii < 0) ii = 0 else if (ii >= a.size) ii = a.size - 1
                acc += a[ii] * k[j + rad]
            }
            out[i] = acc
        }
        return out
    }

    /** Horizontally smeared noise, normalised to unit standard deviation. */
    private fun noiseH(rng: FastRng, w: Int, h: Int, sigma: Float, par: Boolean): FloatArray {
        val raw = FloatArray(w * h) { rng.nextGauss() }
        val sg = min(sigma, w / 4f)
        val k = kernel(sg) ?: return raw
        var s2 = 0f
        for (v in k) s2 += v * v
        val f = 1f / sqrt(s2)
        val sm = blurH(raw, w, h, sg, par)
        for (i in sm.indices) sm[i] *= f
        return sm
    }

    private fun shiftRows(a: FloatArray, w: Int, h: Int, s: FloatArray, par: Boolean): FloatArray {
        val out = FloatArray(a.size)
        forRows(h, par) { y ->
            val base = y * w
            val sh = s[y]
            for (x in 0 until w) {
                val pos = x - sh
                val x0 = floor(pos).toInt()
                val f = pos - x0
                val i0 = if (x0 < 0) 0 else if (x0 >= w) w - 1 else x0
                val i1 = if (x0 + 1 < 0) 0 else if (x0 + 1 >= w) w - 1 else x0 + 1
                out[base + x] = a[base + i0] * (1f - f) + a[base + i1] * f
            }
        }
        return out
    }

    private fun shiftCols(a: FloatArray, w: Int, h: Int, d: Int): FloatArray {
        if (d == 0) return a
        val out = FloatArray(a.size)
        for (y in 0 until h) {
            val base = y * w
            for (x in 0 until w) {
                val sx = if (x - d < 0) 0 else if (x - d >= w) w - 1 else x - d
                out[base + x] = a[base + sx]
            }
        }
        return out
    }
}

// ===== ANDROID WRAPPER BELOW =====

/** Bitmap handling and the on-screen display, on top of the pure core. */
object VhsEffect {

    /** Rotates by [rotation] degrees, optionally mirrors, and scales so the result is [targetW] pixels wide. */
    fun fit(src: Bitmap, rotation: Int, targetW: Int, mirror: Boolean): Bitmap {
        var s = src
        val rotated = rotation % 180 != 0
        while ((if (rotated) s.height else s.width) >= targetW * 2) {
            s = Bitmap.createScaledBitmap(s, s.width / 2, s.height / 2, true)
        }
        val rw = if (rotated) s.height else s.width
        val rh = if (rotated) s.width else s.height
        val scale = targetW.toFloat() / rw
        val outH = (rh * scale).roundToInt().coerceAtLeast(1)
        val m = Matrix()
        m.postRotate(rotation.toFloat(), s.width / 2f, s.height / 2f)
        m.postTranslate((rw - s.width) / 2f, (rh - s.height) / 2f)
        if (mirror) m.postScale(-1f, 1f, rw / 2f, rh / 2f)
        m.postScale(scale, scale)
        val out = Bitmap.createBitmap(targetW, outH, Bitmap.Config.ARGB_8888)
        Canvas(out).drawBitmap(s, m, Paint(Paint.FILTER_BITMAP_FLAG))
        return out
    }

    /** Applies the effect. [jpegAmount] 0..100 adds blocky compression artifacts. */
    fun apply(src: Bitmap, p: VhsParams, elapsedSec: Int, par: Boolean, jpegAmount: Int): Bitmap {
        val w = src.width
        val h = src.height
        val px = IntArray(w * h)
        src.getPixels(px, 0, w, 0, 0, w, h)
        val osd = if (p.osd) osdLayer(w, h, elapsedSec) else null
        val out = VhsCore.process(px, w, h, p, FastRng(System.nanoTime()), osd, par)
        val bmp = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888)
        bmp.setPixels(out, 0, w, 0, 0, w, h)
        return if (jpegAmount > 0) jpegArtifacts(bmp, jpegAmount) else bmp
    }

    private fun jpegArtifacts(bmp: Bitmap, amount: Int): Bitmap {
        val quality = (92 - amount * 0.85f).toInt().coerceIn(6, 92)
        val bos = ByteArrayOutputStream()
        bmp.compress(Bitmap.CompressFormat.JPEG, quality, bos)
        val bytes = bos.toByteArray()
        val dec = BitmapFactory.decodeByteArray(bytes, 0, bytes.size) ?: return bmp
        bmp.recycle()
        return dec
    }

    private fun osdLayer(w: Int, h: Int, elapsed: Int): IntArray {
        val layer = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888)
        drawOsd(Canvas(layer), w, w / 480f, elapsed)
        val px = IntArray(w * h)
        layer.getPixels(px, 0, w, 0, 0, w, h)
        layer.recycle()
        return px
    }

    private fun drawOsd(c: Canvas, w: Int, u: Float, elapsed: Int) {
        val white = Color.rgb(245, 245, 245)
        val dark = Color.rgb(20, 20, 20)
        val green = Color.rgb(60, 235, 70)
        val p = Paint()
        p.isAntiAlias = false
        val x0 = 28f * u
        val y0 = 52f * u

        // tape icon
        val tape = RectF(x0, y0, x0 + 48f * u, y0 + 28f * u)
        p.style = Paint.Style.FILL
        p.color = dark
        c.drawRoundRect(tape, 6f * u, 6f * u, p)
        p.style = Paint.Style.STROKE
        p.strokeWidth = 4f * u
        p.color = white
        c.drawRoundRect(tape, 6f * u, 6f * u, p)
        p.strokeWidth = 2f * u
        c.drawCircle(x0 + 14f * u, y0 + 11f * u, 5f * u, p)
        c.drawCircle(x0 + 34f * u, y0 + 11f * u, 5f * u, p)
        c.drawLine(x0 + 14f * u, y0 + 22f * u, x0 + 34f * u, y0 + 22f * u, p)

        // battery icon
        val bx = x0 + 64f * u
        p.style = Paint.Style.FILL
        p.color = dark
        c.drawRect(bx, y0, bx + 56f * u, y0 + 28f * u, p)
        p.style = Paint.Style.STROKE
        p.strokeWidth = 4f * u
        p.color = white
        c.drawRect(bx, y0, bx + 56f * u, y0 + 28f * u, p)
        p.style = Paint.Style.FILL
        c.drawRect(bx + 56f * u, y0 + 8f * u, bx + 62f * u, y0 + 20f * u, p)
        for (i in 0..2) {
            c.drawRect(bx + (8 + 16 * i) * u, y0 + 8f * u, bx + (18 + 16 * i) * u, y0 + 20f * u, p)
        }

        val tp = Paint()
        tp.isAntiAlias = false
        tp.typeface = Typeface.DEFAULT_BOLD
        tp.textSize = 30f * u
        tp.strokeJoin = Paint.Join.ROUND

        fun outlined(text: String, x: Float, top: Float, fill: Int, align: Paint.Align) {
            tp.textAlign = align
            val base = top - tp.fontMetrics.ascent
            tp.style = Paint.Style.STROKE
            tp.strokeWidth = 7f * u
            tp.color = Color.BLACK
            c.drawText(text, x, base, tp)
            tp.style = Paint.Style.FILL
            tp.color = fill
            c.drawText(text, x, base, tp)
        }

        outlined("TBC", x0, y0 + 40f * u, green, Paint.Align.LEFT)

        val rx = w - 28f * u
        outlined("LP", rx - 140f * u, y0 - 4f * u, white, Paint.Align.LEFT)
        val tx = rx - 56f * u
        val tri = Path()
        tri.moveTo(tx, y0)
        tri.lineTo(tx, y0 + 28f * u)
        tri.lineTo(tx + 24f * u, y0 + 14f * u)
        tri.close()
        p.style = Paint.Style.FILL
        p.color = white
        c.drawPath(tri, p)
        p.style = Paint.Style.STROKE
        p.strokeWidth = 2f * u
        p.color = Color.BLACK
        c.drawPath(tri, p)

        val minutes = (elapsed / 60) % 60
        val seconds = elapsed % 60
        outlined(String.format(Locale.US, "-0:%02d:%02d", minutes, seconds), rx, y0 + 40f * u, white, Paint.Align.RIGHT)
    }
}
