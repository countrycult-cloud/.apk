package com.example.vhscam

import android.graphics.Bitmap
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Matrix
import android.graphics.Paint
import android.graphics.Path
import android.graphics.RectF
import android.graphics.Typeface
import java.util.Locale
import java.util.Random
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

/**
 * CPU VHS effect. Works on any bitmap size, all sizes are scaled relative to a 480 px wide frame.
 * No flares or blown highlights: just soft colour, smeared chroma, noise, scanlines,
 * tape dropouts, tracking wobble and a camcorder on-screen display.
 */
object VhsEffect {

    private val GAMMA = FloatArray(256) { (it / 255.0).pow(0.85).toFloat() }

    /** Rotates by [rotation] degrees and scales so the result is [targetW] pixels wide. */
    fun fit(src: Bitmap, rotation: Int, targetW: Int): Bitmap {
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
        m.postScale(scale, scale)
        val out = Bitmap.createBitmap(targetW, outH, Bitmap.Config.ARGB_8888)
        Canvas(out).drawBitmap(s, m, Paint(Paint.FILTER_BITMAP_FLAG))
        return out
    }

    fun apply(src: Bitmap, rng: Random, elapsedSec: Int): Bitmap {
        val w = src.width
        val h = src.height
        val n = w * h
        val u = w / 480f

        val px = IntArray(n)
        src.getPixels(px, 0, w, 0, 0, w, h)
        var r = FloatArray(n)
        var g = FloatArray(n)
        var b = FloatArray(n)
        var sum = 0.0
        for (k in 0 until n) {
            val c = px[k]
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
        val gain = (0.36f / max(mean, 0.001f)).coerceIn(0.85f, 1.3f)

        // colour grade: purple-blue shadows, toxic greens, strong saturation, crushed blacks
        for (k in 0 until n) {
            var rr = shoulder(r[k] * gain)
            var gg = shoulder(g[k] * gain)
            var bb = shoulder(b[k] * gain)
            val lum = 0.299f * rr + 0.587f * gg + 0.114f * bb
            val d = 1f - lum
            val sh = d * d
            rr += sh * 0.06f
            gg = (gg - sh * 0.04f) * 1.06f
            bb += sh * 0.15f
            val gray = 0.299f * rr + 0.587f * gg + 0.114f * bb
            rr = gray + (rr - gray) * 1.45f
            gg = gray + (gg - gray) * 1.45f
            bb = gray + (bb - gray) * 1.45f
            r[k] = curve(rr)
            g[k] = curve(gg)
            b[k] = curve(bb)
        }

        // camcorder on-screen display, burned in before the "tape"
        val layer = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888)
        drawOsd(Canvas(layer), w, u, elapsedSec)
        val lp = IntArray(n)
        layer.getPixels(lp, 0, w, 0, 0, w, h)
        layer.recycle()
        for (k in 0 until n) {
            val c = lp[k]
            val al = c ushr 24
            if (al != 0) {
                val a = al / 255f
                r[k] = r[k] * (1f - a) + ((c shr 16) and 255) / 255f * a
                g[k] = g[k] * (1f - a) + ((c shr 8) and 255) / 255f * a
                b[k] = b[k] * (1f - a) + (c and 255) / 255f * a
            }
        }

        // tracking wobble and head-switching at the bottom
        val shifts = gauss1d(FloatArray(h) { rng.nextGaussian().toFloat() }, 7f * u)
        for (y in 0 until h) {
            shifts[y] = shifts[y] * 3f * u + sin(y / (70f * u) + 1.3f) * 0.9f * u
        }
        repeat(3) {
            val ln = max(4, ((14 + rng.nextInt(26)) * u).roundToInt())
            if (ln < h) {
                val yb = rng.nextInt(h - ln)
                val burst = gauss1d(FloatArray(ln) { rng.nextGaussian().toFloat() }, 2f * u)
                for (j in 0 until ln) shifts[yb + j] += burst[j] * 5f * u
            }
        }
        val hs = max(4, (16f * u).roundToInt())
        if (hs < h) {
            for (j in 0 until hs) {
                val t = j / (hs - 1f)
                shifts[h - hs + j] += t * t * 18f * u + rng.nextGaussian().toFloat() * 2.5f * u
            }
        }
        r = shiftRows(r, w, h, shifts)
        g = shiftRows(g, w, h, shifts)
        b = shiftRows(b, w, h, shifts)

        // analog bandwidth: sharp-ish soft luma, heavily smeared and delayed chroma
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
        val yb = blurV(blurH(yy, w, h, 1.35f * u), w, h, 0.45f * u)
        val soft = blurV(blurH(yb, w, h, 2.2f * u), w, h, 0.4f * u)
        val lumaNoise = noiseH(rng, w, h, 1.1f * u)
        val gd = max(1, (9f * u).roundToInt())
        val y2 = FloatArray(n)
        for (y in 0 until h) {
            val base = y * w
            for (x in 0 until w) {
                val k = base + x
                var v = yb[k] + (yb[k] - soft[k]) * 1.5f // over-sharpen ringing
                if (x >= gd) v += yb[k - gd] * 0.07f // ghost echo
                val c = if (v < 0f) 0f else if (v > 1f) 1f else v
                y2[k] = v + lumaNoise[k] * 0.024f * (1.2f - 0.6f * c)
            }
        }
        val i2 = shiftCols(blurV(blurH(ii, w, h, 5f * u), w, h, 1.6f * u), w, h, (4f * u).roundToInt())
        val q2 = shiftCols(blurV(blurH(qq, w, h, 6f * u), w, h, 1.6f * u), w, h, (6f * u).roundToInt())
        val cnI = noiseH(rng, w, h, 4f * u)
        val cnQ = noiseH(rng, w, h, 4f * u)
        for (k in 0 until n) {
            i2[k] = i2[k] * 1.15f + cnI[k] * 0.02f
            q2[k] = q2[k] * 1.15f + cnQ[k] * 0.02f
        }
        for (k in 0 until n) {
            r[k] = max(0f, y2[k] + 0.956f * i2[k] + 0.621f * q2[k])
            g[k] = max(0f, y2[k] - 0.272f * i2[k] - 0.647f * q2[k])
            b[k] = max(0f, y2[k] - 1.106f * i2[k] + 1.703f * q2[k])
        }

        // interlace: odd field is offset and a bit darker
        for (y in 0 until h) {
            val odd = (y and 1) == 1
            val base = y * w
            if (odd) {
                for (x in w - 1 downTo 1) {
                    val k = base + x
                    r[k] = (r[k - 1] * 0.8f + r[k] * 0.2f) * 0.93f
                    g[k] = (g[k - 1] * 0.8f + g[k] * 0.2f) * 0.93f
                    b[k] = (b[k - 1] * 0.8f + b[k] * 0.2f) * 0.93f
                }
                r[base] *= 0.93f
                g[base] *= 0.93f
                b[base] *= 0.93f
            } else {
                for (x in 0 until w) {
                    val k = base + x
                    r[k] *= 1.02f
                    g[k] *= 1.02f
                    b[k] *= 1.02f
                }
            }
        }

        // tape dropouts: short white dashes
        val drops = max(6, (22f * h / 640f).roundToInt())
        repeat(drops) {
            val yy0 = if (rng.nextFloat() < 0.35f) {
                min(h - 1, (abs(rng.nextGaussian()) * h * 0.55).toInt())
            } else {
                rng.nextInt(h)
            }
            val xx = rng.nextInt(max(1, w - 10))
            val ll = max(3, ((6 + rng.nextInt(40)) * u).toInt())
            val amt = 0.5f + 0.5f * rng.nextFloat()
            for (x in xx until min(w, xx + ll)) {
                val k = yy0 * w + x
                r[k] = r[k] * (1f - amt) + amt
                g[k] = g[k] * (1f - amt) + amt
                b[k] = b[k] * (1f - amt) + amt
            }
        }

        // head-switching noise band at the bottom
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

        // purple stripe on the left edge, darker right edge
        val sw = max(3, (9f * u).roundToInt())
        val rown = gauss1d(FloatArray(h) { rng.nextGaussian().toFloat() }, 3f * u)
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

        val out = IntArray(n)
        for (k in 0 until n) {
            val ri = (r[k].coerceIn(0f, 1f) * 255f).toInt()
            val gi = (g[k].coerceIn(0f, 1f) * 255f).toInt()
            val bi = (b[k].coerceIn(0f, 1f) * 255f).toInt()
            out[k] = (255 shl 24) or (ri shl 16) or (gi shl 8) or bi
        }
        val result = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888)
        result.setPixels(out, 0, w, 0, 0, w, h)
        return result
    }

    // ---------- helpers ----------

    private fun shoulder(x: Float): Float {
        val v = if (x > 0.6f) 0.6f + 0.4f * tanh((x - 0.6f) / 0.4f) else x
        return if (v < 0f) 0f else if (v > 1f) 1f else v
    }

    private fun curve(x0: Float): Float {
        val x = if (x0 < 0f) 0f else if (x0 > 1f) 1f else x0
        val s = 0.5f * x + 0.5f * (x * x * (3f - 2f * x))
        val v = (s - 0.05f) / 0.95f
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

    private fun blurH(a: FloatArray, w: Int, h: Int, sigma: Float): FloatArray {
        val k = kernel(sigma) ?: return a
        val rad = k.size / 2
        val out = FloatArray(a.size)
        for (y in 0 until h) {
            val base = y * w
            for (x in 0 until w) {
                var acc = 0f
                for (j in -rad..rad) {
                    var xx = x + j
                    if (xx < 0) xx = 0 else if (xx >= w) xx = w - 1
                    acc += a[base + xx] * k[j + rad]
                }
                out[base + x] = acc
            }
        }
        return out
    }

    private fun blurV(a: FloatArray, w: Int, h: Int, sigma: Float): FloatArray {
        val k = kernel(sigma) ?: return a
        val rad = k.size / 2
        val out = FloatArray(a.size)
        for (y in 0 until h) {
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

    /** Horizontally smeared gaussian noise, normalised to unit standard deviation. */
    private fun noiseH(rng: Random, w: Int, h: Int, sigma: Float): FloatArray {
        val raw = FloatArray(w * h) { rng.nextGaussian().toFloat() }
        val k = kernel(sigma) ?: return raw
        var s2 = 0f
        for (v in k) s2 += v * v
        val f = 1f / sqrt(s2)
        val sm = blurH(raw, w, h, sigma)
        for (i in sm.indices) sm[i] *= f
        return sm
    }

    private fun shiftRows(a: FloatArray, w: Int, h: Int, s: FloatArray): FloatArray {
        val out = FloatArray(a.size)
        for (y in 0 until h) {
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
