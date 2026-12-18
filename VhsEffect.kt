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
import java.io.ByteArrayInputStream
import java.util.Base64
import java.util.Calendar
import java.util.zip.GZIPInputStream
import kotlin.math.PI
import kotlin.math.cos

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
        val pool = obtainPool(n, par)

        var r = pool.get()
        var g = pool.get()
        var b = pool.get()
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
            val ys = pool.get()
            for (k in 0 until n) ys[k] = 0.299f * r[k] + 0.587f * g[k] + 0.114f * b[k]
            val yl = blur2(ys, w, h, 2.2f * u, 2.2f * u, par, pool)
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
            val r0 = r
            val g0 = g
            val b0 = b
            r = shiftRows(r0, w, h, shifts, par, pool)
            g = shiftRows(g0, w, h, shifts, par, pool)
            b = shiftRows(b0, w, h, shifts, par, pool)
            pool.release(r0)
            pool.release(g0)
            pool.release(b0)
        }

        // analog bandwidth: luma and heavily smeared, delayed chroma
        val yy = pool.get()
        val ii = pool.get()
        val qq = pool.get()
        for (k in 0 until n) {
            val rr = r[k]
            val gg = g[k]
            val bb = b[k]
            yy[k] = 0.299f * rr + 0.587f * gg + 0.114f * bb
            ii[k] = 0.596f * rr - 0.274f * gg - 0.322f * bb
            qq[k] = 0.211f * rr - 0.523f * gg + 0.312f * bb
        }
        val yb = blur2(yy, w, h, 1.35f * u * p.luma, 0.45f * u * p.luma, par, pool)
        if (yb !== yy) pool.release(yy)
        val ringing = p.ring > 0f
        val soft = if (ringing) blur2(yb, w, h, 2.2f * u, 0.4f * u, par, pool) else yb
        val lumaNoise = if (p.noise > 0f) noiseFor(0, 1.1f * u, rng, w, h, par, pool) else null
        val coarseNoise = if (p.noise > 0f) noiseFor(1, 5f * u, rng, w, h, par, pool) else null
        val gd = max(1, (9f * u).roundToInt())
        val ringK = 1.5f * p.ring
        val ghostK = 0.07f * p.ring
        val noiseK = 0.024f * p.noise
        val y2 = pool.get()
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
        val i2 = shiftCols(blur2(ii, w, h, 5f * u * p.chroma, 1.6f * u * p.chroma, par, pool), w, h, (4f * u * p.chroma).roundToInt(), pool)
        val q2 = shiftCols(blur2(qq, w, h, 6f * u * p.chroma, 1.6f * u * p.chroma, par, pool), w, h, (6f * u * p.chroma).roundToInt(), pool)
        val chromaGain = 1f + 0.15f * p.chroma
        for (k in 0 until n) {
            i2[k] *= chromaGain
            q2[k] *= chromaGain
        }
        if (p.noise > 0f) {
            val cnI = noiseFor(2, 4f * u, rng, w, h, par, pool)
            val cnQ = noiseFor(3, 4f * u, rng, w, h, par, pool)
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

        // head-switching band at the bottom: smeared, drained picture, a black line and a grey streak
        if (p.band) {
            val bh = max(3, (0.03f * h).roundToInt())
            val half = max(2, (12f * u).roundToInt())
            val tmp = FloatArray(w + 1)
            for (y in h - bh until h) {
                val t = (y - (h - bh)) / (bh - 1f)
                val base = y * w
                val smear = 0.55f + 0.4f * t
                val dimK = 0.85f - 0.4f * t
                for (ch in 0..2) {
                    val arr = if (ch == 0) r else if (ch == 1) g else b
                    tmp[0] = 0f
                    for (x in 0 until w) tmp[x + 1] = tmp[x] + arr[base + x]
                    for (x in 0 until w) {
                        val x0 = max(0, x - half)
                        val x1 = min(w, x + half + 1)
                        val avg = (tmp[x1] - tmp[x0]) / (x1 - x0)
                        arr[base + x] = arr[base + x] * (1f - smear) + avg * smear
                    }
                }
                for (x in 0 until w) {
                    val k = base + x
                    val gray = 0.299f * r[k] + 0.587f * g[k] + 0.114f * b[k]
                    val nz = (rng.nextFloat() - 0.5f) * 0.06f
                    r[k] = (r[k] * 0.35f + gray * 0.65f) * dimK + nz
                    g[k] = (g[k] * 0.35f + gray * 0.65f) * dimK + nz
                    b[k] = (b[k] * 0.35f + gray * 0.65f) * dimK + nz
                }
            }
            if (h > 4) {
                val notchW = w / 10 + rng.nextInt(max(1, w / 6))
                val notchX = rng.nextInt(max(1, w - notchW))
                for (x in 0 until w) {
                    val inNotch = x >= notchX && x < notchX + notchW
                    val v2 = if (inNotch) 0f else 0.04f + rng.nextFloat() * 0.03f
                    val v1 = if (inNotch) 0.01f else 0.2f + rng.nextFloat() * 0.08f
                    val k2 = (h - 2) * w + x
                    val k1 = (h - 1) * w + x
                    r[k2] = v2; g[k2] = v2; b[k2] = v2
                    r[k1] = v1; g[k1] = v1; b[k1] = v1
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
                for (x in max(0, w - max(2, (0.012f * w).roundToInt())) until w) {
                    val k = y * w + x
                    r[k] *= 0.06f
                    g[k] *= 0.06f
                    b[k] *= 0.06f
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

    private fun fastTanh(x: Float): Float {
        if (x >= 3f) return 1f
        if (x <= -3f) return -1f
        val x2 = x * x
        return x * (27f + x2) / (27f + 9f * x2)
    }

    private fun shoulder(x: Float, knee: Float): Float {
        val v = if (x > knee) knee + (1f - knee) * fastTanh((x - knee) / (1f - knee)) else x
        return if (v < 0f) 0f else if (v > 1f) 1f else v
    }

    private fun curve(x0: Float, mix: Float, lift: Float): Float {
        val x = if (x0 < 0f) 0f else if (x0 > 1f) 1f else x0
        val smooth = x * x * (3f - 2f * x)
        val s = x + (smooth - x) * mix
        val v = (s - lift) / (1f - lift)
        return if (v < 0f) 0f else if (v > 1f) 1f else v
    }

    /** Per-frame scratch arrays, so the preview does not churn memory. */
    class Pool(val n: Int) {
        private val arrs = ArrayList<FloatArray>()
        private val free = ArrayList<FloatArray>()
        private var idx = 0
        fun reset() {
            free.clear()
            idx = 0
        }
        fun get(): FloatArray {
            if (free.isNotEmpty()) return free.removeAt(free.size - 1)
            if (idx == arrs.size) arrs.add(FloatArray(n))
            return arrs[idx++]
        }
        fun release(a: FloatArray) {
            free.add(a)
        }
    }

    private val poolHolder = ThreadLocal<Pool?>()

    private fun obtainPool(n: Int, par: Boolean): Pool {
        if (par) return Pool(n)
        var q = poolHolder.get()
        if (q == null || q.n != n) {
            q = Pool(n)
            poolHolder.set(q)
        }
        q.reset()
        return q
    }

    private val noiseCache = HashMap<String, Array<FloatArray>>()

    private fun cachedNoise(kind: Int, sigma: Float, w: Int, h: Int): Array<FloatArray> {
        synchronized(noiseCache) {
            if (noiseCache.size > 40) noiseCache.clear()
            val key = "$kind:$w:$h"
            var f = noiseCache[key]
            if (f == null) {
                val tmp = Pool(w * h)
                val rr = FastRng(12345L + kind * 977L)
                f = Array(3) {
                    tmp.reset()
                    noiseH(rr, w, h, sigma, false, tmp).copyOf()
                }
                noiseCache[key] = f
            }
            return f
        }
    }

    /** Smeared noise. Previews reuse a few pre-made fields at random offsets, photos get fresh noise. */
    private fun noiseFor(kind: Int, sigma: Float, rng: FastRng, w: Int, h: Int, par: Boolean, pool: Pool): FloatArray {
        if (par) return noiseH(rng, w, h, sigma, par, pool)
        val fields = cachedNoise(kind, sigma, w, h)
        val n = w * h
        val out = pool.get()
        val f = fields[rng.nextInt(fields.size)]
        val sh = rng.nextInt(n)
        System.arraycopy(f, sh, out, 0, n - sh)
        System.arraycopy(f, 0, out, n - sh, sh)
        return out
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

    private const val BOX_FROM = 1.8f

    private fun boxRadius(sg: Float): Int = max(1, ((sqrt(4f * sg * sg + 1f) - 1f) / 2f).roundToInt())

    private fun boxRow(src: FloatArray, dst: FloatArray, base: Int, w: Int, r: Int) {
        val inv = 1f / (2 * r + 1)
        var acc = src[base] * (r + 1)
        for (i in 1..r) acc += src[base + (if (i < w) i else w - 1)]
        for (x in 0 until w) {
            dst[base + x] = acc * inv
            val a = x + r + 1
            val s = x - r
            acc += src[base + (if (a < w) a else w - 1)] - src[base + (if (s > 0) s else 0)]
        }
    }

    private fun boxCols(src: FloatArray, dst: FloatArray, w: Int, h: Int, r: Int) {
        val inv = 1f / (2 * r + 1)
        val acc = FloatArray(w)
        for (x in 0 until w) acc[x] = src[x] * (r + 1)
        for (i in 1..r) {
            val row = (if (i < h) i else h - 1) * w
            for (x in 0 until w) acc[x] += src[row + x]
        }
        for (y in 0 until h) {
            val o = y * w
            for (x in 0 until w) dst[o + x] = acc[x] * inv
            val add = (if (y + r + 1 < h) y + r + 1 else h - 1) * w
            val sub = (if (y - r > 0) y - r else 0) * w
            for (x in 0 until w) acc[x] += src[add + x] - src[sub + x]
        }
    }

    private fun blurH(a: FloatArray, w: Int, h: Int, sigma: Float, par: Boolean, pool: Pool): FloatArray {
        val sg = min(sigma, w / 4f)
        if (sg < 0.3f) return a
        if (sg > BOX_FROM) {
            val r = boxRadius(sg)
            val t1 = pool.get()
            val t2 = pool.get()
            forRows(h, par) { y ->
                val base = y * w
                boxRow(a, t1, base, w, r)
                boxRow(t1, t2, base, w, r)
                boxRow(t2, t1, base, w, r)
            }
            pool.release(t2)
            return t1
        }
        val k = kernel(sg) ?: return a
        val rad = k.size / 2
        val out = pool.get()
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

    private fun blurV(a: FloatArray, w: Int, h: Int, sigma: Float, par: Boolean, pool: Pool): FloatArray {
        val sg = min(sigma, h / 4f)
        if (sg < 0.3f) return a
        if (sg > BOX_FROM) {
            val r = boxRadius(sg)
            val t1 = pool.get()
            val t2 = pool.get()
            boxCols(a, t1, w, h, r)
            boxCols(t1, t2, w, h, r)
            boxCols(t2, t1, w, h, r)
            pool.release(t2)
            return t1
        }
        val k = kernel(sg) ?: return a
        val rad = k.size / 2
        val out = pool.get()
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

    private fun blur2(a: FloatArray, w: Int, h: Int, sH: Float, sV: Float, par: Boolean, pool: Pool): FloatArray {
        val t = blurH(a, w, h, sH, par, pool)
        val o = blurV(t, w, h, sV, par, pool)
        if (t !== a && t !== o) pool.release(t)
        return o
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
    private fun noiseH(rng: FastRng, w: Int, h: Int, sigma: Float, par: Boolean, pool: Pool): FloatArray {
        val raw = pool.get()
        for (i in 0 until w * h) raw[i] = rng.nextGauss()
        val sg = min(sigma, w / 4f)
        val k = kernel(sg) ?: return raw
        var s2 = 0f
        for (v in k) s2 += v * v
        val f = 1f / sqrt(s2)
        val sm = blurH(raw, w, h, sg, par, pool)
        for (i in 0 until w * h) sm[i] *= f
        return sm
    }

    private fun shiftRows(a: FloatArray, w: Int, h: Int, s: FloatArray, par: Boolean, pool: Pool): FloatArray {
        val out = pool.get()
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

    private fun shiftCols(a: FloatArray, w: Int, h: Int, d: Int, pool: Pool): FloatArray {
        if (d == 0) return a
        val out = pool.get()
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

    /**
     * Rotates by [rotation] degrees, optionally mirrors, centre-crops to [ratio] (width / height of a
     * landscape frame, turned upside down automatically for a portrait frame) and scales so the result
     * is [targetW] pixels wide.
     */
    fun fit(src: Bitmap, rotation: Int, targetW: Int, mirror: Boolean, ratio: Float): Bitmap {
        var s = src
        val rotated = rotation % 180 != 0
        while ((if (rotated) s.height else s.width) >= targetW * 2) {
            s = Bitmap.createScaledBitmap(s, s.width / 2, s.height / 2, true)
        }
        val rw = if (rotated) s.height else s.width
        val rh = if (rotated) s.width else s.height
        val a = if (rw >= rh) ratio else 1f / ratio
        var cropW = rw.toFloat()
        var cropH = rh.toFloat()
        if (cropW / cropH > a) cropW = cropH * a else cropH = cropW / a
        val scale = targetW / cropW
        val outH = (cropH * scale).roundToInt().coerceAtLeast(1)
        val m = Matrix()
        m.postRotate(rotation.toFloat(), s.width / 2f, s.height / 2f)
        m.postTranslate((rw - s.width) / 2f, (rh - s.height) / 2f)
        if (mirror) m.postScale(-1f, 1f, rw / 2f, rh / 2f)
        m.postTranslate(-(rw - cropW) / 2f, -(rh - cropH) / 2f)
        m.postScale(scale, scale)
        val out = Bitmap.createBitmap(targetW, outH, Bitmap.Config.ARGB_8888)
        Canvas(out).drawBitmap(s, m, Paint(Paint.FILTER_BITMAP_FLAG))
        return out
    }

    /** Applies the effect. [jpegAmount] 0..100 adds blocky compression artifacts. [rec] shows the REC dot. */
    fun apply(src: Bitmap, p: VhsParams, elapsedSec: Int, par: Boolean, jpegAmount: Int, rec: Boolean): Bitmap {
        val w = src.width
        val h = src.height
        val px = IntArray(w * h)
        src.getPixels(px, 0, w, 0, 0, w, h)
        val osd = if (p.osd) osdLayer(w, h, elapsedSec, rec) else null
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

    private var osdKey = ""
    private var osdCache: IntArray? = null

    private fun osdLayer(w: Int, h: Int, elapsed: Int, rec: Boolean): IntArray {
        val key = "$w:$h:$elapsed:$rec"
        synchronized(this) {
            val c = osdCache
            if (c != null && key == osdKey) return c
        }
        val px = osdRender(w, h, elapsed, rec)
        synchronized(this) {
            osdKey = key
            osdCache = px
        }
        return px
    }

    private fun osdRender(w: Int, h: Int, elapsed: Int, rec: Boolean): IntArray {
        val layer = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888)
        drawOsd(Canvas(layer), w, w / 480f, elapsed, rec)
        val px = IntArray(w * h)
        layer.getPixels(px, 0, w, 0, 0, w, h)
        layer.recycle()
        return px
    }

    private fun drawOsd(c: Canvas, w: Int, u: Float, elapsed: Int, rec: Boolean) {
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
        if (rec) {
            p.style = Paint.Style.FILL
            p.color = Color.rgb(235, 35, 35)
            c.drawCircle(tx + 12f * u, y0 + 14f * u, 13f * u, p)
            p.style = Paint.Style.STROKE
            p.strokeWidth = 2f * u
            p.color = Color.BLACK
            c.drawCircle(tx + 12f * u, y0 + 14f * u, 13f * u, p)
        } else {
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
        }

        val minutes = (elapsed / 60) % 60
        val seconds = elapsed % 60
        outlined(String.format(Locale.US, "-0:%02d:%02d", minutes, seconds), rx, y0 + 40f * u, white, Paint.Align.RIGHT)
    }
}

// ===== CAMCORDER LOOK =====

/**
 * The "camcorder" look: a digitised home-video tape, 720 x 576, with the camera's own date / time stamp.
 * Every number here was measured on real frames from such a camera.
 * Pure number crunching, no Android classes, so it can be tested on a normal JVM.
 */
object CamcorderCore {
    const val W = 720
    const val H = 576
    const val N = W * H

    /** Brightness of the stamp digits. Lower = more muted. */
    const val STAMP_Y = 0.45f

    /** Rows of the picture that carry the stamp. */
    const val STAMP_ROW0 = 460
    const val STAMP_ROWS = 60

    private const val BAND0 = 448
    private const val BAND1 = 536

    // measured frame edge of the digitised tape (identical in every reference frame)
    private val LEFT = floatArrayOf(11f, 11f, 9f, 17f, 25f, 44f, 32f, 29f, 30f, 31f, 31f, 28f)
    private val RIGHT_X = intArrayOf(713, 714, 715, 716, 717, 718, 719)
    private val RIGHT_V = floatArrayOf(9f, 10f, 22f, 26f, 27f, 24f, 23f)
    private val BOTTOM_V = floatArrayOf(5f, 1f, 1f) // rows 573, 574, 575

    // grain parameters, tuned against the reference frames
    private const val NY_A = 0.0032f
    private const val NY_AD = 0.0025f
    private const val SH_A = 0.0006f
    private const val SH_AD = 0.0135f
    private const val BN_A = 0.0006f
    private const val BN_S = 0.05f
    private const val XL = 0.03f
    private const val XC = 0.11f
    private const val ROWG = 0.003f

    // ---------------------------------------------------------------- helpers

    class Pool(val n: Int) {
        private val free = ArrayList<FloatArray>()
        fun get(): FloatArray = if (free.isEmpty()) FloatArray(n) else free.removeAt(free.size - 1)
        fun put(a: FloatArray) {
            free.add(a)
        }
    }

    /** One shared set of scratch arrays; frames are processed one at a time. */
    private val sharedPool = Pool(N)
    private val lock = Any()

    private inline fun forRows(h: Int, par: Boolean, crossinline body: (Int) -> Unit) {
        if (par) {
            IntStream.range(0, h).parallel().forEach { y -> body(y) }
        } else {
            for (y in 0 until h) body(y)
        }
    }

    /** Gaussian kernel the way scipy builds it: radius = 4 sigma. */
    private fun kernel(sigma: Float): FloatArray {
        val rad = max(1, (4f * sigma + 0.5f).toInt())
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

    /** Three box passes whose total variance equals sigma squared. */
    private fun boxRadii(sigma: Float): IntArray {
        val n = 3
        val wIdeal = sqrt(12f * sigma * sigma / n + 1f)
        var wl = floor(wIdeal).toInt()
        if (wl % 2 == 0) wl--
        val wu = wl + 2
        val mIdeal = (12f * sigma * sigma - n * wl * wl - 4f * n * wl - 3f * n) / (-4f * wl - 4f)
        val m = Math.round(mIdeal)
        return IntArray(n) { i -> (((if (i < m) wl else wu)) - 1) / 2 }
    }

    private const val BOX_FROM = 2.6f

    private fun boxRow(src: FloatArray, dst: FloatArray, base: Int, w: Int, r: Int) {
        val inv = 1f / (2 * r + 1)
        var acc = src[base] * (r + 1)
        for (i in 1..r) acc += src[base + (if (i < w) i else w - 1)]
        for (x in 0 until w) {
            dst[base + x] = acc * inv
            val a = x + r + 1
            val s = x - r
            acc += src[base + (if (a < w) a else w - 1)] - src[base + (if (s > 0) s else 0)]
        }
    }

    private fun boxCols(src: FloatArray, dst: FloatArray, w: Int, h: Int, r: Int) {
        val inv = 1f / (2 * r + 1)
        val acc = FloatArray(w)
        for (x in 0 until w) acc[x] = src[x] * (r + 1)
        for (i in 1..r) {
            val row = (if (i < h) i else h - 1) * w
            for (x in 0 until w) acc[x] += src[row + x]
        }
        for (y in 0 until h) {
            val o = y * w
            for (x in 0 until w) dst[o + x] = acc[x] * inv
            val add = (if (y + r + 1 < h) y + r + 1 else h - 1) * w
            val sub = (if (y - r > 0) y - r else 0) * w
            for (x in 0 until w) acc[x] += src[add + x] - src[sub + x]
        }
    }

    /** Horizontal blur into a new array. */
    private fun blurH(a: FloatArray, w: Int, h: Int, sigma: Float, par: Boolean, pool: Pool): FloatArray {
        val out = pool.get()
        if (sigma > BOX_FROM) {
            val rr = boxRadii(sigma)
            val t = pool.get()
            val u = pool.get()
            forRows(h, par) { y ->
                val base = y * w
                boxRow(a, t, base, w, rr[0])
                boxRow(t, u, base, w, rr[1])
                boxRow(u, out, base, w, rr[2])
            }
            pool.put(t)
            pool.put(u)
            return out
        }
        val k = kernel(sigma)
        val rad = k.size / 2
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

    /** Vertical blur into a new array. */
    private fun blurV(a: FloatArray, w: Int, h: Int, sigma: Float, par: Boolean, pool: Pool): FloatArray {
        val out = pool.get()
        if (sigma > BOX_FROM) {
            val rr = boxRadii(sigma)
            val t = pool.get()
            val u = pool.get()
            boxCols(a, t, w, h, rr[0])
            boxCols(t, u, w, h, rr[1])
            boxCols(u, out, w, h, rr[2])
            pool.put(t)
            pool.put(u)
            return out
        }
        val k = kernel(sigma)
        val rad = k.size / 2
        forRows(h, par) { y ->
            val o = y * w
            for (x in 0 until w) out[o + x] = 0f
            for (j in -rad..rad) {
                var yy = y + j
                if (yy < 0) yy = 0 else if (yy >= h) yy = h - 1
                val s = yy * w
                val kv = k[j + rad]
                for (x in 0 until w) out[o + x] += a[s + x] * kv
            }
        }
        return out
    }

    private fun gauss1d(a: FloatArray, sigma: Float): FloatArray {
        val k = kernel(sigma)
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

    /** Shifts the row [y] of [a] right by [s] pixels (sub-pixel, edge clamped). [tmp] is a scratch row. */
    private fun shiftRow(a: FloatArray, y: Int, s: Float, tmp: FloatArray) {
        if (s == 0f) return
        val base = y * W
        System.arraycopy(a, base, tmp, 0, W)
        for (x in 0 until W) {
            var p = x - s
            if (p < 0f) p = 0f else if (p > W - 1f) p = W - 1f
            val i = p.toInt()
            val f = p - i
            val j = if (i + 1 < W) i + 1 else W - 1
            a[base + x] = tmp[i] * (1f - f) + tmp[j] * f
        }
    }

    private fun clamp01(v: Float): Float = if (v < 0f) 0f else if (v > 1f) 1f else v

    // ---------------------------------------------------------------- noise fields

    /** The grain is made once (this takes a moment), then every frame reads it from a random offset. */
    private const val VARIANTS = 2
    private const val F_NY = 0
    private const val F_SH = 1
    private const val F_BN = 2
    private const val F_C1 = 3
    private const val F_C2 = 4

    @Volatile private var fields: Array<Array<FloatArray>>? = null

    fun warmUp() {
        fields()
    }

    private fun fields(): Array<Array<FloatArray>> {
        val f = fields
        if (f != null) return f
        synchronized(this) {
            val g = fields
            if (g != null) return g
            val made = buildFields()
            fields = made
            return made
        }
    }

    private fun gaussRand(rng: FastRng, n: Int): FloatArray {
        val out = FloatArray(n)
        var i = 0
        while (i < n) {
            val u1 = max(1e-7f, rng.nextFloat())
            val u2 = rng.nextFloat()
            val rr = sqrt(-2f * kotlin.math.ln(u1))
            out[i++] = rr * cos(2f * PI.toFloat() * u2)
            if (i < n) out[i++] = rr * sin(2f * PI.toFloat() * u2)
        }
        return out
    }

    private fun unit(a: FloatArray): FloatArray {
        var s = 0.0
        for (v in a) s += v
        val mean = s / a.size
        var q = 0.0
        for (v in a) q += (v - mean) * (v - mean)
        val inv = (1.0 / (sqrt(q / a.size) + 1e-6)).toFloat()
        for (i in a.indices) a[i] *= inv
        return a
    }

    /** gaussian_filter(R, (sy, sx)) */
    private fun gauss2(a: FloatArray, sy: Float, sx: Float, pool: Pool): FloatArray {
        val t = if (sx > 0f) blurHTrue(a, sx, pool) else a
        val o = if (sy > 0f) blurVTrue(t, sy, pool) else t
        return o
    }

    // plain true-kernel blurs for the one-off field generation (never the box approximation)
    private fun blurHTrue(a: FloatArray, sigma: Float, pool: Pool): FloatArray {
        val k = kernel(sigma)
        val rad = k.size / 2
        val out = FloatArray(a.size)
        for (y in 0 until H) {
            val base = y * W
            for (x in 0 until W) {
                var acc = 0f
                for (j in -rad..rad) {
                    var xx = x + j
                    if (xx < 0) xx = -xx - 1 else if (xx >= W) xx = 2 * W - xx - 1
                    if (xx < 0) xx = 0 else if (xx >= W) xx = W - 1
                    acc += a[base + xx] * k[j + rad]
                }
                out[base + x] = acc
            }
        }
        return out
    }

    private fun blurVTrue(a: FloatArray, sigma: Float, pool: Pool): FloatArray {
        val k = kernel(sigma)
        val rad = k.size / 2
        val out = FloatArray(a.size)
        for (y in 0 until H) {
            val o = y * W
            for (j in -rad..rad) {
                var yy = y + j
                if (yy < 0) yy = -yy - 1 else if (yy >= H) yy = 2 * H - yy - 1
                if (yy < 0) yy = 0 else if (yy >= H) yy = H - 1
                val s = yy * W
                val kv = k[j + rad]
                for (x in 0 until W) out[o + x] += a[s + x] * kv
            }
        }
        return out
    }

    private fun buildFields(): Array<Array<FloatArray>> {
        val rng = FastRng(987654321L)
        val pool = Pool(N)
        fun rnd() = gaussRand(rng, N)
        // two-part grain: fine and broad
        fun mix(sy1: Float, sx1: Float, w2: Float, sy2: Float, sx2: Float): FloatArray {
            val a = unit(gauss2(rnd(), sy1, sx1, pool))
            val b = unit(gauss2(rnd(), sy2, sx2, pool))
            for (i in 0 until N) a[i] += w2 * b[i]
            return unit(a)
        }
        return Array(5) { kind ->
            Array(VARIANTS) {
                when (kind) {
                    F_NY -> mix(3.2f, 1.5f, 0.6f, 7.0f, 4.5f)
                    F_SH -> {
                        // sharp grain: ~1px wide, a few lines tall, energy pushed toward Nyquist
                        val s = unit(gauss2(rnd(), 1.3f, 0.25f, pool))
                        val o = FloatArray(N)
                        for (y in 0 until H) {
                            val b = y * W
                            for (x in 0 until W) {
                                val l = s[b + (if (x > 0) x - 1 else W - 1)]
                                val r = s[b + (if (x < W - 1) x + 1 else 0)]
                                o[b + x] = s[b + x] - 0.30f * (l + r)
                            }
                        }
                        unit(o)
                    }
                    F_BN -> {
                        // narrow band around the colour subcarrier (0.33 cycles / px), along x
                        val v = gauss2(rnd(), 1.1f, 0f, pool)
                        val rad = 12
                        val k = FloatArray(2 * rad + 1) { i ->
                            val d = (i - rad).toFloat()
                            exp(-d * d / (2f * 3.7f * 3.7f)) * cos(2f * PI.toFloat() * 0.33f * d)
                        }
                        val o = FloatArray(N)
                        for (y in 0 until H) {
                            val b = y * W
                            for (x in 0 until W) {
                                var acc = 0f
                                for (j in -rad..rad) {
                                    var xx = x + j
                                    if (xx < 0) xx = -xx else if (xx >= W) xx = 2 * W - 2 - xx
                                    acc += v[b + xx] * k[j + rad]
                                }
                                o[b + x] = acc
                            }
                        }
                        unit(o)
                    }
                    else -> mix(1.6f, 3.0f, 0.35f, 2.5f, 8.0f)
                }
            }
        }
    }

    // ---------------------------------------------------------------- stamp

    object Stamp {
        private class Patch(val mode: Int, val slot: Int, val ch: Int, val x: Int, val y: Int, val w: Int, val h: Int, val data: ByteArray)

        private val patches: List<Patch> by lazy {
            val gz = Base64.getDecoder().decode(CamStampData.CHUNKS.joinToString(""))
            val raw = GZIPInputStream(ByteArrayInputStream(gz)).readBytes()
            var p = 0
            fun u8(): Int = raw[p++].toInt() and 255
            fun u16(): Int = (u8() shl 8) or u8()
            val n = u16()
            val out = ArrayList<Patch>(n)
            repeat(n) {
                val mode = u8()
                val slot = u8()
                val ch = u8()
                val x = u16()
                val y = u8()
                val w = u8()
                val h = u8()
                val d = raw.copyOfRange(p, p + w * h)
                p += w * h
                out.add(Patch(mode, slot, ch, x, y, w, h, d))
            }
            out
        }

        private var cacheKey = ""
        private var cache: FloatArray? = null

        /**
         * The glyph mask of the stamp, STAMP_ROWS rows from STAMP_ROW0, values 0..1.
         * [mode] 0 = date (day month year), 1 = time (hh:mm:ss), anything else = none (returns null).
         */
        @Synchronized
        fun mask(mode: Int, year: Int, month: Int, day: Int, hour: Int, minute: Int, second: Int): FloatArray? {
            if (mode != 0 && mode != 1) return null
            // what to draw: slot -> char
            val chars = ArrayList<Pair<Int, Char>>()
            if (mode == 1) {
                val s = String.format("%02d:%02d:%02d", hour, minute, second)
                for (i in s.indices) chars.add(Pair(i, s[i]))
            } else {
                val d = day.toString().padStart(2, ' ')
                val m = month.toString().padStart(2, ' ')
                val y = year.toString().padStart(4, '0').takeLast(4)
                for (i in 0..1) if (d[i] != ' ') chars.add(Pair(i, d[i]))
                for (i in 0..1) if (m[i] != ' ') chars.add(Pair(2 + i, m[i]))
                for (i in 0..3) chars.add(Pair(4 + i, y[i]))
            }
            val key = "$mode:" + chars.joinToString("") { "${it.first}${it.second}" }
            val c = cache
            if (c != null && key == cacheKey) return c
            val out = FloatArray(STAMP_ROWS * W)
            for ((slot, ch) in chars) {
                val pt = patches.firstOrNull { it.mode == mode && it.slot == slot && it.ch == ch.code } ?: continue
                for (yy in 0 until pt.h) {
                    for (xx in 0 until pt.w) {
                        val v = (pt.data[yy * pt.w + xx].toInt() and 255) / 255f
                        val o = (pt.y + yy) * W + pt.x + xx
                        if (v > out[o]) out[o] = v
                    }
                }
            }
            cache = out
            cacheKey = key
            return out
        }
    }

    // ---------------------------------------------------------------- the effect

    /**
     * [src]: 720 x 576 ARGB pixels. [stamp]: the glyph mask from [Stamp.mask] or null for none.
     * Returns 720 x 576 ARGB pixels, still before the capture JPEG round trip.
     * [det] turns every random element off (used for testing against the reference implementation).
     */
    fun process(src: IntArray, stamp: FloatArray?, rng: FastRng, par: Boolean, det: Boolean = false): IntArray {
        require(src.size == N) { "frame must be ${W}x$H" }
        synchronized(lock) { return processLocked(src, stamp, rng, par, det) }
    }

    private fun processLocked(src: IntArray, stamp: FloatArray?, rng: FastRng, par: Boolean, det: Boolean): IntArray {
        val pool = sharedPool
        val fl = if (det) null else fields()

        // ---- light sources: glow and vertical CCD streaks, before the tape range is squeezed
        var r = pool.get()
        var g = pool.get()
        var b = pool.get()
        val hi = pool.get()
        val rowMax = FloatArray(H)
        forRows(H, par) { row ->
            var m = 0f
            for (k in row * W until (row + 1) * W) {
                val c = src[k]
                val rr = ((c shr 16) and 255) / 255f
                val gg = ((c shr 8) and 255) / 255f
                val bb = (c and 255) / 255f
                r[k] = rr
                g[k] = gg
                b[k] = bb
                val v = clamp01((0.299f * rr + 0.587f * gg + 0.114f * bb - 0.80f) / 0.15f)
                hi[k] = v
                if (v > m) m = v
            }
            rowMax[row] = m
        }
        var mx = 0f
        for (v in rowMax) if (v > mx) mx = v
        if (mx > 0.3f) {
            val h2 = pool.get()
            for (k in 0 until N) h2[k] = hi[k] * hi[k]
            val core = blurH(h2, W, H, 6f, par, pool)
            for (k in 0 until N) {
                val c2 = core[k] * core[k]
                core[k] = c2 * c2
            }
            val s1 = blurV(core, W, H, 40f, par, pool)
            val s2 = blurV(core, W, H, 110f, par, pool)
            val t1 = blurH(h2, W, H, 10f, par, pool)
            val bl1 = blurV(t1, W, H, 10f, par, pool)
            val t2 = blurH(h2, W, H, 30f, par, pool)
            val bl2 = blurV(t2, W, H, 30f, par, pool)
            for (k in 0 until N) {
                val sm = min(0.8f, max(0f, s1[k] * 2.6f + s2[k] * 1.3f))
                val bm = bl1[k] * 0.16f + bl2[k] * 0.14f
                r[k] += sm + bm
                g[k] += sm * 0.96f + bm * 0.90f
                b[k] += sm * 0.88f + bm * 0.75f
            }
            for (a in arrayOf(h2, core, s1, s2, t1, bl1, t2, bl2)) pool.put(a)
        }
        pool.put(hi)

        // ---- luma / colour, tape range: blacks near 30/255, brightest parts near 150/255
        var y = pool.get()
        var cb = pool.get()
        var cr = pool.get()
        val twoPiOver = 2f * PI.toFloat() / 3.05f
        forRows(H, par) { row ->
            val dy = (row - H / 2f) / (H / 2f)
            val base = row * W
            for (x in 0 until W) {
                val k = base + x
                val rr = r[k]
                val gg = g[k]
                val bb = b[k]
                val yy = 0.299f * rr + 0.587f * gg + 0.114f * bb
                val cbv = (bb - yy) * 0.565f
                val crv = (rr - yy) * 0.713f
                var t = clamp01(yy)
                t = t * 0.62f + (t * t * (3f - 2f * t)) * 0.38f
                t = 0.112f + 0.50f * t
                val lim = 1f / (1f + 1.2f * sqrt(cbv * cbv + crv * crv))
                val dx = (x - W / 2f) / (W / 2f)
                t *= 1f - 0.09f * (dx * dx + dy * dy) / 2f // faint lens vignette
                y[k] = t
                cb[k] = cbv * lim * 0.88f
                cr[k] = crv * lim * 0.88f
            }
        }
        pool.put(r)
        pool.put(g)
        pool.put(b)

        // ---- the digitiser's frame edge goes in before the filters, so the picture overshoots next to it
        for (row in 0 until H) {
            val base = row * W
            for (x in 0 until 13) {
                y[base + x] = 0.075f
                cb[base + x] = 0f
                cr[base + x] = 0f
            }
            for (x in 713 until W) {
                y[base + x] = 0.05f
                cb[base + x] = 0f
                cr[base + x] = 0f
            }
            if (row >= 573) {
                for (x in 0 until W) {
                    y[base + x] = 0.01f
                    cb[base + x] = 0f
                    cr[base + x] = 0f
                }
            }
        }

        // ---- the stamp is burnt into the picture before it goes on tape, so it takes every later step
        if (stamp != null) {
            val bh = BAND1 - BAND0
            val bn = bh * W
            val fill = FloatArray(bn)
            val tmp = FloatArray(W)
            for (rr in 0 until STAMP_ROWS) {
                val dst = (STAMP_ROW0 + rr - BAND0) * W
                System.arraycopy(stamp, rr * W, fill, dst, W)
                val s = if (det) 0f else rng.nextGauss() * 0.35f
                if (s != 0f) {
                    System.arraycopy(fill, dst, tmp, 0, W)
                    for (x in 0 until W) {
                        var p = x - s
                        if (p < 0f) p = 0f else if (p > W - 1f) p = W - 1f
                        val i = p.toInt()
                        val f = p - i
                        val j = if (i + 1 < W) i + 1 else W - 1
                        fill[dst + x] = clamp01(tmp[i] * (1f - f) + tmp[j] * f)
                    }
                }
            }
            val bp = Pool(bn)
            val ol = blurV(blurH(fill, W, bh, 1.2f, false, bp), W, bh, 1.2f, false, bp)
            for (rr in 0 until bh) {
                val base = (BAND0 + rr) * W
                val lb = rr * W
                for (x in 0 until W) {
                    val k = base + x
                    val o = clamp01(ol[lb + x] * 3.0f)
                    val f = fill[lb + x]
                    if (o == 0f && f == 0f) continue
                    var yv = y[k] * (1f - o * 0.6f) + 0.03f * o * 0.6f
                    var cbv = cb[k] * (1f - o * 0.6f)
                    var crv = cr[k] * (1f - o * 0.6f)
                    yv = yv * (1f - f) + STAMP_Y * f
                    cbv = cbv * (1f - f) + (-0.01f) * f
                    crv = crv * (1f - f) + 0.004f * f
                    y[k] = yv
                    cb[k] = cbv
                    cr[k] = crv
                }
            }
        }

        // ---- lost resolution
        run {
            val t = blurH(y, W, H, 0.85f, par, pool)
            val u = blurV(t, W, H, 0.9f, par, pool)
            pool.put(t)
            pool.put(y)
            y = u
        }

        // ---- camera edge enhancement: halos, punchy local contrast, a faint echo to the right
        val hp = pool.get()
        run {
            val lo = blurH(y, W, H, 1.9f, par, pool)
            val lov = blurV(y, W, H, 1.2f, par, pool)
            forRows(H, par) { row ->
                for (k in row * W until (row + 1) * W) {
                    val yk = y[k]
                    val h = yk - lo[k]
                    hp[k] = h
                    y[k] = yk + h * 1.15f + (yk - lov[k]) * 0.16f
                }
            }
            pool.put(lo)
            pool.put(lov)
            val t = blurH(y, W, H, 14f, par, pool)
            val big = blurV(t, W, H, 14f, par, pool)
            pool.put(t)
            forRows(H, par) { row ->
                val base = row * W
                for (x in 0 until W) {
                    val xs = if (x >= 9) x - 9 else x - 9 + W
                    y[base + x] += 0.30f * (y[base + x] - big[base + x]) + 0.05f * hp[base + xs]
                }
            }
            pool.put(big)
            pool.put(hp)
        }

        // ---- colour: very blurry, late, and it leaks into fine detail (cross colour)
        fun smearChroma(c: FloatArray): FloatArray {
            val t = blurH(c, W, H, 6.0f, par, pool)
            val u = blurV(t, W, H, 2.4f, par, pool)
            pool.put(t)
            pool.put(c)
            // shift right by 2.5 px (wrapping, like the reference)
            forRows(H, par) { yy ->
                val row = FloatArray(W)
                val base = yy * W
                System.arraycopy(u, base, row, 0, W)
                for (x in 0 until W) {
                    val a = row[(x - 2 + W) % W]
                    val bq = row[(x - 3 + W) % W]
                    u[base + x] = a * 0.5f + bq * 0.5f
                }
            }
            return u
        }
        cb = smearChroma(cb)
        cr = smearChroma(cr)

        // phase of the colour subcarrier: x / 3.05 cycles, plus a quarter turn per line
        val cosT = Array(4) { q -> FloatArray(W) { x -> cos(twoPiOver * x + q * (PI.toFloat() / 2f)) } }
        val sinT = Array(4) { q -> FloatArray(W) { x -> sin(twoPiOver * x + q * (PI.toFloat() / 2f)) } }
        run {
            val lo2 = blurH(y, W, H, 2.0f, par, pool)
            forRows(H, par) { row ->
                val ct = cosT[row and 3]
                val st = sinT[row and 3]
                val base = row * W
                for (x in 0 until W) {
                    val k = base + x
                    val h2 = y[k] - lo2[k]
                    cb[k] += XC * h2 * ct[x]
                    cr[k] += XC * h2 * st[x]
                }
            }
            pool.put(lo2)
        }

        // ---- tape grain
        val dark = pool.get()
        forRows(H, par) { row ->
            for (k in row * W until (row + 1) * W) {
                val t = clamp01(1f - (y[k] - 0.1f) * 2.4f)
                dark[k] = if (t <= 0f) 0f else t.pow(1.4f)
            }
        }
        val rowg = if (det) FloatArray(H) else gauss1d(FloatArray(H) { rng.nextGauss() }, 0.6f)
        var oNy = 0
        var oBn = 0
        var oC1 = 0
        var oC2 = 0
        var oSh = 0
        var fNy: FloatArray? = null
        var fBn: FloatArray? = null
        var fC1: FloatArray? = null
        var fC2: FloatArray? = null
        var fSh: FloatArray? = null
        if (fl != null) {
            fNy = fl[F_NY][rng.nextInt(VARIANTS)]
            fBn = fl[F_BN][rng.nextInt(VARIANTS)]
            fC1 = fl[F_C1][rng.nextInt(VARIANTS)]
            fC2 = fl[F_C2][rng.nextInt(VARIANTS)]
            fSh = fl[F_SH][rng.nextInt(VARIANTS)]
            oNy = rng.nextInt(N)
            oBn = rng.nextInt(N)
            oC1 = rng.nextInt(N)
            oC2 = rng.nextInt(N)
            oSh = rng.nextInt(N)
        }
        forRows(H, par) { row ->
            val ct = cosT[row and 3]
            val st = sinT[row and 3]
            val base = row * W
            val rg = rowg[row] * ROWG
            for (x in 0 until W) {
                val k = base + x
                val d = dark[k]
                val cbv = cb[k]
                val crv = cr[k]
                var yv = y[k]
                // cross luminance: saturated colour leaks into luma on the same subcarrier
                yv += XL * (cbv * ct[x] + crv * st[x]) + rg
                if (fl != null) {
                    var q = k + oNy
                    if (q >= N) q -= N
                    yv += fNy!![q] * (NY_A + NY_AD * d)
                    q = k + oBn
                    if (q >= N) q -= N
                    yv += fBn!![q] * (BN_A + BN_S * sqrt(cbv * cbv + crv * crv))
                    q = k + oC1
                    if (q >= N) q -= N
                    cb[k] = cbv + fC1!![q] * (0.0045f + 0.0042f * d)
                    q = k + oC2
                    if (q >= N) q -= N
                    cr[k] = crv + fC2!![q] * (0.0040f + 0.0035f * d)
                }
                y[k] = yv
            }
        }

        // ---- back to RGB, with brown shadows
        r = pool.get()
        g = pool.get()
        b = pool.get()
        forRows(H, par) { row ->
            for (k in row * W until (row + 1) * W) {
                val yc = clamp01(y[k])
                val rr = yc + 1.403f * cr[k]
                val bb = yc + 1.773f * cb[k]
                val gg = (yc - 0.299f * rr - 0.114f * bb) / 0.587f
                val d = dark[k]
                r[k] = clamp01(rr + d * 0.030f)
                g[k] = clamp01(gg + d * 0.012f)
                b[k] = clamp01(bb - d * 0.010f)
            }
        }
        pool.put(y)
        pool.put(cb)
        pool.put(cr)

        // ---- line jitter
        if (!det) {
            val wob0 = FloatArray(H / 6 + 2) { rng.nextGauss() }
            val wob = gauss1d(FloatArray(H) { wob0[it / 6] }, 2.0f)
            val chans = arrayOf(r, g, b)
            forRows(H, par) { yy ->
                val s = wob[yy] * 0.75f
                val tmp = FloatArray(W)
                for (c in chans) shiftRow(c, yy, s, tmp)
            }
            // sharp grain goes on after the line jitter, so it keeps its full bandwidth
            val fs = fSh!!
            forRows(H, par) { row ->
                val base = row * W
                for (x in 0 until W) {
                    val k = base + x
                    var q = k + oSh
                    if (q >= N) q -= N
                    val v = fs[q] * (SH_A + SH_AD * dark[k])
                    r[k] = clamp01(r[k] + v)
                    g[k] = clamp01(g[k] + v)
                    b[k] = clamp01(b[k] + v)
                }
            }
        }
        pool.put(dark)

        // ---- head-switching line at the very bottom: the last ~9 lines are pulled sideways, more and more
        val dd = if (det) -4.5f else -(4.5f + 4.5f * rng.nextFloat())
        val r0 = if (det) 562 else 562 + rng.nextInt(4)
        run {
            val tmp = FloatArray(W)
            val chans = arrayOf(r, g, b)
            for (row in r0..572) {
                val t = (row - r0) / (572f - r0)
                val s = dd * t.pow(1.6f) + (if (det) 0f else rng.nextGauss() * 0.5f)
                for (c in chans) shiftRow(c, row, s, tmp)
            }
        }

        // ---- the digitiser's own frame edge: dead straight, same on every frame
        val pic12 = FloatArray(H * 3)
        val pic712 = FloatArray(H * 3)
        val pic572 = FloatArray(W * 3)
        for (row in 0 until H) {
            val k12 = row * W + 12
            val k712 = row * W + 712
            pic12[row * 3] = r[k12]; pic12[row * 3 + 1] = g[k12]; pic12[row * 3 + 2] = b[k12]
            pic712[row * 3] = r[k712]; pic712[row * 3 + 1] = g[k712]; pic712[row * 3 + 2] = b[k712]
        }
        for (x in 0 until W) {
            val k = 572 * W + x
            pic572[x * 3] = r[k]; pic572[x * 3 + 1] = g[k]; pic572[x * 3 + 2] = b[k]
        }
        for (row in 0 until H) {
            val base = row * W
            val curl = row >= r0 + 2 // rows where the picture has been pulled over the border
            for (x in 0 until 12) {
                if (x < 4 || !curl) {
                    val v = LEFT[x] / 255f
                    r[base + x] = v; g[base + x] = v; b[base + x] = v
                }
            }
            if (!curl) {
                val e = 22f / 255f * 0.45f
                r[base + 12] = pic12[row * 3] * 0.55f + e
                g[base + 12] = pic12[row * 3 + 1] * 0.55f + e
                b[base + 12] = pic12[row * 3 + 2] * 0.55f + e
            }
            for (i in RIGHT_X.indices) {
                val v = RIGHT_V[i] / 255f
                r[base + RIGHT_X[i]] = v; g[base + RIGHT_X[i]] = v; b[base + RIGHT_X[i]] = v
            }
            val e2 = 30f / 255f * 0.5f
            r[base + 712] = pic712[row * 3] * 0.5f + e2
            g[base + 712] = pic712[row * 3 + 1] * 0.5f + e2
            b[base + 712] = pic712[row * 3 + 2] * 0.5f + e2
        }
        for (x in 0 until W) {
            val k = 572 * W + x
            r[k] = pic572[x * 3] * 0.5f + 0.05f
            g[k] = pic572[x * 3 + 1] * 0.5f + 0.05f
            b[k] = pic572[x * 3 + 2] * 0.5f + 0.05f
        }
        for (i in 0 until 3) {
            val v = BOTTOM_V[i] / 255f
            val base = (573 + i) * W
            for (x in 0 until W) {
                r[base + x] = v; g[base + x] = v; b[base + x] = v
            }
        }

        val out = IntArray(N)
        forRows(H, par) { row ->
            for (k in row * W until (row + 1) * W) {
                val ri = (clamp01(r[k]) * 255f).toInt()
                val gi = (clamp01(g[k]) * 255f).toInt()
                val bi = (clamp01(b[k]) * 255f).toInt()
                out[k] = (255 shl 24) or (ri shl 16) or (gi shl 8) or bi
            }
        }
        pool.put(r)
        pool.put(g)
        pool.put(b)
        return out
    }
}

/** Bitmap handling for the camcorder look, on top of the pure [CamcorderCore]. */
object CamcorderFx {

    const val W = CamcorderCore.W
    const val H = CamcorderCore.H

    /** Stamp modes. */
    const val STAMP_DATE = 0
    const val STAMP_TIME = 1
    const val STAMP_NONE = 2

    /** Makes the grain fields and decodes the stamp glyphs. Takes a moment, so call it off the UI thread. */
    fun warmUp() {
        CamcorderCore.warmUp()
        val c = Calendar.getInstance()
        CamcorderCore.Stamp.mask(
            STAMP_DATE, c.get(Calendar.YEAR), c.get(Calendar.MONTH) + 1, c.get(Calendar.DAY_OF_MONTH),
            c.get(Calendar.HOUR_OF_DAY), c.get(Calendar.MINUTE), c.get(Calendar.SECOND)
        )
    }

    /**
     * Rotates by [rotation] degrees, optionally mirrors, centre-crops to a landscape 5:4 frame (like a camcorder,
     * whichever way the phone is held) and scales to exactly 720 x 576.
     */
    fun fit(src: Bitmap, rotation: Int, mirror: Boolean): Bitmap {
        var s = src
        val rotated = rotation % 180 != 0
        while ((if (rotated) s.height else s.width) >= W * 2) {
            s = Bitmap.createScaledBitmap(s, s.width / 2, s.height / 2, true)
        }
        val rw = if (rotated) s.height else s.width
        val rh = if (rotated) s.width else s.height
        val a = W.toFloat() / H
        var cropW = rw.toFloat()
        var cropH = rh.toFloat()
        if (cropW / cropH > a) cropW = cropH * a else cropH = cropW / a
        val m = Matrix()
        m.postRotate(rotation.toFloat(), s.width / 2f, s.height / 2f)
        m.postTranslate((rw - s.width) / 2f, (rh - s.height) / 2f)
        if (mirror) m.postScale(-1f, 1f, rw / 2f, rh / 2f)
        m.postTranslate(-(rw - cropW) / 2f, -(rh - cropH) / 2f)
        m.postScale(W / cropW, H / cropH)
        val out = Bitmap.createBitmap(W, H, Bitmap.Config.ARGB_8888)
        Canvas(out).drawBitmap(s, m, Paint(Paint.FILTER_BITMAP_FLAG))
        return out
    }

    /** [src] must be 720 x 576 (see [fit]). [stampMode] is one of the STAMP_ constants. */
    fun apply(src: Bitmap, stampMode: Int, par: Boolean): Bitmap {
        val px = IntArray(CamcorderCore.N)
        src.getPixels(px, 0, W, 0, 0, W, H)
        val c = Calendar.getInstance()
        val stamp = CamcorderCore.Stamp.mask(
            stampMode, c.get(Calendar.YEAR), c.get(Calendar.MONTH) + 1, c.get(Calendar.DAY_OF_MONTH),
            c.get(Calendar.HOUR_OF_DAY), c.get(Calendar.MINUTE), c.get(Calendar.SECOND)
        )
        val out = CamcorderCore.process(px, stamp, FastRng(System.nanoTime()), par)
        val bmp = Bitmap.createBitmap(W, H, Bitmap.Config.ARGB_8888)
        bmp.setPixels(out, 0, W, 0, 0, W, H)
        return captureJpeg(bmp)
    }

    /** The capture card's compression: JPEG quality 87, 4:2:0, the same as the reference frames. */
    private fun captureJpeg(bmp: Bitmap): Bitmap {
        val bos = ByteArrayOutputStream()
        bmp.compress(Bitmap.CompressFormat.JPEG, 87, bos)
        val bytes = bos.toByteArray()
        val dec = BitmapFactory.decodeByteArray(bytes, 0, bytes.size) ?: return bmp
        bmp.recycle()
        return dec
    }
}

/** Pre-rendered glyphs of the camera's date/time stamp (gzip + base64, split because of the JVM constant size limit). */
internal object CamStampData {
    val CHUNKS: Array<String> = arrayOf(
        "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"
    )
}
