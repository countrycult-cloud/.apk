package com.example.vhscam

import java.io.ByteArrayInputStream
import java.util.Base64
import java.util.stream.IntStream
import java.util.zip.GZIPInputStream
import kotlin.math.PI
import kotlin.math.cos
import kotlin.math.exp
import kotlin.math.floor
import kotlin.math.max
import kotlin.math.min
import kotlin.math.pow
import kotlin.math.sin
import kotlin.math.sqrt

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
