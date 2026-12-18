package com.example.vhscam

import android.graphics.Bitmap
import android.graphics.BitmapFactory
import android.graphics.Canvas
import android.graphics.Matrix
import android.graphics.Paint
import java.io.ByteArrayOutputStream
import java.util.Calendar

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
