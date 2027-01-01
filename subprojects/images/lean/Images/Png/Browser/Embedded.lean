/- Ported from the crate `png` 0.18.1 and from libpng 1.6.59 and 1.6.40, and under their licenses, which are in `spec-data/png-crate/0.18.1/LICENSE.md`, `spec-data/libpng/1.6.59/LICENSE.md` and `spec-data/libpng/1.6.40/LICENSE.md`. -/
import Compression.Adler32
import Compression.Crc32
import Compression.Zlib
import Images.Png.Datastream
import Raster.Color.Icc.Profile

/-!
# The ICC profile of a PNG file as browsers take it out (spec 066 FR9, FR15)

A chunk `iCCP` has the name of the profile, of 1 to 79 bytes, a zero, the compression method, and the compressed profile (PNG 3 §11.3.2.3). What becomes of a chunk that isn't like this, and how much of the profile is looked at, is up
to who reads: the crate `png` 0.18.1 of Chromium 159.0.8154.112 (`decoder/stream.rs`) wants a right stream and doesn't look into it, and libpng 1.6.59 of Firefox 162.0.2 and 1.6.40 of WebKit at 89ba57fa (`pngrutil.c`, `png.c`) want the header and the table of tags to be as an image needs them,
but don't mind a wrong sum of the chunk or of the stream.
-/

namespace Images.Png.Browser

open Compression Images.Gen.Png
open Raster (bigEndian)
open Raster.Icc (code)

/-- Where the compressed profile begins: behind a name that has one byte and not more than `most`, a zero, and the method 0. -/
def profileAt? (most : Nat) (data : ByteArray) : Option Nat := do
  let k ← (List.range (most + 1)).find? fun i => data[i]? = some 0
  guard (0 < k && data[k + 1]? = some 0)
  return k + 2

/-- `parse_iccp_raw` of the crate, whose names may have 80 bytes. The profile may have 64 MiB. -/
def crateProfile? (data : ByteArray) : Option ByteArray := do
  let own := Zlib.decode (data.extract (← profileAt? 80 data) data.size) { output := some (2 ^ 26) } .zlib
  match own.ended with
  | .done => some own.output
  | _ => none

namespace Libpng

/-- Whether a chunk `iCCP` is long enough to be looked at: 11 bytes at least stand behind the first 81. -/
def hasProfile (data : ByteArray) : Bool := 92 ≤ data.size

/-- `png_handle_iCCP` with `png_icc_check_length`, `png_icc_check_header` and `png_icc_check_tag_table`: a profile of `most` bytes at most, for an image with colors or for a gray one. -/
def profile? (h : Header) (most : Nat) (data : ByteArray) : Option ByteArray := do
  let stream := data.extract (← profileAt? 79 data) data.size
  -- What comes out before something is wrong counts.
  let head := (Zlib.decode stream { output := some 132 } .zlib).output
  guard (head.size = 132)
  let at_ (i : Nat) : Nat := bigEndian head i 4
  let (length, count) := (at_ 0, at_ 128)
  guard (132 ≤ length && length ≤ most && ((head[8]?.getD 0) ≤ 3 || length % 4 = 0) && 132 + 12 * count ≤ length && at_ 64 < 0xffff && at_ 36 = code "acsp")
  let isGray := h.type = .greyscale || h.type = .greyscaleWithAlpha
  guard (at_ 16 = code (if isGray then "GRAY" else "RGB ") && at_ 12 ≠ code "abst" && at_ 12 ≠ code "link" && (at_ 20 = code "XYZ " || at_ 20 = code "Lab "))
  let own := (Zlib.decode stream { output := some length } .zlib).output
  guard (own.size = length && (List.range count).all fun k => bigEndian own (136 + 12 * k) 4 + bigEndian own (140 + 12 * k) 4 ≤ length)
  return own

/-- `png_sRGB_checks`: the Adler-32, the CRC-32, the length, the field with the MD5 and the rendering intent of seven profiles for sRGB that libpng 1.6.40 knows, four of ICC and three of HP and Microsoft. -/
def known : List (UInt32 × UInt32 × Nat × Nat × Nat) := [
  (0x0a3fd9f6, 0x3b8772b9, 3048, 0x29f83ddeaff255ae7842fae4ca83390d, 0), (0x4909e5e1, 0x427ebb21, 3052, 0xc95bd637e95d8a3b0df38f99c1320389, 1),
  (0xfd2144a1, 0x306fd8ae, 60988, 0xfc66337837e2886bfd72e9838228f1b8, 0), (0x209c35d2, 0xbbef7812, 60960, 0x34562abf994ccd066d2c5721d0d68c5d, 0),
  (0xa054d762, 0x5d5129ce, 3024, 0, 1), (0xf784f3fb, 0x182ea552, 3144, 0, 0), (0x0398f3fc, 0xf29e526d, 3144, 0, 1)]

/-- `png_compare_ICC_profile_with_sRGB` -/
def isSrgb (profile : ByteArray) : Bool :=
  known.any fun (adler, crc, length, md5, intent) => profile.size = length && bigEndian profile 84 16 = md5 && bigEndian profile 64 4 = intent && Adler32.of profile == adler && Crc32.of profile == crc

end Libpng

end Images.Png.Browser
