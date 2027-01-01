import Images.Gif.Browser.Page
import Images.GifTest
import Compression.Bytes

/-!
# What browsers make of small GIF files

Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 were shown each of these files on Jan 1 2027, in an element and with `ImageDecoder`, and what stands here is what they gave. Where they do otherwise than GIF89a there is a case
in `tests/profiles/gif/`, which the suite `images/gif` asks every profile about.
-/

namespace Images.GifBrowserTest

open Images.Gif
open Images.Browser (Profile)

/-- What a browser gave: the picture in an element, or nothing for a file that it refuses, and of each frame its milliseconds and its pixels, with how often all are played, and nothing where `ImageDecoder` failed. Each pixel is red, green,
blue and alpha. -/
structure Seen where
  still : String
  frames? : Option (List (Nat × String) × Option Nat) := none
deriving BEq

/-- Every file with its bytes, and what Chromium, Firefox and WebKit gave. -/
def files : List (String × String × Seen × Seen × Seen) := [
  ("background", "47494638396102000100810200ff000000ff000000ffffff002c00000000010001000002024401003b",
    ⟨"ff0000ff00000000", some ([(0, "ff0000ff00000000")], none)⟩,
    ⟨"ff0000ff00000000", some ([(100, "ff0000ff00000000")], none)⟩,
    ⟨"ff0000ff00000000", some ([(100, "ff0000ff00000000")], none)⟩),
  ("taken away", "47494638396102000100810200ff000000ff000000ffffff002c0000000002000100000202440a0021f904080a0000002c01000000010001000002025c010021f904000a0000002c00000000010001000002024c01003b",
    ⟨"ff0000ff00ff00ff", some ([(0, "ff0000ff00ff00ff"), (100, "ff0000ffffff00ff"), (100, "00ff00ff00000000")], some 1)⟩,
    ⟨"ff0000ff00ff00ff", some ([(100, "ff0000ff00ff00ff"), (100, "ff0000ffffff00ff"), (100, "00ff00ff00000000")], some 1)⟩,
    ⟨"ff0000ff00ff00ff", some ([(100, "ff0000ff00ff00ff"), (100, "ff0000ffffff00ff"), (100, "00ff00ff00000000")], some 1)⟩),
  ("disposal 5", "47494638396102000100810000ff000000ff000000ffffff002c0000000002000100000202440a0021f904080a0000002c0000000002000100000202940a0021f904140a0000002c00000000010001000002025c01002c00000000010001000002024c01003b",
    ⟨"ff0000ff00ff00ff", some ([(0, "ff0000ff00ff00ff"), (100, "0000ffff0000ffff"), (100, "ffff00ff00000000"), (0, "00ff00ff00000000")], some 1)⟩,
    ⟨"ff0000ff00ff00ff", some ([(100, "ff0000ff00ff00ff"), (100, "0000ffff0000ffff"), (100, "ffff00ff00000000"), (100, "00ff00ff00000000")], some 1)⟩,
    ⟨"ff0000ff00ff00ff", some ([(100, "ff0000ff00ff00ff"), (100, "0000ffff0000ffff"), (100, "ffff00ff00000000"), (100, "00ff00ff00000000")], some 1)⟩),
  ("disposal 5 behind 2 in webkit", "47494638396102000100810000ff000000ff000000ffffff002c0000000002000100000202440a0021f904080a00000021f904140a0000002c0000000002000100000202940a002c00000000010001000002025c01003b",
    ⟨"ff0000ff00ff00ff", some ([(0, "ff0000ff00ff00ff"), (100, "0000ffff0000ffff"), (0, "ffff00ff0000ffff")], some 1)⟩,
    ⟨"ff0000ff00ff00ff", some ([(100, "ff0000ff00ff00ff"), (100, "0000ffff0000ffff"), (100, "ffff00ff0000ffff")], some 1)⟩,
    ⟨"ff0000ff00ff00ff", some ([(100, "ff0000ff00ff00ff"), (100, "0000ffff0000ffff"), (100, "ffff00ff00000000")], some 1)⟩),
  ("disposal 6", "47494638396102000100810000ff000000ff000000ffffff002c0000000002000100000202440a0021f904180a0000002c01000000010001000002025401002c00000000010001000002025c01003b",
    ⟨"ff0000ff00ff00ff", some ([(0, "ff0000ff00ff00ff"), (100, "ff0000ff0000ffff"), (0, "ffff00ff0000ffff")], some 1)⟩,
    ⟨"ff0000ff00ff00ff", some ([(100, "ff0000ff00ff00ff"), (100, "ff0000ff0000ffff"), (100, "ffff00ff0000ffff")], some 1)⟩,
    ⟨"ff0000ff00ff00ff", some ([(100, "ff0000ff00ff00ff"), (100, "ff0000ff0000ffff"), (100, "ffff00ff0000ffff")], some 1)⟩),
  ("loops", "47494638396101000100810000ff000000ff000000ffffff0021ff0b4e45545343415045322e30030102000021f904000a0000002c000000000100010000020244010021f904000a0000002c00000000010001000002024c01003b",
    ⟨"ff0000ff", some ([(100, "ff0000ff"), (100, "00ff00ff")], some 3)⟩,
    ⟨"ff0000ff", some ([(100, "ff0000ff"), (100, "00ff00ff")], some 3)⟩,
    ⟨"ff0000ff", some ([(100, "ff0000ff"), (100, "00ff00ff")], some 3)⟩),
  ("animexts", "47494638396101000100810000ff000000ff000000ffffff0021ff0b414e494d45585453312e3003010000002c00000000010001000002024401002c00000000010001000002024c01003b",
    ⟨"ff0000ff", some ([(0, "ff0000ff"), (0, "00ff00ff")], none)⟩,
    ⟨"ff0000ff", some ([(100, "ff0000ff"), (100, "00ff00ff")], none)⟩,
    ⟨"ff0000ff", some ([(100, "ff0000ff"), (100, "00ff00ff")], none)⟩),
  ("byte between blocks", "47494638396101000100810000ff000000ff000000ffffff002c00000000010001000002024c01000021f904000a0000002c00000000010001000002025401003b",
    ⟨"00ff00ff", some ([(0, "00ff00ff")], none)⟩,
    ⟨"00ff00ff", some ([(100, "00ff00ff")], none)⟩,
    ⟨"00ff00ff", some ([(100, "00ff00ff")], none)⟩),
  ("no trailer", "47494638396101000100810000ff000000ff000000ffffff002c00000000010001000002024c0100",
    ⟨"00ff00ff", some ([(0, "00ff00ff")], none)⟩,
    ⟨"00ff00ff", some ([(100, "00ff00ff")], none)⟩,
    ⟨"00ff00ff", none⟩),
  ("extension behind the end of the file", "47494638396101000100810000ff000000ff000000ffffff002c00000000010001000002024c010021fe0901",
    ⟨"00ff00ff", some ([(0, "00ff00ff")], none)⟩,
    ⟨"00ff00ff", some ([(100, "00ff00ff")], none)⟩,
    ⟨"00ff00ff", none⟩),
  ("two controls", "47494638396102000100810000ff000000ff000000ffffff0021f904011400010021f904011e0002002c00000000020001000002028c0a003b",
    ⟨"00ff00ff00000000", some ([(300, "00ff00ff00000000")], none)⟩,
    ⟨"00ff00ff00000000", some ([(300, "00ff00ff00000000")], none)⟩,
    ⟨"00ff00ff00000000", some ([(300, "00ff00ff00000000")], none)⟩),
  ("size behind the pixels", "47494638396101000100810000ff000000ff000000ffffff002c00000000010001000002038c38150021f904000a0000002c00000000010001000002025c01003b",
    ⟨"00ff00ff", some ([(0, "00ff00ff"), (100, "ffff00ff")], some 1)⟩,
    ⟨"00ff00ff", some ([(100, "00ff00ff"), (100, "ffff00ff")], some 1)⟩,
    ⟨"00ff00ff", some ([(100, "00ff00ff"), (100, "ffff00ff")], some 1)⟩),
  ("text takes the control", "47494638396102000100810000ff000000ff000000ffffff002c0000000002000100000202040a0021f904010a00010021010c000000000200010001010203022020002c00000000020001000002028c0a003b",
    ⟨"ff0000ffff0000ff", some ([(0, "ff0000ffff0000ff"), (100, "ff0000ff0000ffff")], some 1)⟩,
    ⟨"ff0000ffff0000ff", some ([(100, "ff0000ffff0000ff"), (100, "ff0000ff0000ffff")], some 1)⟩,
    ⟨"ff0000ffff0000ff", some ([(100, "ff0000ffff0000ff"), (100, "ff0000ff0000ffff")], some 1)⟩),
  ("59 bytes behind the pixels", "47494638396101000100810000ff000000ff000000ffffff002c00000000010001000002024c013b0707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707002c00000000010001000002025401003b",
    ⟨"00ff00ff", some ([(0, "00ff00ff"), (0, "0000ffff")], some 1)⟩,
    ⟨"00ff00ff", none⟩,
    ⟨"00ff00ff", some ([(100, "00ff00ff"), (100, "0000ffff")], some 1)⟩),
  ("58 bytes behind the pixels", "47494638396101000100810000ff000000ff000000ffffff002c00000000010001000002024c013a07070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707002c00000000010001000002025401003b",
    ⟨"00ff00ff", some ([(0, "00ff00ff"), (0, "0000ffff")], some 1)⟩,
    ⟨"00ff00ff", some ([(100, "00ff00ff"), (100, "0000ffff")], some 1)⟩,
    ⟨"00ff00ff", some ([(100, "00ff00ff"), (100, "0000ffff")], some 1)⟩),
  ("control of three bytes", "47494638396102000100810000ff000000ff000000ffffff0021f903010000002c0000000002000100000202440a003b",
    ⟨"refused", none⟩,
    ⟨"refused", none⟩,
    ⟨"0000000000000000", none⟩),
  ("label of the trailer", "47494638396102000100810000ff000000ff000000ffffff002c0000000002000100000202040a0021f904010a000100213b0100002c00000000020001000002028c0a003b",
    ⟨"ff0000ffff0000ff", some ([(0, "ff0000ffff0000ff"), (100, "ff0000ff0000ffff")], some 1)⟩,
    ⟨"ff0000ffff0000ff", some ([(100, "ff0000ffff0000ff"), (100, "ff0000ff0000ffff")], some 1)⟩,
    ⟨"ff0000ffff0000ff", some ([(100, "ff0000ffff0000ff"), (100, "ff0000ff0000ffff")], some 1)⟩),
  ("app extension of ten bytes", "47494638396101000100810000ff000000ff000000ffffff0021ff0a4e45545343415045322e03010200002c00000000010001000002024401002c00000000010001000002024c01003b",
    ⟨"ff0000ff", some ([(0, "ff0000ff"), (0, "00ff00ff")], some 1)⟩,
    ⟨"ff0000ff", some ([(100, "ff0000ff"), (100, "00ff00ff")], some 1)⟩,
    ⟨"ff0000ff", some ([(100, "ff0000ff"), (100, "00ff00ff")], some 1)⟩),
  ("end in the second image", "47494638396102000200810000ff000000ff000000ffffff002c000000000200020000020344a815002c00000000020002000002039c9802002c00000000010001000002024401003b",
    ⟨"ff0000ff00ff00ff0000ffffffff00ff", none⟩,
    ⟨"ff0000ff00ff00ff0000ffffffff00ff", none⟩,
    ⟨"ff0000ff00ff00ff0000ffffffff00ff", none⟩),
  ("loops 65535", "47494638396101000100810000ff000000ff000000ffffff0021ff0b4e45545343415045322e300301ffff002c00000000010001000002024401002c00000000010001000002024c01003b",
    ⟨"ff0000ff", some ([(0, "ff0000ff"), (0, "00ff00ff")], some 65536)⟩,
    ⟨"ff0000ff", some ([(100, "ff0000ff"), (100, "00ff00ff")], some 65536)⟩,
    ⟨"ff0000ff", some ([(100, "ff0000ff"), (100, "00ff00ff")], some 65536)⟩)]

/-- A picture as hex digits: red, green, blue and alpha of each pixel. -/
def hexOf (p : Images.Bmp.Picture) : String :=
  let digit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)
  let byte (b : UInt8) : String := .ofList [digit (b.toNat / 16), digit (b.toNat % 16)]
  p.pixels.foldl (init := "") fun out (c : UInt32) => out ++ byte (c >>> 16).toUInt8 ++ byte (c >>> 8).toUInt8 ++ byte c.toUInt8 ++ byte (c >>> 24).toUInt8

/-- What a browser gives of a file by its profile, in the same form. How often a single frame is played can't be seen. -/
def given (profile : Profile) (data : ByteArray) : Seen := match Browser.film? profile data with
  | none => ⟨"refused", none⟩
  | some film => ⟨hexOf film.still, some (film.frames.map (fun one => (one.milliseconds, (one.picture?.map hexOf).getD "nothing")), if film.frames.length < 2 then none else film.plays)⟩

/-- spec 066 FR2, FR9, FR12, FR15: each browser shows these files as it did: nothing where no image is, what the methods of disposal leave, delays, how often a file is played by each of the two extensions, what stands between blocks and behind
pixels, and where a file ends without a trailer. -/
def small_files_are_shown_as_by_each_browser : Bool := files.all fun (_, text, chromium, firefox, webkit) => match Compression.hex? text with
  | none => false
  | some data => [(Profile.chromium, chromium), (.firefox, firefox), (.webkit, webkit)].all fun (profile, seen) =>
    let own := given profile data
    own.still == seen.still && (seen.frames?.isNone || own == seen)
#guard small_files_are_shown_as_by_each_browser

/-- spec 066 FR9, FR15: a file with only a header, one that is cut in its first image, one without any image, and the smallest one that WebKit looks at. A size that nobody has room for is refused, or is the size of a picture without pixels. -/
def files_without_an_image_are_refused_or_empty : Bool :=
  let head := "GIF89a".toUTF8 ++ ⟨#[2, 0, 1, 0, 0, 0, 0]⟩
  let size (width height : Nat) : ByteArray := ⟨#[width.toUInt8, (width / 256).toUInt8, height.toUInt8, (height / 256).toUInt8]⟩
  let huge := "GIF89a".toUTF8 ++ size 65535 65535 ++ ⟨#[0, 0, 0, 0x2c, 0, 0, 0, 0]⟩ ++ size 65535 65535 ++ ⟨#[0, 2, 1, 0x2c, 0, 0x3b]⟩
  let still (profile : Profile) (data : ByteArray) : Option (Nat × Nat × Nat × Nat) := (Browser.film? profile data).map fun film => (film.still.width, film.still.height, film.still.pixels.size, film.frames.length)
  let all (data : ByteArray) : List (Option (Nat × Nat × Nat × Nat)) := [still .chromium data, still .firefox data, still .webkit data]
  all head = [none, none, none] && all (head.push 0x3b) = [some (2, 1, 2, 0), none, some (2, 1, 2, 0)] && all (head ++ ⟨#[0, 0]⟩) = [some (2, 1, 2, 0), none, some (2, 1, 2, 0)] &&
    all (head ++ ⟨#[0x2c, 0, 0, 0, 0, 2, 0, 1, 0, 0]⟩) = [some (2, 1, 2, 1), some (2, 1, 2, 1), some (2, 1, 2, 1)] && all huge = [none, some (65535, 65535, 0, 0), none]
#guard files_without_an_image_are_refused_or_empty

end Images.GifBrowserTest
