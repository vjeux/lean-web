import JpegXl.Gain
import JpegXl.JpegTest

/-!
# Tests of gain maps, previews and levels (ISO/IEC 18181-2, 9.11; 18181-1, A.1 and annex M)

A codestream is put together here bit by bit. Its frames are of one color each, whose section is that of a file of the standard's suite.
-/

namespace JpegXl.GainTest

open HeaderTest (bytes)

/-- Bits, the first one first, from numbers with their widths. -/
def bits (all : List (Nat × Nat)) : List Nat := all.flatMap fun (n, count) => (List.range count).map fun i => n / 2 ^ i % 2

/-- As many bytes as the bits need. -/
def packed (all : List Nat) : ByteArray := ⟨((List.range ((all.length + 7) / 8)).map fun i => ((List.range 8).foldl (init := 0) fun n k => n + all.getD (8 * i + k) 0 <<< k).toUInt8).toArray⟩

/-- A section whose samples are all 128, for a picture of any size with three channels. -/
def gray : ByteArray := bytes "4b382948022018"

def u32 (n : Nat) : ByteArray := ⟨#[(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]⟩
def box (type : String) (content : ByteArray) : ByteArray := u32 (8 + content.size) ++ type.toUTF8 ++ content

/-- A frame of modular samples: its header, how long its section is, and the section. `extra` is how many other channels the image has, and `time?` how many ticks the frame stays and its time code. -/
def frame (extra : Nat := 0) (time? : Option (Nat × Nat) := none) (isLast : Bool := true) : ByteArray :=
  let each : List (Nat × Nat) := .replicate extra (0, 2)
  let time : List (Nat × Nat) := match time? with | some (ticks, code) => [(3, 2), (ticks, 32), (code, 32)] | none => []
  packed (bits ([(0, 1), (0, 2), (1, 1), (0, 2), (0, 1), (0, 2)] ++ each ++ [(1, 2), (0, 2), (0, 1), (0, 2)] ++ each ++ time ++ (if isLast then [(1, 1)] else [(0, 1), (0, 2)]) ++
    [(0, 2), (0, 1), (0, 1), (0, 2), (0, 2), (0, 2), (0, 1)])) ++ packed (bits [(0, 2), (7, 10)]) ++ gray

/-- The size `8 h × 8 w`, and a header with these bits instead of `extra_fields` and what follows it, 8 bits for each sample, no channel but the colors, and `extra` behind these. -/
def file (h w : Nat) (fields : List (Nat × Nat)) (depth : List (Nat × Nat) := [(0, 1), (0, 2)]) (channels : List (Nat × Nat) := [(0, 2)]) (isNarrow : Nat := 1) : ByteArray :=
  bytes "ff0a" ++ packed (bits ([(1, 1), (h - 1, 5), (0, 3), (w - 1, 5), (0, 1)] ++ fields ++ depth ++ [(isNarrow, 1)] ++ channels ++ [(0, 1), (1, 1)] ++
    (if fields.headD (0, 1) = (1, 1) then [(1, 1)] else []) ++ [(0, 2), (1, 1)]))

/-- With a preview of 16 × 32 samples. -/
def previewed : ByteArray := file 1 1 [(1, 1), (0, 3), (0, 1), (1, 1), (1, 1), (2, 2), (1, 5), (0, 3), (2, 2), (3, 5), (0, 1)] ++ frame ++ frame

/-- spec 066 FR16: an image can begin with a small one that is a frame by itself (A.1), and the others follow it. -/
def previews_come_first : Bool := match decode previewed with
  | .ok own =>
    let all (one : Shown) (width height : Nat) : Bool := one.planes.size = 3 && one.planes.all fun p => p.width = width && p.height = height && p.samples.size = width * height &&
      p.samples.foldl (init := true) fun ok v => ok && (v - 128 / 255).abs < 1e-12
    own.image.preview? == some { width := 32, height := 16 } && own.preview?.any (all · 32 16) && own.frames.size = 1 && all (own.frames.getD 0 default) 8 8
  | .error _ => false

#guard previews_come_first

/-- spec 066 FR16: what the headers of an image ask for is inside of the level that is promised, or there is no picture (annex M). -/
def levels_are_kept : Bool :=
  let is (data : ByteArray) (level : Level) : Bool := match decode data { level } with | .ok _ => true | .error e => e != .wrong "M"
  let plain := file 1 1 [(0, 1)] ++ frame
  -- 31 bits for each sample, and a channel of black ink.
  let wide := file 1 1 [(0, 1)] (depth := [(0, 1), (3, 2), (30, 6)]) ++ frame
  let inked := file 1 1 [(0, 1)] (channels := [(1, 2), (0, 1), (2, 2), (2, 4), (0, 1), (0, 2), (0, 2), (0, 2)]) ++ frame
  let long := file 1 1 [(0, 1)] (isNarrow := 0) ++ frame
  [plain, wide, inked, long].map (is · .five) == [true, false, false, false] && [plain, wide, inked, long].map (is · .ten) == [true, true, true, true] &&
    Level.of? 5 == some .five && Level.of? 10 == some .ten && Level.of? 7 == none &&
    -- A file says its level in a box, and is of level 5 without one. What breaks it is shown all the same.
    [(wide, []), (wide, [box "jxll" ⟨#[10]⟩]), (plain, [])].map (fun (stream, before) =>
      (File.read (signature ++ fileType ++ before.foldl (· ++ ·) .empty ++ box "jxlc" stream)).toOption.bind fun own => own.decoded.toOption.map (·.2)) == [some false, some true, some true]

#guard levels_are_kept

/-! ## Gain maps -/

/-- Metadata of ISO 21496-1 with one number for all colors: a headroom of 0 and one of `more`, and a map from `least` to `greatest`, all by halves. -/
def metadata (more least greatest : Nat) (isInBase : Bool := true) : ByteArray :=
  u32 0 ++ (ByteArray.mk #[if isInBase then 64 else 0]) ++ [(0, 1), (more, 2), (least, 2), (greatest, 2), (1, 1), (1, 64), (1, 64)].foldl (init := .empty) fun out (n, d) => out ++ u32 n ++ u32 d

/-- The box, with the bits of the alternate image's colors. -/
def gainBox (numbers : ByteArray) (colors : List (Nat × Nat)) (map : ByteArray) (version : UInt8 := 0) : ByteArray :=
  let c := packed (bits colors)
  box "jhgm" (ByteArray.mk #[version, (numbers.size / 256).toUInt8, numbers.size.toUInt8] ++ numbers ++ ByteArray.mk #[c.size.toUInt8] ++ c ++ u32 0 ++ map)

def plain : ByteArray := file 1 1 [(0, 1)] ++ frame
def boxed (more : ByteArray) : ByteArray := signature ++ fileType ++ box "jxlc" plain ++ more

/-- The first color of the first pixel of the alternate image. -/
def shown (data : ByteArray) (headroom? : Option Rat := none) : Option Float := do
  let (own, _) ← (File.read data >>= fun own => own.alternate {} headroom?).toOption
  return ((← own.frames[0]?).planes.getD 0 default).at_ 0 0

/-- spec 066 FR16: a gray of 128 whose map is 128 / 255 of the way from none to twice as much light, by the formulas of ISO 21496-1 with the curve of sRGB; a display with no headroom
shows the baseline image, and one with half of it a part of the map. -/
def maps_brighten : Bool :=
  let near (a : Option Float) (b : Float) : Bool := a.any fun a => (a - b).abs < 1e-9
  let data := boxed (gainBox (metadata 2 0 2) [] plain)
  near (shown data) 0.5945219052182 && near (shown data (some 0)) (128 / 255) && near (shown data (some (1 / 2))) 0.5467060481020 && near (shown (boxed .empty)) (128 / 255)

#guard maps_brighten

/-- spec 066 FR16: the light for the numbers of a coding, with white as 1, is that of ITU-T H.273 in `Raster`, which computes it with bounds. By Table E.6 sRGB and BT.709 are those of their own texts, whose numbers are rounded, so they are a little off. And
the numbers for that light are those that it came from. -/
def light_is_that_of_the_code_points : Bool :=
  [(13, 13, 5e-6), (1, 1, 1.4e-4), (16, 16, 1e-9), (18, 18, 1e-9), (8, 8, 1e-12), (17, 17, 1e-9)].all fun (transfer, code, most) =>
    let colors : Colors := { transfer, primaries := 11 }
    let shade := colors.shade (if transfer = 18 then 1000 else 10000)
    match Raster.Coding.ofCodes? 12 code 0 with
    | none => false
    | some own => (List.range 17).all fun i =>
      let v : Rat × Rat × Rat := ((i : Rat) / 16, (((5 * i) % 17 : Nat) : Rat) / 16, (((3 * i + 2) % 17 : Nat) : Rat) / 16)
      let numbers := reals v
      let light := shade.light numbers
      let back := shade.coded light
      let near (a b most : Float) : Bool := (a - b).abs ≤ most * max 1 b.abs
      near back.1 numbers.1 1e-6 && near back.2.1 numbers.2.1 1e-6 && near back.2.2 numbers.2.2 1e-6 && match own.light v with
        | some (r, g, b) => near (light.1 * colors.top) (real r.middle.toRat) most && near (light.2.1 * colors.top) (real g.middle.toRat) most && near (light.2.2 * colors.top) (real b.middle.toRat) most
        | none => false

#guard light_is_that_of_the_code_points

/-- spec 066 FR16: an image and its map each say which way up they are, and stand on each other as both are shown: of a map that is a quarter of a turn on, the upper left corner is where the lower left one was. -/
def maps_turn_with_images : Bool :=
  let gray (width height : Nat) (f : Nat → Nat → Float) : Array Plane := .replicate 3 (.make width height f)
  let turned (n : Nat) : Plane := (Plane.make 3 2 fun x y => Float.ofNat (3 * y + x)).turned ({ size := default, orientation := n } : Image).turn
  let same : GainBox := { (default : GainBox) with numbers := { (default : Heif.Gain.Numbers) with alternateHeadroom := 1, channels := (one, one, one) } }
  let out := same.applied { transfer := 8 } { transfer := 8 } (gray 2 1 fun x _ => Float.ofNat x) (gray 4 1 fun _ _ => 0.25)
  (List.range 8).map (fun i => (turned (i + 1)).samples.toList.map (·.toUInt64)) ==
    [[0, 1, 2, 3, 4, 5], [2, 1, 0, 5, 4, 3], [5, 4, 3, 2, 1, 0], [3, 4, 5, 0, 1, 2], [0, 3, 1, 4, 2, 5], [3, 0, 4, 1, 5, 2], [5, 2, 4, 1, 3, 0], [2, 5, 1, 4, 0, 3]] &&
    (out.getD 0 default).samples.toList.map (fun v => (v * 1000000).round.toUInt64) == [250000, 353553, 500000, 500000]
where
  one : Heif.Gain.Channel := { min := 0, max := 1, gamma := 1, baseOffset := 0, alternateOffset := 0 }

#guard maps_turn_with_images

/-- spec 066 FR16: what the box can have wrong: another version, metadata that don't count, fields that aren't all there, colors that name a profile which isn't there, and a map with a map. -/
def wrong_maps_are_told : Bool :=
  let of (b : ByteArray) : Except Stop (Option Nat) := (GainBox.read (b.extract 8 b.size)).map fun own => own.map (·.map.size)
  let good := gainBox (metadata 2 0 2) [] plain
  of good == .ok (some plain.size) && of (gainBox (metadata 2 0 2) [] plain (version := 1)) == .ok none && of (gainBox (metadata 0 0 2) [] plain) == .ok none && of (good.extract 0 20) == .error .short &&
    of (gainBox (metadata 2 0 2) [(0, 1), (1, 1), (0, 2)] plain) == .error (.wrong "9.11") &&
    (match File.read (boxed (gainBox (metadata 2 0 2) [] (boxed good))) >>= fun own => own.alternate with | .error (.wrong "9.11") => true | _ => false)

#guard wrong_maps_are_told

end JpegXl.GainTest
