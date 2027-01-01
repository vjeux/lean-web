import JpegXl.HeaderTest
import JpegXl.Container

/-!
# Tests of modular images, whole files, and what undoes a transform (ISO/IEC 18181-1, annexes H and O)
-/

namespace JpegXl.ModularTest

open HeaderTest (bytes)

/-! ## What undoes a transform -/

/-- How colors are mixed (O.3.4), with the places of the text's inverse. -/
def mixed (type : Nat) (v : Int × Int × Int) : Int × Int × Int :=
  let (d, e, f) := match type / 7 with
    | 0 => (v.1, v.2.1, v.2.2)
    | 1 => (v.2.1, v.2.2, v.1)
    | 2 => (v.2.2, v.1, v.2.1)
    | 3 => (v.1, v.2.2, v.2.1)
    | 4 => (v.2.1, v.1, v.2.2)
    | _ => (v.2.2, v.2.1, v.1)
  if type % 7 = 6 then
    let b := d - f
    let t := f + b >>> 1
    let c := e - t
    (t + c >>> 1, b, c)
  else
    (d, (match type % 7 / 2 with | 1 => e - d | 2 => e - (d + f) >>> 1 | _ => e), if type % 7 % 2 = 1 then f - d else f)

/-- spec 066 FR17: mixing colors is undone, for each of the 42 ways and all numbers. -/
theorem unmixed_mixed (type : Nat) (h : type < 42) (v : Int × Int × Int) : let (a, b, c) := mixed type v; unmixed type a b c = v := by
  obtain ⟨x, y, z⟩ := v
  have hp : type / 7 = 0 ∨ type / 7 = 1 ∨ type / 7 = 2 ∨ type / 7 = 3 ∨ type / 7 = 4 ∨ type / 7 = 5 := by omega
  have hk : type % 7 = 0 ∨ type % 7 = 1 ∨ type % 7 = 2 ∨ type % 7 = 3 ∨ type % 7 = 4 ∨ type % 7 = 5 ∨ type % 7 = 6 := by omega
  rcases hp with hp | hp | hp | hp | hp | hp <;> rcases hk with hk | hk | hk | hk | hk | hk | hk <;>
    simp [mixed, unmixed, hp, hk] <;> omega

/-- The average of two samples and what is left of them (O.3.2), by the sample before them and the average behind. -/
def squeezed (a b before next : Int) : Int × Int :=
  let average := (a + b + if a > b then 1 else 0) >>> 1
  (average, a - b - tendency before average next)

/-- spec 066 FR17: two samples come back from their average and the rest, whatever stands around them. -/
theorem unsqueezed_squeezed (a b before next : Int) : let (average, residue) := squeezed a b before next; unsqueezed average residue before next = (a, b) := by
  simp only [squeezed, unsqueezed, Int.sub_add_cancel, Int.shiftRight_eq_div_pow]
  by_cases h : a > b
  · have : (a - b).tdiv 2 = (a - b) / 2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
    simp only [h, ↓reduceIte, this]
    refine Prod.ext ?_ ?_ <;> simp <;> omega
  · have : (a - b).tdiv 2 = -((b - a) / 2) := by rw [show a - b = -(b - a) by omega, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    simp only [h, ↓reduceIte, this]
    refine Prod.ext ?_ ?_ <;> simp <;> omega

/-- spec 066 FR16: the example of the text for the way 10 (H.6.3): green, blue less green and red less green are red, green and blue. -/
def colors_are_those_of_the_example : Bool := unmixed 10 50 (30 - 50) (200 - 50) == (200, 50, 30)

#guard colors_are_those_of_the_example

/-- spec 066 FR16: a color of a palette, one that is known without being told, and those of the two cubes behind the palette (H.6.4). -/
def palettes_go_on_behind_their_end : Bool :=
  let table : Channel := { width := 2, height := 3, samples := #[1, 2, 3, 4, 5, 6] }
  let color (index : Int) (depth : Nat := 8) : List Int := (List.range 3).map (paletteColor table depth index)
  color 0 == [1, 3, 5] && color 1 == [2, 4, 6] && color 2 == [32, 32, 32] && color 3 == [95, 32, 32] && color (2 + 64) == [0, 0, 0] && color (2 + 64 + 1 + 5 * 4) == [63, 255, 0] &&
    color (-1) == [0, 0, 0] && color (-2) == [4, 4, 4] && color (-3) == [-4, -4, -4] && color (-2) 10 == [16, 16, 16]

#guard palettes_go_on_behind_their_end

/-- spec 066 FR16: which steps there are where a squeeze says none (H.6.2.1): the chroma of a picture is halved both ways first. -/
def squeezes_know_their_steps : Bool :=
  let steps (sizes : List (Nat × Nat)) : List (Bool × Bool × Nat × Nat) :=
    (defaultSteps { all := (sizes.map fun (width, height) => ({ width, height } : Channel)).toArray }).toList.map fun s => (s.isHorizontal, s.isInPlace, s.begin_, s.count)
  steps [(20, 9)] == [(true, true, 0, 1), (false, true, 0, 1), (true, true, 0, 1)] && steps [(8, 8)] == [] &&
    steps [(9, 9), (9, 9), (9, 9)] == [(true, false, 1, 2), (false, false, 1, 2), (false, true, 0, 3), (true, true, 0, 3)]

#guard squeezes_know_their_steps

/-! ## Whole files

They are from the suite of ISO/IEC 18181-3, whose files are public (CC0), and so are the samples that they are to have. -/

/-- The samples at some places of the only frame, or what stopped it. -/
def shown (hex : String) (places : List (Nat × Nat × Nat)) : Except Stop (List Float) := do
  let own ← decode (bytes hex)
  if own.frames.size ≠ 1 then throw (.wrong "frames")
  return places.map fun (c, x, y) => (((own.frames.getD 0 default).planes.getD c default).at_ x y)

/-- `mul_no_extra_channels`: a frame of 128 multiplied with another one, without any extra channel. -/
def multiplied : String := "ff0a410024080602001c004b38294802201808c62900001c004b382948022018"

/-- spec 066 FR16: two frames are multiplied, and the factor is said to be cut also where there is no extra channel. -/
def frames_are_multiplied : Bool := match shown multiplied [(0, 0, 0), (1, 7, 7), (2, 3, 4)] with
  | .ok all => all.all fun v => (v - 128 * 128 / 65025).abs < 1e-12
  | .error _ => false

#guard frames_are_multiplied

/-- spec 066 FR16: a stream that ends early says so, at each of its bytes, and bits behind the end of a section are 0. -/
def streams_end_where_they_say : Bool :=
  let data := bytes multiplied
  (List.range data.size).all (fun n => match decode (data.extract 0 n) with | .error .short => true | _ => false) && (decode (data.push 1)).toOption.isSome &&
    (match decode ((data.set! 31 0x98)) with | .error (.wrong _) => true | _ => false)

#guard streams_end_where_they_say

/-- spec 066 FR16: a file of boxes has its codestream in one of them or in parts that come in their order (part 2, 9.9 and 9.10). -/
def boxes_have_the_codestream : Bool :=
  let stream := bytes multiplied
  let u32 (n : Nat) : ByteArray := ⟨#[(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]⟩
  let box (type : String) (content : ByteArray) : ByteArray := u32 (8 + content.size) ++ type.toUTF8 ++ content
  let file (all : List ByteArray) : ByteArray := all.foldl (· ++ ·) (signature ++ fileType)
  let read (all : List ByteArray) : Except Stop (ByteArray × Nat) := (File.read (file all)).map fun own => (own.codestream, own.level)
  let part (n : Nat) (a b : Nat) : ByteArray := box "jxlp" (u32 n ++ stream.extract a b)
  read [box "jxlc" stream] == .ok (stream, 5) && read [box "jxll" ⟨#[10]⟩, box "free" ⟨#[1]⟩, box "jxlc" stream] == .ok (stream, 10) &&
    read [part 0 0 10, box "xml " ⟨#[1]⟩, part (2 ^ 31 + 1) 10 40] == .ok (stream, 5) && (File.read stream).toOption.any (·.codestream == stream) &&
    read [part 0 0 10, part (2 ^ 31 + 2) 10 40] == .error (.wrong "9.10") && read [part 0 0 40] == .error (.wrong "9.10") && read [box "jxlc" stream, part (2 ^ 31) 0 40] == .error (.wrong "9.9") &&
    read [box "jxlc" stream, box "jxll" ⟨#[10]⟩] == .error (.wrong "9.3") && read [] == .error (.wrong "4") && read [box "jxlc" stream, box "brob" ("jxlc".toUTF8 ++ stream)] == .error (.wrong "9.7")

#guard boxes_have_the_codestream

/-- Bytes as a Brotli stream that has them as they are. -/
def stored (content : ByteArray) : ByteArray :=
  let n := (content.size - 1) <<< 4 ||| 1 <<< 20
  ⟨#[n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8]⟩ ++ content |>.push 3

/-- spec 066 FR16: a box that is compressed counts by the type that it has then (part 2, 9.7): a second gain map and another signature are refused also there. One whose type nobody knows is passed over, whatever is in it (clause 5), and a file can end in the long form
of a size (clause 8). -/
def boxes_count_by_what_they_are : Bool :=
  let u32 (n : Nat) : ByteArray := ⟨#[(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]⟩
  let box (type : String) (content : ByteArray) : ByteArray := u32 (8 + content.size) ++ type.toUTF8 ++ content
  let small (type : String) (content : ByteArray) : ByteArray := box "brob" (type.toUTF8 ++ content)
  let read (all : List ByteArray) : Except Stop File := File.read (all.foldl (· ++ ·) (signature ++ fileType ++ box "jxlc" (bytes multiplied)))
  let map : ByteArray := ⟨#[1, 2, 3]⟩
  let wrong (all : List ByteArray) : Option Stop := match read all with | .ok _ => none | .error e => some e
  (read [small "jhgm" (stored map)]).toOption.any (·.gain? == some map) && (read [small "xml " (stored map), small "xml " (stored map)]).toOption.any (·.xml == #[map, map]) &&
    wrong [box "jhgm" map, small "jhgm" (stored map)] == some (.wrong "9.11") && wrong [small "ftyp" (stored map)] == some (.wrong "9.2") && wrong [small "JXL " (stored map)] == some (.wrong "9.1") &&
    wrong [small "abcd" ⟨#[255, 255]⟩] == none && wrong [small "jumb" ⟨#[255, 255]⟩] == some (.wrong "9.7") && wrong [box "brob" ⟨#[97]⟩] == some (.wrong "9.7") &&
    (read [u32 1 ++ "free".toUTF8 ++ u32 0]).toOption.any (!·.isWhole) && (read [u32 1 ++ "free".toUTF8 ++ u32 0 ++ u32 17 ++ ⟨#[0]⟩]).toOption.any (·.isWhole) &&
    -- One frame from byte 9 on, which lasts 25 ticks of a hundredth of a second and is the only one.
    (read [box "jxli" (⟨#[1]⟩ ++ u32 1 ++ u32 100 ++ ⟨#[9, 25, 1]⟩)]).toOption.any (·.index? == some ((1, 100), #[{ first := 9, ticks := 25, frames := 1 }]))

#guard boxes_count_by_what_they_are

end JpegXl.ModularTest
