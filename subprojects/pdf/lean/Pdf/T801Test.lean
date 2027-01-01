import Pdf.Graphics.Image
import Pdf.Graphics.Screen
import Pdf.Jpeg2000.Layers
import Pdf.Jpeg2000.Write

/-!
# Tests of what JPX adds to JPEG 2000 (spec 070 FR7; ISO 32000-2, 7.4.9; ITU-T T.801, M.9.2)

Components that arrays make of others, curves over samples, files in pieces and with a header for each layer, and the color spaces of the baseline. What has to come out is worked
out from the equations of the text.
-/

namespace Pdf.T801Test

open Filter Jpeg2000 Jpeg2000.Encode

/-! ## Segments of T.801 -/

def extension (marker : Gen.Extension) (all : List ByteArray) : ByteArray :=
  let body := joinAll all
  joinAll [be (codeOfExtension marker) 2, be (body.size + 2) 2, body]

def elements (kind : Nat) (values : List Float) : ByteArray :=
  let signed (bytes : Nat) (value : Float) : ByteArray := be (value.toInt64.toInt % 256 ^ bytes).toNat bytes
  joinAll <| values.map fun value => match kind with
    | 0 => signed 2 value
    | 1 => signed 4 value
    | 2 => be value.toFloat32.toBits.toNat 4
    | _ => be value.toBits.toNat 8

/-- An array: its index, what it is for, how its elements are written, and these, in so many segments (A.3.7). -/
def array (index use kind : Nat) (values : List Float) (pieces : Nat := 1) : ByteArray :=
  let data := elements kind values
  let size := (data.size + pieces - 1) / pieces
  joinAll <| (List.range pieces).map fun i =>
    extension .MCT ([be i 2, be (index + 256 * use + 1024 * kind) 2] ++ (if i = 0 then [be (pieces - 1) 2] else []) ++ [data.extract (i * size) ((i + 1) * size)])

/-- One collection: its kind, the components that go in and that come out, the indices of its two arrays, and whether it can be undone exactly (A.3.8). -/
structure Written where
  kind : Nat := 1
  inputs : List Nat
  outputs : List Nat
  transform : Nat := 0
  offset : Nat := 0
  isReversible : Bool := false
  wide : Nat := 1

def collections (index : Nat) (all : List Written) : ByteArray :=
  let list (wide : Nat) (own : List Nat) : ByteArray := joinAll (be (own.length + if wide = 2 then 0x8000 else 0) 2 :: own.map (be · wide))
  extension .MCC <| [be 0 2, be index 1, be 0 2, be all.length 2] ++ all.map fun own => joinAll [be own.kind 1, list own.wide own.inputs, list own.wide own.outputs,
    be (own.transform + 256 * own.offset + if own.isReversible then 65536 else 0) 3]

def stages (all : List Nat) : ByteArray := extension .MCO (be all.length 1 :: all.map (be · 1))

def depthsOf (all : List (Nat × Bool)) : ByteArray := extension .CBD (be all.length 2 :: all.map depthByte)

/-- A number with eight bits in front of the point and sixteen behind it (table A.45). -/
def parameter16 (value : Rat) : ByteArray := be value.floor.toNat 1 ++ be ((value - value.floor) * 65535 + 1 / 2).floor.toNat 2

def curve (component : Nat) (depth : Nat × Bool) (kind : Nat) (rest : List ByteArray := []) : ByteArray :=
  extension .NLT ([be component 2, depthByte depth, be kind 1] ++ rest)

/-! ## Streams with them -/

/-- A stream of four samples in a row for each component, on the reversible path, which says by `Rsiz` what it needs. -/
def stream (needs : Nat) (components : List (Nat × Bool)) (planes : List (List Int)) (segments : ByteArray) (hasArrays : Bool := false)
    (more : Plan → Plan := id) : ByteArray :=
  let own : Array Component := (components.map fun (bits, isSigned) => { bits, isSigned, dx := 1, dy := 1 }).toArray
  codestream (more {
    size := { capabilities := needs, x := 4, y := 1, xt := 4, yt := 1, components := own }, quantization := { guardBits := 2, steps := .none #[18] }, others := segments
    style := { hasArrays, coding := { levels := 0, xcb := 4, ycb := 4, isReversible := true } } }) (planes.map List.toArray).toArray

/-- What comes out: of each component its bits, whether it has a sign, and its samples. Or what stopped it. -/
def shown (data : ByteArray) : Except String (List (Nat × Bool × List Int)) :=
  match decode data 1000 with
  | .ok own => if own.faults ≠ [] then .error (match (own.faults.headD ⟨0, .dataEnd⟩).wrong with | .jpeg2000 part => "fault " ++ part | _ => "a fault")
    else .ok (own.planes.toList.map fun plane => (plane.component.bits, plane.component.isSigned, plane.values.toList))
  | .error (.wrong fault) => .error (match fault.wrong with | .jpeg2000 part => part | _ => "")
  | .error (.unsupported what) => .error what
  | .error _ => .error ""

def gives (data : ByteArray) (all : List (Nat × Bool × List Int)) : Bool := match shown data with | .ok own => own == all | .error _ => false
def stops (data : ByteArray) (why : String) : Bool := match shown data with | .ok _ => false | .error own => own == why

/-- Two components with a sign, of nine bits. -/
def two : List (Nat × Bool) := [(9, true), (9, true)]
def planes : List (List Int) := [[10, 20, -30, 100], [4, -8, 2, 100]]
def factors : List Float := [1, 0.5, 2, -1, -1, 0.25]
def eight : List (Nat × Bool) := [(8, false), (8, false), (8, false)]

/-- spec 070 FR7: arrays make three components of two (T.801, J-2): `a + b / 2 + 10`, `2 a - b + 20` and `b / 4 - a + 128`, without the offset of T.800, kept in the range that CBD
says. However its elements are written, and in however many segments, an array is the same; one in the header of a tile counts there in place of the main header's (A.3.7). -/
def arrays_make_components : Bool :=
  let all : List (Nat × Bool × List Int) := [(8, false, [22, 26, 0, 160]), (8, false, [36, 68, 0, 120]), (8, false, [119, 106, 158, 53])]
  let of (segments : List ByteArray) := stream 0x8100 two planes (joinAll ([depthsOf eight] ++ segments ++ [stages [7]])) true
  let way : ByteArray := collections 7 [{ inputs := [0, 1], outputs := [0, 1, 2], transform := 3, offset := 4 }]
  let both := of [array 3 1 2 factors, array 4 2 0 [10, 20, 128], way]
  -- A MCC or a MCT with the same index in the header of the tile is another one there.
  let inTile (own : ByteArray) (data : ByteArray) : ByteArray :=
    let sot := (List.range data.size).findIdx fun i => data[i]? = some 0xFF && data[i + 1]? = some 0x90
    let sod := (List.range data.size).findIdx fun i => data[i]? = some 0xFF && data[i + 1]? = some 0x93
    let length := (List.range 4).foldl (init := 0) fun n i => 256 * n + (data[sot + 6 + i]?.getD 0).toNat
    data.extract 0 (sot + 6) ++ be (length + own.size) 4 ++ data.extract (sot + 10) sod ++ own ++ data.extract sod data.size
  gives both all && gives (of [array 3 1 3 factors, array 4 2 1 [10, 20, 128], way]) all
    && gives (of [array 3 1 3 factors (pieces := 5), array 4 2 2 [10, 20, 128] (pieces := 2), way]) all
    && gives (of [way, array 4 2 3 [10, 20, 128], array 3 2 2 [9, 9, 9], array 3 1 2 factors]) all
    && gives (inTile (array 4 2 0 [0, 0, 0]) both) [(8, false, [12, 16, 0, 150]), (8, false, [16, 48, 0, 100]), (8, false, [0, 0, 30, 0])]
    && gives (inTile (collections 7 [{ inputs := [1, 0], outputs := [2, 0], wide := 2 }]) both)
      [(8, false, [10, 20, 0, 100]), (8, false, [0, 0, 0, 0]), (8, false, [4, 0, 2, 100])]
    && gives (inTile (stages []) (stream 0x8100 [(8, false), (8, false)] [[1, 2, 3, 4], [5, 6, 7, 8]] (depthsOf [(8, false), (7, false)] ++ stages [7]) true))
      [(8, false, [1, 2, 3, 4]), (7, false, [5, 6, 7, 8])]

#guard arrays_make_components

/-- spec 070 FR7: stages go one behind the other, and one that has nothing to do hands a component on (T.801, J.2.2, J.3.1). A component that no stage has made has only 0s
(J.2.3.1). -/
def stages_follow_each_other : Bool :=
  let segments (rest : List ByteArray) : ByteArray := joinAll ([depthsOf [(8, true), (8, true)], array 1 1 0 [2, 0, 0, 3], array 1 2 0 [1, -1], array 2 1 0 [1, 1]] ++ rest)
  let first := collections 5 [{ inputs := [0, 1], outputs := [1, 0], transform := 1, offset := 1 }]
  let sum := collections 6 [{ inputs := [0, 1], outputs := [0], transform := 2 }, { inputs := [1], outputs := [1] }]
  -- From the first one comes `2 a + 1` as the second component and `3 b - 1` as the first one.
  gives (stream 0x8100 two planes (segments [first, stages [5]]) true) [(8, true, [11, -25, 5, 127]), (8, true, [21, 41, -59, 127])]
    && gives (stream 0x8100 two [[1, 2, 3, 4], [5, 6, 7, 8]] (segments [first, sum, stages [5, 6]]) true) [(8, true, [17, 22, 27, 32]), (8, true, [3, 5, 7, 9])]
    -- The first stage makes only the second component, so that the first one is nothing in the second stage.
    && gives (stream 0x8100 two [[1, 2, 3, 4], [5, 6, 7, 8]] (segments [collections 5 [{ inputs := [0, 1], outputs := [1], transform := 2 }], sum, stages [5, 6]]) true)
      [(8, true, [6, 8, 10, 12]), (8, true, [6, 8, 10, 12])]

#guard stages_follow_each_other

/-- spec 070 FR7: what the text forbids stops with its section: a component that goes into no collection or comes out twice, one that there isn't, an array with too few elements
or a gap in its series, and a stage that nobody describes. What its baseline leaves out stops by its name (T.801, M.9.2.3). -/
def other_arrays_stop : Bool :=
  let of (written : List Written) (segments : List ByteArray := [array 1 1 0 [1, 0, 0, 1]]) (depths : List (Nat × Bool) := two) (last : List Nat := [5]) :=
    stream 0x8100 two planes (joinAll ([depthsOf depths] ++ segments ++ [collections 5 written, stages last])) true
  let own : Written := { inputs := [0, 1], outputs := [0, 1], transform := 1 }
  gives (of [own]) [(9, true, [10, 20, -30, 100]), (9, true, [4, -8, 2, 100])]
    && stops (of [{ inputs := [0], outputs := [0] }]) "T.801 J.2.3.1" && stops (of [{ own with inputs := [0, 2] }]) "T.801 J.2.2"
    && stops (of [{ own with outputs := [0, 2] }]) "T.801 J.2.3.3" && stops (of [{ own with outputs := [1, 1] }]) "T.801 J.2.3.3"
    && stops (of [{ own with outputs := [0, 1, 2] }] (depths := eight)) "T.801 A.3.7" && stops (of [{ own with transform := 2 }]) "T.801 A.3.7"
    && stops (of [own] [extension .MCT [be 1 2, be 257 2, elements 0 [1, 0, 0, 1]]]) "T.801 A.3.7" && stops (of [own] (last := [6])) "T.801 A.3.8"
    && stops (of [own] (last := [])) "T.801 J.2.2" == false && stops (of [{ own with kind := 2 }]) "T.801 A.3.8"
    && stops (of [{ own with kind := 3 }]) "JPEG 2000 with wavelets across the components (J.3.2) of ITU-T T.801"
    && stops (of [{ own with kind := 0 }]) "JPEG 2000 with components that follow from those before them (J.3.1.2) of ITU-T T.801"
    && stops (of [{ own with isReversible := true }]) "JPEG 2000 with arrays that can be undone exactly (J.3.1.1.2 to J.3.1.1.4) of ITU-T T.801"
    && stops (stream 0x8100 two planes (joinAll [array 1 1 0 [1, 0, 0, 1], collections 5 [own], stages [5]]) true) "T.801 A.3.6"
    -- Without its bit in `Rsiz` no stream can be made of arrays.
    && stops (stream 0x8000 two planes .empty true) "A.6.1"

#guard other_arrays_stop

/-- spec 070 FR7: a stream that can't be decoded without something else of T.801 says so by `Rsiz`, and stops by the name of that; trellis quantization and visual masking only make
it better (T.801, A.2.1). -/
def needs_stop_by_their_names : Bool :=
  let of (bit : Nat) := shown (stream (0x8000 + 2 ^ bit) [(8, false)] [[1, 2, 3, 4]] .empty)
  let name (own : Except String (List (Nat × Bool × List Int))) : String := match own with | .error what => what | .ok _ => "nothing"
  (List.range 12).map (fun bit => name (of bit)) == (List.range 12).map (fun bit => match unbuilt.lookup bit with
      | some what => s!"JPEG 2000 with {what} of ITU-T T.801"
      | none => "nothing") && unbuilt.map (·.1) == [0, 1, 4, 5, 6, 7, 10, 11]

#guard needs_stop_by_their_names

/-- spec 070 FR7: a curve over the samples of a component (T.801, annex K). A table of 0, 255 and 0 of 255 rises to the middle and falls again, and with values of 16 bits in 12 bits it
is the same curve (K-6 to K-9). The curve of figure K.2, which is that of television, gives back the light: 128 of 255 is 0.2615 of it, and 20 of 255 stands on the line near 0
(K-2). Numbers below 0 as a sign and a size: the one that was the next to 0 is the one farthest from it (K.2.3). -/
def curves_go_over_samples : Bool :=
  let all : Nat := 2 ^ 32 - 1
  let hill (wide : Nat) (most : Nat) : List ByteArray := [be 2 2, be 0 4, be all 4, be wide 1, be 0 (bytesOfValue wide), be most (bytesOfValue wide), be 0 (bytesOfValue wide)]
  let television : List ByteArray := [45 / 100, 45 / 10, 81 / 1000, 1099 / 1000, 99 / 1000].map parameter16
  let one (depth : Nat × Bool) (values : List Int) (segments : List ByteArray) := stream 0x8200 [depth] [values] (joinAll segments)
  gives (one (8, false) [0, 51, 204, 255] [curve 0 (8, false) 2 (hill 8 255)]) [(8, false, [0, 102, 102, 0])]
    && gives (one (8, false) [0, 51, 204, 255] [curve 65535 (12, false) 2 (hill 16 65535)]) [(12, false, [0, 1638, 1638, 0])]
    -- With a sign the least value is that of the beginning.
    && gives (one (8, true) [-128, -77, 76, 127] [curve 0 (8, true) 2 (hill 20 (2 ^ 20 - 1))]) [(8, true, [-128, -26, -26, -128])]
    && gives (one (8, false) [0, 20, 128, 255] [curve 0 (8, false) 1 television]) [(8, false, [0, 4, 67, 255])]
    && gives (one (8, false) [0, 20, 128, 255] [curve 0 (12, false) 1 television]) [(12, false, [0, 71, 1071, 4095])]
    && gives (one (8, true) [-128, -64, 64, 127] [curve 0 (8, true) 1 television]) [(8, true, [-128, -33, 33, 127])]
    && gives (one (8, true) [-1, -2, -128, 5] [curve 0 (8, true) 3]) [(8, true, [-128, -127, -1, 5])]
    -- Values outside of a table that doesn't go from end to end are those of its ends (K.2.2).
    && gives (one (8, false) [0, 102, 128, 255] [curve 0 (8, false) 2 [be 1 2, be (all / 5 * 2) 4, be (all / 5 * 3) 4, be 8 1, be 10 1, be 20 1]]) [(8, false, [10, 10, 15, 20])]
    -- A curve of nothing takes the place of one for all (A.3.10).
    && gives (one (8, false) [0, 51, 204, 255] [curve 65535 (12, false) 2 (hill 8 255), curve 0 (8, false) 0]) [(8, false, [0, 51, 204, 255])]
    && stops (one (8, false) [0, 51, 204, 255] [curve 0 (7, false) 0]) "fault T.801 K.1.3" && stops (one (8, false) [1, 2, 3, 4] [curve 0 (8, false) 4]) "T.801 A.3.10"
    && stops (one (8, false) [1, 2, 3, 4] [curve 0 (8, false) 0, curve 0 (8, false) 0]) "T.801 A.3.10"
    && stops (one (8, false) [1, 2, 3, 4] [curve 0 (8, false) 1 ([1, 0, 0, 1, 0].map parameter16)]) "T.801 A.3.10"

#guard curves_go_over_samples

/-- spec 070 FR7: what is said of a component goes before what is said of all, and what the tile says before what the main header says (T.801, A.3.10). Arrays come first, and the curve
goes over what they give (K.1.1). -/
def nearer_curves_count : Bool :=
  let named (bits : Nat) : Bent := { curve := .none, bits, isSigned := false }
  let header (own all : Option Nat) : Extended :=
    { curves := (own.toList.map fun bits => (1, named bits)) ++ (all.toList.map fun bits => (65535, named bits)) }
  let of (main tile : Extended) : Option Nat := (curveOf main tile 1).map (·.bits)
  of (header (some 1) (some 2)) (header (some 3) (some 4)) == some 3 && of (header (some 1) (some 2)) (header none (some 4)) == some 4
    && of (header (some 1) (some 2)) {} == some 1 && of (header none (some 2)) {} == some 2 && of {} {} == none
    && gives (stream 0x8300 two [[10, 20, 30, 40], [1, 2, 3, 4]] (joinAll [depthsOf [(8, false)], array 1 1 0 [2, 1], collections 5 [{ inputs := [0, 1], outputs := [0], transform := 1 }],
        stages [5], curve 0 (8, false) 2 [be 1 2, be 0 4, be (2 ^ 32 - 1) 4, be 8 1, be 255 1, be 0 1]]) true)
      [(8, false, [234, 213, 192, 171])]

#guard nearer_curves_count

/-- spec 070 FR7: indices that were chosen along a trellis are decoded as others are, without their lowest bits (T.801, D.4.2), so that 21 is taken for 20. With a step of 1 each value is
in the middle between an index and the next one (T.800, E-6), and then the nearest even number. -/
def a_trellis_is_nearly_undone : Bool :=
  let of (isTrellis : Bool) (values : List Int) := decode (stream 0x8004 [(9, true)] [values] .empty (more := fun plan => { plan with
    quantization := { guardBits := 2, steps := .expounded #[(9, 0)], isTrellis }, style := { plan.style with coding := { plan.style.coding with isReversible := false } } })) 1000
  let plane (own : Except Stop Picture) : List Int := match own with | .ok own => (own.planes.toList.map (·.values.toList)).flatten | .error _ => []
  plane (of false [10, 21, -31, 1]) == [10, 22, -32, 2] && plane (of true [10, 21, -31, 1]) == [10, 20, -30, 0]

#guard a_trellis_is_nearly_undone

/-! ## Files (annex M) -/

/-- A box that T.801 adds. -/
def more (kind : Gen.MoreBox) (all : List ByteArray) : ByteArray :=
  let body := joinAll all
  joinAll [be (body.size + 8) 4, be ((Gen.moreBoxes.lookup kind).getD 0) 4, body]

/-- The color specifications of a header, and the image header, each as boxes by themselves. -/
def colorBoxes (colors : List ColorSpecification) : ByteArray := joinAll ((headerBoxes { colors }).drop 1)
def imageHeader (header : FileHeader) : ByteArray := joinAll ((headerBoxes { header with colors := [] }).take 1)

/-- A file that only a reader of JPX can read, with its boxes behind the one for its type. -/
def jpx (boxes : List ByteArray) (minor : Nat := 1) : ByteArray :=
  joinAll ([box .jP [be 0x0D0A870A 4], box .ftyp [be brandOfJpx 4, be minor 4, be brandOfJpx 4, be brandOfBaseline 4]] ++ boxes)

def bare (count : Nat) (colors : List ColorSpecification := []) : FileHeader := { height := 1, width := 4, components := count, depth := some (8, false), colors }

/-- What a file says of its channels, each with its kind, what it belongs to, and its samples. -/
def channelsOf (data : ByteArray) : Except String (List (Nat × Nat × List Int)) :=
  match Jpeg2000.readAnyImage data 1000 with
  | .ok own => if own.faults ≠ [] then .error (match (own.faults.headD ⟨0, .dataEnd⟩).wrong with | .jpeg2000 part => "fault " ++ part | _ => "a fault")
    else .ok (own.channels.toList.map fun own => (own.kind, own.association, own.plane.values.toList))
  | .error (.wrong fault) => .error (match fault.wrong with | .jpeg2000 part => part | .dataEnd => "end" | _ => "")
  | .error _ => .error ""

def says (data : ByteArray) (all : List (Nat × Nat × List Int)) : Bool := match channelsOf data with | .ok own => own == all | .error _ => false
def refuses (data : ByteArray) (why : String) : Bool := match channelsOf data with | .ok _ => false | .error own => own == why

def gray (space : Nat := 17) : ColorSpecification := ⟨0, 1, .enumerated space⟩

/-- spec 070 FR7: a file of JPX shows its first layer by its first codestream, and the headers of both say what that of the file doesn't (T.801, M.5.2.1, M.9.2.2, M.11.6, M.11.7): here the
palette, the color space, and by the shortest way that the last channel is how much of the others is there (M.11.7.6). Further layers and codestreams change nothing. -/
def layers_have_headers : Bool :=
  let data := stream 0 [(8, false)] [[0, 1, 1, 0]] .empty
  let two := stream 0 [(8, false), (8, false)] [[1, 2, 3, 4], [5, 6, 7, 8]] .empty
  let header (own : FileHeader) : ByteArray := box .jp2h (headerBoxes own)
  let palette : ByteArray := joinAll ((headerBoxes { bare 1 with
    palette := some { columns := [(8, false), (8, false)], entries := #[#[10, 200], #[20, 0]] }, mappings := some [⟨0, some 0⟩, ⟨0, some 1⟩] }).drop 1)
  let layer (rest : List ByteArray) : ByteArray := more .jplh ([more .cgrp [colorBoxes [gray]]] ++ rest)
  says (jpx [header (bare 1), more .jpch [palette], layer [more .opct [be 0 1]], box .jp2c [data], box .jp2c [two]]) [(0, 1, [10, 20, 20, 10]), (1, 0, [200, 0, 0, 200])]
    && says (jpx [header (bare 2), layer [more .opct [be 1 1]], layer [], box .jp2c [two], box .jp2c [data]]) [(0, 1, [1, 2, 3, 4]), (2, 0, [5, 6, 7, 8])]
    -- The header of the image can stand in that of the codestream alone, and what the layer says of its channels goes before what the file says.
    && says (jpx [box .jp2h [], more .jpch [imageHeader (bare 2)], layer [], box .jp2c [two]]) [(0, 1, [1, 2, 3, 4]), (0, 2, [5, 6, 7, 8])]
    && says (jpx [header { bare 2 with channels := some [⟨1, 0, 1⟩, ⟨0, 0, 2⟩] }, layer [box .cdef [be 1 2, be 1 2, be 0 2, be 1 2]], box .jp2c [two]]) [(0, 1, [5, 6, 7, 8])]
    && says (jpx [header { bare 2 with channels := some [⟨1, 0, 1⟩, ⟨0, 0, 2⟩] }, layer [more .opct [be 2 1, be 2 1, be 0 2]], box .jp2c [two]])
      [(0, 1, [1, 2, 3, 4]), (0, 2, [5, 6, 7, 8])]
    -- What a file says of itself: the next number of the version, and how close its spaces are to the right ones.
    && refuses (jpx [header (bare 1 [gray]), box .jp2c [data]] (minor := 0)) "fault T.801 M.8"
    && refuses (jpx [header (bare 1 [⟨0, 0, .enumerated 17⟩]), box .jp2c [data]]) "fault T.801 M.11.7.2"
    && refuses (jpx [header (bare 1), box .jp2c [data]]) "fault I.5.3" && refuses (jpx [layer [], box .jp2c [data]]) "T.801 M.11.5.1"
    -- The header of the file can be missing, but not in a file of the baseline (M.11.5, M.9.2.7), where it stands in front of everything that it is about.
    && refuses (jpx [more .jpch [imageHeader (bare 1)], layer [], box .jp2c [data]]) "fault T.801 M.9.2.7"
    && refuses (jpx [layer [], header (bare 1), box .jp2c [data]]) "fault T.801 M.9.2.7"
    && refuses (jpx [header (bare 1), layer [more .opct [be 3 1]], box .jp2c [data]]) "T.801 M.11.7.6"

#guard layers_have_headers

/-- spec 070 FR7: the codestream can lie in pieces, of which a table says where each is, and so can a box of a header that only says where it is (T.801, M.4, M.11.3, M.11.4). The
pieces are in the file itself, one behind the other (M.9.2.5, M.9.2.6), and in another order the codestream is the same. -/
def pieces_are_put_together : Bool :=
  let data := stream 0 [(8, false)] [[9, 8, 7, 6]] .empty
  let list (all : List (Nat × Nat × Nat)) : ByteArray := more .flst (be all.length 2 :: all.map fun (place, length, other) => joinAll [be place 8, be length 4, be other 2])
  let color := (colorBoxes [gray]).extract 8 (colorBoxes [gray]).size
  -- Two boxes of other data, `mdat`, with the three parts of the stream and the color in them, and something between these.
  let free (data : ByteArray) : ByteArray := joinAll [be (data.size + 8) 4, be 0x6D646174 4, data]
  let head := [box .jp2h (headerBoxes (bare 1))]
  let first := (jpx head).size + 8
  let (a, b) := (data.extract 0 30, data.extract 30 50)
  let c := data.extract 50 data.size
  let parts := free (joinAll [color, a, be 77 1, b]) ++ free (joinAll [be 78 2, c])
  let second := first + color.size + a.size + 1 + b.size + 8 + 2
  let places : List (Nat × Nat × Nat) := [(first + color.size, a.size, 0), (first + color.size + a.size + 1, b.size, 0), (second, c.size, 0)]
  let of (places : List (Nat × Nat × Nat)) (layer : ByteArray := more .jplh [more .cgrp [colorBoxes [gray]]]) (parts : ByteArray := parts) := jpx (head ++ [parts, layer, more .ftbl [list places]])
  -- The second part of the stream stands in front of the first one.
  let turned := of [(first + b.size, a.size, 0), (first, b.size, 0), (first + b.size + a.size, c.size, 0)] (parts := free (joinAll [b, a, c]))
  let referenced (kind : Nat) (places : List (Nat × Nat × Nat)) : ByteArray := more .jplh [more .cgrp [], more .cref [be kind 4, list places]]
  says (of places) [(0, 1, [9, 8, 7, 6])] && refuses (of (places.map fun (place, length, _) => (place, length, 1))) "T.801 M.9.2.5"
    && refuses turned "fault T.801 M.9.2.5" && ((Jpeg2000.readAnyImage turned 1000).toOption.map fun own => own.channels.toList.map (·.plane.values.toList)) == some [[9, 8, 7, 6]]
    && refuses (of [(first, 100000, 0)]) "end"
    -- The definitions of the channels stand elsewhere.
    && says (jpx ([box .jp2h (headerBoxes (bare 1 [gray])), free (joinAll [be 1 2, be 0 2, be 0 2, be 0 2]),
        more .jplh [more .cref [be 0x63646566 4, list [((jpx [box .jp2h (headerBoxes (bare 1 [gray]))]).size + 8, 8, 0)]]], box .jp2c [data]])) [(0, 0, [9, 8, 7, 6])]
    && refuses (of places (referenced 0x63726566 places)) "T.801 M.11.4"

#guard pieces_are_put_together

/-! ## Color spaces (M.9.2.4, M.11.7) -/

/-- An image of a PDF that is such a file, four samples wide and one high, without a word of its own about colors. -/
def imageOfPdf (data : ByteArray) : Except Stop Image :=
  Image.readImage { version := ⟨2, 0⟩ } [] [("Width", .integer 4), ("Height", .integer 1), ("Filter", .name "JPXDecode")] data

def coloredFile (method : ColorMethod) (depth : Nat × Bool) (planes : List (List Int)) : ByteArray :=
  let count := planes.length
  let exponent : Plan → Plan := fun plan => { plan with quantization := { plan.quantization with steps := .none #[31] } }
  jpx [box .jp2h (headerBoxes { bare count [⟨0, 1, method⟩] with depth := some depth }), box .jp2c [stream 0 (List.replicate count depth) planes .empty (more := exponent)]]

def numbers (own : Except Stop Image) : List (List Nat) := match own with
  | .ok own => (List.range own.samples.width).map fun x => own.samples.at' x 0
  | .error _ => []

def space (own : Except Stop Image) : String := match own with | .ok own => own.space.family | .error _ => "none"

/-- spec 070 FR7: e-sRGB has sRGB in its middle (PIMA 7667:2001, table in 4.4.3): with ten bits 384 is no light and 894 all of it, with sixteen 24,576 and 57,216, and what is beyond
them becomes the nearest color of the screen (A.3). e-sYCC has differences of color with twice the reach of sYCC (annex B): red is 76, 106 and 192 of 255. -/
def extended_spaces_become_srgb : Bool :=
  let rgb (bits : Nat) (values : List Int) := imageOfPdf (coloredFile (.enumerated 20) (bits, false) [values, values, values])
  let same (value : Nat) : List Nat := [value, value, value]
  space (rgb 10 [384, 894, 538, 0]) == "DeviceRGB" && numbers (rgb 10 [384, 894, 538, 0]) == [same 0, same 65535, same (77 * 257), same 0]
    && numbers (rgb 10 [1023, 385, 386, 639]) == [same 65535, same 129, same 257, same 32768]
    && numbers (rgb 16 [24576, 57216, 24704, 65535]) == [same 0, same 65535, same 257, same 65535]
    && numbers (rgb 12 [1536, 3576, 1544, 1535]) == [same 0, same 65535, same 257, same 0]
    && numbers (imageOfPdf (coloredFile (.enumerated 24) (8, false) [[76, 255, 0, 150], [106, 128, 128, 128], [192, 128, 128, 128]])) ==
      [[255, 0, 0], same 255, same 0, same 150]

#guard extended_spaces_become_srgb

/-- spec 070 FR7: CIELAB as the data have it (T.801, M.11.7.4.1). Without parameters eight bits are those of T.4, E.6.4: 255 parts of 100, of 170 with 128 for no color, and of 200 with
96. With them they are what these say, here the numbers that profiles have, with 128 for no color and a step of 1. With a sign 0 is no color. White is what the illuminant says. -/
def lab_has_ranges_and_offsets : Bool :=
  let of (code : Option LabCode) (depth : Nat × Bool := (8, false)) := imageOfPdf (coloredFile (.lab code) depth [[0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3]])
  let decode (own : Except Stop Image) : List (Rat × Rat) := match own with | .ok own => own.decode | .error _ => []
  let white (own : Except Stop Image) : List Rat := match own with | .ok { space := .lab white .., .. } => [white.x, white.y, white.z] | _ => []
  let usual := of none
  let other (illuminant : Nat) := of (some { l := (100, 0), a := (255, 128), b := (255, 128), illuminant })
  space usual == "Lab" && decode usual == [(0, 100), (-256 / 3, 254 / 3), (-1280 / 17, 2120 / 17)] && white usual == [96422 / 100000, 1, 82521 / 100000]
    && decode (other 0x00443530) == [(0, 100), (-128, 127), (-128, 127)] && white (other 0x00443635) == [3127 / 3290, 1, 3583 / 3290]
    && white (other 0x00005343) == [310 / 316, 1, 374 / 316] && decode (of none (12, false)) == [(0, 100), (-2048 * 170 / 4095, 2047 * 170 / 4095), (-1536 * 200 / 4095, 2559 * 200 / 4095)]
    && decode (of none (8, true)) == [(-12800 / 127, 100), (-21760 / 127, 170), (-25600 / 127, 200)]
    && (match other 0x00005341 with | .error (.unsupported what) => what == "CIELAB under the illuminant 21313 (ITU-T T.801, table M.29)" | _ => false)

#guard lab_has_ranges_and_offsets

/-- spec 070 FR7: ROMM RGB is the space that CSS calls ProPhoto RGB, and its example has one color in this and in sRGB: "color(prophoto-rgb 0.36589 0.41717 0.31333)" and
"color(srgb 0.41587 0.503670 0.36664)" (CSS Color 4). White is white. -/
def romm_is_a_profile : Bool :=
  let of (r g b : Rat) : List Rat :=
    let one (x : Rat) : List Int := List.replicate 4 (x * 65535 + 1 / 2).floor
    match imageOfPdf (coloredFile (.enumerated 21) (16, false) [one r, one g, one b]) with
    | .ok own => (Screen.byText.convert {} .rgb own.space (own.colorAt 0 0)).toOption.getD []
    | .error _ => []
  let isNear (own wanted : List Rat) : Bool := own.length = 3 && (own.zip wanted).all fun (a, b) => -2 / 1000 < a - b && a - b < 2 / 1000
  isNear (of (36589 / 100000) (41717 / 100000) (31333 / 100000)) [41587 / 100000, 50367 / 100000, 36664 / 100000] && isNear (of 1 1 1) [1, 1, 1] && isNear (of 0 0 0) [0, 0, 0]
    && isNear (of (1 / 64) (1 / 64) (1 / 64)) (of (1 / 64) (1 / 64) (1 / 64))

#guard romm_is_a_profile

/-- spec 070 FR7: in a file of JPX a sample with a sign stands for no light at 0 and for the most at its largest value (T.801, M.11.7.2), and a difference of color for none. -/
def samples_can_have_a_sign : Bool :=
  let of (space : Nat) (planes : List (List Int)) := numbers (imageOfPdf (coloredFile (.enumerated space) (8, true) planes))
  of 17 [[-128, 0, 1, 127]] == [[0], [0], [516], [65535]] && of 18 [[127, 127, 0, 64], [0, 0, 0, 0], [0, 0, 0, 0]] ==
    [List.replicate 3 255, List.replicate 3 255, List.replicate 3 0, List.replicate 3 129]

#guard samples_can_have_a_sign

end Pdf.T801Test
