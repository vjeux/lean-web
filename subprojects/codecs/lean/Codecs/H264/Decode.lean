import Codecs.Decoded
import Codecs.Frame
import Codecs.H264.Read

/-!
# H.264, decoded

`codecs-notation` makes a program of H.264's specification (spec 068 FR9, FR21). Here its slices are read with their macroblocks, and what comes out is a picture. What is by
hand is where one picture ends and the next one begins, which units make one slice, and in which order pictures are shown.

There are pictures in frames, in fields and with pairs of macroblocks that are one or the other, with slices of all types and both codes, with planes that are coded apart, and with chroma that
has another depth than luma. They come out in the order of their counts (§8.2.1, §C.4).
-/

namespace Codecs.H264

open Notation

/-- Why a stream is not decoded to its end: the function of the text, or its process, where it stops. -/
inductive Error where
  /-- What conforming streams keep to does not hold. -/
  | refused (function : String)
  /-- The stream needs something that nothing has set: the text gives it no meaning. -/
  | undefined (function : String)
deriving Repr, DecidableEq, Inhabited

/-- What the header of a slice says of its picture. -/
structure Header where
  frame : Option Int
  parameters : Option Int
  isField : Option Int
  isBottom : Option Int
  reference : Option Int
  orderKind : Option Int
  orders : List Int
  isIdr : Option Int
  idr : Option Int
deriving Inhabited

/-- [H.264: 7.4.1.2.4/4] -/
def Header.of (l : Linked) (s : Notation.State) : Header :=
  let number (x : String) := l.number x s
  let orderKind := number "pic_order_cnt_type"
  let deltas := l.array "delta_pic_order_cnt" s
  let orders := match orderKind with
    | some 0 => ["pic_order_cnt_lsb", "delta_pic_order_cnt_bottom"].map fun x => (number x).getD nothing
    | some 1 => [deltas.number 0, deltas.number 1]
    | _ => []
  { frame := number "frame_num", parameters := number "pic_parameter_set_id", isField := number "field_pic_flag", isBottom := number "bottom_field_flag"
    reference := number "nal_ref_idc", orderKind, orders, isIdr := number "IdrPicFlag", idr := number "idr_pic_id" }

/-- Whether two slices that follow each other are of two pictures (§7.4.1.2.4). [H.264: 7.4.3/73] -/
def Header.differs (a b : Header) : Bool :=
  a.frame != b.frame || a.parameters != b.parameters || a.isField != b.isField
    || (a.isBottom.isSome && b.isBottom.isSome && a.isBottom != b.isBottom)
    || (a.reference != b.reference && (a.reference == some 0 || b.reference == some 0))
    || (a.orderKind == b.orderKind && a.orders != b.orders)
    || a.isIdr != b.isIdr || (a.isIdr == some 1 && b.isIdr == some 1 && a.idr != b.idr)

/-- Whether a unit of this type stands behind the last slice of a picture (§7.4.1.2.3): messages, a delimiter, and the ends of a sequence and of a stream. Parameter sets can stand between
two slices, too, and there the next slice says whether it is of another picture. [H.264: 7.4.1.2.3/18] -/
def endsPicture (type : Nat) : Bool := type = 6 || 9 ≤ type && type ≤ 11

/-- A slice whose levels are in units of their own (§7.3.2.9), or one that came behind such a slice. -/
structure Held where
  /-- The unit with its header. -/
  data : ByteArray
  /-- `slice_id`, by which its other parts find it; none when it has no parts. -/
  number : Option Int := none
  /-- What the units with the levels of its intra macroblocks and of its others carry. -/
  intra : Option ByteArray := none
  inter : Option ByteArray := none
deriving Inhabited

/-- A picture that was decoded: a frame, or one of its two fields while the other one is not there. A field has every other line of its frame, and the bottom field the second one. -/
inductive Decoded where
  | frame (own : Frame)
  | field (isBottom : Bool) (own : Frame)

/-- The number of a transfer function: one that is reserved says as little as 2 does (Table E-4). -/
def knownTransfer (n : Nat) : Nat := if n = 0 || n = 3 || n > 18 then 2 else n

/-- The lines of two fields by turns, which makes a frame. -/
def weave (top bottom : Frame) : Frame :=
  let plane (a b : Plane) : Plane :=
    let line (y : Nat) : Array UInt16 := (if y % 2 = 0 then a else b).samples.extract (y / 2 * a.width) ((y / 2 + 1) * a.width)
    { width := a.width, height := 2 * a.height, samples := (2 * a.height).fold (init := Array.emptyWithCapacity (2 * a.samples.size)) fun y _ out => out ++ line y }
  { top with planes := (Array.range top.planes.size).filterMap fun i => return plane (← top.planes[i]?) (← bottom.planes[i]?) }

/-- Two fields of a frame put together. -/
def Decoded.with (first second : Decoded) : Decoded := match first, second with
  | .field false top, .field true bottom => .frame (weave top bottom)
  | .field true bottom, .field false top => .frame (weave top bottom)
  | _, _ => second

/-- The same with another transfer function where a message prefers one to that of the sequence (§D.2.32, unit 8). [H.264: D.2.32/8] -/
def Decoded.preferring (transfer : Option Nat) (own : Decoded) : Decoded :=
  let of (f : Frame) : Frame := match transfer with
    | some n => { f with signals := { f.signals with transfer := knownTransfer n } }
    | none => f
  match own with
  | .frame f => .frame (of f)
  | .field isBottom f => .field isBottom (of f)

/-- What is given for it. The specification gives a field by itself where its frame has no other one (§C.4.5.3), and a frame here has all lines: it has each of the field twice. -/
def Decoded.given : Decoded → Frame
  | .frame own => own
  | .field _ own => weave own own

/-- What a decoder keeps from one unit to the next. Where the three planes of a picture are coded apart there are three of them, each of which decodes the slices of one plane as if no others
were there (§8). -/
structure Decoder where
  own : State
  /-- The plane that it decodes, by `colour_plane_id`, when a stream has such pictures. -/
  plane : Option Int := none
  /-- The header of a picture of which another plane was there, and this one not yet. -/
  besides : Option Header := none
  /-- The header of the last slice of a picture that was not given yet. -/
  last : Option Header := none
  /-- The slices of that picture that are not decoded yet, from the first one in parts on: the parts of a slice can stand behind other slices (§7.4.1.2.5), so all is there only when the picture ends. -/
  held : List Held := []
  /-- The pictures that were not shown yet, by the numbers that the buffer of pictures has for them (§C.4). -/
  waiting : List (Int × Decoded) := []
  /-- A field that was shown before its frame was whole, with its number: it waits for the other one, which would be the next picture. -/
  half : Option (Int × Decoded) := none
  /-- What came since the last slice. -/
  standing : Standing := {}
  /-- Whether a sequence parameter set came that has the number of the active one and says something else. -/
  isChanged : Bool := false
  /-- The same for a picture parameter set, since the last slice: one that changes back is a change, too. -/
  isPictureChanged : Bool := false
  /-- `redundant_pic_cnt` of the last slice of a redundant picture behind this one. -/
  redundant : Int := 0
  /-- How many pictures have begun, two fields as two. -/
  begun : Nat := 0
  /-- What messages have said of the sequence that is active, up to its end (§D.2.29, unit 8; §D.2.31, unit 12; §D.2.32, unit 4). -/
  ofSequence : OfSequence := {}

/-- How a run ended. -/
def ended (s : Notation.State) : End Error := match s.signal, s.why with
  | .stopped, .input => .error (.refused "slice_data")
  | .stopped, .nothing f _ => if f.startsWith "section " then .unsupported f else .error (.undefined f)
  | .stopped, .refused f _ => .error (.refused f)
  | .stopped, .limit what => .limit what
  | .stopped, .unsupported what => .unsupported what
  | _, _ => .done

/-- What a sequence says of its colors (§E.2.1). A number for the matrix that is reserved says as little as 2 does. Where chroma samples stand is asked for 4:2:0 alone. [H.264: E.2.1/25, 28,
38, 44, 115] -/
def colorsSaid (l : Linked) (s : Notation.State) : Option Signals := do
  let number (x : String) := (l.number x s).map (·.toNat)
  let (transfer, matrix) := (← number "transfer_characteristics", ← number "matrix_coefficients")
  let place (x : String) := if number "chroma_loc_info_present_flag" == some 1 && number "chroma_format_idc" == some 1 then number x else none
  let (top, bottom) := (place "chroma_sample_loc_type_top_field", place "chroma_sample_loc_type_bottom_field")
  return { primaries := ← number "colour_primaries", transfer := knownTransfer transfer
           matrix := if matrix = 3 || matrix > 17 then 2 else matrix, isFull := number "video_full_range_flag" == some 1, chromaPlace := top
           chromaPlaceBelow := if bottom == top then none else bottom }

/-- The picture that is decoded, without what is cut off at its edges (§7.4.2.1.1). None when a sample of it was never written. A field has half of the lines, and of those that are cut off. One
plane of three that are coded apart is at its place among empty ones. [H.264: 7.4.2.1.1/133, 136, 137; C.2.2/20] -/
def picture (l : Linked) (s : Notation.State) : Option Decoded := do
  let number (x : String) := (l.number x s).map (·.toNat)
  let format ← number "ChromaArrayType"
  let (width, height) := (← (number "CroppedWidth").filter (· > 0), ← (number "CroppedHeight").filter (· > 0))
  let (left, top) := ((← number "CropUnitX") * (← number "frame_crop_left_offset"), (← number "CropUnitY") * (← number "frame_crop_top_offset"))
  let isField := number "field_pic_flag" == some 1
  let (top, height) := if isField then (top / 2, height / 2) else (top, height)
  let (subX, subY) := (if format = 1 || format = 2 then 1 else 0, if format = 1 then 1 else 0)
  let bitDepth ← number "BitDepth_Y"
  -- Where the planes are coded apart, or there is no chroma, the depth of luma is that of all samples (§7.4.2.1.1, units 53 and 54).
  let chromaDepth? := (number "BitDepth_C").filter fun depth => format > 0 && depth != bitDepth
  let arrays := l.array "Sprime" s
  let plane (index left top width height : Nat) : Option Plane := do
    let own := arrays.array index
    let samples ← (List.range height).foldlM (init := Array.emptyWithCapacity (width * height)) fun out (y : Nat) =>
      (List.range width).foldlM (init := out) fun out (x : Nat) =>
        let v := (own.array (left + x : Nat)).number (top + y : Nat)
        if v = nothing then none else some (out.push v.toNat.toUInt16)
    return { width, height, samples }
  let first ← plane 0 left top width height
  let more ← if format = 0 then pure #[] else do
    let (w, h) := (width >>> subX, height >>> subY)
    pure #[← plane 1 (left >>> subX) (top >>> subY) w h, ← plane 2 (left >>> subX) (top >>> subY) w h]
  let signals ← colorsSaid l s
  let planes := match number "separate_colour_plane_flag", number "colour_plane_id" with
    | some 1, some own => (Array.range 3).map fun i => if i = own then first else default
    | _, _ => #[first] ++ more
  -- 0 and 0 where nobody says it (§E.2.1, unit 12).
  let sampleShape? := (number "SampleWidth").bind fun w => (number "SampleHeight").bind fun h => if w = 0 || h = 0 then none else some (w, h)
  let own : Frame := { bitDepth, subX, subY, planes, signals, chromaDepth?, sampleShape? }
  return if isField then .field (number "bottom_field_flag" == some 1) own else .frame own

/-- A new picture: its order count is known, frames stand in for the numbers that were left out before it (§8.2.1, §8.2.5.2), no sample of it is written yet, and none of its macroblocks is
decoded. -/
def beginning_of_picture (l : Linked) (s : Notation.State) : Notation.State := l.clear "SliceOf" (l.clear "Sprime" (l.call "begin_picture" [] s))

/-- spec 068 FR9: no sample of a picture is one of the picture before it: where it begins there are none, and `picture` gives none that is not there. -/
theorem samples_begin_anew (l : Linked) (s : Notation.State) : l.array "Sprime" (beginning_of_picture l s) = .empty :=
  l.array_clear_other _ _ _ (l.array_clear _ _)

/-- spec 068 FR9: and none of its macroblocks was there yet. -/
theorem macroblocks_begin_anew (l : Linked) (s : Notation.State) : l.array "SliceOf" (beginning_of_picture l s) = .empty := l.array_clear _ _

/-- What the buffer of pictures has shown in this run (§C.4), in its order, and which pictures still wait there. One that is not to be shown any more is in neither. A field that is the last
picture waits for the next one, which can be the other field of its frame: a picture with another number gives it free, and so does one that is shown after it. -/
def fromBuffer (l : Linked) (s : Notation.State) (d : Decoder) : List (Int × Frame) × Decoder :=
  let (used, needed, numbers) := (l.array "IsUsed" s, l.array "IsNeeded" s, l.array "NumberOf" s)
  let isThere (number : Int) : Bool := (List.range 16).any fun (i : Nat) => used.number i = 1 && needed.number i = 1 && numbers.number i = number
  let last := l.number "PictureCount" s
  let given (own : Int × Decoded) : Int × Frame := (own.1, own.2.given)
  let (before, half) := match d.half with
    | some own => if some own.1 == last then ([], d.half) else ([given own], none)
    | none => ([], none)
  let all := s.shown.toList.filterMap fun own => own.1.head?.bind fun number => (d.waiting.lookup number).map fun own => (number, own)
  let (frames, half) := all.foldl (init := (before, half)) fun (out, half) (number, own) =>
    let out := if half.any (·.1 != number) then out ++ half.toList.map given else out
    match own with
    | .field .. => if some number == last then (out, some (number, own)) else (out ++ [given (number, own)], none)
    | .frame own => (out ++ [(number, own)], none)
  (frames, { d with waiting := d.waiting.filter (isThere ·.1), half })

/-- Run a function that works on the buffer of pictures: the decoder behind it, with what was shown, each by the number of its picture, and how that ended. -/
def onBuffer (l : Linked) (f : String) (d : Decoder) : Decoder × List (Int × Frame) × End Error :=
  let s := l.call f [] { d.own.own with signal := .on, why := .none, shown := #[] }
  let (frames, d) := fromBuffer l s d
  ({ d with own.own := { s with shown := #[] } }, frames, ended s)

/-- Decode a slice whose NAL unit was read, from the first bit on of what that carries: its header once more, for now the picture has begun, its data, and the bits behind them. One in parts has the
two with its levels before it (§8.2.3). -/
def readSlice (l : Linked) (parts : Option (ByteArray × ByteArray)) (s : Notation.State) : Notation.State := match parts with
  | none => run l "rbsp" [] s.input s
  | some (intra, inter) => run l "slice_in_parts" [intra.size, inter.size, s.input.size] (intra ++ inter ++ s.input) s

/-- Decode the slices that wait, in the order in which they came. -/
def settle (l : Linked) (d : Decoder) : Decoder :=
  let own := d.held.foldl (init := d.own.own) fun s slice =>
    if s.signal != .on then s else
      let s := run l "nal_unit" [slice.data.size] slice.data s
      if s.signal != .on then s else
        readSlice l (slice.number.map fun _ => (slice.intra.getD .empty, slice.inter.getD .empty)) { s with input := payload l s }
  { d with own.own := { own with shown := #[] }, held := [] }

/-- A part with levels goes to its slice, which came before it, and that of the intra macroblocks before the other one. Where slices have an order, the parts of one stand directly behind each other
(§7.4.1.2.5, which says it once more for planes that are coded apart): then `before` is the type of the unit before this one. -/
def attach (l : Linked) (type before : Nat) (number : Option Int) (part : ByteArray) (d : Decoder) : Decoder × End Error :=
  let refused (place : String) : Decoder × End Error := (d, .error (.refused place))
  let (first, second, third) := if d.plane.isSome then ("7.4.1.2.5/20", "7.4.1.2.5/21", "7.4.1.2.5/22") else ("7.4.1.2.5/16", "7.4.1.2.5/17", "7.4.1.2.5/18")
  let (behind, others) := d.held.reverse.span fun own => own.number.isNone || own.number != number
  match others with
  | [] => refused (if type = 3 then "7.4.1.2.5/11" else "7.4.1.2.5/12")
  | own :: others =>
    let isNext := (l.asked "allows_any_order" [] d.own.own).1 == some 1 || behind.isEmpty && (before = 2 || before = 3)
    let put (own : Held) : Decoder × End Error := ({ d with held := others.reverse ++ own :: behind.reverse }, .done)
    if type = 3 then
      if own.inter.isSome then refused "7.4.1.2.5/13"
      else if own.intra.isSome then refused "7.4.2.9.2/13"
      else if !isNext then refused first
      else put { own with intra := some part }
    else if own.inter.isSome then refused "7.4.2.9.3/8"
    else if !isNext then refused (if own.intra.isSome then third else second)
    else put { own with inter := some part }

/-- The picture that is open, when there is one, goes into the buffer behind its deblocking filter (§8.7), which looks at all of its macroblocks. It comes out when its turn is, or never when
a later picture says so (§C.4.4). A sample that no macroblock has written is an error, and not a picture less. [H.264: A.2.8/17; A.2.9/14; A.2.10/14; A.2.11/9] -/
def close (l : Linked) (d : Decoder) : Decoder × List (Int × Frame) × End Error :=
  -- A picture has each macroblock in all three planes (§6.3).
  if d.last.isNone then (d, [], if d.besides.isSome then .error (.refused "6.3/11") else .done) else
    let d := settle l { d with last := none }
    if d.own.own.signal != .on then (d, [], ended d.own.own) else
    if (picture l d.own.own).isNone then (d, [], .error (.undefined "picture")) else
      let s := l.call "process_8_7" [] d.own.own
      let d := { d with own.own := s }
      if s.signal != .on then (d, [], ended s) else match picture l s, l.number "PictureCount" s with
        | some own, some number =>
          -- When the first field of its frame was there before, the second one has its number: that one waits there, or has been shown.
          let own := own.preferring d.ofSequence.transfer
          let own := ((d.waiting.lookup number).orElse fun _ => d.half.bind fun half => if half.1 == number then some half.2 else none).elim own (·.with own)
          onBuffer l "end_picture" { d with waiting := (number, own) :: d.waiting.filter (·.1 != number) }
        | _, _ => (d, [], .error (.undefined "picture"))

/-- A slice of a plane that this decoder has nothing to do with, as it was read (`s`): the first one of another picture ends the one before it, and nothing else of it is kept but that the
picture is there. The slices of the planes stand in any order to each other (§7.4.1.2.5). -/
def passOver (l : Linked) (data : ByteArray) (s : State) (d : Decoder) : Decoder × List (Int × Frame) × End Error :=
  let header := Header.of l s.own
  match d.last with
  | some last =>
    if !last.differs header then ({ d with own.before := 1 }, [], .done) else
      let (d, frames, end_) := close l d
      ({ d with own := { (unit l data d.own).1 with before := 1 }, besides := some header }, frames, end_)
  | none =>
    if d.besides.any (·.differs header) then (d, [], .error (.refused "6.3/11"))
    else ({ d with own := { s with before := 1 }, besides := some header }, [], .done)

/-- Whether a picture parameter set is kept although it does not fit the sequence that is there: its own one can still come (§7.4.1.2.1), and whether they fit is asked when a slice refers to them.
`s` is what is known behind it, and `left` what it leaves itself. -/
def isForLater (l : Linked) (s : State) (left : Notation.State) (type : Nat) : Bool := type = 8 && s.pictures.head?.any (·.2 == payload l left)

/-- Which condition on what came before it a slice does not keep to. In the slices of one picture the parameter sets stay what they are, and up to the next IDR picture the sequence does; no
parameter set says something else under the number of an active one (§7.4.1.2.1); behind the end of a sequence a new one begins (§7.4.1.2.2); behind a slice of a redundant picture there is none
of the first one; and what fills, and types of units without a meaning, do not stand before a picture (§7.4.1.2.3). [H.264: 7.4.2.5/1] -/
def wrongBefore (d : Decoder) (before : Standing) (s : State) (isNew isIdr : Bool) : Option String :=
  let sequence (s : State) := s.active.map (·.1)
  if !isNew && (d.isPictureChanged || s.active != d.own.active) then some "7.4.1.2.1/10"
  else if !isNew then if d.redundant > 0 then some "7.4.1.2.3/20" else none
  else if before.isTooEarly then some "7.4.1.2.3/26"
  else if isIdr then none
  else if d.isChanged then some "7.4.1.2.1/22"
  else if d.own.active.isSome && sequence s != sequence d.own then some "7.4.1.2.1/20"
  else if before.hasEnded then some "7.4.1.2.2/7" else none

/-- Whether a list of parameter sets has one in front with the number of the active one and other bytes: what the list was before it and is behind it. Its number is one of its bytes, so no two
with other numbers have the same. -/
def isOtherThan (active : ByteArray) (before : List (Int × ByteArray)) : List (Int × ByteArray) → Bool
  | (number, own) :: _ => before.lookup number == some active && own != active
  | [] => false

/-- Whether a unit was a sequence parameter set that says something else than the active one under its number: what is known before it and behind it. -/
def changes (before s : State) (type : Nat) : Bool := type = 7 && before.active.any fun active => isOtherThan active.1 before.sequences s.sequences

/-- The same for a picture parameter set. -/
def changesPicture (before s : State) (type : Nat) : Bool := type = 8 && before.active.any fun active => isOtherThan active.2 before.pictures s.pictures

/-- One NAL unit whose place in the order of units is right, and the pictures that come out with it, each by its number: a slice of another picture ends the one before it, and so does a unit that
stands behind a picture. The slices of a picture can come in any order (§7.4.3); each begins with the macroblock that it names, and one that was there already is refused (`macroblock_layer`).
[H.264: 3/203; 7.4.1.2.2/5] -/
def decodeInOrder (l : Linked) (data : ByteArray) (before : Standing) (d : Decoder) : Decoder × List (Int × Frame) × End Error :=
  let isNone := passesOver d.own data
  let (s, left) := unit l data d.own
  let type := (byte data 0).elim 0 (·.toNat % 32)
  if left.signal != .on && !isForLater l s left type then
    -- The picture before a unit that can't be read is given when it is whole: an error keeps what was there before it.
    let (closed, frames, end_) := close l d
    if end_ == .done then (closed, frames, ended left) else ({ d with last := none, held := [] }, [], ended left)
  else if isNone then ({ d with own := s }, [], .done)
  else if endsPicture type then
    let (d, frames, end_) := close l d
    ({ d with own := (unit l data d.own).1 }, frames, end_)
  else if type = 0 || type > 5 then
    ({ d with own := s, isChanged := d.isChanged || changes d.own s type, isPictureChanged := d.isPictureChanged || changesPicture d.own s type }, [], .done)
  else if d.plane.any fun own => l.number "separate_colour_plane_flag" left == some 1 && l.number "colour_plane_id" left != some own then
    if type = 3 || type = 4 then ({ d with own.before := 1 }, [], .done) else passOver l data s d
  -- A slice of a redundant picture, which is there for the case that the first one is lost: it stands behind a slice of that, and a decoder may leave it out (§7.4.3). Then everything is
  -- as it was before.
  else if (l.number "redundant_pic_cnt" left).any (· > 0) then
    let own := (l.number "redundant_pic_cnt" left).getD 0
    ({ d with own.before := type, redundant := own }, [],
      if d.last.isNone then .error (.refused "7.4.3/91") else if own < d.redundant then .error (.refused "7.4.1.2.3/21") else .done)
  else if type = 3 || type = 4 then
    -- It is a part of a reference picture when its slice is (§7.4.1).
    let isOther := d.last.any fun own => (own.reference == some 0) != (l.number "nal_ref_idc" left == some 0)
    let (d, end_) := attach l type d.own.before (l.number "slice_id" left) left.input { d with own := s }
    (d, [], if isOther && end_ == .done then .error (.refused "7.4.1/15") else end_)
  else
    let header := Header.of l left
    let isNew := d.last.all header.differs
    let isBehind := isNew && d.last.isSome
    if d.last.isNone && d.besides.any (·.differs header) then ({ d with own := s }, [], .error (.refused "6.3/11")) else
    let wrong := wrongBefore d before s isNew (header.isIdr == some 1)
    -- What the last picture leaves is there before this unit, which is read again behind it.
    let (d, frames, end_) := if isBehind then close l d else (d, [], .done)
    if end_ != .done then (d, frames, end_) else
    if let some place := wrong then ({ d with own := s, last := none }, frames, .error (.refused place)) else
    let d := if isNew then { d with redundant := 0, isChanged := false, isPictureChanged := false, begun := d.begun + 1 } else d
    -- A sequence begins with an IDR picture, and with nothing that was said of the one before it.
    let d := if isNew then { d with ofSequence := s.said.foldl OfSequence.hear (if header.isIdr == some 1 then {} else d.ofSequence) } else d
    let (s, left) := if isBehind then unit l data d.own else (s, left)
    -- A stream can begin at a picture that a message calls a point of recovery (§D.2.8).
    let recovers := isNew && d.begun = 1 && s.said.any (· matches .recovery ..)
    let left := if recovers then (l.set "Begins_At_Recovery" 1 left).getD left else left
    let own := if isNew then beginning_of_picture l { left with shown := #[] } else left
    let (more, d) := if isNew then fromBuffer l own d else ([], d)
    let own := { own with shown := #[] }
    let d : Decoder := { d with own := { s with own }, last := some header, besides := none, held := if isNew then [] else d.held }
    if own.signal != .on then (d, frames ++ more, ended own)
    else if type = 2 || !d.held.isEmpty then
      let number := if type = 2 then l.number "slice_id" own else none
      -- No other slice of the picture has its number (§7.4.2.9.1).
      let isThere := number.isSome && d.held.any (·.number == number)
      let place := if d.plane.isSome then "7.4.2.9.1/11" else "7.4.2.9.1/8"
      ({ d with held := d.held ++ [{ data, number }] }, frames ++ more, if isThere then .error (.refused place) else .done)
    else
      let own := readSlice l none own
      ({ d with own.own := own }, frames ++ more, ended own)

/-- One NAL unit: its bytes, its place among the others, and what it does there. [H.264: C.2.2/5] -/
def decodeUnit (l : Linked) (data : ByteArray) (d : Decoder) : Decoder × List (Int × Frame) × End Error :=
  let wrong (place : String) : Decoder × List (Int × Frame) × End Error :=
    -- The picture before it is given when it is whole.
    let (closed, frames, end_) := close l d
    if end_ == .done then (closed, frames, .error (.refused place)) else ({ d with last := none, held := [] }, [], .error (.refused place))
  match wrongBytes data, d.standing.next ((byte data 0).elim 0 (·.toNat % 32)) with
  | some place, _ => wrong place
  | none, .error place => wrong place
  | none, .ok standing => decodeInOrder l data d.standing { d with standing }

/-- The end of a stream: the picture that is open, unless something was wrong before, and then all pictures that wait, in their order. What is wrong with that order ends it, too. -/
def finish (l : Linked) (d : Decoder) (before : End Error) : Decoder × List (Int × Frame) × End Error :=
  let (d, frames, end_) := if before != .done then (d, [], before) else close l d
  -- Before the first picture there is no buffer.
  let (d, rest, last) := if d.waiting.isEmpty then (d, [], .done) else onBuffer l "flush" d
  (d, frames ++ rest ++ d.half.toList.map (fun own => (own.1, own.2.given)), if end_ == .done then last else end_)

/-- The decoders of a stream: one, or one for each plane when one of its sequences has pictures in three planes. -/
def decoders (l : Linked) (all : List ByteArray) : List Decoder :=
  let isApart (data : ByteArray) : Bool :=
    (byte data 0).any (·.toNat % 32 = 7) && l.number "separate_colour_plane_flag" (unit l data (beginning l)).2 == some 1
  if all.any isApart then [0, 1, 2].map fun plane => { own := beginning l, plane := some plane } else [{ own := beginning l }]

/-- One picture of what the decoders have for it: each has the plane with its own number, or all of them where a sequence has whole pictures. -/
def join (first : Frame) (all : List Frame) : Frame :=
  { first with planes := (Array.range first.planes.size).filterMap fun i => (all[i]?.getD first).planes[i]? }

/-- The pictures that all decoders have given, in the order of the first one, and what still waits for another plane. -/
def joined (all : List (List (Int × Frame))) : List Frame × List (List (Int × Frame)) :=
  let found : List (Int × Frame) := (all.headD []).filterMap fun (number, own) => (all.mapM (List.lookup number)).map fun planes => (number, join own planes)
  (found.map (·.2), all.map fun waiting => waiting.filter fun own => !found.any (·.1 == own.1))

/-- What each decoder does, and how the first of them ended that did not end well. -/
def together (run : Decoder → Decoder × List (Int × Frame) × End Error) (all : List Decoder) : List Decoder × List (List (Int × Frame)) × End Error :=
  let ran := all.map run
  let end_ := ((ran.map (·.2.2)).find? (· != .done)).getD .done
  let frames := ran.map (·.2.1)
  (ran.map (·.1), frames, end_)

/-- Something made of the pictures of some NAL units, one after the other as they come out, up to the first unit that does not end well. With the program that has the text's conditions, a stream
that does not keep to one of them ends there; the pictures before that come out all the same. [H.264: 7.4.1.2/4] -/
def foldUnits {α : Type} (l : Linked) (all : List ByteArray) (give : α → Frame → α) (start : α) : α × End Error :=
  let first := decoders l all
  let (own, waiting, out, end_) := all.foldl (init := (first, first.map fun _ => [], start, (.done : End Error))) fun (own, waiting, out, end_) data =>
    if end_ matches .done then
      let (own, more, end_) := together (decodeUnit l data) own
      let (frames, waiting) := joined (waiting.zipWith (· ++ ·) more)
      (own, waiting, frames.foldl give out, end_)
    else (own, waiting, out, end_)
  let (_, more, last) := together (finish l · end_) own
  let (frames, left) := joined (waiting.zipWith (· ++ ·) more)
  (frames.foldl give out, if last == .done && left.any (!·.isEmpty) then .error (.undefined "picture") else last)

/-- The same of a byte stream (§B). -/
def foldFrames {α : Type} (l : Linked) (stream : ByteArray) (give : α → Frame → α) (start : α) : α × End Error := foldUnits l (units stream) give start

/-- The pictures of some NAL units, as a file has them that says the length of each, and how they ended. [H.264: C.4/2] -/
def decodeUnits (l : Linked) (all : List ByteArray) : List Frame × End Error :=
  let (frames, end_) := foldUnits l all (fun all frame => frame :: all) []
  (frames.reverse, end_)

/-- The pictures of a byte stream, and how it ended. -/
def decode (l : Linked) (stream : ByteArray) : List Frame × End Error := decodeUnits l (units stream)

end Codecs.H264
