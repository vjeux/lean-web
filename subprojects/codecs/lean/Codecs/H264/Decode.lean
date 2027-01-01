import Codecs.Decoded
import Codecs.Frame
import Codecs.H264.Read

/-!
# H.264, decoded

`codecs-notation` makes a program of H.264's specification (spec 068 FR9, FR21). Here its slices are read with their macroblocks, and what comes out is a picture. What is by
hand is where one picture ends and the next one begins, and in which order they are shown.

There are intra pictures with codes of variable length so far, which come out in the order of their counts (§8.2.1, §C.4). Whatever else a stream needs stops as `unsupported` with the
section of the text that is not here.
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

/-- Whether two slices that follow each other are of two pictures (§7.4.1.2.4). -/
def Header.differs (a b : Header) : Bool :=
  a.frame != b.frame || a.parameters != b.parameters || a.isField != b.isField
    || (a.isBottom.isSome && b.isBottom.isSome && a.isBottom != b.isBottom)
    || (a.reference != b.reference && (a.reference == some 0 || b.reference == some 0))
    || (a.orderKind == b.orderKind && a.orders != b.orders)
    || a.isIdr != b.isIdr || (a.isIdr == some 1 && b.isIdr == some 1 && a.idr != b.idr)

/-- Whether a unit of this type stands behind the last slice of a picture (§7.4.1.2.3): messages, a delimiter, and the ends of a sequence and of a stream. Parameter sets can stand between
two slices, too, and there the next slice says whether it is of another picture. -/
def endsPicture (type : Nat) : Bool := type = 6 || 9 ≤ type && type ≤ 11

/-- What a decoder keeps from one unit to the next. -/
structure Decoder where
  own : State
  /-- The header of the last slice of a picture that was not given yet. -/
  last : Option Header := none
  /-- The pictures that were not shown yet, by the numbers that the buffer of pictures has for them (§C.4). -/
  waiting : List (Int × Frame) := []

/-- How a run ended. -/
def ended (s : Notation.State) : End Error := match s.signal, s.why with
  | .stopped, .input => .error (.refused "slice_data")
  | .stopped, .nothing f _ => if f.startsWith "section " then .unsupported f else .error (.undefined f)
  | .stopped, .refused f _ => .error (.refused f)
  | .stopped, .limit what => .limit what
  | .stopped, .unsupported what => .unsupported what
  | _, _ => .done

/-- What a stream needs that is not here yet, by the section of the text. -/
def missing (l : Linked) (type : Nat) (s : Notation.State) : Option String :=
  let is (x : String) := (l.number x s).any (· != 0)
  -- A slice in three parts.
  if 2 ≤ type && type ≤ 4 then some "7.3.2.9"
  -- What direct prediction takes from the second list, and SP and SI slices have transforms of their own.
  else if (l.number "slice_type" s).any (· % 5 = 1) then some "8.4.1.2"
  else if (l.number "slice_type" s).any (· % 5 > 2) then some "8.6"
  -- A frame here has one depth for all of its planes.
  else if is "ChromaArrayType" && l.number "BitDepth_Y" s != l.number "BitDepth_C" s then some "7.4.2.1.1"
  else if is "entropy_coding_mode_flag" then some "9.3"
  else if is "num_slice_groups_minus1" then some "8.2.2.1"
  -- Two fields that make one frame.
  else if is "field_pic_flag" then some "C.4.5.1"
  -- Pairs of macroblocks, each of a frame or of its two fields.
  else if is "MbaffFrameFlag" then some "6.4.10"
  else if is "separate_colour_plane_flag" then some "8"
  else none

/-- The picture that is decoded, without what is cut off at its edges (§7.4.2.1.1). None when a sample of it was never written. -/
def picture (l : Linked) (s : Notation.State) : Option Frame := do
  let number (x : String) := (l.number x s).map (·.toNat)
  let format ← number "ChromaArrayType"
  let (width, height) := (← (number "CroppedWidth").filter (· > 0), ← (number "CroppedHeight").filter (· > 0))
  let (left, top) := ((← number "CropUnitX") * (← number "frame_crop_left_offset"), (← number "CropUnitY") * (← number "frame_crop_top_offset"))
  let (subX, subY) := (if format = 1 || format = 2 then 1 else 0, if format = 1 then 1 else 0)
  let bitDepth ← number "BitDepth_Y"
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
  let place := if number "chroma_loc_info_present_flag" == some 1 then number "chroma_sample_loc_type_top_field" else none
  let signals := { primaries := ← number "colour_primaries", transfer := ← number "transfer_characteristics", matrix := ← number "matrix_coefficients"
                   isFull := number "video_full_range_flag" == some 1, chromaPlace := place }
  return { bitDepth, subX, subY, planes := #[first] ++ more, signals }

/-- A new picture: its order count is known, frames stand in for the numbers that were left out before it (§8.2.1, §8.2.5.2), no sample of it is written yet, and none of its macroblocks is
decoded. -/
def beginning_of_picture (l : Linked) (s : Notation.State) : Notation.State := l.clear "SliceOf" (l.clear "Sprime" (l.call "begin_picture" [] s))

/-- spec 068 FR9: no sample of a picture is one of the picture before it: where it begins there are none, and `picture` gives none that is not there. -/
theorem samples_begin_anew (l : Linked) (s : Notation.State) : l.array "Sprime" (beginning_of_picture l s) = .empty :=
  l.array_clear_other _ _ _ (l.array_clear _ _)

/-- spec 068 FR9: and none of its macroblocks was there yet. -/
theorem macroblocks_begin_anew (l : Linked) (s : Notation.State) : l.array "SliceOf" (beginning_of_picture l s) = .empty := l.array_clear _ _

/-- What the buffer of pictures has shown in this run (§C.4), in its order, and which pictures still wait there. One that is not to be shown any more is in neither. -/
def fromBuffer (l : Linked) (s : Notation.State) (waiting : List (Int × Frame)) : List Frame × List (Int × Frame) :=
  let (used, needed, numbers) := (l.array "IsUsed" s, l.array "IsNeeded" s, l.array "NumberOf" s)
  let isThere (number : Int) : Bool := (List.range 16).any fun (i : Nat) => used.number i = 1 && needed.number i = 1 && numbers.number i = number
  (s.shown.toList.filterMap fun own => own.1.head?.bind fun number => waiting.lookup number, waiting.filter (isThere ·.1))

/-- Run a function that works on the buffer of pictures: the decoder behind it, with what was shown and how that ended. -/
def onBuffer (l : Linked) (f : String) (d : Decoder) : Decoder × List Frame × End Error :=
  let s := l.call f [] { d.own.own with signal := .on, why := .none, shown := #[] }
  let (frames, waiting) := fromBuffer l s d.waiting
  ({ d with own.own := { s with shown := #[] }, waiting }, frames, ended s)

/-- The picture that is open, when there is one, goes into the buffer behind its deblocking filter (§8.7), which looks at all of its macroblocks. It comes out when its turn is, or never when
a later picture says so (§C.4.4). A sample that no macroblock has written is an error, and not a picture less. -/
def close (l : Linked) (d : Decoder) : Decoder × List Frame × End Error :=
  if d.last.isNone then (d, [], .done) else
    let d := { d with last := none }
    if (picture l d.own.own).isNone then (d, [], .error (.undefined "picture")) else
      let s := l.call "process_8_7" [] d.own.own
      let d := { d with own.own := s }
      if s.signal != .on then (d, [], ended s) else match picture l s, l.number "PictureCount" s with
        | some own, some number => onBuffer l "end_picture" { d with waiting := (number, own) :: d.waiting }
        | _, _ => (d, [], .error (.undefined "picture"))

/-- One NAL unit, and the pictures that come out with it: a slice of another picture ends the one before it, and so does a unit that stands behind a picture. The slices of a picture can come
in any order (§7.4.3); each begins with the macroblock that it names, and one that was there already is refused (`macroblock_layer`). -/
def decodeUnit (l : Linked) (data : ByteArray) (d : Decoder) : Decoder × List Frame × End Error :=
  let isNone := passesOver d.own data
  let (s, left) := unit l data d.own
  let type := (byte data 0).elim 0 (·.toNat % 32)
  if left.signal != .on then
    -- The picture before a unit that can't be read is given when it is whole: an error keeps what was there before it.
    let (closed, frames, end_) := close l d
    if end_ == .done then (closed, frames, ended left) else ({ d with last := none }, [], ended left)
  else if isNone then ({ d with own := s }, [], .done)
  else if endsPicture type then
    let (d, frames, end_) := close l d
    ({ d with own := (unit l data d.own).1 }, frames, end_)
  else if type = 0 || type > 5 then ({ d with own := s }, [], .done)
  -- A slice of a redundant picture, which is there for the case that the first one is lost: it stands behind a slice of that, and a decoder may leave it out (§7.4.3). Then everything is
  -- as it was before.
  else if (type = 1 || type = 5) && (l.number "redundant_pic_cnt" left).any (· > 0) then
    ({ d with own.before := type }, [], if d.last.isNone then .error (.refused "7.4.3/91") else .done)
  else
    let header := Header.of l left
    let isNew := d.last.all header.differs
    let isBehind := isNew && d.last.isSome
    -- The parameter sets of a picture stay what they are in all of its slices (§7.4.1.2.1).
    if !isNew && s.active != d.own.active then ({ d with own := s }, [], .error (.refused "7.4.1.2.1/10")) else
    -- What the last picture leaves is there before this unit, which is read again behind it.
    let (d, frames, end_) := if isBehind then close l d else (d, [], .done)
    if end_ != .done then (d, frames, end_) else
    let (s, left) := if isBehind then unit l data d.own else (s, left)
    match missing l type left with
    | some «section» => ({ d with own := s }, frames, .unsupported «section»)
    | none =>
      let own := if isNew then beginning_of_picture l { left with shown := #[] } else left
      let (more, waiting) := if isNew then fromBuffer l own d.waiting else ([], d.waiting)
      let own := if own.signal = .on then l.call "slice_data" [] { own with shown := #[] } else own
      ({ own := { s with own }, last := some header, waiting }, frames ++ more, ended own)

/-- The end of a stream: the picture that is open, unless something was wrong before, and then all pictures that wait, in their order. -/
def finish (l : Linked) (d : Decoder) (before : End Error) : Decoder × List Frame × End Error :=
  let (d, frames, end_) := if before != .done then (d, [], before) else close l d
  -- Before the first picture there is no buffer.
  if d.waiting.isEmpty then (d, frames, end_) else
    let (d, rest, _) := onBuffer l "flush" d
    (d, frames ++ rest, end_)

/-- A byte stream, up to the first unit that does not end well. With the program that has the text's conditions, a stream that does not keep to one of them ends there; the pictures before
that come out all the same. -/
def decode (l : Linked) (stream : ByteArray) : List Frame × End Error :=
  let first : Decoder := { own := beginning l }
  let (d, frames, end_) := (units stream).foldl (init := (first, ([] : List Frame), (.done : End Error))) fun (d, frames, end_) data =>
    if end_ matches .done then
      let (d, own, end_) := decodeUnit l data d
      (d, frames ++ own, end_)
    else (d, frames, end_)
  let (_, last, end_) := finish l d end_
  (frames ++ last, end_)

end Codecs.H264
