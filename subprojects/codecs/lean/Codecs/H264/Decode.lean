import Codecs.Decoded
import Codecs.Frame
import Codecs.H264.Read

/-!
# H.264, decoded

`codecs-notation` makes a program of H.264's specification (spec 068 FR9, FR21). Here its slices are read with their macroblocks, and what comes out is a picture. What is by
hand is where one picture ends and the next one begins, and in which order they are shown.

There are intra pictures with codes of variable length so far. Whatever else a stream needs stops as `unsupported` with the section of the text that is not here.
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
  /-- Whether there was a picture before. -/
  isLater : Bool := false

/-- How a run ended. -/
def ended (s : Notation.State) : End Error := match s.signal, s.why with
  | .stopped, .input => .error (.refused "slice_data")
  | .stopped, .nothing f _ => if f.startsWith "section " then .unsupported f else .error (.undefined f)
  | .stopped, .refused f _ => .error (.refused f)
  | .stopped, .limit what => .limit what
  | .stopped, .unsupported what => .unsupported what
  | _, _ => .done

/-- What a stream needs that is not here yet, by the section of the text; `isLater` for a picture that is not the first one. -/
def missing (l : Linked) (type : Nat) (isLater : Bool) (s : Notation.State) : Option String :=
  let is (x : String) := (l.number x s).any (· != 0)
  -- A slice in three parts.
  if 2 ≤ type && type ≤ 4 then some "7.3.2.9"
  -- P and B slices look at other pictures, and SP and SI slices have transforms of their own.
  else if (l.number "slice_type" s).any (· % 5 < 2) then some "8.4"
  else if (l.number "slice_type" s).any (· % 5 != 2) then some "8.6"
  -- Only pictures that begin anew are shown in the order in which they are decoded.
  else if type != 5 then some "8.2.1"
  -- Another picture for the case that the first one is lost.
  else if is "redundant_pic_cnt" then some "7.4.3"
  -- Pictures that were not shown yet are not to be shown any more: which ones these are, the buffer of pictures says.
  else if isLater && is "no_output_of_prior_pics_flag" then some "C.4.4"
  -- A frame here has one depth for all of its planes.
  else if is "ChromaArrayType" && l.number "BitDepth_Y" s != l.number "BitDepth_C" s then some "7.4.2.1.1"
  else if is "entropy_coding_mode_flag" then some "9.3"
  else if is "num_slice_groups_minus1" then some "8.2.2.1"
  else if !is "frame_mbs_only_flag" then some "8.2.1"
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

/-- A new picture: no sample of it is written yet, and none of its macroblocks is decoded. -/
def beginning_of_picture (l : Linked) (s : Notation.State) : Notation.State := l.clear "SliceOf" (l.clear "Sprime" s)

/-- spec 068 FR9: no sample of a picture is one of the picture before it: where it begins there are none, and `picture` gives none that is not there. -/
theorem samples_begin_anew (l : Linked) (s : Notation.State) : l.array "Sprime" (beginning_of_picture l s) = .empty :=
  l.array_clear_other _ _ _ (l.array_clear _ _)

/-- spec 068 FR9: and none of its macroblocks was there yet. -/
theorem macroblocks_begin_anew (l : Linked) (s : Notation.State) : l.array "SliceOf" (beginning_of_picture l s) = .empty := l.array_clear _ _

/-- The picture that is open, when there is one, behind its deblocking filter (§8.7), which looks at all of its macroblocks, and what a decoder keeps of it. A sample that none of them
has written is an error, and not a picture less. -/
def close (l : Linked) (s : Notation.State) (isOpen : Bool) : Notation.State × List Frame × End Error :=
  if !isOpen then (s, [], .done) else
    if (picture l s).isNone then (s, [], .error (.undefined "picture")) else
      let s := l.call "process_8_7" [] s
      if s.signal != .on then (s, [], ended s) else match picture l s with
        | some own => (s, [own], .done)
        | none => (s, [], .error (.undefined "picture"))

/-- One NAL unit, and the picture that it ends: a slice of another picture ends the one before it, and so does a unit that stands behind a picture. The slices of a picture can come in
any order (§7.4.3); each begins with the macroblock that it names, and one that was there already is refused (`macroblock_layer`). -/
def decodeUnit (l : Linked) (data : ByteArray) (d : Decoder) : Decoder × List Frame × End Error :=
  let isNone := passesOver d.own data
  let (s, left) := unit l data d.own
  let type := (byte data 0).elim 0 (·.toNat % 32)
  if left.signal != .on then ({ d with own := s }, [], ended left)
  else if isNone then ({ d with own := s }, [], .done)
  else if endsPicture type then
    let (own, done, end_) := close l d.own.own d.last.isSome
    ({ d with own := (unit l data { d.own with own }).1, last := none }, done, end_)
  else if type = 0 || type > 5 then ({ d with own := s }, [], .done)
  else
    let header := Header.of l left
    let isNew := d.last.all header.differs
    -- What the last picture leaves is there before this unit, which is read again behind it.
    let (own, done, end_) := close l d.own.own (isNew && d.last.isSome)
    let (s, left) := if isNew && d.last.isSome then unit l data { d.own with own } else (s, left)
    if end_ != .done then ({ d with own := s, last := none }, done, end_) else
    -- The parameter sets of a picture stay what they are in all of its slices (§7.4.1.2.1).
    if !isNew && s.active != d.own.active then ({ d with own := s, last := none }, [], .error (.refused "7.4.1.2.1/10")) else
    match missing l type (isNew && d.isLater) left with
    | some «section» => ({ d with own := s, last := none }, done, .unsupported «section»)
    | none =>
      let own := l.call "slice_data" [] (if isNew then beginning_of_picture l left else left)
      ({ own := { s with own }, last := some header, isLater := true }, done, ended own)


/-- A byte stream, up to the first unit that does not end well. With the program that has the text's conditions, a stream that does not keep to one of them ends there. -/
def decode (l : Linked) (stream : ByteArray) : List Frame × End Error :=
  let first : Decoder := { own := beginning l }
  let (d, frames, end_) := (units stream).foldl (init := (first, ([] : List Frame), (.done : End Error))) fun (d, frames, end_) data =>
    if end_ matches .done then
      let (d, own, end_) := decodeUnit l data d
      (d, frames ++ own, end_)
    else (d, frames, end_)
  if end_ != .done then (frames, end_) else
    let (_, last, end_) := close l d.own.own d.last.isSome
    (frames ++ last, end_)

end Codecs.H264
