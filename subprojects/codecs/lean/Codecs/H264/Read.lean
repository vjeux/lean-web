import Codecs.Gen.H264.Program
import Codecs.H264.Units
import Codecs.Notation.Link

/-!
# The NAL units of H.264, read

`codecs-notation` makes a program of H.264's specification: its syntax tables, with what its semantics infer and calculate beside them (spec 068 FR9, FR21). Here that
program is run on one NAL unit after the other. What is by hand is which units are passed over, and which parameter sets are in effect.
-/

namespace Codecs.H264

open Notation

/-- H.264 with its names resolved. That none is missing is seen when it is built (suite `codecs/notation`). -/
def linked : Except String Linked := program.link

/-- What is known of a stream from one NAL unit to the next. -/
structure State where
  own : Notation.State
  /-- The parameter sets by their numbers, each as the bytes that came last with it (§7.4.1.2.1). -/
  sequences : List (Int × ByteArray) := []
  pictures : List (Int × ByteArray) := []
  /-- The two that are in effect. -/
  active : Option (ByteArray × ByteArray) := none
  /-- What type the unit before had: one of type 14 takes the next one with it, unless that is a slice. -/
  before : Nat := 0
deriving Inhabited

/-- Before the first unit, for a program: its variables have their own places. -/
def beginning (l : Linked) : State := { own := l.start }

def start : State := match linked with
  | .ok l => beginning l
  | .error _ => default

/-- A list with this in the place of what had the same number. -/
def put (all : List (Int × ByteArray)) (number : Int) (own : ByteArray) : List (Int × ByteArray) := (number, own) :: all.filter (·.1 != number)

/-- Run a function of the text on some bytes, from their first bit on. -/
def run (l : Linked) (f : String) (arguments : List Int) (data : ByteArray) (s : Notation.State) : Notation.State :=
  let s := { s with signal := .on, why := .none, input := data, position := 0 }
  l.call f arguments ((l.set "Input_Size" data.size s).getD s)

/-- What a function of the text gives for some bytes. -/
def ask (l : Linked) (f : String) (data : ByteArray) (s : Notation.State) : Option Int :=
  let s := { s with signal := .on, why := .none, input := data, position := 0 }
  (l.asked f [] ((l.set "Input_Size" data.size s).getD s)).1

/-- The bytes that a NAL unit carries, without those that only keep a start code from standing among them (§7.3.1). -/
def payload (l : Linked) (s : Notation.State) : ByteArray :=
  let bytes := l.array "rbsp_byte" s
  let count := ((l.number "NumBytesInRBSP" s).getD 0).toNat
  count.fold (init := .emptyWithCapacity count) fun i _ out => out.push (bytes.number i).toNat.toUInt8

/-- Whether a decoder of the profiles of Annex A passes over a NAL unit of this type: those of the other annexes, those that have no meaning, and an auxiliary picture,
which it may leave out (§7.4.1). -/
def isPassedOver (type : Nat) : Bool := !([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].contains type)

/-- Whether a unit of this type goes with a prefix that stands directly before it (§7.4.1): that is only for a slice. -/
def goesWithPrefix (before type : Nat) : Bool := before == 14 && type != 1 && type != 5

/-- Whether a unit is passed over, behind this state: then it leaves everything as it was. One that ends a sequence is read, although nothing is in it. -/
def passesOver (s : State) (data : ByteArray) : Bool :=
  let type := (byte data 0).elim 0 (·.toNat % 32)
  isPassedOver type || goesWithPrefix s.before type

/-- What stops a run, with the function that it is in. -/
def stopped (s : Notation.State) (function : String) : Notation.State := s.stop (.nothing function .skip)

/-- Put the parameter sets into effect to which a slice refers, or a picture parameter set alone: first the sequence, for the other one is read by it (§7.4.1.2.1). What
is shown of the sequence is of its own unit, and of no other. -/
def activate (l : Linked) (picture : ByteArray) (s : State) : State :=
  match (ask l "sequence_of_picture" picture s.own).bind (s.sequences.lookup ·) with
  | none => { s with own := stopped s.own "pic_parameter_set_rbsp" }
  | some sequence =>
    if s.active == some (sequence, picture) then s else
      let own := { run l "seq_parameter_set_rbsp" [] sequence s.own with shown := s.own.shown }
      let own := if own.signal = .on then run l "pic_parameter_set_rbsp" [] picture own else own
      { s with own, active := if own.signal = .on then some (sequence, picture) else none }

/-- One NAL unit: what is known behind it, and what it leaves itself. A slice is read up to its data. -/
def unit (l : Linked) (data : ByteArray) (s : State) : State × Notation.State :=
  let type := (byte data 0).elim 0 (·.toNat % 32)
  let isNone := isPassedOver type || goesWithPrefix s.before type
  let s := { s with own := { s.own with signal := .on, why := .none, shown := #[], position := 0 }, before := type }
  if isNone then (s, s.own) else
    let own := run l "nal_unit" [data.size] data s.own
    if own.signal != .on then (s, own) else
      let bytes := payload l own
      let s := { s with own }
      match type with
      | 7 =>
        let own := run l "seq_parameter_set_rbsp" [] bytes own
        match own.signal, l.number "seq_parameter_set_id" own with
        | .on, some number => ({ s with sequences := put s.sequences number bytes }, own)
        | _, _ => (s, own)
      | 8 => match ask l "ue" bytes own with
        | none => (s, stopped own "pic_parameter_set_rbsp")
        | some number =>
          let new := { s with pictures := put s.pictures number bytes }
          -- Its sequence can still come: that has to be there when a slice asks for the two.
          match (ask l "sequence_of_picture" bytes own).bind (s.sequences.lookup ·) with
          | none => (new, own)
          | some _ => (new, (activate l bytes { s with active := none }).own)
      | 1 | 2 | 5 => match (ask l "picture_of_slice" bytes own).bind (s.pictures.lookup ·) with
        | none => (s, stopped own "slice_header")
        | some picture =>
          let s := { activate l picture s with own.shown := own.shown }
          if s.own.signal != .on then (s, s.own) else
            -- The number of a slice in parts stands behind its header (§7.3.2.9.1).
            let own := run l (if type = 2 then "rbsp" else "slice_header") [] bytes s.own
            ({ s with own }, own)
      -- The parts with its levels go by the parameter sets of the slice before them (§7.3.2.9.2, §7.3.2.9.3).
      | 3 | 4 => let own := run l "rbsp" [] bytes own; ({ s with own }, own)
      | 9 | 10 | 11 | 12 => let own := run l "rbsp" [] bytes own; (s, own)
      | _ => (s, own)

end Codecs.H264
