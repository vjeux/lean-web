import Codecs.Gen.H264.Program
import Codecs.H264.Messages
import Codecs.Notation.Collected
import Codecs.Notation.Noted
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

/-- A program that does not ask what these places do. -/
def _root_.Codecs.Notation.Linked.without (l : Linked) (isOut : String → Bool) : Linked :=
  { l with bodies := l.bodies.map fun b => { b with run := b.run.without isOut } }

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
  /-- What the units with messages carry that came since the last slice, in their order. They are read when a slice says which sequence is theirs, for how long some of them are stands in
  that (§D.2.3, units 2 and 3). -/
  messages : List ByteArray := []
  /-- What was said since the slice before the last one, and how the reading of the first message ended that could not be read. No sample depends on them, so that a decoder goes on behind
  one that is wrong. -/
  said : List Message := []
  wrong : Option Notation.State := none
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

/-- What a NAL unit carries, its RBSP: byte `i` is `rbsp_byte[ i ]` (§7.4.1, unit 57). The syntax of a NAL unit (§7.3.1) puts each byte there, but for a byte 3 behind two zeros, which only keeps a
start code from standing among the others: it is read and discarded (units 73 and 74). -/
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

/-- The place in the text whose condition the bytes of a unit do not keep to, from the byte `i` on: they have no start code among them, and nothing that could become one but a byte 3 behind two zeros,
which has a byte of at most 3 behind it, or none; and the last one is not zero (§7.4.1). [H.264: 7.4.1/76 to 79, 81 to 84] -/
def wrongBytes (data : @& ByteArray) (i : Nat := 0) : Option String :=
  if h : i + 2 < data.size then
    if data[i] == 0 && data[i + 1] == 0 && data[i + 2] ≤ 3 then
      if data[i + 2] < 3 then some s!"7.4.1/{77 + data[i + 2].toNat}"
      else if (byte data (i + 3)).any (· > 3) then some "7.4.1/80"
      else wrongBytes data (i + 1)
    else wrongBytes data (i + 1)
  else if data.size > 0 && byte data (data.size - 1) == some 0 then some "7.4.1/75" else none
termination_by data.size - i

/-- What came since the last slice, as far as the order of units goes by it (§7.4.1.2.3). Before the first unit of a stream nothing did, and no picture is there yet. -/
structure Standing where
  /-- Whether a picture came. -/
  hasPicture : Bool := false
  /-- Whether the next access unit has begun: by a delimiter, a parameter set, a message, or a unit of the types 14 to 18. -/
  hasBegun : Bool := false
  /-- Whether a unit came that does not stand before the first slice of a picture: that it does is known only when the next slice comes, for a parameter set can stand between two slices of one. -/
  isTooEarly : Bool := false
  /-- Whether the sequence has ended, and whether the stream has. -/
  hasEnded : Bool := false
  hasStopped : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- One unit more, or the place whose condition it does not keep to. A delimiter is the first unit of its access unit; what ends a sequence stands behind a picture, with nothing of the next access
unit between; and behind the end of the stream there is nothing (§7.4.1.2.2, §7.4.1.2.3). [H.264: 7.4.1/22; 7.4.1.2.3/12, 17; 7.4.1.2.5/24 to 26; 7.4.2.6/1; C/60] -/
def Standing.next (s : Standing) (type : Nat) : Except String Standing :=
  let isBehind := s.hasPicture && !s.hasBegun
  if s.hasStopped then .error "7.4.1.2.2/9" else
  match type with
  | 1 | 2 | 3 | 4 | 5 => .ok { hasPicture := true }
  | 9 => if s.hasBegun then .error "7.4.1.2.3/16" else .ok { s with hasBegun := true }
  | 6 | 7 | 8 | 14 | 15 | 16 | 17 | 18 => .ok { s with hasBegun := true }
  | 10 => if isBehind then .ok { s with hasEnded := true } else .error "7.4.1.2.3/24"
  | 11 => if isBehind then .ok { s with hasStopped := true } else .error "7.4.1.2.3/25"
  -- An auxiliary picture, and what a sequence says of those, are passed over.
  | 13 | 19 => .ok s
  | _ => .ok { s with isTooEarly := s.isTooEarly || !isBehind }

/-- Put the parameter sets into effect to which a slice refers, or a picture parameter set alone: first the sequence, for the other one is read by it (§7.4.1.2.1). What
is shown of the sequence is of its own unit, and of no other. [H.264: 7.4.1.2.1/17] -/
def activate (l : Linked) (picture : ByteArray) (s : State) : State :=
  match (ask l "sequence_of_picture" picture s.own).bind (s.sequences.lookup ·) with
  | none => { s with own := stopped s.own "pic_parameter_set_rbsp" }
  | some sequence =>
    if s.active == some (sequence, picture) then s else
      let own := { run l "seq_parameter_set_rbsp" [] sequence s.own with shown := s.own.shown }
      let own := if own.signal = .on then run l "pic_parameter_set_rbsp" [] picture own else own
      { s with own, active := if own.signal = .on then some (sequence, picture) else none }

/-- Put one array of a state into another one. -/
def carry (l : Linked) (name : String) (from_ into : Notation.State) : Notation.State := match l.names.slots[name]? with
  | some (.sharedArray x _) => { into with sharedArrays := into.sharedArrays.set! x (from_.sharedArrays.getD x .empty) }
  | _ => into

/-- The messages of a unit, by what it carries, and what it leaves: each is read with its own table once more when it is known where it stands. -/
def messagesOf (l : Linked) (bytes : ByteArray) (s : Notation.State) : List Message × Notation.State :=
  let left := run l "sei_rbsp" [] bytes { s with shown := #[] }
  let all := left.shown.toList.filterMap fun (numbers, _) => match numbers with
    | [type, first, size] =>
      let payload := bytes.extract first.toNat (first + size).toNat
      Message.of l (run l "sei_payload" [type, size] payload (((l.set "PayloadEnd" (8 * size) s).getD s))) type.toNat payload
    | _ => none
  (all, left)

/-- The sequence that a unit of messages puts into effect: a message about a buffering period begins with the number of one (§7.4.1.2.1, unit 17; §D.1.2), and that is the one that is known by it then. None inside where
no parameter set has come with this number yet, and none at all where no message is about such a period. -/
def namedBy (l : Linked) (s : State) (bytes : ByteArray) : Option (Option ByteArray) :=
  (run l "sei_rbsp" [] bytes { s.own with shown := #[] }).shown.toList.findSome? fun (numbers, _) => match numbers with
    | [0, first, size] => some ((ask l "ue" (bytes.extract first.toNat (first + size).toNat) s.own).bind (s.sequences.lookup ·))
    | _ => none

/-- How a unit of messages ended: one whose last message goes on behind the bytes that it has says more of them than there are (§7.4.2.3.1, unit 3). -/
def endedInMessages (s : Notation.State) : Option Notation.State := match s.signal, s.why with
  | .on, _ => none
  | .stopped, .input => some (s.stop (.refused "7.4.2.3.1/3" .skip))
  | _, _ => some s

/-- Read the messages that wait, for the parameter sets of their picture are in effect now. What they leave in the state is theirs alone: it stays as it was. [H.264: 7.4.1.2.1/35] -/
def hear (l : Linked) (s : State) : State :=
  if s.messages.isEmpty then { s with said := [] } else
    let (said, wrong, own) := s.messages.foldl (init := ([], s.wrong, s.own)) fun (said, wrong, state) bytes =>
      let (own, left) := messagesOf l bytes state
      -- A program that notes its steps, or what does not hold, goes on with those of the messages (`Notation.Noted`, `Notation.Collected`).
      (said ++ own, wrong.orElse fun _ => endedInMessages left, carry l broken left (carry l noted left state))
    { s with messages := [], said, wrong, own }

/-- One NAL unit: what is known behind it, and what it leaves itself. A slice is read up to its data. [H.264: 8.1/1 to 3; C/20] -/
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
            let s := hear l s
            -- The number of a slice in parts stands behind its header (§7.3.2.9.1).
            let own := run l (if type = 2 then "rbsp" else "slice_header") [] bytes s.own
            ({ s with own }, own)
      -- The parts with its levels go by the parameter sets of the slice before them (§7.3.2.9.2, §7.3.2.9.3).
      | 3 | 4 => let own := run l "rbsp" [] bytes own; ({ s with own }, own)
      | 6 => ({ s with messages := s.messages ++ [bytes] }, own)
      -- What a delimiter says is asked of the slices behind it (§7.4.2.4).
      | 9 | 10 | 11 | 12 => let own := run l "rbsp" [] bytes own; ({ s with own }, own)
      | _ => (s, own)

end Codecs.H264
