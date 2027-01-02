import Codecs.Gen.H264.Checked
import Codecs.H264.Read

/-!
# What a stream of H.264 has to keep to

The text says between which numbers most elements stay, some of them only for certain values of others (§7.4, §E.2), and what a stream of a profile and a level has at most (§A). There is one
program with all of these questions in their places, and what does not hold is said by the number of its sentence. Of its questions

* a stream that is held to all that its text and its own profile say is asked every one (`checkedLinked`);
* headers by themselves are not asked what belongs to a profile (`headersLinked`);
* a decoder does not ask either what no picture depends on, and what it is told to ignore (`decoderLinked`).
-/

namespace Codecs.H264

open Notation

/-- The program with all that the text asks of streams, its names resolved. -/
def checkedLinked : Except String Linked := checked.link

/-- The same program, which goes on behind each condition that does not hold and notes it, with the places of its conditions by their numbers. -/
def collectingLinked (isOut : String → Bool := fun _ => false) : Except String (Linked × Array String) := do
  let (program, places) := (checked.without isOut).collecting
  return (← program.link, places)

/-- Whether a condition belongs to the profile or the level of a stream (§A). -/
def isOfProfile (place : String) : Bool := place.startsWith "A."

/-- The program for headers alone: with what every stream keeps to, whatever its profile is. -/
def headersLinked : Except String Linked := (checked.without isOfProfile).link

/-- The conditions that a decoder takes no notice of: some flags of a sequence parameter set are reserved and have to be 0, and it ignores what they are (§7.4.2.1.1, 15, 20, 25 and 29).
How many decisions the bytes of a picture allow is for whoever makes a stream, and one of the ITU's own has more (docs/spec-issues/h264-more-decisions-than-bytes.md). And another one has the order
counts of other pictures in frames that only stand in for missing ones (docs/spec-issues/h264-frames-that-stand-in.md). A message that is shorter than it says changes no picture, and neither do bytes
behind what a unit carries (§7.4.1, unit 69; §7.4.2.5, unit 2; §7.4.2.6, unit 2). [H.264: 7.4.2.1.1/15, 20, 25, 29] -/
def ignored : List String :=
  ["7.4.1/69", "7.4.2.1.1/14", "7.4.2.1.1/19", "7.4.2.1.1/24", "7.4.2.1.1/27", "7.4.2.3.1/3", "7.4.2.5/2", "7.4.2.6/2", "7.4.2.10/4", "8.2.1/22"]

/-- Whether a decoder does not ask for a condition: one that it ignores; what a profile has, for whoever gives it a stream asked before whether it plays that one, and a stream that has more is
not wrong by that; and what the parameters beside a sequence say of its colors, its clock and its buffers (§E.1), and what messages say (§D.2), on which no picture depends. -/
def isOutOfDecoder (place : String) : Bool := isOfProfile place || place.startsWith "D." || place.startsWith "E." || ignored.contains place

/-- The program of a decoder: with what the text asks of streams, but for what a decoder does not ask. [H.264: A.1/1; A.2.1/14; A.2.1.1/6 to 8; A.2.2/13; A.2.3/11, 12; A.2.4/14, 15;
A.2.4.1/4 to 8; A.2.4.2/4 to 8; A.2.5/14, 15; A.2.5.1/4 to 8; A.2.6/14, 15; A.2.7/12, 13; A.2.8/11 to 13; A.2.9/11 to 13; A.2.10/11 to 13; A.2.11/7, 8] -/
def decoderLinked : Except String Linked := (checked.without isOutOfDecoder).link

/-- A NAL unit with what is wrong in it. Where a question of the text fails, it is noted and the unit read again without it, so that everything that is wrong is found. -/
def checkUnit (l : Linked) (data : ByteArray) (before : State) (problems : List String) : (count : Nat) → State × Notation.State × List String
  | 0 => let (s, left) := unit l data before; (s, left, problems)
  | count + 1 =>
    let (s, left) := unit l data before
    match left.signal, left.why with
    | .stopped, .refused place _ => checkUnit (l.without (· == place)) data before (problems ++ [place]) count
    | _, _ => (s, left, problems)

/-- How a run ended, by a name. -/
def ending (s : Notation.State) : String := match s.signal, s.why with
  | .stopped, .input => "needsInput"
  | .stopped, .nothing f _ => s!"nothing.{f}"
  | .stopped, .refused f _ => s!"refused.{f}"
  | .stopped, .limit what => s!"limit.{what}"
  | .stopped, .unsupported what => s!"unsupported.{what}"
  | _, _ => "done"

/-- What an element or a variable of the text is, `a` or `a[1][2]`: none when it is not there. Where the text has a name for each of the two lists, `luma_weight_l0`, the
program has one array whose first index says which. -/
def valueOf (l : Linked) (s : Notation.State) (name : String) : Option Int :=
  let parts := name.split "[" |>.toList.map (·.toString)
  let indices := (parts.drop 1).filterMap fun part => (part.dropEndWhile (· == ']')).toInt?
  let base := parts.headD ""
  let look (base : String) (indices : List Int) : Option Int := match l.names.slots[base]?, indices with
    | some (.sharedNumber _), [] => l.number base s
    | some (.sharedArray _ levels), first :: more => if indices.length = levels then
        let array := (first :: more).dropLast.foldl (·.array ·) (l.array base s)
        some (array.number (indices.getLastD 0)) |>.filter (· != nothing) else none
    | _, _ => none
  let ofLists := [("_l0", 0), ("_l1", 1)].filterMap fun (part, number) =>
    if base.contains part then look (base.replace part "_l") (number :: indices) else none
  look base indices <|> ofLists.head?

/-- The messages of a unit by themselves, before the slice came that they stand before: with the picture parameter set that came last, and its sequence. What they leave, or what the unit left
where no parameter set is there. -/
def heardAlone (l : Linked) (s : State) (left : Notation.State) : Notation.State := match s.messages.getLast?, s.pictures.head? with
  | some bytes, some (_, picture) =>
    let s := activate l picture s
    if s.own.signal != .on then s.own else (messagesOf l bytes s.own).2
  | _, _ => left

/-- What these names stand for behind the last NAL unit of a byte stream that is read, whether they are written there or inferred; or the first thing that a unit does not
keep to. -/
def valuesOf (stream : ByteArray) (names : List String) : Except String (List (Option Int)) := do
  let l ← headersLinked
  let (_, last) ← (units stream).foldlM (init := (beginning l, none)) fun (s, last) data => do
    let (after, left) := unit l data s
    let left := if left.signal = .on && (byte data 0).any (·.toNat % 32 = 6) then heardAlone l after left else left
    if left.signal != .on then throw (ending left)
    return (after, if passesOver s data then last else some left)
  let some last := last | throw "no unit is read"
  return names.map (valueOf l last)

/-- What the headers of a byte stream do not keep to, for each NAL unit that has something: its number from 1, and the sentences. -/
def problems (stream : ByteArray) : Except String (List (Nat × List String)) := do
  let l ← headersLinked
  let (_, all) := (units stream).zipIdx.foldl (init := (beginning l, ([] : List (Nat × List String)))) fun (s, all) (data, at_) =>
    let (s, _, own) := checkUnit l data s [] 64
    (s, if own.isEmpty then all else (at_ + 1, own) :: all)
  return all.reverse

end Codecs.H264
