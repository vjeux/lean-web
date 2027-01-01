import Codecs.Gen.H264.Checked
import Codecs.H264.Read

/-!
# What the headers of H.264 have to keep to

The text says between which numbers most elements stay, some of them only for certain values of others (§7.4, §E.2). A decoder looks after none of that. Here the
headers of a stream are read by the same program with all of these questions in their places, and what does not hold is said by the number of its sentence.
-/

namespace Codecs.H264

open Notation

/-- The program with what the text asks of streams, its names resolved. -/
def checkedLinked : Except String Linked := checked.link

/-- The conditions that a decoder takes no notice of: some flags of a sequence parameter set are reserved and have to be 0, and it ignores what they are (§7.4.2.1.1, 15, 20, 25 and 29).
How many decisions the bytes of a picture allow is for whoever makes a stream, and one of the ITU's own has more (docs/spec-issues/h264-more-decisions-than-bytes.md). -/
def ignored : List String := ["7.4.2.1.1/14", "7.4.2.1.1/19", "7.4.2.1.1/24", "7.4.2.1.1/27", "7.4.2.10/4"]

/-- The program of a decoder: with what the text asks of streams, but for what a decoder ignores. -/
def decoderLinked : Except String Linked := return (← checkedLinked).without ignored

/-- A NAL unit with what is wrong in it. Where a question of the text fails, it is noted and the unit read again without it, so that everything that is wrong is found. -/
def checkUnit (l : Linked) (data : ByteArray) (before : State) (problems : List String) : (count : Nat) → State × Notation.State × List String
  | 0 => let (s, left) := unit l data before; (s, left, problems)
  | count + 1 =>
    let (s, left) := unit l data before
    match left.signal, left.why with
    | .stopped, .refused place _ => checkUnit (l.without [place]) data before (problems ++ [place]) count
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

/-- What these names stand for behind the last NAL unit of a byte stream that is read, whether they are written there or inferred; or the first thing that a unit does not
keep to. -/
def valuesOf (stream : ByteArray) (names : List String) : Except String (List (Option Int)) := do
  let l ← checkedLinked
  let (_, last) ← (units stream).foldlM (init := (beginning l, none)) fun (s, last) data => do
    let (after, left) := unit l data s
    if left.signal != .on then throw (ending left)
    return (after, if passesOver s data then last else some left)
  let some last := last | throw "no unit is read"
  return names.map (valueOf l last)

/-- What the headers of a byte stream do not keep to, for each NAL unit that has something: its number from 1, and the sentences. -/
def problems (stream : ByteArray) : Except String (List (Nat × List String)) := do
  let l ← checkedLinked
  let (_, all) := (units stream).zipIdx.foldl (init := (beginning l, ([] : List (Nat × List String)))) fun (s, all) (data, at_) =>
    let (s, _, own) := checkUnit l data s [] 64
    (s, if own.isEmpty then all else (at_ + 1, own) :: all)
  return all.reverse

end Codecs.H264
