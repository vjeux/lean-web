import Codecs.H264.Check
import Codecs.H264.Decode
import Codecs.Notation.Noted
import Protocol.Batch

/-!
# What streams need of a text

The answer to `{"noted": "h264", "requests": [ … ]}`, where each request is one that the suites of codecs ask, `{"headers": …}` or `{"pictures": …}`: for each of them, the functions of
the text that it calls, each with the numbers of its steps that were carried out and of its conditions that held (`Codecs.Notation.Noted`), counted from the first one of the function.
With `"together": true` it is one answer for all of them. With `"functions": true` in the place of requests it is each function with the number of its first step among all, by which
`codecs-notation` sees that it numbers the same steps.
-/

namespace Codecs.Run

open Protocol Codecs.Notation

namespace H264

open Codecs.H264

/-- Put the notes of a run into another state. -/
def withNotes (l : Linked) (own : Arr) (s : Notation.State) : Notation.State := match l.names.slots[noted]? with
  | some (.sharedArray x _) => { s with sharedArrays := s.sharedArrays.set! x own }
  | _ => s

/-- What a stream notes behind what was noted before it. A unit that does not end well is the last one. -/
def notesOf (l : Linked) (before : Arr) (request : Json) : Except String Arr := do
  let stream ← request.get "stream" Json.hex?
  let first := beginning l
  let isOfPictures := (request.field? "pictures").isSome
  let (d, isGood) := (units stream).foldl (init := (({ own := { first with own := withNotes l before first.own } } : Decoder), true)) fun (d, isGood) data =>
    if !isGood then (d, false)
    else if isOfPictures then
      let (d, _, end_) := decodeUnit l data d
      (d, end_ matches .done)
    else
      -- What a parameter set notes is only in what it leaves.
      let (s, left) := unit l data d.own
      ({ d with own := { s with own := withNotes l (l.array noted left) s.own } }, left.signal == .on)
  -- The last picture ends with its stream.
  return l.array noted (finish l d (if isGood then .done else .error (.undefined "picture"))).1.own.own

end H264

/-- The numbers that are noted, by the functions that they are of. -/
def byFunction (firsts : List (String × Nat)) (own : Arr) : Json :=
  let (low, items, _) := own.allNumbers
  let has (n : Nat) : Bool := items[n + low]?.any (· == 1)
  let ends := (firsts.drop 1).map (·.2) ++ [items.size - low]
  .obj <| (firsts.zip ends).filterMap fun ((name, first), last) =>
    let own := (List.range (last - first)).filter fun n => has (first + n)
    if own.isEmpty then none else some (name, .arr (own.map fun (n : Nat) => .num n))

/-- The answer to `{"noted": …}`. -/
def ofNoted (name : String) (request : Json) : Except String Json := do
  if name != "h264" then return unsupported name
  let firsts := Codecs.H264.checked.firstNumbers
  if (request.field? "functions").isSome then
    return .obj [("functions", .arr (firsts.map fun (name, first) => .arr [.str name, .num (first : Nat)]))]
  let l ← Codecs.H264.checked.noting.link
  let requests ← request.get "requests" (·.arr?)
  if (request.field? "together").isSome then
    let own ← requests.foldlM (init := Arr.empty) (H264.notesOf l)
    return .obj [("noted", byFunction firsts own)]
  let own ← requests.mapM (H264.notesOf l .empty)
  return .obj [("noted", .arr (own.map (byFunction firsts)))]

end Codecs.Run
