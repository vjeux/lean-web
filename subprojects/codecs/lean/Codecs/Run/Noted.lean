import Codecs.H264.Check
import Codecs.H264.Decode
import Codecs.Notation.Noted
import Codecs.Run.Streams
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

/-- The program that notes its steps, as each kind of request runs it. -/
structure Notings where
  ofHeaders : Linked
  ofPictures : Linked
  ofHeld : Linked

/-- The steps have the numbers that they have in the whole program: what a kind of request does not ask is left out behind that. -/
def notings : Except String Notings := do
  let all := checked.noting
  return { ofHeaders := ← (all.without isOfProfile).link, ofPictures := ← (all.without isOutOfDecoder).link, ofHeld := ← all.link }

/-- What a stream notes behind what was noted before it. A unit that does not end well is the last one. -/
def notesOf (all : Notings) (before : Arr) (request : Json) : Except String Arr := do
  let units ← unitsOf request
  let isHeld := (request.field? "held").isSome
  let isOfPictures := isHeld || (request.field? "pictures").isSome
  let l := if isHeld then all.ofHeld else if isOfPictures then all.ofPictures else all.ofHeaders
  -- One decoder goes on with the notes of the one before it.
  let after (run : Decoder → Decoder × Bool) (own : List Decoder) (notes : Arr) : List Decoder × Arr × Bool :=
    own.foldl (init := ([], notes, true)) fun (out, notes, isGood) d =>
      if !isGood then (out ++ [d], notes, false) else
        let (d, isGood) := run { d with own.own := withNotes l notes d.own.own }
        (out ++ [d], l.array noted d.own.own, isGood)
  let (own, notes, isGood) := units.foldl (init := (if isOfPictures then decoders l units else [{ own := beginning l }], before, true)) fun (own, notes, isGood) data =>
    if !isGood then (own, notes, false) else
      let step (d : Decoder) : Decoder × Bool :=
        if isOfPictures then
          let (d, _, end_) := decodeUnit l data d
          (d, end_ matches .done)
        else
          -- What a parameter set notes is only in what it leaves.
          let (s, left) := unit l data d.own
          let left := if left.signal = .on && (byte data 0).any (·.toNat % 32 = 6) then heardAlone l s left else left
          ({ d with own := { s with own := withNotes l (l.array noted left) s.own } }, left.signal == .on)
      after step own notes
  -- The last picture ends with its stream.
  let (_, notes, _) := after (fun d => ((finish l d (if isGood then .done else .error (.undefined "picture"))).1, true)) own notes
  return notes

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
  let l ← H264.notings
  let requests ← request.get "requests" (·.arr?)
  if (request.field? "together").isSome then
    let own ← requests.foldlM (init := Arr.empty) (H264.notesOf l)
    return .obj [("noted", byFunction firsts own)]
  let own ← requests.mapM (H264.notesOf l .empty)
  return .obj [("noted", .arr (own.map (byFunction firsts)))]

end Codecs.Run
