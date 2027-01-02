import Codecs.Run.Noted

/-!
# Tests of what streams need of a text

The answers by which `codecs-tests carried` knows what the examples of H.264 carry out (spec 006 FR16, FR17).
-/

namespace Codecs.Run.NotedTest

open Protocol

/-- A picture of one macroblock with 4x4 blocks. -/
def small : String := "0000012742000ada7900000128ce3c80000001258884affffc3d14fc"

/-- What is noted for some streams, asked as headers or as pictures. -/
def notes (kinds : List String) (isTogether : Bool := false) : List Json :=
  let requests := kinds.map fun kind => Json.obj [(kind, .str "h264"), ("stream", .str small)]
  let together := if isTogether then [("together", Json.bool true)] else []
  match ofNoted "h264" (.obj ([("requests", .arr requests)] ++ together)) with
  | .ok own => match own.field? "noted" with
    | some (.arr all) => all
    | some one => [one]
    | none => []
  | .error _ => []

/-- Whether something of a function was carried out. -/
def has (own : Json) (function : String) : Bool := (own.field? function).isSome

/-- How many numbers a function has there. -/
def count (own : Json) (function : String) : Nat := match own.field? function with
  | some (.arr all) => all.length
  | _ => 0

/-- spec 006 FR16, FR17: headers need the tables that read them, and pictures also the macroblocks and what is predicted there: each stream says its own, and all together what any of them
needs. A decoder does not ask what a profile has; a stream that is held to all that is said of it needs more steps of the same functions. -/
def streams_say_what_they_need : Bool :=
  match notes ["headers", "pictures", "held"], notes ["headers", "pictures"] (isTogether := true) with
  | [headers, pictures, held], [both] =>
    has headers "seq_parameter_set_data" && has headers "slice_header" && !has headers "macroblock_layer" &&
    has pictures "seq_parameter_set_data" && has pictures "macroblock_layer" && has pictures "process_8_3_1_2" && !has pictures "process_8_3_3" &&
    ["seq_parameter_set_data", "slice_header", "macroblock_layer"].all (fun f => max (count headers f) (count pictures f) ≤ count both f && count both f ≤ count headers f + count pictures f) &&
    count pictures "macroblock_layer" < count held "macroblock_layer" && has held "keeps_to_baseline" && !has pictures "keeps_to_baseline"
  | _, _ => false
#guard streams_say_what_they_need

/-- spec 006 FR16: the numbers of functions begin at 0 and go up, and a text whose program notes nothing yet is said to be missing. -/
def functions_have_their_first_numbers : Bool :=
  let firsts := Codecs.H264.checked.firstNumbers
  firsts.head?.map (·.2) == some 0 && (firsts.zip (firsts.drop 1)).all (fun (a, b) => a.2 < b.2)
    && match ofNoted "av1" (.obj []) with
      | .ok own => (own.field? "error").isSome || (own.field? "unsupported").isSome
      | .error _ => true
#guard functions_have_their_first_numbers

end Codecs.Run.NotedTest
