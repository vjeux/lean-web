import EcmaEngine.KernelTest
import Run.Reached

/-!
# The notes of a small run

A program that calls another one in a loop: the notes have the steps that the run takes, and no others (spec 010 FR8, spec 004 FR13).
-/

namespace Run.ReachedTest

open Ecma Ecma.Machine Ecma.Notation

abbrev M : Model := EcmaEngine.model .v8

/-- "For each _x_ of « 1, 2 », do: if _x_ is 3, then return 3; let _y_ be F(_x_). Return _y_." F returns what it is given, or 0 when that is 5. -/
def standard : Notation.Program where
  algs := .ofEntries [
    (n%"Main", { id := n%"Main", clause := n%"sec-main", body := .steps [
      .forEach 0x01 n%"x" (.list [.lit (.math 1 1), .lit (.math 2 1)]) [
        .if_ 0x0101 (.is (.var n%"x") (.lit (.math 3 1))) [.return_ 0x010100 (.lit (.math 3 1))] [],
        .let_ 0x0102 n%"y" (.call n%"F" [.var n%"x"])],
      .return_ 0x02 (.var n%"y")] }),
    (n%"F", { id := n%"F", clause := n%"sec-f", params := [{ name := n%"v" }], body := .steps [.if_ 0x01 (.is (.var n%"v") (.lit (.math 5 1))) [.return_ 0x0100 (.lit (.math 0 1))] [], .return_ 0x02 (.var n%"v")] })]

def program : Machine.Program := lower (Mutation.numbered standard) { parse := fun _ _ _ _ => .error .limit }

/-- What the run from Main has come to: each step, with its algorithm. -/
def reached : Option (List (AlgId × StepPath)) := match Machine.start (M := M) program EcmaEngine.KernelTest.host n%"Main" [] () with
  | .error _ => none
  | .ok c => match Reached.noting (Reached.Notes.add program) 100 program c [] (.of program) with
    | (.done (.math (.int 2)) _ _, notes) => some ((notes.steps program).all.toList.mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 ≤ b.2)
    | _ => none

/-! spec 010 FR8, spec 004 FR13: of F it has come to the question and to the second return, and of Main to the loop, both steps in it and the return, and not to what stands behind the questions. -/

#guard reached == some [(n%"F", 1), (n%"F", 3), (n%"Main", 1), (n%"Main", 5), (n%"Main", 0x10002), (n%"Main", 0x10004)]

/-- "Return ? G(_v_)" three times, each with another argument, one after the other: G throws when it is given 5. -/
def abruptly : Notation.Program where
  algs := .ofEntries [
    (n%"Main", { id := n%"Main", clause := n%"sec-main", completion := true, body := .steps [
      .perform 0x01 (.returnIfAbrupt (.call n%"G" [.lit (.math 1 1)])),
      .perform 0x02 (.returnIfAbrupt (.call n%"G" [.lit (.math 5 1)])),
      .perform 0x03 (.returnIfAbrupt (.call n%"G" [.lit (.math 1 1)])),
      .return_ 0x04 (.lit (.math 0 1))] }),
    (n%"G", { id := n%"G", clause := n%"sec-g", completion := true, params := [{ name := n%"v" }], body := .steps [
      .if_ 0x01 (.is (.var n%"v") (.lit (.math 5 1))) [.return_ 0x0100 (.call n%"ThrowCompletion" [.lit (.math 7 1)])] [], .return_ 0x02 (.var n%"v")] }),
    (n%"ThrowCompletion", { id := n%"ThrowCompletion", clause := n%"sec-throwcompletion", params := [{ name := n%"value" }], body := .steps [
      .return_ 0x01 (.record n%"Completion Record" [n%"Type", n%"Value", n%"Target"] [.lit (.enum n%"throw"), .var n%"value", .lit (.enum n%"empty")])] })]

def abruptProgram : Machine.Program := lower (Mutation.numbered abruptly) { parse := fun _ _ _ _ => .error .limit }

/-- What the run from Main has come to, and where an abrupt completion came. -/
def reachedAbruptly : Option (List StepPath × List (AlgId × StepPath)) := match Machine.start (M := M) abruptProgram EcmaEngine.KernelTest.host n%"Main" [] () with
  | .error _ => none
  | .ok c => match Reached.noting (Reached.Notes.add abruptProgram) 100 abruptProgram c [] (.of abruptProgram) with
    | (.done (.completion n%"throw" _ _) _ _, notes) =>
      let steps := notes.steps abruptProgram
      some (((steps.all.toList.filter (·.1 == n%"Main")).map (·.2)).mergeSort (· ≤ ·), steps.abrupt.toList)
    | _ => none

/-! spec 010 FR8, spec 004 FR13: the run comes to two of the three calls. For the first of them `!` would have been the same as `?`, for G returned a normal completion; at the second an abrupt one came. -/

#guard reachedAbruptly == some ([1, 2], [(n%"Main", 2)])

/-! What has no byte is not left out in silence: here there are none for any algorithm, and the notes say how often the run came to something. -/

#guard (match Machine.start (M := M) program EcmaEngine.KernelTest.host n%"Main" [] () with
  | .error _ => none
  | .ok c => some ((Reached.noting (Reached.Notes.add program) 100 program c [] { Reached.Notes.of program with first := {}, seen := .empty }).2.steps program).lost) != some 0
#guard (match Machine.start (M := M) program EcmaEngine.KernelTest.host n%"Main" [] () with
  | .error _ => none
  | .ok c => some ((Reached.noting (Reached.Notes.add program) 100 program c [] (.of program)).2.steps program).lost) == some 0

/-- A program with a rule for early errors, whose id looks like that of a closure, one for what a node covers, which the parser asks for, and two operations that the host has in place of the text: it answers one, and
has steps for the other, whose numbers are the text's. -/
def withRules : Notation.Program := { standard with
  algs := .ofEntries (standard.algs.toList ++ [n%"Asked", n%"Filled"].map fun id => (id, { id, clause := n%"sec-of-the-host", body := .steps [.return_ 0x01 (.lit (.math 1 1))] }))
  earlyErrors := .ofEntries [(n%"X.1", [{ clause := n%"sec-rules", rules := [.syntaxErrorIf (.is (.lit (.math 1 1)) (.lit (.math 2 1))), .mustCover .thisNode n%"Y"] }])] }

def unsaid : Reached.Unsaid := Reached.unsaid (Mutation.parts (Mutation.numbered withRules)) [n%"Filled"] (lower ((Mutation.numbered withRules).leave [n%"Asked"]) { parse := fun _ _ _ _ => .error .limit })

/-! spec 004 FR13: a run that has come to everything has come to each place, but for those that the host answers for. So no place looks as if no run came to it because the notes and the list name it in two ways, as the
rules for early errors once did. -/

#guard unsaid.mistakes == []
#guard unsaid.ofHost == [("sec-of-the-host Filled", 2), ("sec-of-the-host Asked", 2)]

/-! spec 004 FR13: the numbered program has the same places as the one of the text, in the same order, and each step has a number of its own. -/

#guard (Mutation.parts (Mutation.numbered standard)).map (fun part => part.places.1.map fun x => (x.change, x.was (), x.now ())) ==
  (Mutation.parts standard).map fun part => part.places.1.map fun x => (x.change, x.was (), x.now ())
#guard (((Mutation.parts (Mutation.numbered standard)).flatMap fun part => (part.places.1.filter (·.change == .step)).map fun x => (part.ids, x.at)).eraseDups).length == 8

end Run.ReachedTest
