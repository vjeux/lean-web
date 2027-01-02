import EcmaEngine.PrimTest
import Host.Test.Program

/-!
# What the machine and the test host do for texts that came after ES2026

Two small things that a proposal or the draft changes under the steps of ES2026: how a direct `eval` is known, and what module a file becomes that is imported
with a type. The kernel runs both.
-/

namespace Run.ProposalStepsTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine EcmaEngine.Test EcmaEngine.PrimTest

/-- PerformEval and ParseText with the parameters of ES2026 that matter here, and with no steps. -/
def evaluators : Machine.Program :=
  lower { algs := .ofEntries ([alg n%"PerformEval" [n%"strictCaller", n%"direct"] [.return_ 1 none_], alg n%"ParseText" [n%"sourceText"] [.return_ 1 none_]].map fun (a : Alg) => (a.id, a)) } parser

/-- The activations when ParseText is called by an activation of `caller` with these arguments, and whether the text is that of a direct eval, or in strict code when it is parsed for this goal symbol. -/
def asked (caller : AlgId) (strictCaller direct : Val (model .v8).toSorts) (goal : Name := n%"Script") : Bool × Bool :=
  let frame (id : AlgId) (locals : List (Val (model .v8).toSorts)) : Frame (model .v8).toSorts := .alg id 0 locals.toArray 0
  (isDirectEval evaluators [frame n%"ParseText" [.undefined], frame caller [strictCaller, direct]], isStrictText evaluators [frame caller [strictCaller, direct]] goal)

/-- spec 010 FR10, spec 015 FR3 (§16.1.1, §11.2.2): a text "is eval code that is being processed by a direct eval" when ParseText runs for a PerformEval whose parameter _direct_ is *true*,
as in ES2026, or ~direct-eval~, as in the draft after it. No other value says that, no other algorithm's parameter does, and _strictCaller_ is a Boolean in both editions. It is about the
|Script| that PerformEval parses, and about no text with another goal symbol. -/
theorem direct_evals_of_both_editions :
    asked n%"PerformEval" (.bool false) (.bool true) = (true, false) ∧ asked n%"PerformEval" (.bool false) (.enum n%"direct-eval") = (true, false) ∧
      asked n%"PerformEval" (.bool true) (.enum n%"indirect-eval") = (false, true) ∧ asked n%"PerformEval" (.enum n%"direct-eval") (.bool false) = (false, false) ∧
      asked n%"PerformEval" .undefined .undefined = (false, false) ∧ asked n%"ParseText" (.bool true) (.bool true) = (false, false) ∧
      asked n%"PerformEval" (.bool true) (.bool true) n%"StringNumericLiteral" = (true, false) := by decide +kernel

/-- A program that loads the file `path` with a type, in one of the two ways that the test host has, with stand-ins for what that calls: the file 0 can't be read, every other one has the text
"f"; the module that CreateTextModule makes of a text is 1, and that of ParseJSONModule 2. -/
def loads (loadAs : Alg) (type : Utf16) (path : Int) : Outcome :=
  let module_ (id : Name) (n : Int) : Alg := { alg id [n%"text"] [.if_ 1 (.is (.var n%"text") (str u%"f")) [.return_ 2 (num n)] [], .return_ 3 (num 0)] with completion := true }
  let read : Alg := { alg n%"TestHost.ReadFile" [n%"path"] [.if_ 1 (.is (.var n%"path") (num 0)) [.throw_ 2 n%"TypeError"] [], .return_ 3 (str u%"f")] with completion := true }
  let main := alg n%"Main" [] [.let_ 1 n%"module" (.call n%"TestHost.LoadAs" [str type, num path]), .return_ 2 (.field (.var n%"module") n%"Value")]
  outcomeOf (lower { algs := .ofEntries ([main, loadAs, read, module_ n%"CreateTextModule" 1, module_ n%"ParseJSONModule" 2].map fun a => (a.id, a)) } parser) 200 n%"Main" []

/-- What a load answers, without how many steps it took. A program as small as these has no %TypeError%, so it stops where one is thrown, which is -1 here. -/
def answer (loadAs : Alg) (type : Utf16) (path : Int) : Option Int :=
  match loads loadAs type path with
  | .returns n _ _ => some n
  | .stops (.unsupported what) => match Nat.beq what n%"TypeError" with
    | true => some (-1)
    | false => none
  | _ => none

/-- spec 010 FR10, spec 014 FR9 (§16.2.1.10, and §1.2 of Import Text): the host of an edition makes the module of a file with the type *"json"* by ParseJSONModule and has nothing for another
type, which is a TypeError (-1 here). With Import Text a file with the type *"text"* is the String of its text, by CreateTextModule, and all else is the same. A file that can't be
read is an error with each of the two. -/
theorem files_with_a_type :
    [u%"json", u%"text", u%"css", u%"Text", u%""].map (answer Host.Test.loadAs · 1) = [some 2, some (-1), some (-1), some (-1), some (-1)] ∧
      [u%"json", u%"text", u%"css", u%"Text", u%""].map (answer Host.Test.loadAsWithText · 1) = [some 2, some 1, some (-1), some (-1), some (-1)] ∧
      [u%"json", u%"text"].map (answer Host.Test.loadAsWithText · 0) = [some (-1), some (-1)] ∧ answer Host.Test.loadAs u%"json" 0 = some (-1) := by decide +kernel

end Run.ProposalStepsTest
