import Ecma.Machine.Walk
import EcmaEngine.PrimTest

/-!
# Tests of the texts that are kept

`runKeeping_eq` says that a run with texts that were parsed before is the run. Here it is seen that one is found again, and for which questions it is not: a tree
is right for one text, one goal symbol, its parameters and one kind of code. And which are kept, for a program can have any number of them.
-/

namespace EcmaEngine.TreesTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine.Test

abbrev M : Model := model .v8

/-- A parser whose tree says what it was asked for. It refuses a text that begins with `!`. -/
def telling : ParserOps where
  parse goal args strict src := match src with
    | 0x21 :: _ => .error (.syntaxError 0)
    | _ => .ok (.node goal args src.length strict 0 src.length [] [])

/-- What is kept after these questions, one after the other. -/
def after (asked : List (Nat × Nat × Bool × M.Str)) : Trees M telling :=
  asked.foldl (fun kept (goal, args, strict, text) => (kept.parse goal args strict text).2) []

/-- The texts that are kept, each with its goal symbol, its parameters, the kind of code, and how long it is. -/
def says (kept : Trees M telling) : List (Nat × Nat × Bool × Nat) := kept.map fun x => (x.goal, x.args, x.strict, M.strLength x.text)

def text (us : List Nat) : M.Str := M.strOfUnits us

/-- spec 011 FR19: a question with the same text, goal symbol, parameters and kind of code is answered by what is kept, and nothing is added. With another one of
these it is another question. -/
theorem a_text_is_found_again :
    says (after [(1, 5, false, text [0x61]), (1, 5, false, text [0x61])]) = [(1, 5, false, 1)] ∧
    says (after [(1, 5, false, text [0x61]), (1, 5, false, text [0x62]), (2, 5, false, text [0x61]), (1, 4, false, text [0x61]), (1, 5, true, text [0x61])]) =
      [(1, 5, true, 1), (1, 4, false, 1), (2, 5, false, 1), (1, 5, false, 1), (1, 5, false, 1)] := by decide +kernel

/-- spec 011 FR19: a text that the parser refuses is not kept. -/
theorem a_refused_text_is_not_kept : says (after [(1, 5, false, text [0x21]), (1, 5, false, text [0x61])]) = [(1, 5, false, 1)] := by decide +kernel

/-- A text of 2 ^ `n` code units. -/
def long : Nat → M.Str
  | 0 => text [0x61]
  | n + 1 => M.strConcat (long n) (long n)

/-- spec 011 FR19, FR15: of the texts with more than 65,536 code units the last one is kept, whatever comes after it, and of all others the last ones that have as many together, 256 at most. What is asked for again comes
to the front, so that it goes last. -/
theorem what_stays :
    says (after [(1, 0, false, long 3), (2, 0, false, long 17)]) = [(2, 0, false, 131072), (1, 0, false, 8)] ∧
    says (after [(1, 0, false, long 3), (2, 0, false, long 17), (3, 0, false, long 4)]) = [(3, 0, false, 16), (2, 0, false, 131072), (1, 0, false, 8)] ∧
    says (after [(1, 0, false, long 3), (2, 0, false, long 17), (3, 0, false, long 4), (4, 0, false, long 18)]) = [(4, 0, false, 262144), (3, 0, false, 16), (1, 0, false, 8)] ∧
    says (after [(1, 0, false, long 15), (2, 0, false, long 15), (3, 0, false, long 1), (4, 0, false, long 0)]) =
      [(4, 0, false, 1), (3, 0, false, 2), (2, 0, false, 32768)] ∧
    says (after [(1, 0, false, long 15), (2, 0, false, long 15), (1, 0, false, long 15), (3, 0, false, long 1), (4, 0, false, long 0)]) =
      [(4, 0, false, 1), (3, 0, false, 2), (1, 0, false, 32768)] ∧
    (after ((List.range 300).map fun i => (i, 0, false, text [0x61]))).map (·.goal) = (List.range 256).map (299 - ·) := by decide +kernel

/-! ## A run that parses one text twice -/

/-- "Let _a_ be ParseText(`"12"`, |Digits|). Let _b_ be ParseText(`"12"`, |Digits|). If _a_ is _b_, return 1. Return 0." -/
def twice : Machine.Program :=
  let parsed : Expr := .prim .parse [.lit (.string u%"12"), .lit (.nonterminal n%"Digits")]
  lower { algs := .ofEntries ([alg n%"Twice" [] [.let_ 1 n%"a" parsed, .let_ 2 n%"b" parsed,
    .if_ 3 (.is (var n%"a") (var n%"b")) [.return_ 0x0300 (num 1)] [], .return_ 4 (num 0)]].map fun a => (a.id, a)) } PrimTest.parser

/-- What a run returned, and its configuration. -/
def ended : RunResult M (host .v8) → Option (Value M × Config M (host .v8))
  | .done v c _ => some (v, c)
  | _ => none

/-- spec 011 FR19, spec 015 FR1 (§5.1.4): "New Parse Nodes are instantiated for each invocation of the parser", so the two trees of one text are two values, though one of them was never parsed. A run
that keeps texts ends in the configuration in which the other one ends, and has one text then; and one that has the text before ends there as well. -/
theorem one_text_has_two_trees : (match start twice (host .v8) n%"Twice" [] (0 : Nat) with
    | .error _ => false
    | .ok c => match ended (run 100 twice (host .v8) c []), runKeeping 100 0 twice (host .v8) [] c [] with
      | some (.math (.int 0), c₁), (r, trees, _) => match ended r, ended (runKeeping 100 0 twice (host .v8) trees c []).1 with
        | some (_, c₂), some (_, c₃) => decide (c₁ = c₂) && decide (c₂ = c₃) && trees.length == 1
        | _, _ => false
      | _, _ => false) = true := by decide +kernel

/-! ## A wrong way -/

/-- Found by the text alone, as if the goal symbol and its parameters were all the same. -/
def byTextAlone (kept : Trees M telling) (goal args : Nat) (strict : Bool) (text : M.Str) : Except ParseFailure ParseNode :=
  match kept.find? fun x => M.strIs x.text text with
  | some x => .ok x.root
  | none => telling.parse goal args strict (M.strUnits text)

/-- The parameters in a tree, which `telling` writes there. -/
def argsIn : Except ParseFailure ParseNode → Option Nat
  | .ok (.node _ args ..) => some args
  | _ => none

/-- spec 005 FR13, spec 011 FR19: no proof can say that the text alone is enough. `/a/` and `/a/u` have other trees. -/
theorem not_byTextAlone : ¬ ∀ (kept : Trees M telling) (goal args : Nat) (strict : Bool) (text : M.Str),
    byTextAlone kept goal args strict text = telling.parse goal args strict (M.strUnits text) := fun h =>
  absurd (congrArg argsIn (h (after [(1, 4, false, text [0x61])]) 1 5 false (text [0x61])))
    (show argsIn (byTextAlone (after [(1, 4, false, text [0x61])]) 1 5 false (text [0x61])) ≠ argsIn (telling.parse 1 5 false (M.strUnits (text [0x61]))) by decide +kernel)

end EcmaEngine.TreesTest
