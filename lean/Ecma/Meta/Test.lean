import Ecma.Meta.Decide
import Ecma.Meta.Link

/-!
# Tests of the commands that write programs down
-/

namespace Ecma.Meta.Test

open Notation

/-- An algorithm with these steps. -/
def alg (id : Name) (body : Body) : Alg := { id, clause := n%"test", kind := .operation, params := [], body }

/-- A standard that declares an operation of the host and calls it. -/
def first : Notation.Program where
  algs := .node n%"HostAsk" (alg n%"HostAsk" .hostDefined)
    (.node n%"Ask" (alg n%"Ask" (.steps [.return_ 1 (.call n%"HostAsk" [])])) .leaf .leaf) .leaf
  slots := .node n%"thing" [n%"Slot"] .leaf .leaf
  members := .node n%"thing" [{ name := n%"size" }] .leaf .leaf
  symbols := [n%"iterator"]

/-- Another one, which has steps for it. -/
def second : Notation.Program where
  algs := .node n%"Other" (alg n%"Other" .untranscribed) .leaf .leaf
  symbols := [n%"other"]
  globals := [.data (.string u%"x") (.lit (.bool true)) true false true]
  members := .node n%"thing" [{ name := n%"color" }] .leaf .leaf
  fills := [alg n%"HostAsk" (.steps [.return_ 1 (.lit .null)])]

link_literal both := [first, second]

/-- spec 010 FR11, spec 011 FR14: the linked program is written down as it is. -/
example : Notation.Program.link [first, second] = .ok both := both.eq_link

/-- spec 010 FR11: what compiled code gets is the same: the operation of the host has its steps, and the rest of both
programs is there. -/
example : both.algs.toList.map (·.1) = [n%"Ask", n%"Other", n%"HostAsk"] ∧
    (both.algs.find? n%"HostAsk").map (·.body matches .steps _) = some true ∧
    both.symbols = [n%"iterator", n%"other"] ∧ both.globals.length = 1 ∧ both.fills.length = 0 ∧
    (both.members.find? n%"thing").map (·.map (·.name)) = some [n%"size", n%"color"] := by decide

/-- error: link_literal: Other is defined twice -/
#guard_msgs in link_literal twice := [second, second]

/-- A parser for programs without source text. -/
def parser : ParserOps where
  parse goal _ _ _ := .error (.unsupported goal)

literal_program Both := lower both parser for [n%"Ask"]

/-- spec 011 FR14: a lowered program is written down as it is, also the algorithms that are not literals. -/
example : lower both parser = Both ∧ (Both.def? n%"HostAsk").isSome = true := ⟨Both.eq_lower, by decide +kernel⟩

/-- spec 011 FR14: the kernel's answer is the proof. The error says when that answer is another one, and when there is none. -/
example : 2 ^ 100 % 7 = 2 := by kernel_decides

/-- error: the kernel evaluates the statement to false -/
#guard_msgs in example : 2 ^ 100 % 7 = 3 := by kernel_decides

/-- A statement that nobody knows how to decide. -/
opaque unknown : Bool

/-- error: the kernel does not evaluate the statement -/
#guard_msgs in example : unknown = true := by kernel_decides

/-- error: expected a statement without variables -/
#guard_msgs in example (n : Nat) : n = n + 0 := by kernel_decides

/-- spec 011 FR14: both sides of an equality are computed by the kernel alone, also of what nobody can decide, and with a variable that nothing hangs on. -/
theorem computed (unused : Nat) : (fun n => (2 ^ 100 % 7 + n, unused)) = fun n => (2 + n, unused) := by kernel_computes

/--
error: (kernel) declaration type mismatch, 'Ecma.Meta.Test._example' has type
  3 = 3
but it is expected to have type
  2 ^ 100 % 7 = 3
-/
#guard_msgs in example : 2 ^ 100 % 7 = 3 := by kernel_computes

/-- error: expected an equality -/
#guard_msgs in example : 1 < 2 := by kernel_computes

end Ecma.Meta.Test
