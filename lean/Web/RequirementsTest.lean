import Web.Gen.Webgpu.R20261116.Clauses.BulkAsynchronyInSentences
import Web.Gen.Webgpu.R20261116.Clauses.Definitions
import Web.Gen.Webgpu.R20261116.Clauses.Operations
import Web.InfraRun

/-!
# What WebGPU requires, run both ways

“If any of the following conditions are unsatisfied …: • _this_ must be ⟦valid⟧.” is `if IsValid(thisObject) is not true then return false` in a closure, which `RequirementsAreMet` runs. Each requirement is run here with a
thing that meets it and with one that does not.
-/

namespace Web.InfraTest

open Ecma Machine Notation

private def x (name : Name) : Expr := .var name

private def must (path : Nat) (algorithm : Name) (args : List Expr) : Step :=
  .if_ path (.not (.is (.call algorithm args) (.lit (.bool true)))) [.return_ (path * 256) (.lit (.bool false))] []

/-- Two requirements as `gen` makes them of a text (`Web.Gen.Webgpu`, `GPUCommandEncoder.finish`), and what is done after them. -/
private def asking : Alg :=
  { id := n%"Asking", clause := n%"case", params := [{ name := n%"object" }, { name := n%"target" }], body := .steps [
      .let_ 1 n%"it" (.call n%"RequirementsAreMet" [.closure false [] [n%"object", n%"target"]
        [must 0x0101 n%"IsValid" [x n%"object"], must 0x0102 n%"IsValidToUseWith" [x n%"object", x n%"target"], .return_ 0x0103 (.lit (.enum n%"unused"))]]),
      .if_ 2 (.is (x n%"it") (.lit (.bool false))) [.return_ 0x0200 (.lit (.string u%"unmet"))] [], .return_ 3 (.lit (.string u%"met"))] }

/-- The same of a thing with itself, which has the device that it has. -/
private def askingItself : Alg :=
  { id := n%"AskingItself", clause := n%"case", params := [{ name := n%"object" }], body := .steps [.return_ 1 (.call n%"Asking" [x n%"object", x n%"object"])] }

private def asked : Machine.Program :=
  let algs := [Gen.Webgpu.R20261116.«IsValid», Gen.Webgpu.R20261116.«IsValidToUseWith», Gen.Webgpu.R20261116.«RequirementsAreMet», asking, askingItself]
  lower { Gen.Infra.R202607.program with algs := .ofEntries (algs.map fun a => (a.id, a)) } { parse := fun _ _ _ _ => .error .limit }

private def answer (alg : Name) (args : List V) : V := match createAgent asked M 0 none M.empty with
  | (agent, σ) => match makeAll args σ with
    | (vs, σ) => match activate asked alg vs σ with
      | .error why => .stops why
      | .ok (frame, σ) => match Machine.run 100000 asked host ⟨[frame], [], agent, σ, page, 0⟩ [] with
        | .done v c _ => show_ c.store 8 v
        | .stop why _ _ => .stops why
        | _ => .goesOn

/-- spec 020 FR1, spec 026 FR8: a requirement that is met lets the steps go on, and one that is not ends them, each of the two that a list has: the object is valid, and it is valid to use with another one only if its device
is (WebGPU §3.1.2). An algorithm that says when its answer is no, and never that it is yes, says yes at its end. -/
def requirements_are_run : Bool :=
  let device (valid : Bool) : V := .r n%"device" [(n%"valid", .b valid)]
  let thing (valid deviceIsValid : Bool) : V := .r n%"thing" [(n%"valid", .b valid), (n%"device", device deviceIsValid)]
  let ask (valid deviceIsValid : Bool) : V := answer n%"AskingItself" [thing valid deviceIsValid]
  same (answer n%"IsValid" [thing true true]) T && same (answer n%"IsValid" [thing false true]) F &&
  same (answer n%"IsValidToUseWith" [thing true false, thing true true]) F &&
  same (ask true true) (.s (u%"met")) && same (ask false true) (.s (u%"unmet")) && same (ask true false) (.s (u%"unmet")) &&
  -- Another thing has another device.
  same (answer n%"Asking" [thing true true, thing true true]) (.s (u%"unmet"))

#guard requirements_are_run

end Web.InfraTest
