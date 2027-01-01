import Ecma.Lower.Program
import Ecma.Machine.Run
import EcmaEngine.Model

/-!
# Tests of the machine

Small programs, written in the notation, lowered and run on the exact model by the kernel (spec 011 FR14).
-/

namespace EcmaEngine.Test

open Ecma Ecma.Notation Ecma.Machine

/-! ## A program and a host -/

def alg (id : Name) (params : List Name) (body : List Notation.Step) : Alg :=
  { id, clause := n%"test", params := params.map fun x => { name := x }, body := .steps body }

def var (x : Name) : Expr := .var x
def num (n : Int) : Expr := .lit (.math n 1)
def none_ : Expr := .lit .undefined

/-- Sum of the numbers from 1 to _n_, in a loop. -/
def sum : Alg := alg n%"Sum" [n%"n"] [
  .let_ 1 n%"total" (num 0),
  .let_ 2 n%"i" (num 0),
  .while_ 3 (.compare .lt (var n%"i") (var n%"n")) [
    .set 0x0301 (var n%"i") (.prim .add [var n%"i", num 1]),
    .set 0x0302 (var n%"total") (.prim .add [var n%"total", var n%"i"])],
  .return_ 4 (var n%"total")]

/-- Factorial, by calls. -/
def factorial : Alg := alg n%"Factorial" [n%"n"] [
  .if_ 1 (.compare .eq (var n%"n") (num 0)) [.return_ 0x0100 (num 1)] [],
  .return_ 2 (.prim .mul [var n%"n", .call n%"Factorial" [.prim .sub [var n%"n", num 1]]])]

def forever : Alg := alg n%"Forever" [] [.repeat_ 1 [.note 2]]

def wrong : Alg := alg n%"Wrong" [] [.note 1, .assert 2 (.is (num 1) (num 2)), .return_ 3 none_]

/-- “Let _r_ be HostAsk(_x_). Return _r_ + 1.” -/
def ask : Alg := alg n%"Ask" [n%"x"] [
  .let_ 1 n%"r" (.call n%"HostAsk" [var n%"x"]),
  .return_ 2 (.prim .add [var n%"r", num 1])]

/-- A program whose [[Call]] calls itself, one execution context deeper each time (§10.2.1). -/
def recurse : Alg := alg n%"Recurse" [n%"O", n%"thisArgument", n%"argumentsList"] [
  .let_ 1 n%"calleeContext" (.prim .newContext []),
  .set 2 (.prim .component [var n%"calleeContext", .lit (.enum n%"Realm")]) (.prim .currentRealm []),
  .act 3 .pushContext [var n%"calleeContext"],
  .let_ 4 n%"result" (.internalMethod (var n%"O") n%"Call" [none_, .list []]),
  .act 5 .removeContext [var n%"calleeContext"],
  .return_ 6 (var n%"result")]

/-- As `recurse`, with the call in tail position (§15.10.3), and an end after `argumentsList` calls. -/
def tailRecurse : Alg := alg n%"TailRecurse" [n%"O", n%"thisArgument", n%"argumentsList"] [
  .let_ 1 n%"calleeContext" (.prim .newContext []),
  .set 2 (.prim .component [var n%"calleeContext", .lit (.enum n%"Realm")]) (.prim .currentRealm []),
  .act 3 .pushContext [var n%"calleeContext"],
  .if_ 4 (.compare .eq (.index (var n%"argumentsList") (num 0)) (num 0)) [
    .act 0x0401 .removeContext [var n%"calleeContext"], .return_ 0x0402 (num 0)] [],
  .act 5 .discardResources [],
  .let_ 6 n%"result" (.internalMethod (var n%"O") n%"Call"
    [none_, .list [.prim .sub [.index (var n%"argumentsList") (num 0), num 1]]]),
  .act 7 .removeContext [var n%"calleeContext"],
  .return_ 8 (var n%"result")]

/-- 100 calls in tail position, then `recurse`, one execution context deeper each time. -/
def tailMain : Alg := alg n%"TailMain" [] [
  .let_ 1 n%"realm" (.prim .newRecord [.lit (.enum n%"Realm Record")]),
  .set 2 (.field (var n%"realm") n%"Intrinsics") (.prim .newRecord [.lit (.enum n%"Record")]),
  .set 3 (.field (.field (var n%"realm") n%"Intrinsics") n%"RangeError.prototype") (.lit .null),
  .set 3 (.field (.field (var n%"realm") n%"Intrinsics") n%"InternalError.prototype") (.lit .null),
  .let_ 4 n%"context" (.prim .newContext []),
  .set 5 (.prim .component [var n%"context", .lit (.enum n%"Realm")]) (var n%"realm"),
  .act 6 .pushContext [var n%"context"],
  .let_ 7 n%"O" (.prim .newObject [.list []]),
  .act 8 .setInternalMethod [var n%"O", .lit (.enum n%"Call"), .lit (.algorithm n%"TailRecurse")],
  .let_ 9 n%"result" (.internalMethod (var n%"O") n%"Call" [none_, .list [num 100]]),
  .if_ 10 (.not (.is (var n%"result") (num 0))) [.return_ 0x0a01 (var n%"result")] [],
  .act 11 .setInternalMethod [var n%"O", .lit (.enum n%"Call"), .lit (.algorithm n%"Recurse")],
  .return_ 12 (.internalMethod (var n%"O") n%"Call" [none_, .list []])]

def recurseMain : Alg := alg n%"RecurseMain" [] [
  .let_ 1 n%"realm" (.prim .newRecord [.lit (.enum n%"Realm Record")]),
  .set 2 (.field (var n%"realm") n%"Intrinsics") (.prim .newRecord [.lit (.enum n%"Record")]),
  .set 3 (.field (.field (var n%"realm") n%"Intrinsics") n%"RangeError.prototype") (.lit .null),
  .set 3 (.field (.field (var n%"realm") n%"Intrinsics") n%"InternalError.prototype") (.lit .null),
  .let_ 4 n%"context" (.prim .newContext []),
  .set 5 (.prim .component [var n%"context", .lit (.enum n%"Realm")]) (var n%"realm"),
  .act 6 .pushContext [var n%"context"],
  .let_ 7 n%"O" (.prim .newObject [.list []]),
  .act 8 .setInternalMethod [var n%"O", .lit (.enum n%"Call"), .lit (.algorithm n%"Recurse")],
  .return_ 9 (.internalMethod (var n%"O") n%"Call" [none_, .list []])]

/-- A call of a function that calls nothing, with the arguments « 1, 2, 3 », and in a realm that has a *RangeError*. -/
def argumentsMain : Alg := alg n%"ArgumentsMain" [] [
  .let_ 1 n%"realm" (.prim .newRecord [.lit (.enum n%"Realm Record")]),
  .set 2 (.field (var n%"realm") n%"Intrinsics") (.prim .newRecord [.lit (.enum n%"Record")]),
  .set 3 (.field (.field (var n%"realm") n%"Intrinsics") n%"RangeError.prototype") (.lit .null),
  .let_ 4 n%"context" (.prim .newContext []),
  .set 5 (.prim .component [var n%"context", .lit (.enum n%"Realm")]) (var n%"realm"),
  .act 6 .pushContext [var n%"context"],
  .let_ 7 n%"O" (.prim .newObject [.list []]),
  .act 8 .setInternalMethod [var n%"O", .lit (.enum n%"Call"), .lit (.algorithm n%"CountArguments")],
  .return_ 9 (.internalMethod (var n%"O") n%"Call" [none_, .list [num 1, num 2, num 3]])]

/-- What it calls: a [[Call]] that returns how many arguments there are. -/
def countArguments : Alg := { alg n%"CountArguments" [n%"O", n%"thisArgument", n%"argumentsList"] [
  .return_ 1 (.prim .listLength [var n%"argumentsList"])] with completion := true }

/-- Steps that a closure holds and that refer to the *this* value, as Web IDL writes the behaviour of a
function: “Let _steps_ be … Let _F_ be CreateBuiltinFunction(_steps_, …)”, and the result of calling _F_ with
3 as *this* and 5. -/
def behaviour : Alg := alg n%"Behaviour" [n%"x"] [
  .let_ 1 n%"steps" (.closure false [{ name := n%"y" }] [n%"x"] [
    .return_ 1 (.prim .add [.thisValue, .prim .mul [num 10,
      .prim .add [var n%"x", .prim .mul [num 10, var n%"y"]]]])]),
  .let_ 2 n%"F" (.prim .newBuiltinFunction [var n%"steps", .list []]),
  .let_ 3 n%"result" (.prim .evaluateBuiltin [var n%"F", num 3, .list [num 5], none_]),
  .return_ 4 (.field (var n%"result") n%"Value")]

/-- The same steps, called as an Abstract Closure: there is no *this* value to take. -/
def behaviourCalled : Alg := alg n%"BehaviourCalled" [n%"x"] [
  .let_ 1 n%"steps" (.closure false [] [] [.return_ 1 .thisValue]),
  .return_ 2 (.apply (var n%"steps") [var n%"x", none_])]

/-- Whether functions with these behaviours are constructors: 1 for the one that asks for NewTarget, 10 for the
one that does not. -/
def constructors : Alg := alg n%"Constructors" [] [
  .let_ 1 n%"n" (num 0),
  .let_ 2 n%"F" (.prim .newBuiltinFunction [.closure false [] [] [.return_ 1 .newTarget], .list []]),
  .let_ 3 n%"G" (.prim .newBuiltinFunction [.closure false [] [] [.return_ 1 .thisValue], .list []]),
  .if_ 4 (.hasInternalMethod (var n%"F") n%"Construct") [
    .set 5 (var n%"n") (.prim .add [var n%"n", num 1])] [],
  .if_ 6 (.hasInternalMethod (var n%"G") n%"Construct") [
    .set 7 (var n%"n") (.prim .add [var n%"n", num 10])] [],
  .return_ 8 (var n%"n")]

/-- A map with three entries: the second is set again, the first is removed and set again. The values in order,
as the digits of a number. -/
def order : Alg :=
  { alg n%"Order" [] [
      .let_ 1 n%"map" (.record n%"Record" [n%"a", n%"b", n%"c"] [num 1, num 2, num 3]),
      .set 2 (.field (var n%"map") n%"b") (num 4),
      .act 3 .setFieldNamed [var n%"map", .lit (.enum n%"a"), var n%"nothing"],
      .set 4 (.field (var n%"map") n%"a") (num 5),
      .let_ 5 n%"n" (num 0),
      .forEach 6 n%"entry" (.prim .entries [var n%"map"]) [
        .set 7 (var n%"n") (.prim .add [.prim .mul [var n%"n", num 10], .index (var n%"entry") (num 1)])],
      .return_ 8 (var n%"n")] with
    params := [{ name := n%"nothing", mode := .optional }] }

def program : Machine.Program :=
  lower {
    algs := .ofEntries ([sum, factorial, forever, wrong, ask, recurse, recurseMain, argumentsMain, countArguments, tailRecurse, tailMain,
      behaviour, behaviourCalled, constructors, order,
      { id := n%"HostAsk", clause := n%"test", params := [{ name := n%"x" }], body := .hostDefined }].map
        fun a => (a.id, a))
    objects := .ofEntries [(n%"built-in function object",
      [(n%"Call", n%"Recurse"), (n%"Construct", n%"Recurse")])] }
    { parse := fun _ _ _ _ => .error .limit }

/-- A host whose only operation adds a choice to its argument and counts how often it was asked. -/
def host (p : Profile) : HostOps (model p) where
  State := Nat
  Choice := Nat
  op := fun alg args _ σ asked => match Nat.beq alg n%"HostAsk", args with
    | true, [.math (.int n)] => .choose fun c => match Nat.ble c 9 with
      | true => some (.math (.int (n + c)), σ, asked + 1)
      | false => none
    | _, _ => .stop (.unsupported alg)

/-- What a run ends with, without its configuration. -/
inductive Outcome where
  | returns (n : Int) (steps : Nat) (asked : Nat)
  | throws (steps : Nat)
  | other (steps : Nat)
  | stops (why : Stop)
  | needsChoice
  | outOfSteps
deriving DecidableEq, Repr

/-- What a run of an algorithm of `P` ends with, for integers as arguments. -/
def outcomeOf (P : Machine.Program) (budget : Nat) (main : Name) (args : List Int) (choices : List Nat := [])
    (p : Profile := .v8) : Outcome :=
  match start P (host p) main (args.map fun n => .math (.int n)) (0 : Nat) with
  | .error why => .stops why
  | .ok c => match run budget P (host p) c choices with
    | .done (.math (.int n)) c _ => .returns n c.steps c.host
    | .done (.completion t _ _) c _ => match Nat.beq t n%"throw" with
      | true => .throws c.steps
      | false => .other c.steps
    | .done _ c _ => .other c.steps
    | .stop why _ _ => .stops why
    | .needsChoice _ => .needsChoice
    | .outOfSteps _ _ => .outOfSteps

def outcome (budget : Nat) (main : Name) (args : List Int) (choices : List Nat := []) (p : Profile := .v8) :
    Outcome := outcomeOf program budget main args choices p

/-! ## Tests -/

/-- spec 011 FR14: the kernel runs a small program to its result. -/
theorem Kernel.runs_small : outcome 1000 n%"Sum" [10] = .returns 55 44 0 := by decide +kernel

/-- spec 011 FR5, FR14: calls and returns. -/
example : outcome 1000 n%"Factorial" [10] = .returns 3628800 32 0 := by decide +kernel

/-- spec 011 FR5: a program that never ends uses up any budget; one that ends, a budget one step too
small. -/
theorem run_reports_out_of_steps :
    outcome 200 n%"Forever" [] = .outOfSteps ∧
    outcome 43 n%"Sum" [10] = .outOfSteps ∧ outcome 44 n%"Sum" [10] = .returns 55 44 0 := by
  decide +kernel

/-- spec 011 FR9: the stop names the algorithm and its step. -/
theorem machine_stops_on_failed_assert : outcome 100 n%"Wrong" [] = .stops (.assertionFailed n%"Wrong" 2) := by decide +kernel

/-- spec 011 FR12: an algorithm without steps is one call of the host's operation, which takes a choice and
changes the host's state. -/
theorem host_defined_calls_go_through_op : outcome 100 n%"Ask" [5] [7] = .returns 13 2 1 := by decide +kernel

/-- spec 011 FR12, spec 014 FR3: a choice the operation does not allow, and one that is missing. -/
example : outcome 100 n%"Ask" [5] [10] = .stops .invalidChoice ∧ outcome 100 n%"Ask" [5] = .needsChoice := by
  decide +kernel

/-- The configuration after `n` steps of `Ask`, with one choice. -/
def after (n choice : Nat) : Option (Config (model .v8) (host .v8)) :=
  match start program (host .v8) n%"Ask" [.math (.int 5)] (0 : Nat) with
  | .error _ => none
  | .ok c => match run n program (host .v8) c [choice] with
    | .outOfSteps c _ => some c
    | _ => none

instance (p : Profile) : DecidableEq (host p).State := inferInstanceAs (DecidableEq Nat)

/-- spec 011 FR13: whole configurations are compared, with their stores, frames and host states. -/
theorem configurations_are_compared :
    decide (after 1 7 = after 1 7) = true ∧ decide (after 1 7 = after 1 8) = false ∧
    decide (after 0 7 = after 1 7) = false := by decide +kernel

/-- A profile with room for `n` execution contexts. -/
def shallow (n : Nat) (p : Profile := .v8) : Profile :=
  { p with limits := { p.limits with callDepth := n } }

/-- spec 011 FR8, spec 012 FR8: the call that does not fit in the execution context stack throws an error that the program can catch, and how many fit is up to the profile. In SpiderMonkey it is an
*InternalError*, which the standard does not have. -/
theorem limits_are_profile_parameters : outcome 1000 n%"RecurseMain" [] (p := shallow 3) = .throws 23 ∧
    outcome 1000 n%"RecurseMain" [] (p := shallow 5) = .throws 35 ∧
    outcome 1000 n%"RecurseMain" [] (p := shallow 3 .spidermonkey) = .throws 23 := by
  decide +kernel

/-- A profile in which a call can have `n` arguments. -/
def few (n : Nat) (p : Profile := .v8) : Profile := { p with limits := { p.limits with arguments := n } }

/-- spec 011 FR8, spec 012 FR8: a call with more arguments than the profile allows throws a *RangeError* before its first step, in all three
engines. -/
theorem arguments_are_a_profile_parameter :
    outcome 1000 n%"ArgumentsMain" [] (p := few 2) = .throws 10 ∧
    outcome 1000 n%"ArgumentsMain" [] (p := few 2 .spidermonkey) = .throws 10 ∧
    outcome 1000 n%"ArgumentsMain" [] (p := few 2 .javascriptcore) = .throws 10 ∧
    outcome 1000 n%"ArgumentsMain" [] (p := few 3) = .other 11 := by
  decide +kernel

/-- spec 011 FR8, spec 012 FR8 (§15.10.3; DIFFERENCES.md): 100 calls in tail position fit in three execution contexts where
the profile has proper tail calls, as in JavaScriptCore and in test262, and calls that are not in tail position do not fit
after them either; in V8 and SpiderMonkey, which have none, the third one does not fit. -/
theorem tail_calls_are_a_profile_parameter :
    outcome 1000 n%"TailMain" [] (p := shallow 3 .test262) = .throws 832 ∧
    outcome 1000 n%"TailMain" [] (p := shallow 3 .javascriptcore) = .throws 832 ∧
    outcome 1000 n%"TailMain" [] (p := shallow 3 .v8) = .throws 28 ∧
    outcome 1000 n%"TailMain" [] (p := shallow 3 .spidermonkey) = .throws 28 := by
  decide +kernel

/-- spec 011 FR4: steps that refer to the *this* value and are not within a built-in function are the behaviour
of one: they get it when the function is called, after what they captured (§10.3.3). -/
example : outcome 100 n%"Behaviour" [1] = .returns 513 6 0 := by decide +kernel

/-- spec 011 FR4: nothing else can call them. -/
example : outcome 100 n%"BehaviourCalled" [1] =
    .stops (.stuck n%"BehaviourCalled" 2 n%"BehaviourCalled#01") := by
  decide +kernel

/-- spec 011 FR4: steps that ask for NewTarget are a constructor's. -/
example : outcome 100 n%"Constructors" [] = .returns 1 7 0 := by decide +kernel

/-- spec 011 FR3: the fields of a Record are in the order they were first set, and one set to no value is
gone. -/
example : outcome 100 n%"Order" [] = .returns 435 17 0 := by decide +kernel

/-- spec 004 FR17: an algorithm the program does not have. -/
example : outcome 100 n%"Missing" [] = .stops (.unsupported n%"Missing") := by decide +kernel

end EcmaEngine.Test
