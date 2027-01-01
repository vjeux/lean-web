import Ecma.Notation.Program

/-!
# Cases for the notation's types

Small pieces of ECMA-262 written by hand in the notation's Lean types, and what the types promise:
lookups and linking reduce in the kernel. The generated data has the same shape.
-/

namespace Ecma.Notation.Test

/-- §14.6:
```
IfStatement[Yield, Await, Return] :
  `if` `(` Expression[+In, ?Yield, ?Await] `)` Statement[?Yield, ?Await, ?Return] `else` Statement[?Yield, ?Await, ?Return]
  `if` `(` Expression[+In, ?Yield, ?Await] `)` Statement[?Yield, ?Await, ?Return] [lookahead != `else`]
``` -/
def ifStatement : Production where
  nt := n%"IfStatement"
  kind := .syntactic
  params := [n%"Yield", n%"Await", n%"Return"]
  alternatives := [
    { id := n%"IfStatement.1", guards := [],
      symbols := [
        .terminal [0x69, 0x66], .terminal [0x28],
        .nonterminal n%"Expression" [⟨n%"In", .set⟩, ⟨n%"Yield", .same⟩, ⟨n%"Await", .same⟩],
        .terminal [0x29],
        .nonterminal n%"Statement" [⟨n%"Yield", .same⟩, ⟨n%"Await", .same⟩, ⟨n%"Return", .same⟩],
        .terminal [0x65, 0x6C, 0x73, 0x65],
        .nonterminal n%"Statement" [⟨n%"Yield", .same⟩, ⟨n%"Await", .same⟩, ⟨n%"Return", .same⟩]] },
    { id := n%"IfStatement.2", guards := [],
      symbols := [
        .terminal [0x69, 0x66], .terminal [0x28],
        .nonterminal n%"Expression" [⟨n%"In", .set⟩, ⟨n%"Yield", .same⟩, ⟨n%"Await", .same⟩],
        .terminal [0x29],
        .nonterminal n%"Statement" [⟨n%"Yield", .same⟩, ⟨n%"Await", .same⟩, ⟨n%"Return", .same⟩],
        .lookahead false [[.terminal [0x65, 0x6C, 0x73, 0x65]]]] }]

/-- §7.2.14:
```
1. If SameType(_x_, _y_) is *false*, return *false*.
1. If _x_ is a Number, then
  1. Return Number::equal(_x_, _y_).
1. Return SameValueNonNumber(_x_, _y_).
``` -/
def isStrictlyEqual : Alg where
  id := n%"IsStrictlyEqual"
  clause := n%"sec-isstrictlyequal"
  params := [
    { name := n%"x", type := .kind .languageValue },
    { name := n%"y", type := .kind .languageValue }]
  returns := .boolean
  body := .steps [
    .if_ 0x01 (.is (.call n%"SameType" [.var n%"x", .var n%"y"]) (.lit (.bool false)))
      [.return_ 0x0100 (.lit (.bool false))] [],
    .if_ 0x02 (.isA (.var n%"x") .number)
      [.return_ 0x0201 (.call n%"Number::equal" [.var n%"x", .var n%"y"])] [],
    .return_ 0x03 (.call n%"SameValueNonNumber" [.var n%"x", .var n%"y"])]

/-- §9.5.5, declared without steps. -/
def hostEnqueuePromiseJob : Alg where
  id := n%"HostEnqueuePromiseJob"
  clause := n%"sec-hostenqueuepromisejob"
  params := [
    { name := n%"job", type := .kind .jobClosure },
    { name := n%"realm", type := .either [.record n%"Realm Record", .null] }]
  returns := .lit (.enum n%"unused")
  body := .hostDefined

/-- What a standard that defines the hook gives: here, steps that only return. -/
def hostEnqueuePromiseJobSteps : Alg where
  id := n%"HostEnqueuePromiseJob"
  clause := n%"hostenqueuepromisejob"
  params := [{ name := n%"job" }, { name := n%"realm" }]
  returns := .lit (.enum n%"unused")
  body := .steps [.return_ 0x01 (.lit (.enum n%"unused"))]

/-- A small “ECMA-262”. -/
def language : Program where
  productions := .node n%"IfStatement" ifStatement .leaf .leaf
  algs := .node n%"IsStrictlyEqual" isStrictlyEqual .leaf
    (.node n%"HostEnqueuePromiseJob" hostEnqueuePromiseJob .leaf .leaf)

/-- A small “HTML” that defines one of ECMA-262's hooks. -/
def environment : Program where
  fills := [hostEnqueuePromiseJobSteps]

/-- What an algorithm of a linked program does: the number of its steps, or `none` when the host
defines it. -/
def stepCount (p : Except LinkError Program) (alg : Name) : Except LinkError (Option Nat) :=
  p.map fun p => match p.algs.find? alg with
    | some { body := .steps ss, .. } => some ss.length
    | some { body := .hostDefault ss, .. } => some ss.length
    | _ => none

/-- The answer a link gives, or why it is refused, in a form with decidable equality. -/
def outcome {α : Type} (p : Except LinkError (Option α)) : Option LinkError × Option α :=
  match p with
  | .ok n => (none, n)
  | .error e => (some e, none)

/-- spec 010 FR1, FR4: a lookup in a table of algorithms gives the algorithm, in the kernel. -/
example : (language.algs.find? n%"IsStrictlyEqual").map (·.clause) = some n%"sec-isstrictlyequal" := by
  decide

/-- spec 010 FR4: the tables are search trees. -/
example : language.algs.ordered = true := by decide

/-- spec 010 FR1: a chain production is one with exactly one nonterminal on its right-hand side. -/
example : ifStatement.alternatives.map (·.chain?) = [none, none] := by decide

/-- spec 010 FR11 (`program_link_cases`): a definition fills the host-defined declaration of its
name, and leaves the other algorithms alone. -/
theorem link_fills :
    outcome (stepCount (Program.link [language, environment]) n%"HostEnqueuePromiseJob") = (none, some 1) ∧
    outcome (stepCount (Program.link [environment, language]) n%"HostEnqueuePromiseJob") = (none, some 1) ∧
    outcome (stepCount (Program.link [language, environment]) n%"IsStrictlyEqual") = (none, some 3) := by
  decide

/-- spec 010 FR11 (`program_link_cases`): without a definition, the declaration stays the host's. -/
theorem link_alone :
    outcome (stepCount (Program.link [language]) n%"HostEnqueuePromiseJob") = (none, none) := by
  decide

/-- spec 010 FR11 (`program_link_cases`): two definitions of one name are refused, whether both are
algorithms of their own or both fill the same declaration. -/
theorem link_refuses_double_definition :
    outcome (stepCount (Program.link [language, language]) n%"IsStrictlyEqual") =
      (some (.definedTwice n%"IfStatement"), none) ∧
    outcome (stepCount (Program.link [language, environment, environment]) n%"IsStrictlyEqual") =
      (some (.definedTwice n%"HostEnqueuePromiseJob"), none) := by
  decide

/-- spec 010 FR11 (`program_link_cases`): two programs can say what one thing has, as HTML says more of the DOM Standard's documents, and the linked program has all of it, the first program's in front. One of them that
names what the other one has is refused. -/
theorem link_joins_members :
    let says (names : List Name) : Program := { members := .ofSorted [(n%"Document", names.map fun name => { name })] }
    let has (ps : List Program) := outcome ((Program.link ps).map fun p => (p.members.find? n%"Document").map (·.map (·.name)))
    has [says [n%"URL", n%"type"], says [n%"active parser"]] = (none, some [n%"URL", n%"type", n%"active parser"]) ∧
    has [says [n%"URL", n%"type"], says [n%"active parser", n%"type"]] = (some (.definedTwice n%"Document"), none) := by
  decide

/-- spec 010 FR11 (`program_link_cases`): a definition of a hook no program declares is refused. -/
theorem link_refuses_undeclared :
    outcome (stepCount (Program.link [environment]) n%"HostEnqueuePromiseJob") =
      (some (.notDeclared n%"HostEnqueuePromiseJob"), none) := by
  decide

/-- spec 010 FR4, FR11: linking keeps the tables balanced search trees. -/
example : (match Program.link [language, environment] with
    | .ok p => p.algs.ordered && p.productions.ordered
    | .error _ => false) = true := by decide

/-- spec 010 FR4: `ofSorted` keeps every entry, and `find?` finds each. -/
example :
    let entries := (List.range 20).map fun i => (3 * i + 1, i)
    let m := NameMap.ofSorted entries
    m.toList = entries ∧ m.ordered = true ∧ entries.all (fun (k, v) => m.find? k == some v) = true := by
  decide

end Ecma.Notation.Test
