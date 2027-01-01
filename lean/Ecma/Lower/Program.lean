import Ecma.Log2
import Ecma.Lower.Alg
import Ecma.Lower.Table

/-!
# Lowering a program

`Ecma.lower` makes the machine's program out of a standard's (spec 011 FR4): every algorithm with steps
becomes code, and so does every rule of a syntax-directed operation and every early error rule. An algorithm
that is declared without steps is the host's (spec 011 FR12). One that is not transcribed yet is code that
stops the run as unsupported, with its name (spec 004 FR17).
-/

namespace Ecma.Lower

open Notation Machine

/-! ## Algorithms -/

/-- The aliases of parameters. -/
def aliases (ps : List Param) : List Local := ps.map fun p => .alias p.name

/-- Whether a local is what was passed for a parameter. -/
def isPassed : Local → Bool
  | .passed _ => true
  | _ => false

/-- The parameters whose presence the steps of a built-in function ask about: they are bound to what was passed,
and the parameter is a local after it. -/
def bindPassed (asked : List Local) : List Local → List Local
  | [] => []
  | .alias x :: ls => match asked.any (Local.passed x).same with
    | true => .passed x :: bindPassed asked ls
    | false => .alias x :: bindPassed asked ls
  | l :: ls => l :: bindPassed asked ls

/-- "Such missing arguments are considered to be 'not present'", but the function behaves "as if it had been given …
the *undefined* value" (§18): the parameter gets what was passed, or *undefined*. -/
def fillPassed (locals : List Local) : List Local → List Line
  | [] => []
  | .passed x :: ls => match position? (.alias x) locals 0, position? (.passed x) locals 0 with
    | some i, some j =>
      ⟨0, .eval i (.lit .undefined)⟩ :: ⟨0, .branch (.isPresent (.var j)) 1⟩ :: ⟨0, .eval i (.var j)⟩ ::
        fillPassed locals ls
    | _, _ => fillPassed locals ls
  | _ :: ls => fillPassed locals ls

/-- The algorithms that something has the result of without their steps, each with what does (`EcmaEngine.ShortcutCorrect.answers_are_the_steps`). -/
def shortcuts : List (AlgId × Shortcut) :=
  [(n%"StringValue@IdentifierName.1", .identifierName), (n%"StringValue@Identifier.1", .identifierName),
    (n%"IsInTailPosition", .tailPosition), (n%"CalendarDateUntil", .dateUntil), (n%"Evaluation@IdentifierReference.1", .evaluateIdentifier),
    (n%"GetIdentifierReference", .identifierReference), (n%"GetValue", .getValue), (n%"PutValue", .putValue),
    (n%"ordinary object.[[Set]]", .setProperty), (n%"IsLessThan", .less), (n%"ToNumeric", .numeric), (n%"ToNumber", .numeric), (n%"Number::add", .addNumbers),
    (n%"CreatePerIterationEnvironment", .copyVariables), (n%"ToUint32", .indexNumber), (n%"StringToCodePoints", .codePoints), (n%"GetStringIndex", .stringIndex),
    (n%"CreateMappedArgumentsObject", .mappedArguments), (n%"MV@HexDigits.2", .hexDigits), (n%"ShallowestContainedJSONValue", .jsonValue)]

/-- The code of steps, as an algorithm whose first locals are `first` and take their values from the
arguments as `modes` says, and the algorithms of the closures in it. -/
def lowerBody (grammar : NameMap Production) (id : AlgId) (isConstructor : Bool) (first : List Local)
    (modes : List ParamMode) (params : List Param) (wrap : Bool) (body : List Step) (isBuiltin : Bool := false)
    (completion : Bool := wrap) (quantities : Bool := false) : List Proc :=
  let asked := match isBuiltin, (steps body).any Local.arguments.same with
    | false, _ => []
    | true, false => (steps body).filter isPassed
    -- The List of all arguments needs what was passed for each parameter.
    | true, true => params.filterMap fun p => match p.mode with
      | .rest => none
      | _ => some (.passed p.name)
  let aliases := first
  let first := bindPassed asked first
  let locals := union (union first aliases) ((steps body).filter fun l => !isPassed l)
  let modes := match isBuiltin with
    -- A parameter whose presence nobody asks about is *undefined* when it is missing.
    | true => (first.zip modes).map fun (l, m) => match m with
      | .rest => .rest
      | _ => match isPassed l with
        | true => .optional
        | false => .required
    | false => modes
  let c : Ctx := {
    grammar, owner := id, locals, size := locals.length, params := params.map (·.name), wrap
    hasThis := first.any ofFunction, quantities }
  match lowerSteps c body {} with
  | (code, s) => {
      id, isConstructor
      params := modes
      size := c.size + s.most
      node := position? .node first 0
      code := (fillPassed locals first ++ linesOf code).toArray
      onLimit := onLimitOf (linesOf code) completion
      shortcut := find? id shortcuts
      names := locals.map nameOf } :: s.closures

/-- An algorithm that stops the run: `what` is not there yet. -/
def missing (id : AlgId) (first : List Local) (modes : List ParamMode) (what : Name) : List Proc :=
  [{ id, params := modes, size := first.length, code := #[⟨0, .unsupported what⟩] }]

/-- What an algorithm takes before its parameters: the *this* value and NewTarget of a built-in function
(§10.3.3), the receiver of a method. -/
def before (a : Alg) : List Local :=
  match a.kind with
  | .builtinFunction | .builtinConstructor => [.this, .newTarget]
  | .method .. | .internalMethod .. => match a.receiver with
    | some x => [.alias x]
    | none => [.this]
  | .operation => []

/-- Whether an algorithm is the behaviour of a built-in function (§10.3, §18). -/
def isBuiltin (a : Alg) : Bool :=
  match a.kind with
  | .builtinFunction | .builtinConstructor => true
  | _ => false

/-- Whether an algorithm is the behaviour of a constructor. -/
def isConstructor (a : Alg) : Bool :=
  match a.kind with
  | .builtinConstructor => true
  | _ => false

/-- Whether the values an algorithm returns are passed to NormalCompletion (§5.2.4.4). “This rule does not apply within the Completion algorithm”, whose value is a
Completion Record already, which `asCompletion` leaves as it is. “skip return checks” in a header is for whoever checks the text, and changes no value: the default
steps of HostEnsureCanCompileStrings have it in the draft after ES2026 and return ~unused~, and `?` stands in front of every call. -/
def wraps (a : Alg) : Bool := a.completion

/-- The host-defined operations with a default implementation that an environment answers itself: the default of the first two is
what `Host.Hooks` has, and the third depends on when the environment runs jobs (§9.5.2, §9.5.3, §9.9.4.1). The fourth has steps in the draft
after ES2026 only, and `Host.Hooks` has what they do. Any other has the steps of its default, unless another standard fills it (`Program.link`). -/
def answered : List Name :=
  [n%"HostMakeJobCallback", n%"HostCallJobCallback", n%"HostEnqueueFinalizationRegistryCleanupJob", n%"HostEnsureCanCompileStrings"]

/-- The definitions an algorithm gives: its own and those of its closures. `first` is what it takes before
its parameters. -/
def define (grammar : NameMap Production) (first : List Local) (firstModes : List ParamMode) (a : Alg) :
    List (Name × Def) :=
  let first := first ++ aliases a.params
  let modes := firstModes ++ a.params.map (·.mode)
  let withSteps (body : List Step) := (lowerBody grammar a.id (isConstructor a) first modes a.params (wraps a) body (isBuiltin a)
    a.completion a.quantities).map fun p => (p.id, Def.proc p)
  match a.body with
  | .steps body => withSteps body
  | .hostDefined => [(a.id, .host)]
  | .hostDefault body => match answered.any (Nat.beq a.id) with
    | true => [(a.id, .host)]
    | false => withSteps body
  | .untranscribed => (missing a.id first modes a.id).map fun p => (p.id, .proc p)

/-- The definitions of an algorithm that is called by name. -/
def defineAlg (grammar : NameMap Production) (a : Alg) : List (Name × Def) :=
  define grammar (before a) ((before a).map fun _ => .required) a

/-! ## Rules for alternatives (§5.2.3) -/

/-- The nonterminals of the children of a Parse Node of this alternative, in order. A restriction has no
child; a child without a nonterminal has 0. -/
def childNames : List Symbol → List Name
  | [] => []
  | s :: ss => match s.hasChild with
    | true => s.nonterminal?.getD 0 :: childNames ss
    | false => childNames ss

/-- The position of occurrence `n` of a nonterminal, counted from `i`, or one that no Parse Node has. -/
def occurrence (nt : Name) : (n i : Nat) → List Name → Nat
  | _, i, [] => i + 1000000
  | n, i, x :: xs => match Nat.beq x nt with
    | true => match n with
      | 0 => i
      | n + 1 => occurrence nt n (i + 1) xs
    | false => occurrence nt n (i + 1) xs

/-- The alternative with an id. -/
def alternative? (productions : NameMap Production) (alt : Name) : Option Alternative :=
  match productions.find? (ParseNode.lhs 8 alt) with
  | some p => p.alternatives.find? fun a => Nat.beq a.id alt
  | none => none

/-- Where the children an algorithm refers to are in a Parse Node of an alternative. -/
def positions (productions : NameMap Production) (alt : Name) (kids : List (Name × Nat)) : List Nat :=
  match alternative? productions alt with
  | some a =>
    let names := childNames a.symbols
    kids.map fun (nt, n) => occurrence nt n 0 names
  | none => kids.map fun _ => 1000000

/-- The children the steps of a rule refer to. -/
def ruleKids (body : Body) : List (Name × Nat) :=
  match body with
  | .steps body => children (union [] (steps body))
  | _ => []

/-- The definitions of the algorithm of a rule. It takes the Parse Node and the children it refers to before
its parameters. -/
def defineRule (grammar : NameMap Production) (a : Alg) : List (Name × Def) :=
  let kids := ruleKids a.body
  define grammar (.node :: kids.map fun (nt, n) => .child nt n) (.required :: kids.map fun _ => .optional) a

/-- The rules of an operation for one alternative. -/
def rulesFor (productions : NameMap Production) (alt : Name) (cases : List SdoCase) : List Rule :=
  cases.map fun c =>
    { optionals := c.optionals, proc := c.alg.id, kids := positions productions alt (ruleKids c.alg.body) }

/-- A syntax-directed operation. -/
def lowerSdo (productions : NameMap Production) (o : Sdo) : SdoTable where
  rules := o.rules.mapWith (rulesFor productions)
  otherwise := o.otherwise.map fun a => { optionals := [], proc := a.id, kids := [] }

/-! ## Early errors (§17) -/

/-- An early error rule as a step: it returns *true* when there is an error. The parser finds the errors of
"must cover" rules, because it parses again what a node covers (spec 015 FR4). -/
def ruleStep (p : StepPath) : EarlyRule → List Step
  | .syntaxErrorIf c => [.if_ p c [.return_ (p * 256) (.lit (.bool true))] []]
  | .mustCover _ _ => []
  | .when c rule => [.if_ p c (ruleStep (p * 256) rule) []]
  | .untranscribed => [.set p (.lit (.enum n%"early error")) (.lit .undefined)]

/-- The rules from number `i` on, one step for each, and at the end that there is no error. -/
def ruleSteps : (i : Nat) → List EarlyRule → List Step
  | i, [] => [.return_ i (.lit (.bool false))]
  | i, r :: rs => ruleStep i r ++ ruleSteps (i + 1) rs

/-- The rules of one clause for one alternative, as an algorithm that says whether there is an error. -/
def earlyAlg (id : AlgId) (c : EarlyCase) : Alg where
  id
  clause := c.clause
  body := .steps (ruleSteps 1 c.rules)

/-- How many bytes a name has. -/
def nameLength (x : Name) : Nat := Nat.div (log2 x) 8 + 1

/-- What the early error rules of an alternative are kept under: `EarlyErrors@IfStatement.1`. -/
def earlyOwner (alt : Name) : AlgId := n%"EarlyErrors@" * 256 ^ nameLength alt + alt

/-- The id of the early error rules number `i` of an alternative: `EarlyErrors@IfStatement.1#01`. -/
def earlyId (alt : Name) (i : Nat) : AlgId := closureId (earlyOwner alt) i

/-- The rules for one alternative, from number `i`. -/
def earlyRules (productions : NameMap Production) (alt : Name) : (i : Nat) → List EarlyCase → List Rule
  | _, [] => []
  | i, c :: cs =>
    { optionals := c.optionals, proc := earlyId alt i,
      kids := positions productions alt (ruleKids (earlyAlg 0 c).body) } ::
      earlyRules productions alt (i + 1) cs

/-- The definitions of the rules for one alternative, from number `i`. -/
def defineEarly (grammar : NameMap Production) (alt : Name) : (i : Nat) → List EarlyCase → List (Name × Def)
  | _, [] => []
  | i, c :: cs => defineRule grammar (earlyAlg (earlyId alt i) c) ++ defineEarly grammar alt (i + 1) cs

/-! ## Programs -/

/-- Where definitions of a program come from. -/
inductive Source where
  /-- An algorithm that is called by name. -/
  | alg (id : Name)
  /-- The same algorithm under another name. -/
  | copy (id : Name) (of : Name)
  /-- Number `i` of `Prose.algorithms`. -/
  | prose (i : Nat)
  /-- Definition number `i` of an operation for an alternative. -/
  | rule (op alt : Name) (i : Nat)
  /-- The definition of an operation for the alternatives without a rule. -/
  | otherwise (op : Name)
  /-- The early errors of an alternative. -/
  | early (alt : Name)
deriving DecidableEq, Repr, Inhabited

/-- The sources of the definitions of an operation, each under the name of its algorithm. A definition for several
productions is there several times. -/
def sdoSources (op : Name) (o : Sdo) : List (Name × Source) :=
  (o.rules.toList.flatMap fun (alt, cases) => cases.zipIdx.map fun (c, i) => (c.alg.id, .rule op alt i)) ++
    match o.otherwise with
    | some a => [(a.id, .otherwise op)]
    | none => []

/-- Every source of a program, in no order, under the name its definitions are kept by. This lowers nothing. -/
def sources (p : Notation.Program) : List (Name × Source) :=
  (p.sdos.toList.flatMap fun (op, o) => sdoSources op o) ++
    (Prose.algorithms.zipIdx.map fun (a, i) => (a.id, .prose i)) ++
    (p.earlyErrors.toList.map fun (alt, _) => (earlyOwner alt, .early alt)) ++
    (everyDay, .copy everyDay n%"MakeDay") :: p.algs.toList.map fun (id, _) => (id, .alg id)

/-- The functions with parameters that ECMA-402 gives a meaning to, and how many these are: a locale, and options. -/
def localeParameters : List (Name × Nat) :=
  [(n%"%String.prototype.toLocaleLowerCase%", 1), (n%"%String.prototype.toLocaleUpperCase%", 1),
   (n%"%Number.prototype.toLocaleString%", 2), (n%"%BigInt.prototype.toLocaleString%", 2),
   (n%"%Date.prototype.toLocaleDateString%", 2), (n%"%Date.prototype.toLocaleString%", 2),
   (n%"%Date.prototype.toLocaleTimeString%", 2)]

/-- How many parameters of a function are for ECMA-402 alone: none where the function is the one that ECMA-402 defines anew, whose parameters have names of
their own. -/
def reservedParameters (a : Alg) : Nat :=
  let isReserved := a.params.any fun x => Nat.beq x.name n%"reserved1"
  if isReserved then (localeParameters.lookup a.id).getD 0 else 0

/-- Code that stops the run where one of the first `n` parameters of a built-in function is given. The locals before them are the
*this* value and NewTarget. -/
def refuseLocale (n : Nat) : Def → Def
  | .proc p => .proc { p with
      code := ((List.range' 2 n).flatMap fun x =>
        [⟨0, .branch (.not (.is (.var x) (.lit .undefined))) 1⟩, ⟨0, .unsupported n%"locales"⟩]).toArray ++ p.code }
  | d => d

/-- What a program calls before the steps of an algorithm that has to do with garbage: `#collectGarbage` before WeakRefDeref, where a
program sees whether an object is still there, and `#registersForCleanup` before FinalizationRegistry.prototype.register. -/
def garbageCall? (id : AlgId) : Option Expr :=
  match Nat.beq id n%"WeakRefDeref", Nat.beq id n%"%FinalizationRegistry.prototype.register%" with
  | true, _ => some (.call Prose.collectGarbage.id [.lit (.bool false)])
  | _, true => some (.call Prose.registersForCleanup.id [])
  | _, _ => none

/-- An algorithm, after the call that it needs. -/
def tellEnvironment (a : Alg) : Alg :=
  match garbageCall? a.id, a.body with
  | some e, .steps ds => { a with body := .steps (.perform 0 e :: ds) }
  | _, _ => a

/-- The definitions from a source. -/
def Source.define (p : Notation.Program) : Source → List (Name × Def)
  | .alg id => match p.algs.find? id with
    | some a => match reservedParameters a with
      | 0 => defineAlg p.productions (tellEnvironment a)
      | n => (defineAlg p.productions a).map fun (x, d) => (x, refuseLocale n d)
    | none => []
  | .copy id of => match p.algs.find? of with
    | some a => defineAlg p.productions { a with id }
    | none => []
  | .prose i => match Prose.algorithms[i]? with
    | some a => defineAlg p.productions a
    | none => []
  | .rule op alt i => match (p.sdos.find? op).bind fun o => (o.rules.find? alt).bind fun cases => cases[i]? with
    | some c => defineRule p.productions c.alg
    | none => []
  | .otherwise op => match (p.sdos.find? op).bind (·.otherwise) with
    | some a => defineRule p.productions a
    | none => []
  | .early alt => match p.earlyErrors.find? alt with
    | some cs => defineEarly p.productions alt 1 cs
    | none => []

end Ecma.Lower

namespace Ecma

/-- The machine's program for a standard's, with the parser its algorithms call (spec 011 FR4). -/
def lower (p : Notation.Program) (parser : ParserOps) : Machine.Program :=
  let defs := (Notation.NameMap.ofEntries (Lower.sources p)).mapWith fun _ s => s.define p
  { defs
    sdos := p.sdos.mapWith fun _ o => Lower.lowerSdo p.productions o
    earlyErrors := p.earlyErrors.mapWith fun alt cs => Lower.earlyRules p.productions alt 1 cs
    schemas := p.schemas
    objects := p.objects
    slots := p.slots
    tables := p.tables
    symbols := p.symbols
    intrinsics := p.intrinsics.toList.map (·.2)
    globals := p.globals
    parser
    index := .mk (.of _ (Machine.idsOf defs)) }

end Ecma

namespace Ecma.Machine

/-- An algorithm with its steps alone, without what has its result (`Proc.shortcut`). -/
def Def.plain : Def → Def
  | .proc p => .proc { p with shortcut := none }
  | .host => .host

/-- A program that takes every step of the text. -/
def Program.plain (P : Program) : Program :=
  let defs := P.defs.mapWith fun _ ds => ds.map fun (id, d) => (id, d.plain)
  { P with defs, index := .mk (.of _ (idsOf defs)) }

end Ecma.Machine
