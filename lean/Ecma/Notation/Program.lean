import Ecma.Notation.Algorithm
import Ecma.Notation.Grammar
import Ecma.Notation.NameMap

/-!
# Programs: a standard as data

A `Program` is what one edition of ECMA-262, or one version of another standard, defines: its
grammar, algorithms, syntax-directed operations, early errors, schemas of Records, intrinsics
(spec 010 FR1, FR4). The machine takes it as a parameter (spec 011 FR1). `Program.link` combines the
programs of several standards into one (spec 010 FR11).
-/

namespace Ecma.Notation

/-- One definition of a syntax-directed operation for one alternative (§5.2.3). -/
structure SdoCase where
  /-- The optional children that the rule's production writes out (true) or leaves out (false), by
  their position among the children of a Parse Node, from 0. An optional symbol written with its
  `opt` is not listed. -/
  optionals : List (Nat × Bool) := []
  /-- The steps, as an algorithm: `n%"BoundNames@LexicalDeclaration.1"`. A rule for several
  productions is one algorithm that several cases share. -/
  alg : Alg

/-- Whether the case is for a Parse Node of its alternative, given which of its symbols matched. -/
def SdoCase.applies (c : SdoCase) (isPresent : Nat → Bool) : Bool :=
  c.optionals.all fun (i, b) => isPresent i == b

/-- A syntax-directed operation: its header and its rules (§5.2.3). -/
structure Sdo where
  id : Name
  clause : ClauseId
  params : List Param := []
  returns : Ty := .any
  /-- Whether it is declared to return a Completion Record (§5.2.4.4). -/
  completion : Bool := false
  /-- The rules, by the id of the alternative they are for. -/
  rules : NameMap (List SdoCase)
  /-- The definition for alternatives that have no rule, where the operation states one: “Every
  grammar production alternative in this specification which is not listed below implicitly has the
  following default definition of Contains” (§8.5.1). Without it, chain productions pass the
  operation to their sole nonterminal (§5.2.3). -/
  otherwise : Option Alg := none

/-- The algorithm an operation runs on a Parse Node of alternative `alt`. -/
def Sdo.find? (op : Sdo) (alt : Name) (isPresent : Nat → Bool) : Option Alg :=
  match op.rules.find? alt with
  | none => none
  | some cases => (cases.find? (·.applies isPresent)).map (·.alg)

/-- An early error rule (§5.2.5, §17). -/
inductive EarlyRule where
  /-- “It is a Syntax Error if `c`.” -/
  | syntaxErrorIf (c : Cond)
  /-- “`node` must cover an |`nt`|.” (§5.1.4) -/
  | mustCover (node : Expr) (nt : Name)
  /-- “If `c`, `rule`” -/
  | when (c : Cond) (rule : EarlyRule)

  /-- A rule that is not transcribed yet: whether it finds an error is not known
  (spec 004 FR17). -/
  | untranscribed

/-- The early error rules one clause gives for one alternative. -/
structure EarlyCase where
  clause : ClauseId
  /-- As in `SdoCase`. -/
  optionals : List (Nat × Bool) := []
  rules : List EarlyRule

/-- What a table of the standard says that every Record of a schema, every object of a kind, every property, every execution context or
everything that implements an interface has. -/
structure Member where
  /-- A field, an internal slot, an attribute, a state component or a property key. -/
  name : Name
  /-- What its value is. -/
  type : Ty := .any
  /-- The value that it has unless something else is said (§6.1.7.1, §9.3). -/
  default : Option Lit := none
  /-- The algorithm that gives that value, where it is one that has to be made each time: “a list, initially empty”. -/
  steps : Option Name := none
  /-- The field whose value it is not below: “an integer ≥ [[StartIndex]]” (§22.2.7.5). -/
  atLeast : Option Name := none
  /-- What it is there for, when not for all: “Values of the [[Kind]] field for which it is present” (§6.2.10), or the kinds of property
  (§6.1.7.1). -/
  only : List Name := []
  /-- Whether an object that implements the interface can do without it (§27.1.1.2). -/
  optional : Bool := false
deriving Repr, Inhabited

/-- A schema of Records (§6.2.2): Property Descriptor, Function Environment Record. -/
structure Schema where
  id : Name
  /-- The schema it is a subclass of: a Function Environment Record is a Declarative Environment
  Record (§9.1). -/
  parent : Option Name := none
  /-- Its methods, each with the algorithm that defines it. A method that is not listed is the
  parent's. -/
  methods : List (Name × Name) := []

/-- A property key written in the standard. -/
inductive PropKey where
  | string (s : Utf16)
  /-- A well-known symbol, %Symbol.iterator%. -/
  | symbol (name : Name)
deriving DecidableEq, Repr

/-- A built-in function object, as CreateBuiltinFunction makes it (§10.3.4, §18). -/
structure FunctionObject where
  /-- The algorithm of its behaviour. -/
  alg : Name
  /-- The value of its *"length"* property. -/
  length : Nat
  /-- The value of its *"name"* property, with the prefix of an accessor (*"get size"*). -/
  name : Utf16
  /-- Whether it has a [[Construct]] internal method. -/
  constructor : Bool := false
  /-- The value of its [[Async]]: “This async function performs the following steps when called”
  (§10.3, §23.1.2.1). -/
  async : Bool := false
deriving DecidableEq, Repr

/-- The value a property has when the realm is created. -/
inductive PropValue where
  | lit (v : Lit)
  /-- A function object that is created for this property and has no intrinsic name. -/
  | function (f : FunctionObject)
  /-- “The initial value of the *"globalThis"* property of the global object in a Realm Record
  _realm_ is _realm_.[[GlobalEnv]].[[GlobalThisValue]]” (§19.1.1). -/
  | globalThis
deriving DecidableEq, Repr

/-- A property of an intrinsic object or of the global object, with its attributes (§6.1.7.1,
§18). -/
inductive PropertyDef where
  | data (key : PropKey) (value : PropValue) (writable enumerable configurable : Bool)
  | accessor (key : PropKey) (get set : Option PropValue) (enumerable configurable : Bool)
  /-- A property that only some profiles have: those with the correction `name` when `has` is true, and those without it when it is
  false (DIFFERENCES.md). -/
  | only (name : Name) (has : Bool) (property : PropertyDef)
deriving DecidableEq, Repr

/-- The property that a realm has, if it has one, where `corrected` says which corrections the profile has. -/
def PropertyDef.under (corrected : Name → Bool) : PropertyDef → Option PropertyDef
  | .only x b p => match corrected x, b with
    | true, true | false, false => p.under corrected
    | _, _ => none
  | p => some p

/-- What kind of object an intrinsic is. -/
inductive IntrinsicKind where
  | ordinary
  | function (f : FunctionObject)
  /-- An exotic object of this kind: %Array.prototype% is an `n%"Array exotic object"`. -/
  | exotic (kind : Name)
deriving DecidableEq, Repr

/-- What an internal slot of an intrinsic object has when the realm is created. -/
inductive SlotValue where
  | lit (v : Lit)
  /-- « *"ca"*, *"hc"*, *"nu"* », a List. -/
  | list (items : List SlotValue)
  /-- `Record { [[Key]]: "ca", [[Property]]: "calendar" }`. -/
  | record (fields : List Name) (values : List SlotValue)
  /-- A new Symbol in each realm, with this [[Description]]. -/
  | newSymbol (description : Utf16)
  /-- What the text leaves to the implementation, by the name of the slot: `%Intl.Collator%.[[AvailableLocales]]`. -/
  | implementation (name : Name)
deriving Repr, Inhabited

/-- A well-known intrinsic object (§6.1.7.4), as the realm creates it (§9.3.2). -/
structure Intrinsic where
  /-- `n%"Array.prototype"` -/
  id : Name
  clause : ClauseId
  kind : IntrinsicKind := .ordinary
  /-- The intrinsic that is the value of [[Prototype]]; `none` for *null*. -/
  prototype : Option Name
  /-- The value of [[Extensible]]. -/
  extensible : Bool := true
  /-- Its other internal slots and their values. -/
  slots : List (Name × SlotValue) := []
  /-- Its own properties, in the order the standard gives them. The *"length"* and *"name"*
  properties of a function are not listed: CreateBuiltinFunction defines them. -/
  properties : List PropertyDef := []

/-- What a standard defines. -/
structure Program where
  /-- The productions, by nonterminal. -/
  productions : NameMap Production := .leaf
  /-- Every algorithm that is called by name, by its id. -/
  algs : NameMap Alg := .leaf
  /-- The syntax-directed operations, by name. -/
  sdos : NameMap Sdo := .leaf
  /-- The early error rules, by alternative. -/
  earlyErrors : NameMap (List EarlyCase) := .leaf
  /-- The schemas of Records, by name. -/
  schemas : NameMap Schema := .leaf
  /-- The internal methods of each kind of object, each with the algorithm that defines it. The kind
  `n%"ordinary object"` has all the essential ones; a method that another kind does not list is the
  ordinary one (§6.1.7.2, §10). -/
  objects : NameMap (List (Name × Name)) := .leaf
  /-- The internal slots an object of each kind is created with, for the kinds whose text asks for
  “the internal slots listed in” a table: `n%"ECMAScript function object"` (§10.2) and
  `n%"built-in function object"` (§10.3). [[Prototype]] and [[Extensible]] come first. -/
  slots : NameMap (List Name) := .leaf
  /-- The tables that algorithms look something up in, by the ids of the standard: what stands in the
  column that is looked up, and the value beside it (§12.9.4.2, Table 32). -/
  tables : NameMap (List (Lit × Lit)) := .leaf
  /-- The well-known symbols (§6.1.5.1); the [[Description]] of each is its name. -/
  symbols : List Name := []
  /-- The well-known intrinsic objects, by name. -/
  intrinsics : NameMap Intrinsic := .leaf
  /-- The properties of the global object (§19). -/
  globals : List PropertyDef := []
  /-- Definitions this standard gives to host-defined operations that another one declares. -/
  fills : List Alg := []
  /-- Alternatives that are “processed as if each matching occurrence of” a |FunctionDeclaration| in them
  “was the sole |StatementListItem| of a |BlockStatement| occupying that position in the source text”
  (Annex B.3.3): each with the alternative that has a |Statement| in that place, `IfStatement.3` with
  `IfStatement.1`. -/
  asBlocks : NameMap Name := .leaf
  /-- What tables list of the Records of a schema, the objects of a kind, properties, execution contexts and interfaces. -/
  members : NameMap (List Member) := .leaf
  /-- The methods that the Records of an abstract schema have and that its subclasses define (§9.1.1, §16.2.1.5), and the essential
  internal methods of objects (§6.1.7.2). -/
  abstractMethods : NameMap (List Name) := .leaf

/-- Why programs do not link. -/
inductive LinkError where
  /-- Two programs define this name. -/
  | definedTwice (name : Name)
  /-- A definition for a host-defined operation that no program declares. -/
  | notDeclared (name : Name)
deriving DecidableEq, Repr

namespace Program

/-- Give a host-defined operation its steps. -/
def fill (algs : NameMap Alg) (definition : Alg) : Except LinkError (NameMap Alg) :=
  match algs.find? definition.id with
  | none => .error (.notDeclared definition.id)
  | some declared => match declared.body with
    | .steps _ | .untranscribed => .error (.definedTwice definition.id)
    | .hostDefined | .hostDefault _ => .ok (algs.modify (fun _ => definition) definition.id)

/-- Give host-defined operations their steps, one after the other. -/
def fillAll : NameMap Alg → List Alg → Except LinkError (NameMap Alg)
  | algs, [] => .ok algs
  | algs, d :: ds => match fill algs d with
    | .error e => .error e
    | .ok algs => fillAll algs ds

/-- What two texts say that something has, one after the other: HTML says more of the DOM Standard's documents (HTML §3.1.1). It is nothing where both name one thing. -/
def bothMembers (xs ys : List Member) : Option (List Member) :=
  match xs.any fun x => ys.any fun y => Nat.beq x.name y.name with
  | true => none
  | false => some (xs ++ ys)

/-- Two programs side by side, before their definitions fill each other's declarations. -/
def combine (a b : Program) : Except LinkError Program := do
  let twice {α : Type} (r : Except Name α) : Except LinkError α := r.mapError .definedTwice
  return {
    productions := ← twice (a.productions.unionDisjoint b.productions)
    algs := ← twice (a.algs.unionDisjoint b.algs)
    sdos := ← twice (a.sdos.unionDisjoint b.sdos)
    earlyErrors := ← twice (a.earlyErrors.unionDisjoint b.earlyErrors)
    schemas := ← twice (a.schemas.unionDisjoint b.schemas)
    objects := ← twice (a.objects.unionDisjoint b.objects)
    slots := ← twice (a.slots.unionDisjoint b.slots)
    tables := ← twice (a.tables.unionDisjoint b.tables)
    symbols := a.symbols ++ b.symbols
    intrinsics := ← twice (a.intrinsics.unionDisjoint b.intrinsics)
    globals := a.globals ++ b.globals
    fills := a.fills ++ b.fills
    asBlocks := ← twice (a.asBlocks.unionDisjoint b.asBlocks)
    members := ← twice (a.members.unionWith bothMembers b.members)
    abstractMethods := ← twice (a.abstractMethods.unionDisjoint b.abstractMethods) }

/-- A program that leaves some operations to the implementation although it has steps for them: those are for an implementation that has nothing of its own. -/
def leave (p : Program) (ids : List Name) : Program :=
  { p with algs := ids.foldl (fun algs id => algs.modify (fun a => { a with body := .hostDefined }) id) p.algs }

/-- `combine` over a list. -/
def combineAll : Program → List Program → Except LinkError Program
  | p, [] => .ok p
  | p, q :: qs => match combine p q with
    | .error e => .error e
    | .ok p => combineAll p qs

/-- One program from the programs of several standards (spec 010 FR11). A definition fills the
host-defined operation of its name, whichever program declares it. It is refused when a name is
defined twice or a definition has no declaration to fill. -/
def link (ps : List Program) : Except LinkError Program :=
  match combineAll {} ps with
  | .error e => .error e
  | .ok p => match fillAll p.algs p.fills with
    | .error e => .error e
    | .ok algs => .ok { p with algs, fills := [] }

end Program

end Ecma.Notation
