import Lean
import Std

/-!
# Which Lean something asks for (spec 006 FR17)

`cargo xtask callers` runs this program with modules on standard input, one per line. It has two commands, for two modules with a `main` cannot be imported together.

`reach <prefix>…` imports the modules, and goes from the `main` that they have along everything that a declaration uses, in the declarations that the kernel has checked. With
prefixes it starts at all that the modules below them declare: the algorithms of a text are called by whoever runs the text, by their names. It prints `reached  <name>` for
each declaration of ours that it comes to.

`judge` imports the modules together, and reads behind an empty line the names that were reached. It prints a line for each declaration that is written in a source file, with
tabs between the fields: `declared  <module>  <first line>  <last line>  <name>  <what asks for it>`. The last is

* `asked` for one that was reached, for a constructor and a field of a type that was, and for a theorem whose statement is about something that was; and for an example of a text, in a
  module `…Examples`, that a test tries, for that is what it is there for;
* `proved` for a relation that a theorem says to hold of something that was reached, for a definition that a theorem says to give the same as one that was, and for all that
  these are made of. Nothing runs them, and they say what runs. It has to be what the theorem comes to: a relation that it only takes for granted, `Valid m → run m ≠ trap`, can be one that nothing
  fulfills, and what runs need not keep to it. A theorem of a test says nothing here, and neither does one that Lean makes by itself;
* `unproved` for any other relation, for all that such a one is made of, and for a theorem that is only about such ones: nobody can run a relation, and no theorem says that what runs
  keeps to it;
* `nothing` for every other one.
-/

open Lean Std

namespace Callers

/-- A module that ships with Lean, by its name. -/
def isLeans (module : Name) : Bool := [`Init, `Std, `Lean].contains module.getRoot

/-- A module of test cases: `EcmaEngine.MathTest`, and what is below `Crypto.Test`. What is below `Host.Test` is the host of test262, which its program runs (`is_test` of `xtask` says the same). -/
def isTest (module : Name) : Bool :=
  module.getRoot != `Host && (module.components.drop 1).any (· == `Test) || match module with | .str _ last => last.endsWith "Test" | _ => false

/-- A module of what texts give as examples: `Compression.Gen.Zstd.Examples`, and what is below `Net.Gen.Examples`. -/
def isOfExamples (module : Name) : Bool :=
  module.components.any fun part => match part with | .str _ last => last.endsWith "Examples" | _ => false

def moduleOf (env : Environment) (name : Name) : Name :=
  (env.getModuleIdxFor? name).elim .anonymous fun i => env.header.moduleNames[i.toNat]!

/-- What Lean makes of one definition and nobody else uses: `run._unsafe_rec`, which is compiled for a recursive one, and `run._f`. What several can share, as `run.match_1`,
says nothing of the one that it is called after. -/
def ofItself : List String := ["_unsafe_rec", "_f", "_unary", "_binary", "_mutual", "_sunfold"]

/-- The definition that something of this kind is made of. -/
def madeOf : Name → Name
  | .str name last => if ofItself.contains last then madeOf name else .str name last
  | name => name

/-- The constants that a declaration mentions, with the body that is compiled for it and what runs in its place. -/
def uses (env : Environment) (name : Name) (info : ConstantInfo) : Array Name :=
  let type := info.type.getUsedConstants
  let own := match info with
    | .defnInfo v | .thmInfo v | .opaqueInfo v => type ++ v.value.getUsedConstants
    | .inductInfo v => type ++ v.ctors
    | .ctorInfo v => type.push v.induct
    | .recInfo v => v.rules.foldl (init := type.push v.getMajorInduct) fun all r => all ++ r.rhs.getUsedConstants
    | .axiomInfo _ | .quotInfo _ => type
  let compiled := Compiler.mkUnsafeRecName name
  let own := if env.contains compiled then own.push compiled else own
  match Compiler.getImplementedBy? env name with
  | some other => own.push other
  | none => own

/-- Everything of ours that these come to, but for what only a proof uses: nobody runs one. A theorem among them is told, and what it says is looked at by itself (`subjects`). With `withoutTests` it
goes through no test: a program that answers a suite can say whether a test holds, and that asks for nothing that the test uses. -/
def reached (env : Environment) (roots : Array Name) (known : NameHashSet := {}) (withoutTests : Bool := false) : NameHashSet := Id.run do
  let mut seen := known
  let mut stack := roots
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    if seen.contains name then continue
    let some info := env.find? name | continue
    if isLeans (moduleOf env name) || withoutTests && isTest (moduleOf env name) then continue
    seen := seen.insert name
    if info matches .thmInfo _ then continue
    let whole := madeOf name
    unless whole == name || seen.contains whole do stack := stack.push whole
    for other in uses env name info do
      unless seen.contains other do stack := stack.push other
  return seen

/-- Whether something is a statement about its arguments, which nothing runs. -/
def isRelation : Expr → Bool
  | .forallE _ _ body _ => isRelation body
  | .sort .zero => true
  | _ => false

/-- Whether something is a type or gives one: `Word`, `Vec α`. -/
def isType : Expr → Bool
  | .forallE _ _ body _ => isType body
  | .sort u => u != .zero
  | _ => false

/-- Whether something says yes or no of its arguments. -/
def isQuestion : Expr → Bool
  | .forallE _ _ body _ => isQuestion body
  | e => e.isConstOf ``Bool

/-- What a declaration belongs to: the type of a constructor or of a field, and else itself. -/
def whole (env : Environment) (name : Name) : Name :=
  match env.find? name with
  | some (.ctorInfo v) => v.induct
  | some (.recInfo v) => v.getMajorInduct
  | _ => if env.isProjectionFn name then name.getPrefix else name

/-- What the two sides of a statement begin with, when it says that they are the same: `fast` and `slow` for `∀ x, fast x = slow x`. -/
partial def sides : Expr → Option (Name × Name)
  | .forallE _ _ body _ => sides body
  | e => match e.getAppFnArgs with
    | (``Eq, #[_, a, b]) | (``Iff, #[a, b]) => do return (← a.getAppFn.constName?, ← b.getAppFn.constName?)
    | _ => none

/-- What a statement names, by how much it is about that. -/
structure Subjects where
  functions : Array Name := #[]
  values : Array Name := #[]
  types : Array Name := #[]
  /-- Statements and questions about others: `IsSorted`, `isValid`. -/
  relations : Array Name := #[]

/-- What a theorem says something about: the functions in its statement; where there is none, the values and what it says of them; and where there are none of these either, the types. So
`decode (encode x) = x` is about `decode` and `encode`, whatever `x` is, and `IsSorted table` is about `table`. A definition that only says something of others is looked through,
and so is what a test defines for itself. -/
def subjects (env : Environment) (statement : Expr) : Subjects := Id.run do
  let mut found : Subjects := {}
  let mut seen : NameHashSet := {}
  let mut stack := statement.getUsedConstants
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    if seen.contains name || isLeans (moduleOf env name) then continue
    seen := seen.insert name
    let some info := env.find? name | continue
    if Meta.isInstanceCore env name || Meta.isMatcherCore env name || info matches .thmInfo _ | .axiomInfo _ then continue
    let isWhole := whole env name == name
    match info with
    | .defnInfo v =>
      if !isWhole || isType info.type then found := { found with types := found.types.push (whole env name) }
      else if isTest (moduleOf env name) then stack := stack ++ v.value.getUsedConstants
      else if isRelation info.type then
        found := { found with relations := found.relations.push name }
        stack := stack ++ v.value.getUsedConstants
      else if isQuestion info.type then found := { found with relations := found.relations.push name }
      else if info.type.isForall then found := { found with functions := found.functions.push name }
      else found := { found with values := found.values.push name }
    | .opaqueInfo _ => found := { found with functions := found.functions.push name }
    | _ =>
      if isWhole && isRelation info.type then found := { found with relations := found.relations.push name }
      else found := { found with types := found.types.push (whole env name) }
  return found

/-- Whether something of ours is a relation or a question. -/
def isOurs (env : Environment) (name : Name) : Bool :=
  !isLeans (moduleOf env name) && (env.find? name).any fun info => isRelation info.type || isQuestion info.type

/-- The types of the fields of a structure, by its constructor and how many parameters it has. -/
def fieldsOf : Expr → Nat → List Expr
  | .forallE _ _ body _, count + 1 => fieldsOf body count
  | .forallE _ type body _, 0 => type :: fieldsOf body 0
  | _, _ => []

/-- What a relation says that only puts a statement in other words: a definition, or a structure of several. An inductive one with its rules says something of its own. -/
def inOtherWords (env : Environment) (name : Name) : Option (List Expr) := match env.find? name with
  | some (.defnInfo v) => if isRelation v.type then some [v.value] else none
  | some (.inductInfo v) => if isRelation v.type && isStructure env name then (v.ctors.head?.bind env.find?).map fun one => fieldsOf one.type v.numParams else none
  | _ => none

/-- What statements say to hold. -/
structure Said where
  /-- The relations and questions. -/
  relations : NameHashSet := {}
  /-- What else those are made of that only put a statement in other words. -/
  parts : NameHashSet := {}
  /-- The relations in a statement and in those that it puts in other words, for each that was asked for. -/
  below : NameMap (Array Name) := {}

/-- A relation with all that it only puts in other words. -/
partial def withBelow (env : Environment) (name : Name) : StateM Said (Array Name) := do
  if let some known := (← get).below.find? name then return known
  modify fun said => { said with below := said.below.insert name #[name] }
  let mut found := #[name]
  for part in (inOtherWords env name).getD [] do
    for own in part.getUsedConstants do if isOurs env own then found := found ++ (← withBelow env own)
  modify fun said => { said with below := said.below.insert name found }
  return found

/-- How often what is put in other words is looked through once more, for one that is given relations: `Always (Holds p)`. -/
def deep : Nat := 8

/-- The relations that a statement says to hold: those that it comes to behind all that it takes for granted, but for these themselves. `run m = r → Steps m r` and `check m = true ↔ Valid m` say it of `Steps` and `Valid`. `Valid m → run m ≠ trap`
says nothing of `Valid`, and neither do `run m = trap → ¬ Valid m`, which is the same, and `Valid m → Valid (run m)`: all of these are so of a relation that nothing fulfills. Only on a side of `↔` does `¬` say something. One that only puts a
statement in other words is looked through on either side, so that nothing gets in by that. -/
partial def comesTo (env : Environment) (taken : NameHashSet) (isInWords isSame : Bool) (depth : Nat) : Expr → StateM Said Unit
  | .forallE _ type body _ => do
    let mut all := taken
    for own in type.getUsedConstants do if isOurs env own then all := all.insertMany (← withBelow env own)
    comesTo env all isInWords isSame depth body
  | .lam _ _ body _ | .mdata _ body | .proj _ _ body => comesTo env taken isInWords isSame depth body
  | .letE _ _ value body _ => do comesTo env taken isInWords isSame depth value; comesTo env taken isInWords isSame depth body
  | e@(.app ..) | e@(.const ..) => do
    let args := e.getAppArgs
    let some name := e.getAppFn.constName? | args.forM (comesTo env taken isInWords isSame depth)
    if (name == ``Not || name == ``Ne) && !isSame then return
    if !isOurs env name then
      if isInWords && !isLeans (moduleOf env name) then modify fun said => { said with parts := said.parts.insert name }
      return ← args.forM (comesTo env taken isInWords (isSame || name == ``Iff) depth)
    if taken.contains name then return
    modify fun said => { said with relations := said.relations.insert name }
    let some words := inOtherWords env name | args.forM (comesTo env taken isInWords isSame depth)
    -- What stands beside it in the words of another one is a part of these.
    if isInWords then args.forM (comesTo env taken true isSame depth)
    if depth == 0 then return
    -- Its own words, without what it is said of: a function that stands there is no part of it.
    words.forM (comesTo env taken true false (depth - 1))
    -- And with that, where it is said of other relations.
    if args.any fun arg => arg.getUsedConstants.any (isOurs env) then
      match env.find? name with
      | some (.defnInfo v) => comesTo env taken false false (depth - 1) (v.value.beta args)
      | _ => args.forM (comesTo env taken isInWords isSame depth)
  | _ => return

/-- Whether somebody has written it as a theorem: not the equations of a definition, `f.eq_1`, nor what goes with a type, `T.brecOn`, for these say of it only what it says itself. Neither does a field of a
statement: `Lawful.sorted : Lawful t → IsSorted t` is a part of what `Lawful` says, and not that anything is so. -/
def isWritten (env : Environment) (name : Name) : Bool :=
  (declRangeExt.find? (level := .server) env name).isSome && !isReservedName env name && !isAuxRecursor env name && !name.isInternalDetail && !env.isProjectionFn name

def Subjects.all (own : Subjects) : Array Name :=
  if !own.functions.isEmpty then own.functions
  else if !(own.values ++ own.relations).isEmpty then own.values ++ own.relations
  else own.types

def imported (modules : List String) : IO Environment :=
  importModules (modules.map ({ module := ·.toName })).toArray {}

def reach (modules prefixes : List String) : IO Unit := do
  let env ← imported modules
  let prefixes := prefixes.map String.toName
  let mut roots := if prefixes.isEmpty then #[`main] else #[]
  for module in env.header.moduleNames, data in env.header.moduleData do
    if prefixes.any (·.isPrefixOf module) then roots := roots ++ data.constNames
  let names := reached env roots (withoutTests := true)
  for module in env.header.moduleNames, data in env.header.moduleData do
    if isLeans module then continue
    for name in data.constNames do
      if names.contains name then IO.println s!"reached\t{name}"

/-- One of these modules can have a `main`: then nothing else is imported with it. -/
def judge (modules : List String) (names : List String) : IO Unit := do
  let env ← imported modules
  let known : Std.HashSet String := names.foldl (·.insert ·) {}
  let own : NameHashSet := modules.foldl (fun all module => all.insert module.toName) {}
  let mut asked : NameHashSet := {}
  let mut theorems := #[]
  let mut tests := #[]
  for module in env.header.moduleNames, data in env.header.moduleData do
    if isLeans module then continue
    if isTest module then
      tests := tests ++ data.constNames
      -- A theorem tries what it is about.
      for info in data.constants do if let .thmInfo v := info then tests := tests ++ v.type.getUsedConstants
    for name in data.constNames, info in data.constants do
      if known.contains name.toString then asked := asked.insert name
      if let .thmInfo v := info then
        if !isTest module && isWritten env name then theorems := theorems.push v.type
  let ofTests := reached env tests
  for module in env.header.moduleNames, data in env.header.moduleData do
    if isOfExamples module then
      for name in data.constNames do if ofTests.contains name then asked := asked.insert name
  -- What theorems say of what is asked for.
  let mut said : Said := {}
  let mut tied := #[]
  for statement in theorems do
    let about := subjects env statement
    if (about.functions ++ about.values ++ about.relations).any asked.contains then said := (comesTo env {} false false deep statement |>.run said).2
    if let some (one, other) := sides statement then
      if asked.contains one then tied := tied.push other
      if asked.contains other then tied := tied.push one
  -- One that only puts a statement in other words is tied by itself, and what it takes for granted there is not.
  tied := tied ++ said.parts.toArray ++ said.relations.toArray.filter fun name => (inOtherWords env name).isNone
  let proved := said.relations.fold (·.insert ·) (reached env tied)
  -- What a relation is made of lacks the same theorem as the relation: `Store`, which only `Step` has.
  let mut rules := #[]
  for module in env.header.moduleNames, data in env.header.moduleData do
    if isLeans module || isTest module then continue
    for name in data.constNames, info in data.constants do
      if info matches .thmInfo _ | .ctorInfo _ | .recInfo _ then continue
      if isRelation info.type && !asked.contains name && !proved.contains name then rules := rules.push name
  let unproved := reached env rules
  let says := fun (names : Array Name) =>
    if names.any fun name => asked.contains name || asked.contains (whole env name) then "asked"
    else if names.any fun name => proved.contains name || proved.contains (whole env name) then "proved"
    else if !names.isEmpty && names.all fun name => (env.find? (whole env name)).any (isRelation ·.type) || unproved.contains (whole env name) then "unproved"
    else "nothing"
  for module in env.header.moduleNames, data in env.header.moduleData do
    unless own.contains module do continue
    for name in data.constNames, info in data.constants do
      let some ranges := declRangeExt.find? (level := .server) env name | continue
      let what := match info with
        -- A field of a statement is worth as much as the statement.
        | .thmInfo v => if env.isProjectionFn name then says #[name] else says (subjects env v.type).all
        | _ => says #[name]
      let shown := (privateToUserName? name).getD name
      IO.println s!"declared\t{module}\t{ranges.range.pos.line}\t{ranges.range.endPos.line}\t{shown}\t{what}"

end Callers

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let lines := (← (← IO.getStdin).readToEnd).splitOn "\n"
  let modules := lines.takeWhile (!·.isEmpty)
  match args with
  | "reach" :: prefixes => Callers.reach modules prefixes
  | ["judge"] => Callers.judge modules (lines.drop (modules.length + 1))
  | _ => throw (.userError "`reach [<prefix>…]` or `judge`")
  return 0
