import Lean
import Std

/-!
# What of a program stops with its name (spec 004 FR25, spec 021 FR25)

Lean that is made from C++ stops with a name where nobody has written what comes there: `missing "fork"`. This program finds all such places, and who comes to them, in the definitions that the kernel has checked. So nobody has to keep a list
beside the Lean. `cargo xtask callers --apart` runs it for Node's own C++.

`Stops <module> <linked> <outside> <host>…` reads names of definitions on standard input, each with a tab and a place behind it: `NodeProgram.Gen.uv_fs_open	deps/uv/src/unix/fs.c:12`. It imports the module, and looks at

* `outside`, a structure of structures of functions: what others give to the program. Of each such function it follows all that it comes to, and prints `other  <owner>.<function>  <words>` for each stop;
* each definition with a place, as far as the next one with a place: `calls  <place>  <owner>.<function>` for what it asks of others, and `place  <place>  <words>` where it stops itself;
* `linked`, a program of algorithms in the notation. One that is not transcribed, that calls one which is not there, a method that no Record has, or something of the host that neither the `host` definitions answer nor another text fills, stops whoever
  comes to it.

A structure of functions that somebody is given is looked into: `vector<T>` is one definition for every `T`, and what it can do with a `T` stands in the structure. So a definition is looked at again for each structure that it is given. What a condition
says that can be seen from there, such as a flag of the structure, decides which side is looked at; every other condition can come out either way.

`undefined`, a place where C++ has no meaning, is none of these, and neither are `broken`, which says that our own Lean is wrong, `limit`, and `unsupported`, which somebody has decided.
-/

open Lean Std

namespace Stops

/-- A value that nobody knows before the program runs. -/
def unknown : Expr := .const `unknown! []
/-- What the program gets from others. -/
def others : Expr := .const `others! []

def isLeans (module : Name) : Bool := [`Init, `Std, `Lean].contains module.getRoot
def moduleOf (env : Environment) (name : Name) : Name := (env.getModuleIdxFor? name).elim .anonymous fun i => env.header.moduleNames[i.toNat]!

/-- What one piece of Lean does itself. -/
structure Piece where
  /-- The functions of others that it calls: `c.fork`. -/
  calls : Array Name := #[]
  /-- The words with which it stops. -/
  words : Array String := #[]
  /-- The algorithms that it has run. -/
  algorithms : Array Nat := #[]
  /-- What else it calls, each with the structures of functions that it gives. -/
  next : Array Expr := #[]
deriving Inhabited

structure Around where
  env : Environment
  /-- The functions that are looked at by themselves. -/
  apart : NameHashSet
  /-- The structures that have functions in them. -/
  ofFunctions : NameHashSet

abbrev W := ReaderT Around (StateM Piece)

/-- A structure as its fields, without a look into these. -/
partial def made (env : Environment) (apart : NameHashSet) (e : Expr) : Option (Name × Array Expr) :=
  let e := e.headBeta
  match e with
  | .mdata _ b => made env apart b
  | .letE _ _ v b _ => made env apart (b.instantiate1 v)
  | _ => match e.getAppFn with
    | .const n _ => match env.find? n with
      | some (.ctorInfo c) => if e.getAppNumArgs == c.numParams + c.numFields then some (c.induct, e.getAppArgs.extract c.numParams e.getAppNumArgs) else none
      | some (.defnInfo d) => match env.getProjectionFnInfo? n with
        | some ⟨_, params, i, _⟩ => do
          let args := e.getAppArgs
          let (_, fields) ← made env apart (← args[params]?)
          made env apart ((← fields[i]?).beta (args.extract (params + 1) args.size))
        | none => if apart.contains n then none else made env apart (d.value.beta e.getAppArgs)
      | _ => none
    | .proj _ i s => do
      let (_, fields) ← made env apart s
      made env apart ((← fields[i]?).beta e.getAppArgs)
    | _ => none

/-- The texts in a term, and what stands between them. -/
partial def words (e : Expr) : String := String.intercalate " … " (go e #[]).toList
where
  go (e : Expr) (out : Array String) : Array String := match e with
    | .lit (.strVal s) => if s.isEmpty then out else out.push s
    | .app f a => go a (go f out)
    | .lam _ _ b _ | .mdata _ b | .proj _ _ b => go b out
    | .letE _ _ v b _ => go b (go v out)
    | _ => out

partial def number? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .mdata _ b => number? b
  | e => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => number? n
    | _ => none

/-- The head of a type behind what it takes. -/
partial def headOf : Expr → Name
  | .forallE _ _ b _ => headOf b
  | .mdata _ b => headOf b
  | e => e.getAppFn.constName?.getD .anonymous
/-- The types of what a function takes. -/
partial def takes : Expr → List Expr
  | .forallE _ t b _ => t :: takes b
  | .mdata _ b => takes b
  | _ => []

/-- What a condition says, when it can be seen: of `true`, `!b`, `a && b` and a field of a structure that is known. -/
partial def known? (around : Around) (e : Expr) : Option Bool := match e with
  | .mdata _ b => known? around b
  | .const ``Bool.true _ | .const ``True _ => some true
  | .const ``Bool.false _ | .const ``False _ => some false
  | _ => match e.getAppFnArgs with
    | (``Eq, #[_, a, .const ``Bool.true _]) | (``Decidable.decide, #[a, _]) => known? around a
    | (``Eq, #[_, a, .const ``Bool.false _]) | (``Bool.not, #[a]) | (``Not, #[a]) => (known? around a).map (!·)
    | (``Bool.and, #[a, b]) | (``And, #[a, b]) => match known? around a, known? around b with
      | some false, _ | _, some false => some false
      | some true, some true => some true
      | _, _ => none
    | (``Bool.or, #[a, b]) | (``Or, #[a, b]) => match known? around a, known? around b with
      | some true, _ | _, some true => some true
      | some false, some false => some false
      | _, _ => none
    | (n, args) => match around.env.getProjectionFnInfo? n with
      | some ⟨_, params, i, _⟩ => do
        let (_, fields) ← made around.env around.apart (← args[params]?)
        known? around ((← fields[i]?).beta (args.extract (params + 1) args.size))
      | none => match e.getAppFn with
        | .proj _ i s => do
          let (_, fields) ← made around.env around.apart s
          known? around ((← fields[i]?).beta args)
        | _ => none

/-- Whether a local function takes the number of an algorithm. -/
def takesAlgorithm : Expr → Bool
  | .lam _ t _ _ => t.isConstOf `Ecma.AlgId
  | .mdata _ b => takesAlgorithm b
  | _ => false

mutual
partial def visit (e : Expr) : W Unit := do
  match e with
  | .mdata _ b => visit b
  | .lam _ _ b _ => visit (b.instantiate1 unknown)
  | .letE _ _ v b _ =>
    -- A helper that is given the number of an algorithm is looked at where it is called, with that number.
    if takesAlgorithm v then visit (b.instantiate1 v) else
      visit v
      visit (b.instantiate1 unknown)
  | .proj .. | .const .. | .app .. => visitApp e.getAppFn e.getAppArgs
  | _ => return
partial def visitAll (es : Array Expr) : W Unit := es.forM visit
partial def visitApp (f : Expr) (args : Array Expr) : W Unit := do
  let { env, apart, ofFunctions } ← read
  match f with
  | .mdata _ b => visitApp b args
  | .lam .. => visit (f.beta args)
  | .proj _ i s => match made env apart s with
    | some (_, fields) => visit ((fields[i]?.getD unknown).beta args)
    | none => visit s; visitAll args
  | .const n _ =>
    if n == ``ite || n == ``dite || n == ``cond then
      -- Of a condition that can be seen only one side is looked at.
      let rest := args.extract (if n == ``cond then 2 else 3) args.size
      match args[1]?.bind (known? (← read)) with
      | some b =>
        let some side := rest[if b then 0 else 1]? | visitAll args
        visit (side.beta ((if n == ``dite then #[unknown] else #[]) ++ rest.extract 2 rest.size))
      | none => visitAll args
    else if n == `Node.Cpp.missing || n == `Node.Cpp.Std.noSuch || n == `Node.Cpp.Stop.missing then modify fun p => { p with words := p.words.push (args.foldl (fun all a => if all.isEmpty then words a else all ++ words a) "") }
    else if n == `NodeHost.call || n == `NodeHost.callback then
      -- An algorithm that is called, or given to be called later. Its number is the argument of that type.
      let types := (env.find? n).elim [] fun info => takes info.type
      let i := types.findIdx (·.isConstOf `Ecma.AlgId)
      match args[i]?.bind number? with
      | some alg => modify fun p => { p with algorithms := p.algorithms.push alg }
      | none => modify fun p => { p with words := p.words.push "an algorithm that is not said here" }
      visitAll (args.extract (i + 1) args.size)
    else match env.getProjectionFnInfo? n with
      | some ⟨_, params, i, _⟩ =>
        let some s := args[params]? | return
        let rest := args.extract (params + 1) args.size
        match made env apart s with
        | some (_, fields) => visit ((fields[i]?.getD unknown).beta rest)
        | none =>
          -- `others.c.fork`
          match s.getAppFn.constName?, s.getAppArgs.back? with
          | some owner, some of => if of == others then modify fun p => { p with calls := p.calls.push (Name.mkSimple owner.getString! ++ Name.mkSimple n.getString!) } else visit s
          | _, _ => visit s
          visitAll rest
      | none =>
        if isLeans (moduleOf env n) then visitAll args else
        match env.find? n with
        | some (.defnInfo d) =>
          if apart.contains n then visitAll args else
          let mut kept := #[]
          let mut types := takes d.type
          for a in args do
            let of := types.head?.map headOf |>.getD .anonymous
            types := types.drop 1
            if a == others then kept := kept.push a
            else if ofFunctions.contains of then
              if (made env apart a).isSome then kept := kept.push a else visit a; kept := kept.push unknown
            else visit a; kept := kept.push unknown
          modify fun p => { p with next := p.next.push (mkAppN (.const n []) kept) }
        | _ => visitAll args
  | _ => visitAll args
end

/-- The structures of ours with a function among their fields. -/
def structures (env : Environment) : NameHashSet := Id.run do
  let mut all := {}
  for module in env.header.moduleNames, data in env.header.moduleData do
    if isLeans module then continue
    for info in data.constants do
      if let .ctorInfo c := info then
        if isStructure env c.induct && (takes c.type |>.drop c.numParams).any fun t => t.isForall then all := all.insert c.induct
  return all

/-- What a piece of Lean is made of: its value for what it gets. -/
def bodyOf (env : Environment) (e : Expr) : Expr := match e.getAppFn with
  | .const n _ => match env.find? n with
    | some (.defnInfo d) => d.value.beta e.getAppArgs
    | _ => e
  | _ => e

abbrev Pieces := Std.HashMap Expr Piece

/-- All that a piece comes to. -/
def reached (around : Around) (root : Expr) (isOpen : Bool) : StateM Pieces Piece := do
  let mut all : Piece := {}
  let mut seen : Std.HashSet Expr := {}
  let mut stack := #[root]
  let mut first := isOpen
  while !stack.isEmpty do
    let e := stack.back!
    stack := stack.pop
    if seen.contains e then continue
    -- The root stands for itself: when it is the bare name of a function, that function is still to be looked at.
    unless first do seen := seen.insert e
    let known := (← get)[e]?
    let piece ← match if first then none else known with
      | some piece => pure piece
      | none =>
        let piece := (visit (if first then e else bodyOf around.env e) |>.run around |>.run {}).2
        unless first do modify (·.insert e piece)
        pure piece
    first := false
    all := { all with calls := all.calls ++ piece.calls, words := all.words ++ piece.words, algorithms := all.algorithms ++ piece.algorithms }
    stack := stack ++ piece.next
  return all

/-! ## Algorithms in the notation -/

/-- What an algorithm of the notation says of itself. -/
structure Algorithm where
  definition : Name
  /-- What it calls or hands on, by the numbers of the names. -/
  calls : Array Nat := #[]
  /-- The methods that it calls. -/
  methods : Array Nat := #[]
  isMissing : Bool := false
  /-- The host does it. -/
  isOfHost : Bool := false

/-- The text of a name's number. -/
partial def textOf (n : Nat) : String := String.ofList (go n []) where
  go (n : Nat) (out : List Char) : List Char := if n == 0 then out else go (n / 256) (Char.ofNat (n % 256) :: out)

/-- Every term in one, each once. -/
partial def forTerms {m : Type → Type} [Monad m] (e : Expr) (f : Expr → m Unit) : m Unit := do
  let mut seen : Std.HashSet Expr := {}
  let mut stack := #[e]
  while !stack.isEmpty do
    let e := stack.back!
    stack := stack.pop
    if seen.contains e then continue
    seen := seen.insert e
    f e
    match e with
    | .app .. => stack := stack.push e.getAppFn ++ e.getAppArgs
    | .lam _ t b _ | .forallE _ t b _ => stack := stack.push t |>.push b
    | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
    | .mdata _ b | .proj _ _ b => stack := stack.push b
    | _ => pure ()

def algorithmOf (definition : Name) (value : Expr) : Option (Nat × Algorithm) := do
  guard (value.getAppFn.isConstOf `Ecma.Notation.Alg.mk)
  let id ← value.getAppArgs[0]?.bind number?
  return (id, (forTerms (m := StateM Algorithm) value fun e => match e.getAppFnArgs with
    | (`Ecma.Notation.Expr.call, args) | (`Ecma.Notation.Lit.algorithm, args) => if let some n := args[0]?.bind number? then modify fun a => { a with calls := a.calls.push n } else pure ()
    | (`Ecma.Notation.Expr.method, args) => if let some n := args[1]?.bind number? then modify fun a => { a with methods := a.methods.push n } else pure ()
    | (`Ecma.Notation.Body.untranscribed, _) => modify fun a => { a with isMissing := true }
    | (`Ecma.Notation.Body.hostDefined, _) => modify fun a => { a with isOfHost := true }
    | _ => pure ()).run { definition } |>.2)

/-- All constants of ours that one comes to. -/
def below (env : Environment) (root : Name) : NameHashSet := Id.run do
  let mut seen : NameHashSet := {}
  let mut stack := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n || isLeans (moduleOf env n) then continue
    seen := seen.insert n
    let some info := env.find? n | continue
    if info matches .thmInfo _ then continue
    if let some v := info.value? then stack := stack ++ v.getUsedConstants
  return seen

/-- The algorithms of a linked program, and for each that comes to one which nobody does, why. -/
def algorithms (env : Environment) (program : Name) (host : List Name) : Std.HashMap Nat Algorithm × Std.HashMap Nat (Array String) := Id.run do
  let mut all : Std.HashMap Nat Algorithm := {}
  -- The methods of Records stand in their schemas, each beside its algorithm.
  let mut methods : Std.HashSet Nat := {}
  for n in (below env program).toArray do
    if let some (.defnInfo d) := env.find? n then
      if d.type.isConstOf `Ecma.Notation.Alg then if let some (id, a) := algorithmOf n d.value then
        -- One that the host of a text does, and that another text fills, has the steps of that one.
        unless a.isOfHost && all.contains id do all := all.insert id a
      methods := (forTerms (m := StateM (Std.HashSet Nat)) d.value fun e =>
        if e.getAppFn.isConstOf `Ecma.Notation.Schema.mk then e.getAppArgs.forM fun own => forTerms own fun e => match e.getAppFnArgs with
          | (``Prod.mk, #[_, _, name, _]) => if let some n := number? name then modify (·.insert n) else pure ()
          | _ => pure ()
        else pure ()).run methods |>.2
  -- The names that the host answers, and what the machine does itself, stand in their Lean as numbers.
  let mut answered : Std.HashSet Nat := {}
  for n in (host.foldl (fun all n => all.append (below env n).toArray) #[]) do
    if let some (.defnInfo d) := env.find? n then
      answered := (forTerms (m := StateM (Std.HashSet Nat)) d.value fun e => match e with | .lit (.natVal n) => if n > 255 then modify (·.insert n) else pure () | _ => pure ()).run answered |>.2
  let mut why : Std.HashMap Nat (Array String) := {}
  for (id, a) in all do
    let mut own := #[]
    if a.isMissing then own := own.push s!"`{textOf id}` has no steps"
    if a.isOfHost && !answered.contains id then own := own.push s!"nobody answers `{textOf id}`"
    for m in a.methods do if !methods.contains m then own := own.push s!"`{textOf id}` calls `{textOf m}` of an object of C++"
    for c in a.calls do if !all.contains c then own := own.push s!"`{textOf id}` calls `{textOf c}`, which is not there"
    unless own.isEmpty do why := why.insert id own
  -- Up from these to all that come to them.
  let mut isNew := true
  while isNew do
    isNew := false
    for (id, a) in all do
      for c in a.calls do
        if let some of := why[c]? then
          let old := why.getD id #[]
          let more := of.filter (!old.contains ·)
          unless more.isEmpty do
            why := why.insert id (old ++ more)
            isNew := true
  return (all, why)

/-- The fields of a structure as they stand, by their names. -/
def fieldsOf (env : Environment) (e : Expr) : Array (Name × Expr) := match made env {} e with
  | some (of, fields) => (getStructureFields env of).zip fields
  | none => #[]


def run (module linked outside : Name) (host : List Name) (lines : List String) : IO Unit := do
  let env ← importModules #[{ module }] {}
  let mut placed := #[]
  for line in lines do
    match line.splitOn "\t" with
    | [name, place] => placed := placed.push (name.toName, place)
    | _ => unless line.isEmpty do throw (.userError s!"`{line}` is not a name with a place")
  -- What this program knows by its name.
  for name in [`Ecma.AlgId, `Ecma.Notation.Alg, `Ecma.Notation.Schema.mk, `Node.Cpp.missing, `NodeHost.call, `NodeHost.callback] do
    unless env.contains name do throw (.userError s!"`{name}` is not there any more")
  let apart : NameHashSet := placed.foldl (fun all (name, _) => all.insert name) {}
  let around : Around := { env, apart, ofFunctions := structures env }
  let (known, why) := algorithms env linked host
  let definition (name : Name) : IO DefinitionVal := match env.find? name with
    | some (.defnInfo d) => pure d
    | _ => throw (.userError s!"there is no definition `{name}`")
  let mut pieces : Pieces := {}
  let whole ← definition outside
  let owners := fieldsOf env ((takes whole.type).foldl (fun e _ => e.beta #[unknown]) whole.value)
  if owners.isEmpty then throw (.userError s!"`{outside}` is no structure that can be seen")
  for (owner, e) in owners do
    let functions := fieldsOf env e
    if functions.isEmpty then throw (.userError s!"`{owner}` of `{outside}` is no structure that can be seen")
    for (name, x) in functions do
      let (all, now) := (reached around x true).run pieces
      pieces := now
      let mut words := all.words
      for a in all.algorithms do words := if known.contains a then words ++ why.getD a #[] else words.push s!"`{textOf a}`, which is not there"
      IO.println s!"function\t{owner}.{name}"
      for w in words.toList.eraseDups do IO.println s!"other\t{owner}.{name}\t{w}"
  for (name, place) in placed do
    let d ← definition name
    let value := (takes d.type).foldl (fun e t => e.beta #[if headOf t == whole.type.getForallBody.getAppFn.constName?.getD .anonymous && !t.isForall then others else unknown]) d.value
    let (all, now) := (reached around value true).run pieces
    pieces := now
    for c in all.calls.toList.eraseDups do IO.println s!"calls\t{place}\t{c}"
    for w in all.words.toList.eraseDups do IO.println s!"place\t{place}\t{w}"

end Stops

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args.map String.toName with
  | module :: linked :: outside :: host => Stops.run module linked outside host ((← (← IO.getStdin).readToEnd).splitOn "\n")
  | _ => throw (.userError "`<module> <linked> <outside> <host>…`")
  return 0
