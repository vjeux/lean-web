import Lean
import Std

/-!
# The single changes of Lean that is written as functions (spec 004 FR13)

`cargo xtask mutate` runs this program on modules that are built. It parses each with Lean's own parser, which knows the syntax that the modules it imports declare, and says where one change can be made, and where a proof stands. That command
writes a copy then in which every such place asks `Mutate.at <number>` which of the two is meant, so that one build has all changes, and a variable of the environment chooses one while the program runs (`Choose.lean`).

Its standard input has a line for each file: its path, a tab, its module, a tab, and `places`, or `proofs` for one that only has to have its proofs put aside, for it is about what has places, or `tests <name> …` for such a one with the definitions and theorems of it that are asked whether they
hold. It prints lines with tabs between the fields, in which `\t`, `\n` and `\\` stand for what they say. `<from>` and `<to>` are bytes of the file.

* `place  <number>  <module>  <declaration>  <kind>  <which of its kind there>  <line>  <from>  <to>  <step or value>  <was>  <now>`. A step that is left out has nothing there `now`.
* `other  <module>  <from>  <to>  <now>`: a proof, and what stands there in the copy.
* `declared  <module>  <declaration>  <from>  <to>  <block>  <from>  <to>  <what it uses>`: a declaration, the byte where the `mutual` or the command begins that it is in, where it says that it ends, or can say so, and 0 twice where it can't, and the names of what it uses
  of these modules, with `;` between them.
* `constant  <module>  <declaration>  <behind its name>  <behind the command>  <its name>  <words in front of its name>  <its type>`: a declaration that the compiler takes for a value and no function. A program works it out while it starts, whatever it is asked, unless it
  is made a function that whoever needs it calls: with `_now (_ : Unit)` behind its name, and behind the command `<words> <its name> <its type> := <its name>_now ()`.
* `of-theorems  <module>  <declaration>`: one that only theorems use: no program of these modules comes to it from its `main`, and no test that is asked does, and a statement or a proof has it. A run can't notice what is changed there.
* `not-parsed  <module>  <why>`

The kinds, each with what it is made of:

* `condition`: `if c`, `while c`, `unless c` and `guard c`, turned around; and `a && b` with `||` and the other way round.
* `exchange`: `a - b` as `b - a`, for each operator that isn't the same both ways, and of a comparison also the one with the border (`<` as `≤`).
* `neighbor`: a number as the next one and the one before, `true` as `false`, a character and `none`/`some` aren't touched.
* `bang`: `x?.getD d` as `x?.get!`, which stops where there is nothing. The other way round is no place: by `getElem!_def`, `xs[i]!` is `(xs[i]?).getD default`, so no theorem can tell the two apart, and a program of ours ends where an index is outside, so no run that passes can.
* `step`: a step of `do` that binds nothing, left out: the last one only where it has no value.
* `return`: a `return e` moved before the step before it, which is then left out.
* `early`: a `throw`, a `.error e` or a `.fail e`, left out where it is a step, and as the other branch where it is one of an `if`.

A proof is no place, and neither is a type, a pattern, a bound that a proof is about, or what is behind `termination_by`.
-/

open Lean Parser

namespace Mutate

/-- One change: what is between two bytes of the file, and what stands there with it. -/
structure Place where
  kind : String
  start : Nat
  stop : Nat
  /-- How it is written with the change. -/
  now : String
  /-- What is in front of the words that stay, when the change isn't made, and what is behind them, for a step of `do`. -/
  isStep : Bool := false
deriving Inhabited

/-- What isn't as it is written: a proof that becomes `sorry`, and what is put in at a place. -/
structure Other where
  start : Nat
  stop : Nat
  now : String
deriving Inhabited

/-- What a file has. -/
structure Found where
  places : Array (String × Place) := #[]
  others : Array Other := #[]

/-- What is known where a node stands. -/
structure Where where
  source : String
  /-- The declaration, by its whole name. -/
  declaration : String
  /-- Whether what the closest steps around it come to is a value that somebody takes. -/
  hasValue : Bool := true

abbrev Look := ReaderT Where (StateM Found)

def textOf (source : String) (start stop : Nat) : String := String.Pos.Raw.extract source ⟨start⟩ ⟨stop⟩

/-- Where a node stands, without the space around it. -/
def rangeOf (stx : Syntax) : Option (Nat × Nat) := do
  let range ← stx.getRange?
  return (range.start.byteIdx, range.stop.byteIdx)

/-- The words of a node. Several lines begin with one of their own, with as much space as the first word had in front of it: Lean goes by the columns, and so the words can stand somewhere else. -/
def saysOf (stx : Syntax) : Look (Option String) := do
  let some (start, stop) := rangeOf stx | return none
  let source := (← read).source
  let words := textOf source start stop
  if !words.contains '\n' then return some words
  let line := ((textOf source 0 start).splitOn "\n").getLast!
  return some ("\n" ++ "".pushn ' ' line.length ++ words)

/-- Whether a node has `(← x)` in it, which Lean takes out in front of the step of the `do` that it stands in: in front of an `if` of the copy too, so that it would run whatever is chosen. -/
partial def lifts : Syntax → Bool
  | .node _ kind args => kind == ``Lean.Parser.Term.nestedAction || (kind != ``Lean.Parser.Term.do && args.any lifts)
  | _ => false

/-- Whether a node has a `·` that stands for an argument of the function around it. -/
partial def hasDot : Syntax → Bool
  | .node _ kind args => kind == ``Lean.Parser.Term.cdot || (kind != ``Lean.Parser.Term.paren && args.any hasDot)
  | _ => false

def add (kind : String) (stx : Syntax) (now : String) (isStep := false) : Look Unit := do
  if lifts stx || hasDot stx && !isStep then return
  let some (start, stop) := rangeOf stx | return
  let place : Place := { kind, start, stop, now, isStep }
  let declaration := (← read).declaration
  modify fun found => { found with places := found.places.push (declaration, place) }

def replace (stx : Syntax) (now : String) : Look Unit := do
  let some (start, stop) := rangeOf stx | return
  modify fun found => { found with others := found.others.push { start, stop, now } }

/-- What stands behind `by`: a proof is put aside, for it is about what has changed. What is no proof stays, with each of its lines where it was: a tactic can make a value, too. -/
def proved (stx : Syntax) : Look Unit := do
  let some words ← saysOf stx[1] | return
  replace stx s!"(by first | exact Mutate.proof _ | ({words}))"

/-- What an operator is with its sides exchanged, or with the one that has the border. Those that are the same both ways aren't here, nor is one whose result has another type then. -/
def operators : List (Name × List String) := [
  (``«term_-_», ["-"]), (``«term_/_», ["/"]), (``«term_%_», ["%"]), (``«term_++_», ["++"]), (``«term_<<<_», ["<<<"]), (``«term_>>>_», [">>>"]), (``«term_^_», ["^"]),
  (``«term_<_», ["<"]), (``«term_≤_», ["≤"]), (``«term_>_», [">"]), (``«term_≥_», ["≥"]), (`«term_<=_», ["<="]), (`«term_>=_», [">="])]

/-- The same comparison with the border, or without it. -/
def border : List (Name × String) := [
  (``«term_<_», "≤"), (``«term_≤_», "<"), (``«term_>_», "≥"), (``«term_≥_», ">"), (`«term_<=_», "<"), (`«term_>=_», ">")]

/-- Words by which a term is seen to be a proof, or to have one: it is about what stands beside it, and that stays as it is then. -/
def isProof (text : String) : Bool :=
  ["rfl", "by ", "by\n", "congrArg", "absurd", "trivial", "Eq.", ".symm", ".trans", ".proof", ".property", ".2.", "Nat.lt", "Nat.le", "fun _ _ =>"].any fun word =>
    (text.splitOn word).length > 1

def isLoop (step : Syntax) : Bool :=
  step.getKind == ``Lean.Parser.Term.doFor || step.getKind.toString.endsWith "doWhile" || step.getKind.toString.endsWith "doRepeat"

/-- Whether a step comes to no value, whatever it is made of: a loop, one that sets something, and an `if` without `else`. -/
def hasNoValue (step : Syntax) : Bool :=
  isLoop step || [``Lean.Parser.Term.doReassign, ``Lean.Parser.Term.doReassignArrow, ``Lean.Parser.Term.doUnless].contains step.getKind ||
    step.getKind == ``Lean.Parser.Term.doIf && step[step.getNumArgs - 1].getNumArgs == 0

/-- What a step is that a mutation leaves out: one that binds nothing. -/
def isPlainStep (step : Syntax) : Bool :=
  hasNoValue step || [``Lean.Parser.Term.doExpr, ``Lean.Parser.Term.doIf, ``Lean.Parser.Term.doMatch, ``Lean.Parser.Term.doTry, ``Lean.Parser.Term.doBreak,
    ``Lean.Parser.Term.doContinue].contains step.getKind

/-- Whether a step is a `throw`, a failure or a return: what comes behind it never runs. -/
def ends (step : Syntax) (text : String) : Bool :=
  let text := text.trimAsciiStart
  [``Lean.Parser.Term.doReturn, ``Lean.Parser.Term.doBreak, ``Lean.Parser.Term.doContinue].contains step.getKind ||
    ["throw ", "throwThe ", ".error ", ".fail ", "failure"].any fun word => text.startsWith word

/-- Whether a term ends an operation early. -/
def isEarly (text : String) : Bool :=
  let text := text.trimAsciiStart
  ["throw ", ".error ", ".fail ", "Except.error ", "fail "].any fun word => text.startsWith word || text.startsWith ("(" ++ word)

mutual

/-- All that is below a node. -/
partial def inside (stx : Syntax) : Look Unit := stx.getArgs.forM look

/-- The places of a value. -/
partial def look (stx : Syntax) : Look Unit := do
  let kind := stx.getKind
  let args := stx.getArgs
  let some text ← saysOf stx | return
  -- Proofs, types and patterns.
  if kind == ``Lean.Parser.Term.byTactic then return ← proved stx
  if kind == ``Lean.Parser.Term.typeAscription then return ← look args[1]!
  if kind == ``Lean.Parser.Term.show || kind == ``Lean.Parser.Term.typeSpec || kind == ``Lean.Parser.Term.explicitBinder || kind == ``Lean.Parser.Term.implicitBinder then return
  if kind == ``Lean.Parser.Termination.suffix then
    -- What says that it ends is about what has changed, and by what it does can stay.
    return
  if kind == ``Lean.Parser.Term.matchAlt || kind == `Lean.Parser.Term.matchAltExpr then return ← look args[3]!
  if kind == ``Lean.Parser.Term.basicFun then return ← look args[3]!
  if kind == ``Lean.Parser.Term.letPatDecl || kind == ``Lean.Parser.Term.letIdDecl || kind == ``Lean.Parser.Term.letIdDeclNoBinders then
    -- `let h : p := proof` is a proof.
    return ← look args[args.size - 1]!
  if kind == ``Lean.Parser.Term.letEqnsDecl then return ← look args[args.size - 1]!
  if kind == ``Lean.Parser.Term.have || kind == ``Lean.Parser.Term.doHave then
    -- What it says is a proof, but what follows it is none.
    return ← if args.size > 0 && kind == ``Lean.Parser.Term.have then look args[args.size - 1]! else pure ()
  if kind == ``Lean.Parser.Term.quotedName || kind == ``Lean.Parser.Term.doubleQuotedName || kind == ``Lean.Parser.Term.proj && isProof text then return
  -- A value with proofs among its parts stays as it is.
  if (kind == ``Lean.Parser.Term.anonymousCtor || kind == ``Lean.Parser.Term.structInst || kind == ``Lean.Parser.Command.whereStructInst) && isProof text then
    return ← proofs stx
  -- `xs[i]` has a proof about `i`.
  if kind == `«term__[_]» then return ← look args[0]!
  if kind == ``Lean.Parser.Term.structInstField then
    -- `b` alone in `{ s with b }` is a name and a value.
    return ← args.toList.drop 1 |>.forM look
  -- What is chosen by a proof: `if h : c then a else b`.
  if kind == `termDepIfThenElse then
    look args[5]!
    return ← look args[7]!
  if kind == `termIfThenElse then
    let (condition, yes, no) := (args[1]!, args[3]!, args[5]!)
    if let some words ← saysOf condition then add "condition" condition s!"!({words})"
    -- A branch that ends early, as the other one.
    if let (some a, some b) := (← saysOf yes, ← saysOf no) then
      if isEarly a && !isEarly b then add "early" yes b
      if isEarly b && !isEarly a then add "early" no a
    look condition; look yes
    return ← look no
  if kind == ``Lean.Parser.Term.doIfProp then
    -- With a name for the proof the branches use that it holds.
    if args[0]!.getNumArgs > 0 then return
    if let some words ← saysOf args[1]! then add "condition" args[1]! s!"!({words})"
    return ← look args[1]!
  if kind == ``Lean.Parser.Term.doUnless then
    if let some words ← saysOf args[1]! then add "condition" args[1]! s!"!({words})"
    return ← inside stx
  if kind == ``Lean.Parser.Term.doSeqIndent || kind == ``Lean.Parser.Term.doSeqBracketed then
    return ← steps (args[if kind == ``Lean.Parser.Term.doSeqIndent then 0 else 1]!.getArgs.map (·[0]))
  -- What a name is bound to is a value, whatever is around it.
  if kind == ``Lean.Parser.Term.do || kind == ``Lean.Parser.Term.doIdDecl || kind == ``Lean.Parser.Term.doPatDecl || kind == ``Lean.Parser.Term.doLetElse then
    return ← withReader ({ · with hasValue := true }) (inside stx)
  if kind == ``Lean.Parser.Term.doForDecl then return ← look args[3]!
  if kind == ``Lean.Parser.Term.app then return ← application stx
  if kind == `«term_&&_» || kind == `«term_||_» then
    if let (some a, some b) := (← saysOf args[0]!, ← saysOf args[2]!) then add "condition" stx s!"({a}) {if kind == `«term_&&_» then "||" else "&&"} ({b})"
  if let some (_, own) := operators.find? (·.1 == kind) then
    if let (some a, some b) := (← saysOf args[0]!, ← saysOf args[2]!) then
      if a != b then own.forM fun op => add "exchange" stx s!"({b}) {op} ({a})"
      if let some (_, other) := border.find? (·.1 == kind) then add "exchange" stx s!"({a}) {other} ({b})"
  if let some n := stx.isNatLit? then
    add "neighbor" stx (toString (n + 1))
    if n > 0 then add "neighbor" stx (toString (n - 1))
    return
  if stx.isIdent then
    if text == "true" then add "neighbor" stx "false"
    if text == "false" then add "neighbor" stx "true"
    return
  inside stx

/-- An application. The first argument of what makes a type out of a number is a part of that type, `uN 1`, and a proof among the arguments is about the others. -/
partial def application (stx : Syntax) : Look Unit := do
  let function := (← saysOf stx[0]).getD ""
  let args := stx[1].getArgs
  let ofTypes := ["BitVec", "Vector", "Fin", "BitVec.ofNat", "BitVec.ofInt", "Vector.replicate", "Fin.ofNat", "Fin.mk", "Subtype.mk", "Nat.lt", "BitVec.zero", "BitVec.allOnes", "Vector.ofFn", "uN", "sN", "iN", "fN"]
  if let some said ← args.findSomeM? (fun arg => do return (← saysOf arg).filter isProof) then
    let _ := said
    return ← proofs stx
  -- `x?.getD d` goes on where there is nothing.
  if function.endsWith "?.getD" && args.size == 1 then add "bang" stx (((function.dropEnd 5).toString) ++ ".get!")
  if function == "guard" && args.size == 1 then
    if let some words ← saysOf args[0]! then add "condition" args[0]! s!"!({words})"
  look stx[0]
  let own := if ofTypes.contains function then args.toList.drop 1 else args.toList
  own.forM look

/-- The steps of a `do`. -/
partial def steps (all : Array Syntax) : Look Unit := do
  for i in [0:all.size] do
    let step := all[i]!
    let some words ← saysOf step | continue
    -- Only the last one gives the value of all of them.
    let hasValue := (← read).hasValue && i + 1 == all.size && !hasNoValue step
    if isPlainStep step && !hasValue && words != "pure ()" then add (if isEarly words then "early" else "step") step "" (isStep := true)
    if step.getKind == ``Lean.Parser.Term.doReturn && i > 0 then
      let before := all[i - 1]!
      if isPlainStep before && !ends before ((← saysOf before).getD "") then add "return" before words (isStep := true)
    withReader ({ · with hasValue }) (look step)

/-- Of what stays as it is, only its proofs. -/
partial def proofs (stx : Syntax) : Look Unit := do
  if stx.getKind == ``Lean.Parser.Term.byTactic then proved stx else stx.getArgs.forM proofs

end

/-- What a command adds to the syntax that the ones behind it can have. It's elaborated, for the parser takes that from the environment: a file with a `local macro` has it only for itself. -/
def isOfSyntax (command : Syntax) : Bool :=
  [``Lean.Parser.Command.mixfix, ``Lean.Parser.Command.notation, ``Lean.Parser.Command.macro_rules, ``Lean.Parser.Command.syntax, ``Lean.Parser.Command.syntaxAbbrev, ``Lean.Parser.Command.syntaxCat,
    ``Lean.Parser.Command.macro, ``Lean.Parser.Command.elab_rules, ``Lean.Parser.Command.elab, ``Lean.Parser.Command.binderPredicate, ``Lean.Parser.Command.open, ``Lean.Parser.Command.namespace,
    ``Lean.Parser.Command.section, ``Lean.Parser.Command.end].contains command.getKind

/-- The declaration of `set_option … in <declaration>`, too. -/
partial def declares (command : Syntax) : Syntax := if command.getKind == ``Lean.Parser.Command.in then declares command[2] else command

/-- The value that a command defines, when it is something that runs. -/
def defined (stx : Syntax) : Option Syntax := do
  let declaration := stx[1]
  let kind := declaration.getKind
  guard (kind == ``Lean.Parser.Command.definition || kind == ``Lean.Parser.Command.instance || kind == ``Lean.Parser.Command.abbrev)
  declaration.getArgs.find? fun arg =>
    [``Lean.Parser.Command.declValSimple, ``Lean.Parser.Command.declValEqns, ``Lean.Parser.Command.whereStructInst].contains arg.getKind

/-- The names of what a module declares, by the line and the column where each begins: an instance has one that nobody has written. -/
def namesOf (env : Environment) (module : Name) : Std.HashMap (Nat × Nat) Name := Id.run do
  let mut found := {}
  let some index := env.getModuleIdx? module | return found
  let some data := env.header.moduleData[index.toNat]? | return found
  for name in data.constNames do
    let some ranges := declRangeExt.find? (level := .server) env name | continue
    let start := (ranges.range.pos.line, ranges.range.pos.column)
    -- What is made of a declaration has the same place and a longer name.
    if (found.get? start).all fun (other : Name) => name.toString.length < other.toString.length then found := found.insert start name
  return found

/-- Whether a declaration is a type or says something, and is nothing that runs: `Bit`, which is `uN 1`. How something is decided is no place either: that its answer is right is what its type says. -/
def isSaid (env : Environment) (name : Name) : Bool :=
  (env.find? name).any fun own =>
    let result := own.type.getForallBody
    result.isSort || result.isAppOf ``Decidable

/-- The proof of a theorem, with what says that it ends. -/
def provedBy (stx : Syntax) : Option Syntax := do
  let declaration := stx[1]
  guard (declaration.getKind == ``Lean.Parser.Command.theorem || declaration.getKind == ``Lean.Parser.Command.example)
  declaration.getArgs.find? fun arg =>
    [``Lean.Parser.Command.declValSimple, ``Lean.Parser.Command.declValEqns, ``Lean.Parser.Command.whereStructInst].contains arg.getKind

/-- The values that the fields of a structure have when nobody says another one. -/
partial def defaults (stx : Syntax) : Array Syntax :=
  if stx.getKind == ``Lean.Parser.Term.binderDefault then #[stx[1]] else stx.getArgs.flatMap defaults

/-- Where something says that it ends: its `decreasing_by`, or the place behind its value where one can stand, in front of a `where`. -/
def endsAt (body : Syntax) : Option (Nat × Nat) := do
  -- `:= value suffix where`, or the alternatives in one node with both.
  let parts := if body.getKind == ``Lean.Parser.Command.declValEqns then body[0].getArgs else body.getArgs
  let at_ ← parts.findIdx? (·.getKind == ``Lean.Parser.Termination.suffix)
  let suffix := parts[at_]!
  if suffix[1].getNumArgs > 0 then return ← rangeOf suffix[1]
  let (_, stop) ← rangeOf suffix <|> (parts[at_ - 1]? >>= rangeOf)
  return (stop, stop)

/-- A value that a program works out while it starts, with what makes it one that is worked out when somebody needs it: the byte behind its name, the name, the words in front of that in the second definition, and its type. An attribute that says how it runs or
that it can be a pattern has to stay with the name, so that such a one stays as it is. -/
def constantOf (source : String) (command : Syntax) : Option (Nat × String × String × String) := do
  let (modifiers, declaration) := (command[0], command[1])
  let isShort := declaration.getKind == ``Lean.Parser.Command.abbrev
  guard (declaration.getKind == ``Lean.Parser.Command.definition || isShort)
  let words (stx : Syntax) : String := (rangeOf stx).elim "" fun (start, stop) => textOf source start stop
  let attributes := words modifiers[1]
  guard (!["implemented_by", "extern", "export", "init", "macro_inline", "match_pattern", "noinline"].any fun own => (attributes.splitOn own).length > 1)
  let id := declaration[1]
  guard (id[1].getNumArgs == 0 && declaration[2][0].getNumArgs == 0)
  let (_, stop) ← rangeOf id[0]
  let own := words id[0]
  guard (!own.endsWith "»")
  let front := " ".intercalate (["@[macro_inline" ++ (if isShort then ", reducible]" else "]"), words modifiers[2], words modifiers[3], "def"].filter (!·.isEmpty))
  return (stop, own, front, words declaration[2][1])

/-- Whether a declaration is a value that runs, and not a function, a type, a proof or something that is one or the other of these by a name. -/
def isValue (env : Environment) (own : ConstantInfo) : IO Bool := do
  let look : MetaM Bool := do
    let type ← Meta.whnf own.type
    return !type.isForall && !type.isSort && !(← Meta.isProp type) && !(← Meta.isClass? own.type).isSome
  let context : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0 }
  match ← ((look.run' : CoreM Bool).run' context { env }).toBaseIO with
  | .ok isSo => return isSo
  | .error _ => return false

/-- Everything of these modules that something comes to when it runs: what its value uses, what is compiled in the place of a definition, and what runs instead of one. What only a statement or a proof has is none of it. -/
def comesTo (env : Environment) (isHere : Name → Bool) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut open_ := roots
  while !open_.isEmpty do
    let name := open_.head!
    open_ := open_.tail!
    if seen.contains name || !isHere name then continue
    seen := seen.insert name
    let instead := (Compiler.getImplementedBy? env name).toList
    open_ := Compiler.mkUnsafeRecName name :: instead ++ open_
    match env.find? name with
    | some (.defnInfo own) => open_ := own.value.getUsedConstants.toList ++ open_
    | some (.opaqueInfo own) => open_ := own.value.getUsedConstants.toList ++ open_
    -- The values that fields have when nobody says another one are definitions of their own.
    | some (.ctorInfo own) => open_ := own.induct :: open_
    | _ => pure ()
  return seen

/-- The declarations of these modules that only theorems use, by their names as they are written (spec 004 FR13). `cases` are the tests that are asked whether they hold; any other theorem of a test is one like those of a library. -/
def ofTheorems (env : Environment) (modules cases : List Name) : NameSet := Id.run do
  let here : NameSet := modules.foldl (fun all module => all.insert module) {}
  let of (name : Name) : Option Name := (env.getModuleIdxFor? name).bind fun index => env.header.moduleNames[index.toNat]?
  let isHere (name : Name) : Bool := (of name).any here.contains
  let constants : List (Name × ConstantInfo) := modules.flatMap fun module =>
    match (env.getModuleIdx? module).bind fun index => env.header.moduleData[index.toNat]? with
    | some data => data.constNames.toList.zip data.constants.toList
    | none => []
  -- The statement of a theorem is what runs when it is asked.
  let ofTests := cases.flatMap fun name => match env.find? name with
    | some (.thmInfo own) => own.type.getUsedConstants.toList
    | _ => [name]
  let mains := constants.filterMap fun (name, _) => if name == `main then some name else none
  let asked := comesTo env isHere (mains ++ ofTests)
  let mut found : NameSet := {}
  for (_, own) in constants do
    let .thmInfo proved := own | continue
    for name in proved.type.getUsedConstants ++ proved.value.getUsedConstants do
      if isHere name && !asked.contains name then found := found.insert name
  -- And what these are made of.
  return (comesTo env isHere found.toList).filter fun name => !asked.contains name

/-- What would break a line or a field. -/
def escaped (text : String) : String :=
  text.foldl (init := "") fun out c => match c with
    | '\n' => out ++ "\\n"
    | '\t' => out ++ "\\t"
    | '\\' => out ++ "\\\\"
    | c => out.push c

/-- A file, and whether it has places or is only about what has some. -/
structure File where
  path : String
  module : String
  hasPlaces : Bool
  /-- The tests of it that are asked whether they hold. -/
  cases : List Name

/-- Say what a file has. Gives the number of the next place. -/
def run (env : Environment) (here : NameSet) (file : File) (first : Nat) : IO Nat := do
  let source ← IO.FS.readFile file.path
  let input := Parser.mkInputContext source file.path
  let (_, state, messages) ← Parser.parseHeader input
  let mut state := state
  let mut messages := messages
  let mut found : Found := {}
  let names := namesOf env file.module.toName
  let mut commands := Elab.Command.mkState env {} {}
  let about : Elab.Command.Context := { fileName := file.path, fileMap := input.fileMap, snap? := none, cancelTk? := none }
  repeat
    -- The namespaces, sections and what is opened are Lean's own to keep, and so is what a file adds to the syntax.
    let scope := commands.scopes.head!
    let context : ParserModuleContext := { env := commands.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (command, next, said) := Parser.parseCommand input context state messages
    state := next
    messages := said
    if Parser.isTerminalCommand command then break
    if isOfSyntax command then
      match ← (Elab.Command.elabCommand command about |>.run commands).toBaseIO with
      | .ok (_, now) => commands := now
      -- One that needs what stands in front of it in the file, a definition, isn't known here; whoever uses it can't be parsed, and that is said.
      | .error _ => pure ()
    -- What stands in a `mutual`, too.
    let block := ((rangeOf command).map (·.1)).getD 0
    let all := if command.getKind == ``Lean.Parser.Command.mutual then command[1].getArgs else #[declares command]
    for command in all do
      let start := input.fileMap.toPosition ((command.getPos?).getD 0)
      let named := names.get? (start.line, start.column)
      if let (some name, some (start, stop)) := (named, rangeOf command) then
        if let some own := env.find? name then
          let uses : List Name := own.getUsedConstantsAsSet.toList.filter fun own =>
            own != name && (env.getModuleIdxFor? own).any fun index => env.header.moduleNames[index.toNat]?.any here.contains
          let (from_, to) := ((defined command) >>= endsAt).getD (0, 0)
          IO.println s!"declared\t{file.module}\t{privateToUserName name}\t{start}\t{stop}\t{block}\t{from_}\t{to}\t{";".intercalate (uses.map fun own => (privateToUserName own).toString)}"
          if all.size == 1 && (← isValue env own) then
            if let some (behind, own, front, type) := constantOf source command then
              IO.println s!"constant\t{file.module}\t{privateToUserName name}\t{behind}\t{stop}\t{escaped own}\t{escaped front}\t{escaped type}"
      if let some (start, stop) := provedBy command >>= rangeOf then
        found := { found with others := found.others.push { start, stop, now := ":= by sorry" } }
      if file.hasPlaces && command[1].getKind == ``Lean.Parser.Command.structure then
        let declaration := (privateToUserName (named.getD .anonymous)).toString
        for value in defaults command[1] do
          let (_, now) := (look value : Look Unit).run { source, declaration } |>.run found
          found := now
      let some body := defined command | continue
      -- One that isn't there is another file than the one that was built.
      let some name := named | IO.println s!"not-parsed\t{file.module}\tnothing is declared at line {start.line}: the module that is built is another one"; continue
      let declaration := (privateToUserName name).toString
      let (_, now) := (if file.hasPlaces && !isSaid env name then look body else proofs body : Look Unit).run { source, declaration } |>.run found
      found := now
  for message in messages.toList.take 2 do IO.println s!"not-parsed\t{file.module}\t{escaped (← message.toString)}"
  for own in found.others do IO.println s!"other\t{file.module}\t{own.start}\t{own.stop}\t{escaped own.now}"
  -- The numbers and names go by the order of the text, and the outer one of two first.
  let isBefore (a b : Nat × Nat) := a.1 < b.1 || a.1 == b.1 && a.2 > b.2
  let sorted := found.places.toList.mergeSort (fun a b => !isBefore (b.2.start, b.2.stop) (a.2.start, a.2.stop))
  let mut counts : Std.HashMap (String × String) Nat := {}
  let mut number := first
  for (declaration, own) in sorted do
    let which := counts.getD (declaration, own.kind) 0 + 1
    counts := counts.insert (declaration, own.kind) which
    let line := (input.fileMap.toPosition ⟨own.start⟩).line
    IO.println s!"place\t{number}\t{file.module}\t{declaration}\t{own.kind}\t{which}\t{line}\t{own.start}\t{own.stop}\t{if own.isStep then "step" else "value"}\t{escaped (textOf source own.start own.stop)}\t{escaped own.now}"
    number := number + 1
  return number

end Mutate

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let files ← ((← (← IO.getStdin).readToEnd).splitOn "\n" |>.filter (!·.isEmpty)).mapM fun line => match line.splitOn "\t" with
    | [path, module, what] => return { path, module, hasPlaces := what == "places", cases := (if what.startsWith "tests " then ((what.drop 6).toString.splitOn " ").map String.toName else []) : Mutate.File }
    | _ => throw (.userError s!"`{line}` is no file with its module")
  let env ← importModules (files.map ({ module := ·.module.toName })).toArray {} (loadExts := true)
  let mut next := 1
  let here : NameSet := files.foldl (fun all file => all.insert file.module.toName) {}
  for file in files do next ← Mutate.run env here file next
  let ofTheorems := Mutate.ofTheorems env (files.map (·.module.toName)) (files.flatMap (·.cases))
  for name in ofTheorems.toList do
    if let some index := env.getModuleIdxFor? name then
      -- Of what somebody has written, and no proof.
      if !(env.find? name matches some (.thmInfo _)) && (Mutate.namesOf env env.header.moduleNames[index.toNat]!).any fun _ own => own == name then
        IO.println s!"of-theorems\t{env.header.moduleNames[index.toNat]!}\t{privateToUserName name}"
  return 0
