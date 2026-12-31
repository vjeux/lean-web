import Lean
import Std

/-!
# The single changes of Lean that is written as functions (spec 004 FR13)

`cargo xtask mutate` runs this program on modules. It parses each with Lean's own parser, which knows the syntax that the modules it imports declare, and elaborates nothing. Of each it writes a copy in which every place where one change can be
made asks `Mutate.at <number>` which of the two is meant, so that one build has all changes, and a variable of the environment chooses one while the program runs (`Mutate/Choose.lean`):

* a value `t` becomes `(if Mutate.at n then (<changed>) else (t))`;
* a step `s` of `do` becomes `if Mutate.at n then pure () else { s }`, so that what it sets and where it goes stay its own.

The changed branch has the words of the place as they are written, and only the other one has the places inside of it: a copy doesn't grow with how deep they are.

Its standard input has the modules that are imported for their syntax, one on a line, an empty line, and then a line for each file: its path, a tab, the path of the copy, a tab, the module, a tab, and the names of the places that are left as they are,
with `;` between them, a tab, and `places`, or `proofs` for one that only has to have its proofs taken out, for it is about what has places. It prints lines with tabs between the fields, in which `\t`, `\n` and `\\` stand for what they say:

* `place  <number>  <module>  <declaration>  <kind>  <which of its kind there>  <line>  <from>  <to>  <was>  <now>`, with `<from>` and `<to>` the bytes in the copy that it has there, or 0 twice for one that is left as it is. That has its
  number all the same, so that the copy of another module stays the same when a place is left.
* `not-parsed  <module>  <why>`

The kinds, each with what it is made of:

* `condition`: `if c`, `while c`, `unless c` and `guard c`, turned around; and `a && b` with `||` and the other way round.
* `exchange`: `a - b` as `b - a`, for each operator that isn't the same both ways, and of a comparison also the one with the border (`<` as `≤`).
* `neighbor`: a number as the next one and the one before, `true` as `false`, a character and `none`/`some` aren't touched.
* `bang`: `xs[i]!` that stops, as one that goes on with the default value, and `x?.getD d` as `x`'s stop: what doesn't stop where it should, or does.
* `step`: a step of `do` that binds nothing, left out: the last one only where it has no value.
* `return`: a `return e` moved before the step before it, which is then left out.
* `early`: a `throw`, a `.error e` or a `.fail e`, left out where it is a step, and as the other branch where it is one of an `if`.

A proof is no place, and neither is a type, a pattern, a bound that a proof is about, or what is behind `termination_by`. In a copy each proof is `sorry`: what it is about has changed.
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

def saysOf (stx : Syntax) : Look (Option String) := do
  let some (start, stop) := rangeOf stx | return none
  return some (textOf (← read).source start stop)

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
  [``Lean.Parser.Term.doReturn, ``Lean.Parser.Term.doBreak, ``Lean.Parser.Term.doContinue].contains step.getKind ||
    ["throw ", "throwThe ", ".error ", ".fail ", "failure"].any fun word => text.startsWith word

/-- Whether a term ends an operation early. -/
def isEarly (text : String) : Bool := ["throw ", ".error ", ".fail ", "Except.error ", "fail "].any fun word => text.startsWith word || text.startsWith ("(" ++ word)

mutual

/-- All that is below a node. -/
partial def inside (stx : Syntax) : Look Unit := stx.getArgs.forM look

/-- The places of a value. -/
partial def look (stx : Syntax) : Look Unit := do
  let kind := stx.getKind
  let args := stx.getArgs
  let some text ← saysOf stx | return
  -- Proofs, types and patterns.
  if kind == ``Lean.Parser.Term.byTactic then
    replace stx "(by sorry)"
    return
  if kind == ``Lean.Parser.Term.typeAscription then return ← look args[1]!
  if kind == ``Lean.Parser.Term.show || kind == ``Lean.Parser.Term.typeSpec || kind == ``Lean.Parser.Term.explicitBinder || kind == ``Lean.Parser.Term.implicitBinder then return
  if kind == ``Lean.Parser.Termination.suffix then
    -- What says that it ends is about what has changed.
    if text.trimAscii.isEmpty then return
    return ← replace stx "decreasing_by all_goals sorry"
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
  if kind == `«term__[_]_!» then
    -- Its words are the array, a group for the space, `[`, the index, `]` and `!`.
    if let (some xs, some i) := (← saysOf args[0]!, ← (args.toList.drop 1).findSomeM? fun arg => if arg.isAtom || arg.getNumArgs == 0 && !arg.isIdent then return none else saysOf arg) then
      add "bang" stx s!"(({xs})[{i}]?).getD default"
  if let some n := stx.isNatLit? then
    add "neighbor" stx (toString (n + 1))
    if n > 0 then add "neighbor" stx (toString (n - 1))
    return
  if stx.isIdent then
    if text == "true" then add "neighbor" stx "false"
    if text == "false" then add "neighbor" stx "true"
    return
  inside stx

/-- An application. The first argument of what makes a type out of a number is a part of that type, and a proof among the arguments is about the others. -/
partial def application (stx : Syntax) : Look Unit := do
  let function := (← saysOf stx[0]).getD ""
  let args := stx[1].getArgs
  let ofTypes := ["BitVec", "Vector", "Fin", "BitVec.ofNat", "BitVec.ofInt", "Vector.replicate", "Fin.ofNat", "Fin.mk", "Subtype.mk", "Nat.lt", "BitVec.zero", "BitVec.allOnes", "Vector.ofFn"]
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
  if stx.getKind == ``Lean.Parser.Term.byTactic then replace stx "(by sorry)" else stx.getArgs.forM proofs

end

/-- The name that a command declares, in the namespaces that are open, and the values that it has, when it is something that runs. Nothing of what a definition says about propositions is one. -/
def defined (stx : Syntax) : Option (Name × Syntax) := do
  let declaration := stx[1]
  let kind := declaration.getKind
  guard (kind == ``Lean.Parser.Command.definition || kind == ``Lean.Parser.Command.instance || kind == ``Lean.Parser.Command.abbrev)
  let id := declaration.getArgs.findSome? fun arg =>
    if arg.getKind == ``Lean.Parser.Command.declId then some arg[0].getId
    else if arg.getKind == nullKind && arg.getNumArgs > 0 && arg[0].getKind == ``Lean.Parser.Command.declId then some arg[0][0].getId
    else none
  let body ← declaration.getArgs.find? fun arg =>
    [``Lean.Parser.Command.declValSimple, ``Lean.Parser.Command.declValEqns, ``Lean.Parser.Command.whereStructInst].contains arg.getKind
  return (id.getD `instance, body)

/-- The proof of a theorem, and whether it is one of several cases or fields. -/
def provedBy (stx : Syntax) : Option (Syntax × Bool) := do
  let declaration := stx[1]
  guard (declaration.getKind == ``Lean.Parser.Command.theorem)
  let value ← declaration.getArgs.find? fun arg =>
    [``Lean.Parser.Command.declValSimple, ``Lean.Parser.Command.declValEqns, ``Lean.Parser.Command.whereStructInst].contains arg.getKind
  return if value.getKind == ``Lean.Parser.Command.declValSimple then (value[1], false) else (value, true)

/-- Whether something recursive says by itself that it ends. -/
partial def saysThatItEnds (stx : Syntax) : Bool :=
  stx.getKind == ``Lean.Parser.Termination.suffix && stx.getArgs.any (·.getNumArgs > 0) || stx.getArgs.any saysThatItEnds

/-- Whether a value names what it defines, so that it is recursive. -/
partial def names (name : Name) (stx : Syntax) : Bool := match stx with
  | .ident _ _ own _ => own == name || name.isSuffixOf own || own.isSuffixOf name && own.components.length ≥ 1 && !own.isAnonymous
  | .node _ _ args => args.any (names name)
  | _ => false

/-- JSON's escapes for what would break a line or a field. -/
def escaped (text : String) : String :=
  text.foldl (init := "") fun out c => match c with
    | '\n' => out ++ "\\n"
    | '\t' => out ++ "\\t"
    | '\\' => out ++ "\\\\"
    | c => out.push c

/-- A piece of a copy: a place with its number, or something else. -/
inductive Piece where
  | place (number : Nat) (own : Place)
  | other (own : Other)
deriving Inhabited

def Piece.start : Piece → Nat
  | .place _ own => own.start
  | .other own => own.start

def Piece.stop : Piece → Nat
  | .place _ own => own.stop
  | .other own => own.stop

/-- Where a place is in a copy: its number, and its first byte and the one behind it. -/
abbrev Stands := Nat × Nat × Nat

/-- The text between two bytes with the pieces that are there, and where each place stands in it. Of several at one place each stands around the next. -/
partial def written (source : String) (start stop : Nat) (pieces : List Piece) : String × Array Stands := Id.run do
  let mut out := ""
  let mut stands : Array Stands := #[]
  let mut at_ := start
  let mut rest := pieces
  repeat
    let piece :: others := rest | break
    let (within, behind) := others.span fun own => own.start < piece.stop || own.start == piece.start && own.stop ≤ piece.stop && piece.stop > piece.start
    rest := behind
    out := out ++ textOf source at_ piece.start
    at_ := piece.stop
    match piece with
    | .other own => out := out ++ own.now
    | .place number own =>
      let first := out.utf8ByteSize
      let (words, inner) := written source own.start own.stop within
      let (front, back) := if own.isStep then (s!"if Mutate.at {number} then {if own.now.isEmpty then "pure ()" else own.now} else \{ ", " }")
        else (s!"(if Mutate.at {number} then ({own.now}) else (", "))")
      let shift := first + front.utf8ByteSize
      out := out ++ front ++ words ++ back
      stands := (stands ++ inner.map fun (own : Stands) => (own.1, own.2.1 + shift, own.2.2 + shift)).push (number, first, out.utf8ByteSize)
  return (out ++ textOf source at_ stop, stands)

/-- A file that is copied. -/
structure File where
  path : String
  copy : String
  module : String
  /-- The names of the places that stay as they are, `<declaration> <kind>/<which>`. -/
  left : List String
  /-- Whether it has places, or is only about what has some. -/
  hasPlaces : Bool

/-- Look for the places of a file and write its copy. Gives the number of the next place. -/
def run (env : Environment) (file : File) (first : Nat) : IO Nat := do
  let source ← IO.FS.readFile file.path
  let input := Parser.mkInputContext source file.path
  let (_, state, messages) ← Parser.parseHeader input
  let mut state := state
  let mut messages := messages
  let mut found : Found := {}
  -- The namespaces and sections that are open, each with how many parts its own name has.
  let mut spaces : List (Name × Nat) := []
  let mut opened : List OpenDecl := []
  repeat
    let space := (spaces.head?.map (·.1)).getD .anonymous
    let context : ParserModuleContext := { env, options := {}, currNamespace := space, openDecls := opened }
    let (command, next, said) := Parser.parseCommand input context state messages
    state := next
    messages := said
    if Parser.isTerminalCommand command then break
    let kind := command.getKind
    let partsOf (stx : Syntax) : Nat := (stx.getArgs.find? (·.isIdent)).elim 0 (·.getId.components.length)
    if kind == ``Lean.Parser.Command.namespace then spaces := (space ++ command[1].getId, command[1].getId.components.length) :: spaces
    if kind == ``Lean.Parser.Command.section then spaces := (space, command.getArgs.foldl (fun most arg => max most (partsOf arg)) 0) :: spaces
    if kind == ``Lean.Parser.Command.end then
      -- `end A.B` closes one that is called so, or one of each name.
      let mut parts := partsOf command[1]
      repeat
        let (_, own) :: rest := spaces | break
        spaces := rest
        if parts ≤ own then break
        parts := parts - own
    if kind == ``Lean.Parser.Command.open then
      let namespaces := (command[1].getArgs.flatMap (·.getArgs)).filter (·.isIdent) |>.map (·.getId)
      opened := namespaces.toList.map (.simple · []) ++ opened
    -- What stands in a `mutual`, too.
    let own := if kind == ``Lean.Parser.Command.mutual then command[1].getArgs else #[command]
    for command in own do
      if let some (proof, isSeveral) := provedBy command then
        if let some (start, stop) := rangeOf proof then
          found := { found with others := found.others.push { start, stop, now := if isSeveral then ":= by sorry" else "by sorry" } }
      let some (name, body) := defined command | continue
      let declaration := (space ++ name).toString
      -- What says something, and how it is decided, isn't what runs: its value is a proof.
      let head := (textOf source ((rangeOf command[1]).map (·.1) |>.getD 0) ((rangeOf body).map (·.1) |>.getD 0)).trimAscii.toString
      let isRun := file.hasPlaces && !head.endsWith "Prop" && !(command[1].getKind == ``Lean.Parser.Command.instance && (head.splitOn "Decidable").length > 1)
      let before := found.places.size
      let (_, now) := (if isRun then look body else proofs body : Look Unit).run { source, declaration } |>.run found
      found := now
      -- What says that a recursive one ends is about what has changed.
      if found.places.size > before && names name body && !saysThatItEnds body && body.getKind != ``Lean.Parser.Command.whereStructInst then
        if let some (_, stop) := rangeOf body then
          found := { found with others := found.others.push { start := stop, stop, now := "\ndecreasing_by all_goals sorry" } }
  for message in messages.toList.take 2 do IO.println s!"not-parsed\t{file.module}\t{escaped (← message.toString)}"
  -- The names, by the order of the text; those that stay as they are have no number.
  let isBefore (a b : Nat × Nat) := a.1 < b.1 || a.1 == b.1 && a.2 > b.2
  let sorted := found.places.toList.mergeSort (fun a b => !isBefore (b.2.start, b.2.stop) (a.2.start, a.2.stop))
  let left : Std.HashSet String := .ofList file.left
  let mut counts : Std.HashMap (String × String) Nat := {}
  let mut number := first
  let mut pieces : Array Piece := #[]
  let mut lines : Array (Nat × String × String) := #[]
  for (declaration, own) in sorted do
    let which := counts.getD (declaration, own.kind) 0 + 1
    counts := counts.insert (declaration, own.kind) which
    let line := ((textOf source 0 own.start).splitOn "\n").length
    lines := lines.push (number, s!"{declaration}\t{own.kind}\t{which}\t{line}", s!"{escaped (textOf source own.start own.stop)}\t{escaped own.now}")
    if !left.contains s!"{declaration} {own.kind}/{which}" then pieces := pieces.push (.place number own)
    number := number + 1
  -- The outer one first, and of a place and a proof with the same words the place.
  let isPlace : Piece → Bool | .place .. => true | .other .. => false
  let all := (pieces ++ found.others.map Piece.other).toList.mergeSort fun a b =>
    a.start < b.start || a.start == b.start && (a.stop > b.stop || a.stop == b.stop && (isPlace a || !isPlace b))
  let front := "import Mutate.Choose\n"
  let (text, stands) := written source 0 source.utf8ByteSize all
  let whereIs : Std.HashMap Nat (Nat × Nat) :=
    stands.foldl (fun all (own : Stands) => all.insert own.1 (own.2.1 + front.utf8ByteSize, own.2.2 + front.utf8ByteSize)) {}
  for (own, about, words) in lines do
    let (first, last) := whereIs.getD own (0, 0)
    IO.println s!"place\t{own}\t{file.module}\t{about}\t{first}\t{last}\t{words}"
  IO.FS.writeFile file.copy (front ++ text)
  return number

end Mutate

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let lines := (← (← IO.getStdin).readToEnd).splitOn "\n"
  let modules := lines.takeWhile (!·.isEmpty)
  let files ← ((lines.drop (modules.length + 1)).filter (!·.isEmpty)).mapM fun line => match line.splitOn "\t" with
    | [path, copy, module, left, what] => return { path, copy, module, left := (left.splitOn ";").filter (!·.isEmpty), hasPlaces := what == "places" : Mutate.File }
    | _ => throw (.userError s!"`{line}` is no file with its copy")
  let env ← importModules (modules.map ({ module := ·.toName })).toArray {} (loadExts := true)
  let mut next := 1
  for file in files do next ← Mutate.run env file next
  return 0
