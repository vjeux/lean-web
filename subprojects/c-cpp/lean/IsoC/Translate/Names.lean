import IsoC.Constants
import IsoC.Environment
import IsoC.Headers.Reserved
import IsoC.Syntax

/-!
# What is known while a program is translated

Names with their scopes and their linkage (C23 6.2.1 to 6.2.4), the types that are declared, and the function whose body is read. A name that isn't there, or that is there twice, breaks a rule of the text, and the translation stops with its
paragraph.
-/

namespace IsoC

open Grammar (Rule)

/-- What an ordinary identifier denotes (C23 6.2.1p1, 6.2.3p1/8). -/
inductive Entity where
  /-- An object, and its value where it is declared with `constexpr` (C23 6.7.2p16/2, 6.2.1p1/3). -/
  | object (own : ObjectId) (constant : Option Value)
  /-- C23 6.2.1p1/4 -/
  | function (number : Nat)
  /-- C23 6.2.1p1/6 -/
  | typedef
  /-- C23 6.2.1p1/11 -/
  | enumerator (value : Int)
  /-- Something of the library whose meaning depends on the types of its operands, so that no function has it. -/
  | generic (name : String)
deriving Repr, Inhabited

structure Declared where
  entity : Entity
  type : Ty
  linkage : Linkage := .none
  isRegister : Bool := false
  /-- Whether the declaration is over, so that the name can be used (C23 6.2.1p7/3). -/
  isComplete : Bool := true
deriving Repr, Inhabited

/-- What the tag of a structure, a union or an enumeration denotes (C23 6.2.3p1/4, 6.2.1p1/5). -/
inductive Tag where
  | record (number : Nat)
  | enumeration (number : Nat)
deriving DecidableEq, Repr, Inhabited

/-- C23 6.2.1p2/3. Labels have the scope of their function, and are apart (C23 6.2.1p3). -/
inductive ScopeKind where
  | file
  | block
  /-- C23 6.2.1p4/4 -/
  | prototype
deriving DecidableEq, Repr, Inhabited

/-- A scope (C23 6.2.1p4), with its names and its tags, which have a name space of their own (C23 6.2.3p1). -/
structure Scope where
  kind : ScopeKind
  names : Std.HashMap String Declared := {}
  tags : Std.HashMap String Tag := {}
deriving Inhabited

/-- A label, or a place from which one jumps to it. -/
structure Mark where
  /-- The identifiers with a variably modified type whose scope it is in, by their numbers, the last one first (C23 6.8.7.2p1/2). -/
  modified : List Nat
deriving DecidableEq, Repr, Inhabited

/-- A `switch` whose body is being read (C23 6.8.5.3). -/
structure Switch where
  /-- The promoted type of its controlling expression. -/
  type : IntegerType
  modified : List Nat
  cases : List (Int × Nat) := []
  default : Option Nat := none
deriving Repr, Inhabited

/-- The function whose body is being read. -/
structure Body where
  result : Ty
  number : Nat
  objects : Array AutomaticObject := #[]
  lengths : Nat := 0
  /-- The numbers of the labels by their names; where they are, and the jumps to them. -/
  names : Std.HashMap String Nat := {}
  /-- C23 6.2.1p1/7, 6.2.1p3/1, 6.2.3p1/3 -/
  labels : List (Nat × Mark) := []
  jumps : List (Nat × Mark) := []
  nextLabel : Nat := 0
  nextBlock : Nat := 0
  /-- The objects of each block that is open, the innermost one first. -/
  blocks : List (List Nat) := [[]]
  modified : List Nat := []
  nextModified : Nat := 0
  switches : List Switch := []
  /-- How many loops are open, and how many loops and `switch` statements. -/
  loops : Nat := 0
  breakable : Nat := 0
  /-- Whether it has what an inline definition must not have (C23 6.7.5p3). -/
  hasStatic : Bool := false
  /-- Whether it defines an object that keeps something from one call to the next (C23 6.7.13.8.1p5). -/
  isStateful : Bool := false
  refersToInternal : Bool := false
deriving Inhabited

/-- All that has been translated, and what is known at a place. -/
structure Translation where
  tags : Tags := {}
  objects : Array StaticObject := #[]
  functions : Array Function := #[]
  /-- The identifiers with linkage, whether they can be seen or not (C23 6.2.2p2). -/
  linked : Std.HashMap String Declared := {}
  scopes : List Scope := [{ kind := .file }]
  body : Option Body := none
  /-- Lengths of arrays that have been read, and aren't evaluated yet, the last one first. -/
  sizes : List (Nat × Expr) := []
  /-- The token that is being looked at. -/
  here : Nat := 0
  pragmas : Pragmas := {}
  /-- The tokens whose pragmas hold. -/
  applied : List Nat := []
  /-- How many operands around this place aren't evaluated. -/
  unevaluated : Nat := 0
  /-- What an expression that is evaluated uses (C23 6.9.1p3, 6.9.1p5). -/
  usedObjects : Std.HashSet Nat := {}
  usedFunctions : Std.HashSet Nat := {}
  /-- The functions that have what an inline definition must not have (C23 6.7.5p3). -/
  inlineBreaks : List Nat := []
  /-- What the declarations of objects with linkage ask for: the object, the alignment, and whether it is a definition (C23 6.7.6p8). -/
  alignments : List (Nat × Option Nat × Bool) := []
  /-- Whether any function type has a property. -/
  hasProperties : Bool := false
  /-- The answers to what the text leaves unspecified there. -/
  choices : Choices := {}
  /-- The names with fewer characters, where an implementation looks at so many of them only (C23 6.4.3.1p13/2), and what they stand for. -/
  cut : Std.HashMap (Bool × String) String := {}
  /-- The functions that some declaration says to be no inline definition (C23 6.7.5p7/3). -/
  external : Std.HashSet Nat := {}
  /-- The first thing without a meaning behind which translation goes on, and where it stands. -/
  noted : Option (Nat × Stop) := none
  /-- What has two declarations with types that aren't compatible, the last one first, and where the second one stands. -/
  mismatched : List (Nat × Entity) := []
  /-- The headers that the program has included so far. -/
  headers : List String := []
deriving Inhabited

structure Context where
  profile : Profile
  tokens : Array Lexeme
  /-- The number of this translation unit. -/
  unit : Nat := 0

/-- Translation stops with the first rule that is broken. What was known then is still there, and with it the place. -/
abbrev Translate := ReaderT Context (ExceptT Stop (StateM Translation))

/-- Something that a translation leaves unspecified gets its answer from outside, as in a run. -/
instance : Asks Translate where
  ask clause paragraph answers := do
    if answers ≤ 1 then return 0
    let choices := (← get).choices
    modify fun state => { state with choices := { choices with count := choices.count + 1, asked := if choices.isKept then ⟨⟨clause, paragraph⟩, answers⟩ :: choices.asked else choices.asked } }
    return choices.answer choices.count % answers

/-- What comes of something that can only stop. -/
def exactly {α : Type} (own : Except Stop α) : Translate α :=
  match own with
  | .ok value => pure value
  | .error why => throw why

namespace Translate

/-- The profile, and the structures, unions and enumerations so far. -/
def profile : Translate Profile := return (← read).profile
def tags : Translate Tags := return (← get).tags

/-- A token by its number, and its text. -/
def tokenAt (at_ : Nat) : Translate Lexeme := return ((← read).tokens[at_]?).getD default
def textAt (at_ : Nat) : Translate String := return (← tokenAt at_).text

/-- The text of something that is one token. -/
def textOf (tree : Tree Rule) : Translate String :=
  match tree with
  | .part at_ _ => textAt at_
  | tree => textAt tree.range.1

/-- Remembers where a part of the program stands. -/
def visit (tree : Tree Rule) : Translate Unit := do
  let (start, _) := tree.range
  modify fun state => { state with here := start }

/-- Something has no meaning here, and what follows can be read all the same. It is said at the end, when nothing breaks a rule of syntax or a constraint: that would have to be said whatever else there is (C23 5.2.1.3p1/1). Where nobody can know
what something without a meaning declares or which type it has, translation stops there, for no rule behind it could be held to anything. -/
def note (clause : String) (paragraph : Nat) : Translate Unit :=
  modify fun state => { state with noted := state.noted <|> some (state.here, .undefined ⟨clause, paragraph⟩) }

/-! ## Scopes -/

/-- What an identifier denotes here: the entity of the innermost scope that has the name (C23 6.2.1p4/7, 6.2.1p5). One whose declaration is not over hides the outer ones, and can't be used (C23 6.2.1p7/3, 6.2.1p1/10, 6.2.1p2/1, 6.2.1p2/2).
-/
def lookup (name : String) : Translate (Option Declared) := do
  return (← get).scopes.findSome? (·.names[name]?)

/-- What a tag stands for in the innermost scope that has it (C23 6.2.1p4). -/
def lookupTag (name : String) : Translate (Option Tag) := do
  return (← get).scopes.findSome? (·.tags[name]?)

/-- The same of the innermost scope alone. -/
def lookupHere (name : String) : Translate (Option Declared) := do
  return (← get).scopes.head?.bind (·.names[name]?)

/-- The same of the innermost scope alone. -/
def lookupTagHere (name : String) : Translate (Option Tag) := do
  return (← get).scopes.head?.bind (·.tags[name]?)

/-- Whether this place is in a header of ours, which can have names that no program has. -/
def isOurs : Translate Bool := return (← tokenAt (← get).here).file.startsWith "<"

/-- C23 6.4.3.1p8: a program declares no name that is reserved for any use, and at file scope none that begins with an underscore (C23 6.4.3.1p7/3). -/
def checkName (name : String) (isFile : Bool) : Translate Unit := do
  -- The translator has declared it (C23 6.4.3.2p1/1).
  if name = "__func__" then note "6.4.3.2" 1
  -- C23 7.5p2/6
  if name = "errno" && !(← isOurs) then note "7.5" 2
  if name.startsWith "_" && (isReservedForAll name || isFile) && (keyword? name).isNone then
    if !(← profile).translation.allowsReserved && !(← isOurs) then note "6.4.3.1" 8

/-- A program has no function and no object of its own with external linkage by the name of a macro that is no function (C23 7.12.1p20/8, 7.13.1p4/2, 7.16.2.1p1/3, 7.17.1p7/2, 7.18.1p5/2); for `assert` only using one is undefined (C23 7.2.1p2/2). -/
def checkMacroOnly (name : String) : Translate Unit := do
  if name ≠ "assert" && !(← isOurs) then
    if let some place := Headers.macroOnly name then note place.clause place.paragraph

/-- The characters of a name that count. In a name with external linkage one that isn't basic counts as many as its universal character name has (C23 5.3.5.2p1/8, 6.4.3.1p13/1, 6.4.3.1p2/5, 6.4.3.1p2/6). -/
def significantIn (name : String) (isExternal : Bool) (count : Nat) : String :=
  let weight (c : Char) : Nat := if !isExternal || c.toNat < 128 then 1 else if c.toNat < 0x10000 then 6 else 10
  let (kept, _) := name.toList.foldl (fun (kept, used) c => if used + weight c ≤ count then (c :: kept, used + weight c) else (kept, count)) (([] : List Char), 0)
  String.ofList kept.reverse

/-- Two names that differ only behind the characters that count are undefined (C23 6.4.3.1p14/2). -/
def checkLength (name : String) (isExternal : Bool) : Translate Unit := do
  let (external, other) := (← profile).characters.significant
  for (isExternal, count) in [(true, if isExternal then external else none), (false, other)] do
    if let some count := count then
      let key := (isExternal, significantIn name isExternal count)
      match (← get).cut[key]? with
      | some before => if before ≠ name then note "6.4.3.1" 14
      | none => modify fun state => { state with cut := state.cut.insert key name }

/-- Behind a header all of its names are reserved with file scope, those too that a freestanding implementation doesn't declare there (C23 7.1.3p1/8, 4p8/2). A function of the library can be declared all the same (C23 6.4.3.1p8, 7.1.4p2). -/
def checkBehind (name : String) (own : Declared) : Translate Unit := do
  let isOfLibrary := own.linkage = .external && (match own.entity with | .function _ => true | _ => false)
  if !isOfLibrary && (← lookupHere name).isNone && !(← isOurs) then
    if let some known := Headers.functionNamed (← profile) name then
      if (← get).headers.contains known.header then note "6.4.3.1" 8

/-- C23 6.2.1p4/1, 6.2.2p2/3 -/
def bind (name : String) (own : Declared) : Translate Unit := do
  let isFile := ((← get).scopes.head?).any (·.kind = .file)
  checkName name isFile
  if isFile then checkBehind name own
  checkLength name (own.linkage = .external)
  modify fun state => match state.scopes with
    | scope :: rest => { state with scopes := { scope with names := scope.names.insert name own } :: rest }
    | [] => state

/-- C23 6.2.1p7/1 -/
def bindTag (name : String) (own : Tag) : Translate Unit := do
  checkName name (((← get).scopes.head?).any (·.kind = .file))
  modify fun state => match state.scopes with
    | scope :: rest => { state with scopes := { scope with tags := scope.tags.insert name own } :: rest }
    | [] => state

/-- A scope around something (C23 6.2.1p4/5, 6.2.1p4/6). -/
def inScope {α : Type} (kind : ScopeKind) (own : Translate α) : Translate α := do
  modify fun state => { state with scopes := { kind } :: state.scopes }
  let result ← own
  modify fun state => { state with scopes := state.scopes.tail }
  return result

/-- Which kind of scope the innermost one is. -/
def scopeKind : Translate ScopeKind := return ((← get).scopes.head?.map (·.kind)).getD .file

/-- Whether this is outside of every block and every list of parameters (C23 6.2.1p4/2). -/
def isFileScope : Translate Bool := return (← scopeKind) = .file

/-- Something that isn't evaluated, as the operand of `sizeof` (C23 6.5.4.5p2/4, 6.9.1p3/3 to 6.9.1p3/7). -/
def unevaluated {α : Type} (own : Translate α) : Translate α := do
  modify fun state => { state with unevaluated := state.unevaluated + 1 }
  let result ← own
  modify fun state => { state with unevaluated := state.unevaluated - 1 }
  return result

/-! ## The function that is read -/

def body : Translate Body := do
  match (← get).body with
  | some own => return own
  | none => unsupported "6.8.1" 2

/-- What is known of the body of this function becomes something else. -/
def modifyBody (change : Body → Body) : Translate Unit :=
  modify fun state => { state with body := state.body.map change }

/-- A new object of the innermost block. -/
def newAutomatic (own : AutomaticObject) : Translate Nat := do
  let number := (← body).objects.size
  modifyBody fun body =>
    { body with
      objects := body.objects.push own
      blocks := match body.blocks with
        | first :: rest => (number :: first) :: rest
        | [] => [[number]] }
  return number

/-- A new object with static or thread storage duration (C23 6.2.4p3, 6.2.4p4). -/
def newStatic (own : StaticObject) : Translate Nat := do
  let number := (← get).objects.size
  modify fun state => { state with objects := state.objects.push own }
  return number

/-- A new length of an array, whose value an expression has (C23 6.7.7.3p5). -/
def newLength (size : Expr) : Translate Length := do
  let number := (← body).lengths
  modifyBody fun body => { body with lengths := body.lengths + 1 }
  modify fun state => { state with sizes := (number, size) :: state.sizes }
  return .computed number

/-- The lengths that were read and aren't evaluated yet, in the order of the text. -/
def takeSizes : Translate (List (Nat × Expr)) := do
  let sizes := (← get).sizes
  modify fun state => { state with sizes := [] }
  return sizes.reverse

/-- An expression that evaluates some lengths, all of them in any order (C23 6.8.1p4/2). -/
def lengthsOf (sizes : List (Nat × Expr)) : Option Expr :=
  if sizes.isEmpty then none else some (.node (.lengths (sizes.map (·.1))) (sizes.map (·.2)))

mutual

/-- The lengths that an expression computes, by their numbers. -/
def lengthsIn : Expr → List Nat
  | .node (.lengths numbers) operands => numbers ++ lengthsInAll operands
  | .node _ operands => lengthsInAll operands
  | .branch condition a b => lengthsIn condition ++ lengthsIn a ++ lengthsIn b
  | .comma a b => lengthsIn a ++ lengthsIn b
  | .after _ rest => lengthsIn rest
  | _ => []

/-- The same for some expressions. -/
def lengthsInAll : List Expr → List Nat
  | [] => []
  | first :: rest => lengthsIn first ++ lengthsInAll rest

end

/-- An expression in front of which some lengths are evaluated. -/
def behindSizes (sizes : List (Nat × Expr)) (own : Expr) : Expr :=
  match lengthsOf sizes with
  | some lengths => .comma lengths own
  | none => own

/-! ## Types -/

/-- A new structure or union. -/
def newRecord (own : RecordType) : Translate Nat := do
  let number := (← get).tags.records.size
  modify fun state => { state with tags := { state.tags with records := state.tags.records.push own } }
  return number

/-- A new enumeration. -/
def newEnumeration (own : EnumerationType) : Translate Nat := do
  let number := (← get).tags.enumerations.size
  modify fun state => { state with tags := { state.tags with enumerations := state.tags.enumerations.push own } }
  return number

/-- Whether a type is complete here, and whether two are compatible (C23 6.2.5p1, 6.2.7p1). -/
def isComplete (type : Ty) : Translate Bool := return (← tags).isComplete type
def compatible (a b : Ty) : Translate Bool := return (← tags).compatible a b

/-- The size and the alignment of a complete type without variable lengths (C23 6.2.5p28/2). -/
def extent (type : Ty) : Translate Extent := do
  match extent? (← profile) (← tags) type with
  | some own =>
    -- C23 6.2.5p28/1
    if (← profile).integers.greatestOf (← profile).integers.sizes < own.size then note "6.2.5" 28
    return own
  | none => unsupported "6.5.4.5" 2

end Translate

end IsoC
