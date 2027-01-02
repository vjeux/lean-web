import IsoC.Translate.Declarations

/-!
# Statements

C23 6.8. Each block is a scope, and its objects begin to exist when it is entered (C23 6.8.1p3). Labels become numbers, and a jump knows by these where it goes.
-/

namespace IsoC

open Grammar (Rule)

namespace Translate

/-- A block around what is read (C23 6.8.1p3/2), with the objects that are declared in it. At its end the pragmas are as they were in front of it (C23 7.6.2p2/5, 7.3.4p2/5, 7.6.2p2/4, 7.6.3p2/4, 7.12.3p2/4). -/
def inBlock (own : Translate (List Statement)) : Translate Statement := do
  let before ← body
  let pragmas := (← get).pragmas
  let number := before.nextBlock
  modifyBody fun body => { body with nextBlock := number + 1, blocks := [] :: body.blocks }
  let statements ← inScope .block own
  let objects := ((← body).blocks.head?.getD []).reverse
  modifyBody fun body => { body with blocks := body.blocks.tail, modified := before.modified }
  modify fun state => { state with pragmas }
  match objects, statements with
  | [], [one] => return one
  | _, _ => return .block number objects statements

/-! ## Labels -/

/-- The number of a label by its name, which a jump can have before the label stands there (C23 6.2.1p3/2). -/
def labelNumber (name : String) : Translate Nat := do
  match (← body).names[name]? with
  | some number => return number
  | none =>
    checkName name false
    let number := (← body).nextLabel
    modifyBody fun body => { body with names := body.names.insert name number, nextLabel := number + 1 }
    return number

/-- A number for a label. -/
def newLabel : Translate Nat := do
  let number := (← body).nextLabel
  modifyBody fun body => { body with nextLabel := number + 1 }
  return number

/-- C23 6.8.2, 6.8.5.3. The number of the label (C23 6.8.2p2/1, 6.8.2p4/1, 6.8.2p4/2, 6.8.5.3p3/1 to 6.8.5.3p3/3, 6.8.5.3p4/2). -/
def labelOf (parts : Parts) (tree : Tree Rule) : Translate Nat := do
  visit tree
  let isIn := (← body).modified
  let mark (number : Nat) : Translate Nat := do
    modifyBody fun body => { body with labels := (number, { modified := isIn }) :: body.labels }
    return number
  let innermost : Translate Switch := do
    match (← body).switches with
    | own :: _ =>
      -- C23 6.8.5.3p2
      if own.modified ≠ isIn then refuse "6.8.5.3" 2
      return own
    | [] => refuse "6.8.2" 2
  let change (new : Switch) : Translate Unit := modifyBody fun body => { body with switches := new :: body.switches.tail }
  match tree with
  | .node .label 0 [attributes, name, _] =>
    checkAttributes .label (← attributesOf attributes)
    let number ← labelNumber (← textOf name)
    -- C23 6.8.2p3
    if (← body).labels.any (·.1 = number) then refuse "6.8.2" 3
    mark number
  | .node .label 1 [attributes, _, value, _] =>
    checkAttributes .label (← attributesOf attributes)
    let own ← innermost
    let n ← integerValue (← parts.expression value) "6.8.5.3" 3
    -- It is converted to what the type of that expression is (C23 6.8.5.3p5/2).
    let n ← exactly (convertInteger (← profile).integers own.type n)
    if own.cases.any (·.1 = n) then refuse "6.8.5.3" 3
    let number ← newLabel
    change { own with cases := own.cases ++ [(n, number)] }
    mark number
  | .node .label _ [attributes, _, _] =>
    checkAttributes .label (← attributesOf attributes)
    let own ← innermost
    if own.default.isSome then refuse "6.8.5.3" 3
    let number ← newLabel
    change { own with default := some number }
    mark number
  | _ => unsupported "6.8.2" 1

/-! ## Statements -/

/-- Whether this is a declaration with the attribute `fallthrough`, and whether that is a `case` or a `default` label (C23 6.7.13.6p1). -/
def isFallthrough (tree : Tree Rule) : Translate Bool := do
  match tree with
  | .node .blockItem 0 [.node .declaration 3 [.node _ _ [attributes, _]]] => return (← attributesOf attributes).any fun own => own.prefix_.isNone && own.name = "fallthrough"
  | _ => return false

/-- Whether an item of a block is a label `case` or `default` (C23 6.8.2p1). -/
def isCase : Tree Rule → Bool
  | .node .blockItem _ [inner] => isCase inner
  | .node .label way _ => way ≠ 0
  | _ => false

/-- The items of a block one after the other (C23 6.8.3). -/
def itemsOf (parts : Parts) (items : List (Tree Rule)) : Translate (List Statement) := do
  let mut all : List Statement := []
  for (item, at_) in items.zipIdx do
    visit item
    if ← isFallthrough item then
      -- C23 6.7.13.6p1/3, 6.7.13.6p1/4
      if (← body).switches.isEmpty then refuse "6.7.13.6" 1
      if let some next := items[at_ + 1]? then if !isCase next then refuse "6.7.13.6" 1
    match item with
    | .node .blockItem 0 [declaration] => all := all ++ (← parts.declaration declaration)
    | .node .blockItem 1 [statement] => all := all ++ [← parts.statement statement]
    -- A label alone is as one in front of a null statement (C23 6.8.3p2/3).
    | .node .blockItem _ [label] => all := all ++ [.label (← labelOf parts label) .empty]
    | _ => unsupported "6.8.3" 1
  return all

/-- The items of a block (C23 6.8.3p1). -/
def itemsIn : Tree Rule → List (Tree Rule)
  | .node .compoundStatement _ [_, list, _] => itemsIn list
  | .node .blockItemList 0 [one] => [one]
  | .node .blockItemList _ [list, one] => itemsIn list ++ [one]
  | _ => []

/-- The body of a loop or a `switch`, in which the two kinds of jumps can stand that leave it. -/
def inLoop {α : Type} (isLoop : Bool) (own : Translate α) : Translate α := do
  let before ← body
  modifyBody fun body => { body with loops := body.loops + (if isLoop then 1 else 0), breakable := body.breakable + 1 }
  let result ← own
  modifyBody fun body => { body with loops := before.loops, breakable := before.breakable }
  return result

/-- A controlling expression as an expression of its own (C23 6.8.5.2p1, 6.8.6.1p2). -/
def controlling (parts : Parts) (tree : Tree Rule) (clause : String) (paragraph : Nat) : Translate (Expr × Bool) := do
  let own ← condition (← parts.expression tree) clause paragraph
  return (own.expr, own.known.isConstant && own.known.value.isSome)

/-- C23 6.8, 6.8.1p2/3, 6.8.3p2/2, 6.8.4p2/1, 6.8.5.2p3, 6.8.5.3p5/1, 6.8.6.4p1/2 to 6.8.6.4p1/6, 6.8.6.4p2/1, 6.8.7.5p1/1, 6.8.7.5p1/2, 6.8.5.3p1, 6.8.7.3p1, 6.8.7.4p1 -/
def statementOf (parts : Parts) (tree : Tree Rule) : Translate Statement := do
  visit tree
  match tree with
  | .node .labeledStatement _ [label, statement] =>
    let number ← labelOf parts label
    return .label number (← parts.statement statement)
  | .node .expressionStatement 0 [.missing, _] => return .empty
  | .node .expressionStatement 0 [own, _] => return .expression (← discarded (← parts.expression own))
  | .node .expressionStatement _ [attributes, own, _] =>
    checkAttributes .other (← attributesOf attributes)
    return .expression (← discarded (← parts.expression own))
  | .node .unlabeledStatement _ [attributes, own] =>
    checkAttributes .other (← attributesOf attributes)
    parts.statement own
  | .node .compoundStatement .. =>
    let outer := (← get).pragmas
    let inner ← inBlock do
      applyPragmas (tree.range.1 + 1) false
      let statements ← itemsOf parts (itemsIn tree)
      -- C23 7.6.2p2/9
      return if outer.accesses && !(← get).pragmas.accesses then .unobserved :: statements else statements
    return inner
  -- A statement in another one is a block also without braces (C23 6.8.1p3/1).
  | .node .secondaryBlock _ [own] => inBlock do return [← parts.statement own]
  | .node .selectionStatement 2 [_, _, value, _, inner] => inBlock do
    let own ← valueOf (← parts.expression value)
    if !own.type.isInteger then refuse "6.8.5.3" 1
    let own ← promoted own
    let .integer type := own.type | unsupported "6.8.5.3" 5
    modifyBody fun body => { body with switches := { type, modified := body.modified } :: body.switches }
    let inner ← inLoop false (parts.statement inner)
    let made := (← body).switches.head?.getD default
    modifyBody fun body => { body with switches := body.switches.tail }
    return [.switch own.expr made.cases made.default inner]
  | .node .selectionStatement way (_ :: _ :: test :: _ :: first :: rest) => inBlock do
    let (test, _) ← controlling parts test "6.8.5.2" 1
    let first ← parts.statement first
    let second ← match way, rest with
      | 1, [_, second] => parts.statement second
      | _, _ => pure .empty
    return [.if_ test first second]
  | .node .iterationStatement 0 [_, _, test, _, inner] => inBlock do
    let (test, isConstant) ← controlling parts test "6.8.6.1" 2
    return [.loop false (some test) none (← inLoop true (parts.statement inner)) (!isConstant)]
  | .node .iterationStatement 1 [_, inner, _, _, test, _, _] => inBlock do
    let inner ← inLoop true (parts.statement inner)
    let (test, isConstant) ← controlling parts test "6.8.6.1" 2
    return [.loop true (some test) none inner (!isConstant)]
  | .node .iterationStatement way children => inBlock do
    let (front, test, step, inner) ← match way, children with
      | 2, [_, _, first, _, test, _, step, _, inner] =>
        let front ← match first with
          | .missing => pure []
          | first => pure [Statement.expression (← discarded (← parts.expression first))]
        pure (front, test, step, inner)
      | _, [_, _, first, test, _, step, _, inner] => pure (← parts.declaration first, test, step, inner)
      | _, _ => unsupported "6.8.6.1" 1
    -- What is left out is a constant other than 0 (C23 6.8.6.4p2/2).
    let (test, isConstant) ← match test with
      | .missing => pure (none, true)
      | test =>
        let (test, isConstant) ← controlling parts test "6.8.6.1" 2
        pure (some test, isConstant)
    let step ← match step with
      | .missing => pure none
      | step => pure (some (← discarded (← parts.expression step)))
    return front ++ [.loop false test step (← inLoop true (parts.statement inner)) (!isConstant)]
  | .node .jumpStatement 0 [_, name, _] =>
    let number ← labelNumber (← textOf name)
    modifyBody fun body => { body with jumps := (number, { modified := body.modified }) :: body.jumps }
    return .goto number
  | .node .jumpStatement 1 _ => if (← body).loops = 0 then refuse "6.8.7.3" 1 else return .continue_
  | .node .jumpStatement 2 _ => if (← body).breakable = 0 then refuse "6.8.7.4" 1 else return .break_
  | .node .jumpStatement _ [_, value, _] =>
    let result := (← body).result
    match value with
    | .missing => if result.isVoid then return .return_ none else refuse "6.8.7.5" 1
    | value =>
      if result.isVoid then refuse "6.8.7.5" 1
      -- C23 6.8.7.5p3/2
      return .return_ (some (← assigned result (← valueOf (← parts.expression value)) "6.5.17.2" 1 (isReturn := true)).expr)
  | .node _ _ [inner] => parts.statement inner
  | _ => unsupported "6.8.1" 1

/-- Whether each jump of a function has its label, and doesn't go into the scope of a name with a variably modified type (C23 6.8.7.2p1/1). -/
def checkJumps : Translate Unit := do
  let own ← body
  for (number, mark) in own.jumps do
    match own.labels.lookup number with
    | none => refuse "6.8.7.2" 1
    | some label => if !label.modified.all mark.modified.contains then refuse "6.8.7.2" 1

/-! ## Functions -/

/-- C23 6.9.2, 6.7.1p6/4, 6.8.3p2/1, 6.9.2p7, 6.9.2p8/1, 6.9.2p2 -/
def functionDefinition (parts : Parts) (tree : Tree Rule) : Translate Unit := do
  let .node .functionDefinition _ [attributes, list, declarator, .node .functionBody _ [compound]] := tree | unsupported "6.9.2" 1
  visit tree
  let attributes ← attributesOf attributes
  let own ← parts.specifiers list false
  -- C23 6.9.2p4, 6.7.6p2
  if own.storage.any (fun word => word ≠ "extern" && word ≠ "static") || 1 < own.storage.length then refuse "6.9.2" 4
  if own.alignment.isSome then refuse "6.7.6" 2
  let some type := own.type | refuse "6.7.3.1" 2
  -- The parameters and the statements are one block (C23 6.9.2p10/1).
  let outer := (← get).scopes
  let pragmas := (← get).pragmas
  modify fun state => { state with scopes := { kind := .block } :: state.scopes, body := some { result := .void, number := 0 } }
  let made ← parts.declarator .definition type declarator
  let some name := made.name | unsupported "6.9.2" 2
  let .function result .. := made.type | refuse "6.9.2" 2
  let some parameters := made.parameters | refuse "6.9.2" 2
  checkAttributes .function (attributes ++ made.attributes)
  -- C23 6.9.2p3
  if !result.isVoid && !(← isComplete result) then refuse "6.9.2" 3
  let inner := (← get).scopes.head?
  modify fun state => { state with scopes := outer }
  let linkage ← if own.storage.contains "static" then pure Linkage.internal else externLinkage name
  -- C23 6.4.3.1p8, 7.1.3p1/7
  if linkage = .external && (Headers.functionNamed (← profile) name).isSome then undefined "6.4.3.1" 8
  let isNoReturn := (attributes ++ made.attributes).any fun own => own.prefix_.isNone && (own.name = "noreturn" || own.name = "_Noreturn")
  let number ← declareFunction name made.type linkage own isNoReturn
  let outer := (← get).scopes
  -- C23 6.9.1p3/1, 6.9.1p5/2
  if (((← get).functions[number]?).bind (·.body)).isSome then (if linkage = .internal then refuse "6.9.1" 3 else undefined "6.9.1" 5)
  -- C23 6.7.5p4
  if name = "main" && (← profile).translation.isHosted && (own.isInline || own.isNoReturn) then refuse "6.7.5" 4
  let sizes ← takeSizes
  modify fun state => { state with scopes := inner.toList ++ outer, body := state.body.map ({ · with result, number, blocks := [[]] }) }
  let count := (← body).objects.size
  applyPragmas (compound.range.1 + 1) false
  let accesses := (← get).pragmas.accesses
  let statements ← itemsOf parts (itemsIn compound)
  checkJumps
  let body ← body
  let atLeast := parameters.zipIdx.filterMap fun (own, at_) => own.atLeast.map fun (count, element) => Statement.atLeast at_ element count
  let unit := (← read).unit
  modify fun state => { state with
    functions := state.functions.modify number fun function => { function with
      parameters := List.range count, objects := body.objects, lengths := body.lengths, sizes := lengthsOf sizes, unit, isStateful := body.isStateful, accesses := accesses
      body := some (.block body.nextBlock ((body.blocks.head?.getD []).reverse) (atLeast ++ statements)) }
    scopes := outer, body := none, pragmas, inlineBreaks := if body.hasStatic || body.refersToInternal then number :: state.inlineBreaks else state.inlineBreaks }


end Translate

end IsoC
