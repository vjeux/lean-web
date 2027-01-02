import IsoC.Directives
import IsoC.Link
import IsoC.Translate.Contexts
import IsoC.Translate.Generic
import IsoC.Translate.Statements

/-!
# A translation unit

C23 5.2.1.1 and 6.9. Here is what ties the parts of the translation together, and what can only be said at the end of a translation unit: what is left of its tentative definitions, and whether everything is defined that is used.
-/

namespace IsoC

open Grammar (Rule)

namespace Translate

/-- How each part is translated, when others stand in one another at most so deep. -/
def parts (generic : String → List Typed → Translate Typed) : Nat → Parts
  | 0 =>
    { expression := fun _ => unsupported "5.3.5.2" 1
      typeName := fun _ => unsupported "5.3.5.2" 1
      specifiers := fun _ _ => unsupported "5.3.5.2" 1
      declarator := fun _ _ _ => unsupported "5.3.5.2" 1
      initializer := fun _ _ => unsupported "5.3.5.2" 1
      declaration := fun _ => unsupported "5.3.5.2" 1
      statement := fun _ => unsupported "5.3.5.2" 1
      generic }
  | depth + 1 =>
    let inner := parts generic depth
    { expression := expressionOf inner
      typeName := typeNameOf inner
      specifiers := specifiersOf inner
      declarator := declaratorOf inner (depth + 1)
      initializer := initializerOf inner
      declaration := declarationOf inner
      statement := statementOf inner
      generic }

/-- The external declarations of a translation unit (C23 6.9.1p1). -/
def externalDeclarations : Tree Rule → List (Tree Rule)
  | .node .translationUnit 0 [one] => [one]
  | .node .translationUnit _ [list, one] => externalDeclarations list ++ [one]
  | _ => []

/-- What a tentative definition has become at the end, if there was no other one (C23 6.9.3p2/2 to 6.9.3p2/4): an object that is all zero, and one element long where its length was never said. -/
def completeTentative : Translate Unit := do
  for (own, number) in (← get).objects.zipIdx do
    if own.isTentative && !own.isDefined then
      let type := match own.type with
        | .array element .unknown => .array element (.known 1)
        | type => type
      if !(← isComplete type) then refuse "6.7.11" 4
      modify fun state => { state with objects := state.objects.modify number ({ · with type, isDefined := true, isTentative := false }) }

/-- The rules for functions with `inline` and external linkage (C23 6.7.5p3, 6.7.5p7), and for names with internal linkage that are used (C23 6.9.1p3). -/
def checkUses : Translate Unit := do
  let state ← get
  for (own, number) in state.functions.zipIdx do
    let isInlineDefinition := own.isInline && own.linkage = .external && !state.external.contains number
    if own.isInline && own.linkage = .external then
      -- C23 6.7.5p7/2
      if own.body.isNone then undefined "6.7.5" 7
      if isInlineDefinition && state.inlineBreaks.contains number then refuse "6.7.5" 3
    if own.linkage = .internal && own.body.isNone && state.usedFunctions.contains number then refuse "6.9.1" 3
    -- One that isn't an inline definition is an external one.
    modify fun state => { state with functions := state.functions.modify number ({ · with isInline := isInlineDefinition, isUsed := state.usedFunctions.contains number }) }
  for (own, number) in state.objects.zipIdx do
    if own.linkage = .internal && !own.isDefined && state.usedObjects.contains number then refuse "6.9.1" 3

/-- The declarations of an object agree in the alignment that they ask for: where its definition asks for none, no other one does, and otherwise each asks for the same or for none (C23 6.7.6p8/1, 6.7.6p8/2). -/
def checkAlignments : Translate Unit := do
  let all := (← get).alignments
  for (_, number) in (← get).objects.zipIdx do
    let own := all.filter (·.1 = number)
    if own.any (·.2.1.isSome) then
      let definitions := own.filter (·.2.2)
      if !definitions.isEmpty then
        match definitions.findSome? (·.2.1) with
        | none => undefined "6.7.6" 8
        | some wanted => if own.any fun (_, other, _) => other.any (· ≠ wanted) then undefined "6.7.6" 8

/-- C23 6.9.1. Each external declaration is as good as read before the next one begins. -/
def unitOf (parts : Parts) (tree : Tree Rule) : Translate Unit := do
  for own in externalDeclarations tree do
    applyPragmas own.range.1 true
    match own with
    | .node .externalDeclaration 0 [definition] => functionDefinition parts definition
    | .node .externalDeclaration _ [declaration] =>
      let _ ← parts.declaration declaration
    | _ => unsupported "6.9.1" 1
  checkPragmas
  completeTentative
  checkAlignments
  checkUses

end Translate

/-- Where something was that stopped a translation (C23 3.13p1/2). -/
structure Mistake where
  why : Stop
  file : String
  line : Nat
deriving Repr, Inhabited

instance : ToString Mistake where
  toString own := s!"{own.file}:{own.line}: {own.why}"

/-- Whether nothing can be read at this place because a name in front of it, behind `auto`, stands for a type already: its type would be inferred in the block, which has no meaning and breaks no rule of syntax (C23 6.7.9p3/7). -/
def isInferredAgain (lexemes : Array Lexeme) (at_ : Nat) : Bool :=
  let others := ["auto", "static", "register", "thread_local", "constexpr", "const", "volatile"]
  let specifiers := (lexemes.extract 0 (at_ - 1)).toList.reverse.takeWhile fun own => own.category = .keyword && others.contains own.text
  lexemes[at_]?.any (·.text = "=") && lexemes[at_ - 1]?.any (·.category = .identifier) && specifiers.any (·.text = "auto")

/-- Phase 7 for the tokens that are left behind the preprocessor: a program of one translation unit, or the first rule that is broken. A program that no production can have breaks a rule of syntax, which is that of the rule that asked for
something else at the last place that could be reached (C23 5.2.1.3p1/1, 5.2.1.2p1/20). -/
def translateTokens (profile : Profile) (unit : Nat) (tokens : List Token) (choices : Choices := {}) : Except Mistake (Program × Choices) := do
  let at_ (why : Stop) (token : Option Lexeme) : Mistake := ⟨why, (token.map (·.file)).getD "", (token.map (·.line)).getD 0⟩
  let lexemes ← match lexemesOf profile tokens with
    | .ok lexemes => pure lexemes.toArray
    | .error why => throw ⟨why, "", 0⟩
  let (tree, _) ← match (phrases lexemes).parse .translationUnit {} with
    | .ok own => pure own
    | .error mistake =>
      if isInferredAgain lexemes mistake.place then throw (at_ (.undefined ⟨"6.7.9", 3⟩) lexemes[mistake.place]?)
      let place := (mistake.rule.map (·.place)).getD ⟨"6.9.1", 1⟩
      throw (at_ (.refused place) (lexemes[mistake.place]? <|> lexemes.back?))
  let (result, state) := ((Translate.unitOf (Translate.parts Translate.generic deepest) tree).run { profile, tokens := lexemes, unit }).run.run { scopes := [Translate.firstScope (Translate.genericNames profile)], choices }
  match result with
  | .ok () => return ({ tags := state.tags, objects := state.objects, functions := checkedJumps state.functions, hasProperties := state.hasProperties }, state.choices)
  | .error why => throw (at_ why lexemes[state.here]?)

/-- The program that several translation units are, each as its tokens with the answers that are left for it (C23 5.2.1.1), and whether anybody has asked for one. -/
def translateUnits (profile : Profile) (units : List (List Token × Choices)) : Except Mistake (Program × Bool) := do
  let all ← units.zipIdx.mapM fun ((tokens, choices), unit) => translateTokens profile unit tokens choices
  match Program.link profile (all.map (·.1)) with
  | .ok program => return (program, all.any fun (_, choices) => choices.count ≠ 0)
  | .error why => throw ⟨why, "", 0⟩

end IsoC
