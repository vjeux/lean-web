import Shaders.Wgsl.Conversion
import Shaders.Wgsl.Layout
import Shaders.Wgsl.Term
import Shaders.Wgsl.Gen.Functions
import Shaders.Wgsl.Gen.Types

/-!
# Which rule applies

A rule applies to an expression when its conclusion has the form of the expression and its premises hold for some substitution (WGSL §6.1). Here
all substitutions are found, by comparing what the premises ask of the parts of the expression with every type that the parts convert to;
and of several rules that apply, overload resolution (§6.1.3) takes one.
-/

namespace Shaders.Wgsl

/-- What a rule can ask of a part of an expression. -/
structure Fact where
  type : Ty
  /-- Whether it is a const-expression (§8.1.1). -/
  isConst : Bool
deriving DecidableEq, Repr, Inhabited

/-- What an identifier or a literal is. -/
inductive Subject where
  | bool (text : String)
  | literal (kind : LiteralKind) (suffix : Option Char)
  | variable (space : AddressSpace) (store : Ty) (access : AccessMode)
  | declared (kind : ValueKind) (type : Ty)
  | enumerant (of : Enumeration)
  | predeclaredType
  | typeAlias
  | struct
deriving DecidableEq, Repr

/-- The form of an expression, with what is known of its parts. -/
inductive Phrase where
  | itself (is : Subject)
  | paren (inside : Fact)
  | unary (operator : String) (operand : Fact)
  | binary (operator : String) (left right : Fact)
  /-- `e.x`, where `x` can be the name of a member or a swizzle name. -/
  | dot (base : Fact) (name : String)
  | index (base index : Fact)
  /-- `vec3<f32>`, with the types of what is in its template list. -/
  | generated (parameters : List Fact)
deriving Repr

/-- The parts of an expression that have a type, in their order. -/
def Phrase.facts : Phrase → List Fact
  | itself _ => []
  | paren e | unary _ e | dot e _ => [e]
  | binary _ a b | index a b => [a, b]
  | generated all => all

/-- §8.5.1: “The color set of convenience names: r, g, b, a for vector components 0, 1, 2, and 3 respectively. The dimensional set of convenience
names: x, y, z, w for vector components 0, 1, 2, and 3, respectively.” “The convenience letterings must not be mixed.” So “A swizzle name Z
represents the K indices” that its letters have in one of the two sets, and none if there are more than four or if they are mixed. -/
def swizzleIndices (name : String) : Option (List Nat) :=
  let of (letters : List Char) := name.toList.mapM fun c => letters.idxOf? c
  if name.length = 0 ∨ name.length > 4 then none
  else (of ['x', 'y', 'z', 'w']).or (of ['r', 'g', 'b', 'a'])

/-- Compare the form in a conclusion with an expression: which part each name of the rule stands for, and what its other names do. -/
def Form.compare : Form → Phrase → Option (List (String × Nat) × Substitution)
  | .literal text, .itself (.bool own) => if text = own then some ([], []) else none
  | .itself _, .itself (.bool _) => none
  | .itself e, .itself _ => some ([(e, 0)], [])
  | .paren e, .paren _ => some ([(e, 0)], [])
  | .unary op e, .unary own _ => if op = own then some ([(e, 0)], []) else none
  | .binary op a b, .binary own _ _ => if op = own then some ([(a, 0), (b, 1)], []) else none
  | .component e letter, .dot _ name => if name = letter.toString then some ([(e, 0)], []) else none
  | .components e letters, .dot _ name =>
    if name.length = letters.length then some ([(e, 0)], letters.zip (name.toList.map .letter)) else none
  | .swizzle e z, .dot _ name | .member e z, .dot _ name => some ([(e, 0)], [(z, .name name)])
  | .index e i, .index _ _ => some ([(e, 0), (i, 1)], [])
  | .generated _ _ _, .generated _ => some ([], [])
  | _, _ => none

/-- Where a rule is asked whether it applies. -/
structure Asked where
  types : Types
  place : ConversionPlace
  /-- What each part of the expression is. -/
  facts : List Fact
  /-- Which part each name of the rule stands for. -/
  names : List (String × Nat)
  /-- What the expression is when it is an identifier or a literal. -/
  subject : Option Subject

/-- A way in which a rule applies: what its names stand for, and what each part of the expression is converted to. -/
structure Way where
  σ : Substitution
  choices : List (Nat × Fit)

namespace Asked

def fact? (q : Asked) (name : String) : Option (Nat × Fact) := do
  let i ← q.names.lookup name
  return (i, ← q.facts[i]?)

/-- All ways in which a part has a type that a rule asks for. -/
def typed (q : Asked) (w : Way) (part : Nat) (fact : Fact) (asked : Ty) : List Way :=
  match w.σ.apply asked with
  | some t => match conversionRank q.place fact.type t with
    | some rank =>
      let loads := match fact.type with
        | .ref _ _ _ | .swizzle _ _ _ _ => t ≠ fact.type
        | _ => false
      [{ w with choices := (part, ⟨t, rank, loads⟩) :: w.choices }]
    | none => []
  | none => (targets fact.type).filterMap fun t => (w.σ.matchType asked t.type).map fun σ => ⟨σ, (part, t) :: w.choices⟩

/-- The names that have to stand for something before a premise can be asked. -/
def needs : Premise → List String
  | .oneOf name _ | .is name _ | .count name _ | .atLeast name _ | .overrideCount name | .letter name _ | .indices name _ _
  | .spaceIs name _ | .accessIs name _ | .writable name | .runtimeElement name | .withoutAtomicOrBuffer name => [name]
  | .oneOfOthers name other _ | .bothVectors name other | .bothAbstract name other | .validAccess name other
  | .layoutAllowed name other => [name, other]
  | .ifVector _ of _ _ | .ifType _ of _ _ _ => [of]
  | .member name struct _ => [name, struct]
  | .channelType _ format => [format]
  | _ => []

/-- §14.3: whether variables in an address space can have an access mode. “The storage address space supports both read and read_write access
modes. Each other address space supports only one access mode.” -/
def isValidAccess (space : AddressSpace) (mode : AccessMode) : Bool :=
  if space = .storage then mode = .read ∨ mode = .read_write
  else Gen.addressSpaces.any fun row => row.1 = space ∧ row.2.2 = mode

/-- What a premise makes of a substitution whose names it needs stand for something: every one with which it holds. -/
def ask (q : Asked) (w : Way) (premise : Premise) : List Way :=
  let Γ := q.types
  let σ := w.σ
  let when (is : Bool) : List Way := if is then [w] else []
  let let_ (σ : Option Substitution) : List Way := match σ with
    | some σ => [{ w with σ }]
    | none => []
  match premise with
  | .typed names types => names.foldl (init := [w]) fun ways name => ways.flatMap fun w => match q.fact? name with
    | some (i, fact) => types.flatMap (q.typed w i fact)
    | none => []
  -- What stands in a template list is looked at with the type that is made of it.
  | .eachTyped _ _ => [w]
  | .oneOf name types | .oneOfOthers name _ types =>
    let differs : Bool := match premise with
      | .oneOfOthers _ other _ => σ.type? name ≠ σ.type? other
      | _ => true
    match σ.type? name with
    | some t => if differs then types.flatMap fun p => let_ (σ.matchType p t) else []
    -- Nothing else says what the name stands for, so it can be each of them.
    | none => types.flatMap fun p => let_ ((σ.apply p).bind fun t => σ.bind name (.type t))
  | .is name classes => when ((σ.type? name).any fun t => classes.any (·.all (Γ.isIn t)))
  | .count name numbers => match σ.count? (.param name) with
    | some (.is n) => when (numbers.contains n)
    | some (.param _) => []
    | none => numbers.flatMap fun n => let_ (σ.bind name (.count (.is n)))
  | .atLeast name number => match σ.count? (.param name) with
    | some (.is n) => when (number ≤ n)
    | _ => []
  | .overrideCount _ => [w]
  -- What the bits of a component are is no question of types.
  | .halves _ _ => [w]
  | .letter name letters => match σ.lookup name with
    | some (.letter c) => when (letters.contains c)
    | _ => []
  | .constant e => when ((q.fact? e).any (·.2.isConst))
  | .supported feature is => when (Γ.features.supported.contains feature = is)
  | .enabled extension => when (Γ.features.enabled.contains extension)
  | .ifVector name of vector other => match σ.type? of with
    | some (.vec _ _) => let_ ((σ.apply vector).bind fun t => σ.bind name (.type t))
    | some _ => let_ ((σ.apply other).bind fun t => σ.bind name (.type t))
    | none => []
  | .ifType name of is same other => match σ.type? of, σ.apply is with
    | some t, some is => let_ ((σ.apply (if t = is then same else other)).bind fun t => σ.bind name (.type t))
    | _, _ => []
  | .member name struct type => match σ.lookup name, σ.type? struct with
    | some (.name m), some (.struct s) => match (Γ.structure? s).bind fun s => s.members.find? (·.name = m) with
      | some m => let_ (σ.bind type (.type m.type))
      | none => []
    -- The members of the results of `frexp`, `modf` and `atomicCompareExchangeWeak`, which §17.5 and §17.8.5 show as structures.
    | some (.name m), some (.parts of size component) =>
      let same : Ty := match size with
        | some n => .vec n (.is component)
        | none => .scalar component
      let exponent : Scalar := if component = .abstractFloat then .abstractInt else .i32
      let exponents : Ty := match size with
        | some n => .vec n (.is exponent)
        | none => .scalar exponent
      match of, m with
      | .modf, "fract" | .modf, "whole" | .frexp, "fract" => let_ (σ.bind type (.type same))
      | .frexp, "exp" => let_ (σ.bind type (.type exponents))
      | _, _ => []
    | some (.name "old_value"), some (.exchanged of) => let_ (σ.bind type (.type of))
    | some (.name "exchanged"), some (.exchanged _) => let_ (σ.bind type (.type (.scalar .bool)))
    | _, _ => []
  | .indices name count indices => match σ.lookup name with
    | some (.name z) => match swizzleIndices z with
      | some all => let_ ((σ.matchCount count (.is all.length)).bind (·.bind indices (.indices all)))
      | none => []
    | _ => []
  | .literal _ kind suffix => when (q.subject = some (.literal kind suffix))
  | .variable _ space store access => match q.subject with
    | some (.variable own t mode) => let_ (do (← (← σ.bind space (.space own)).bind store (.type t)).bind access (.access mode))
    | _ => []
  | .declared _ kind type => match q.subject with
    | some (.declared own t) => if own = kind then let_ (σ.bind type (.type t)) else []
    | _ => []
  | .enumerant _ enumeration => match q.subject with
    | some (.enumerant of) => let_ (σ.bind enumeration (.type (.enumeration of)))
    | _ => []
  | .predeclaredType _ => when (q.subject = some .predeclaredType)
  | .typeAlias _ => when (q.subject = some .typeAlias)
  | .struct _ => when (q.subject = some .struct)
  | .typeGenerator _ | .anySpace _ | .anyAccess _ | .anyFormat _ | .validType _ | .specificContexts => [w]
  | .spaceIs name spaces => match σ.space? (.param name) with
    | some (.is s) => when (spaces.contains s)
    | _ => []
  | .accessIs name modes => match σ.access? (.param name) with
    | some (.is m) => when (modes.contains m)
    | _ => []
  | .writable name => match σ.space? (.param name) with
    | some (.is s) => when (isValidAccess s .read_write)
    | _ => []
  -- The types of the parameters of a structure's constructor are those of its members (`callStructure`).
  | .structOf _ _ => []
  | .bothVectors name other => match σ.type? name, σ.type? other with
    | some a, some b => when (Γ.isIn a .vector = Γ.isIn b .vector)
    | _, _ => []
  | .bothAbstract name other => match σ.type? name, σ.type? other with
    | some a, some b => when ((Γ.traits a).abstract = (Γ.traits b).abstract)
    | _, _ => []
  | .channelType name format => match σ.format? (.param format) with
    | some (.is f) => match Gen.texelFormats.find? (·.format = f) with
      | some row => let_ (σ.bind name (.type (.scalar row.value.1)))
      | none => []
    | _ => []
  -- §6.2.9: the elements of an array have “a creation-fixed footprint”.
  | .runtimeElement name => when ((σ.type? name).any fun t => (Γ.traits t).creationFixed)
  | .validAccess access space => match σ.space? (.param space), σ.access? (.param access) with
    | some (.is s), some (.is m) => when (isValidAccess s m)
    | _, _ => []
  | .withoutAtomicOrBuffer name => when ((σ.type? name).any fun t => !(Γ.traits t).hasAtomic ∧ !(Γ.traits t).hasBuffer)
  -- This is asked of the results of `bufferView` and `bufferArrayView` alone.
  | .layoutAllowed name space => match σ.type? name, σ.space? (.param space) with
    | some t, some (.is s) => when (Γ.obeysLayout s true ((Γ.traits t).depth + 1) t)
    | _, _ => []

/-- Ask all premises, first those whose names stand for something. `fuel` is their number. -/
def askAll (q : Asked) : (fuel : Nat) → List Premise → Way → List Way
  | 0, _, w => [w]
  | _, [], w => [w]
  | fuel + 1, first :: rest, w =>
    let isReady (p : Premise) : Bool := (needs p).all fun name => (w.σ.lookup name).isSome
    let next := (first :: rest).find? isReady |>.getD first
    (q.ask w next).flatMap (q.askAll fuel ((first :: rest).erase next))

end Asked

/-- A rule that applies to an expression. -/
structure Candidate where
  /-- What the text calls it, or the number of a built-in function in the table. -/
  rule : String
  σ : Substitution
  /-- What each part of the expression is converted to. -/
  choices : List Fit
  result : Ty
deriving Repr

/-- The ways of a rule that say of every part what it is converted to. -/
def Way.candidate (w : Way) (rule : String) (count : Nat) (result : Ty) : Option Candidate := do
  let choices ← (List.range count).mapM fun i => w.choices.lookup i
  return { rule, σ := w.σ, choices, result }

/-- The rules for expressions, from all tables of §8. -/
def expressionRules : List Rule := Gen.rules ++ Gen.mixedRules.map (·.1) ++ Gen.matrixRules

/-- The rules of the tables in §8 that apply to an expression. -/
def candidates (Γ : Types) (phrase : Phrase) : List Candidate :=
  let facts := phrase.facts
  let subject := match phrase with
    | .itself is => some is
    | _ => none
  expressionRules.flatMap fun rule => rule.conclusions.flatMap fun (form, type) => match form.compare phrase with
    | none => []
    | some (names, σ) =>
      let q : Asked := { types := Γ, place := .other, facts, names, subject }
      -- What the parts are is asked first, for it says what most names stand for.
      let (typed, others) := rule.premises.partition fun | .typed _ _ => true | _ => false
      let ways := q.askAll rule.premises.length (typed ++ others) ⟨σ, []⟩
      ways.filterMap fun w => (w.σ.apply type).bind (w.candidate rule.name facts.length)

/-! ## Calls -/

/-- What the built-in function is called that makes a value of a type, and what its template list has (§17.1): “Such a constructor built-in function
has the same spelling as the type, or a type alias for the type.” A structure has one that no table lists. -/
def Ty.constructor? : Ty → Option (String × List TemplateArgument)
  | .scalar .bool => some ("bool", [])
  | .scalar .i32 => some ("i32", [])
  | .scalar .u32 => some ("u32", [])
  | .scalar .f32 => some ("f32", [])
  | .scalar .f16 => some ("f16", [])
  | .vec (.is n) (.is s) => some (s!"vec{n}", [.type (.scalar s)])
  | .mat (.is c) (.is r) (.is s) => some (s!"mat{c}x{r}", [.type (.scalar s)])
  | .array of (some n) => some ("array", [.type of, .count n])
  | _ => none

/-- Compare the template list of a declaration with that of a call, or with none. -/
def matchTemplate (σ : Substitution) : List TemplateParameter → List TemplateArgument → Option Substitution
  | [], [] => some σ
  | .type p :: ps, .type t :: ts => (σ.matchType p t).bind (matchTemplate · ps ts)
  | .count name :: ps, .count n :: ts => (σ.bind name (.count n)).bind (matchTemplate · ps ts)
  | _, _ => none

/-- The types of the parameters for a call with `count` arguments, and what the names of the declaration stand for then. The points of `(e1 : T, ...,
eN : T)` stand for all between the two, which have the same type. -/
def parametersFor (parameters : List FormalParameter) (count : Nat) : Option (List Ty × Substitution) :=
  match parameters with
  | [.one _ type, .more, .one last _] =>
    let isAny := last = "eN"
    let isThis := last = "e" ++ toString count
    if count > 0 ∧ (isAny ∨ isThis) then some (List.replicate count type, if isAny then [("N", .count (.is count))] else []) else none
  | all => do
    let types ← all.mapM fun | .one _ type => some type | .more => none
    if types.length = count then some (types, []) else none

/-- The names that stand for something in a type. -/
def Ty.names : Ty → List String
  | .param name => [name]
  | .vec n s => slot n ++ slot s
  | .mat c r s => slot c ++ slot r ++ slot s
  | .atomic t | .exchanged t => t.names
  | .array t n => t.names ++ (n.map slot).getD []
  | .buffer n | .parts _ n _ => (n.map slot).getD []
  | .ref s t a | .ptr s t a => slot s ++ t.names ++ slot a
  | .swizzle s of n k => slot s ++ slot of ++ slot n ++ slot k
  | .texture is => match is with
    | .sampled _ _ of | .multisampled of => slot of
    | .storage _ _ f a => slot f ++ slot a
    | _ => []
  | _ => []
where
  slot {α : Type} : Slot α → List String
    | .param name => [name]
    | .is _ => []

/-- The names of the types that a premise compares with. -/
def Premise.others : Premise → List String
  | .oneOf _ types | .oneOfOthers _ _ types => types.flatMap Ty.names
  | .ifVector name _ a b => name :: a.names ++ b.names
  | .ifType name _ a b c => name :: a.names ++ b.names ++ c.names
  | .channelType name _ => [name]
  | _ => []

/-- The premises that are about some names of a declaration, and about those that these premises bring in. In the tables of §17 several
declarations share their premises, and one does not use the names of another. `fuel` is their number: each time but the last one there is a premise more. -/
def relevant (names : List String) (premises : List Premise) (fuel : Nat) : List Premise :=
  let own := premises.filter fun p => (Asked.needs p).all names.contains
  let more := (own.flatMap Premise.others).filter (!names.contains ·)
  match fuel with
  | 0 => own
  | fuel + 1 => if more.isEmpty then own else relevant (names ++ more) premises fuel

/-- The attributes of a declaration of an atomic function are not in its text, which says of all of them (§17.8): “The address space AS of the
atomic_ptr parameter in all atomic built-in functions must be either storage or workgroup. Unless otherwise specified, T must be either u32 or
i32.” And of the two for 64 bits: “These functions all require the atomic_vec2u_min_max language feature.” -/
def atomicFunctions : List Function := Gen.atomicFunctions.map fun f =>
  { f with premises := [.spaceIs "AS" [.storage, .workgroup], .oneOf "T" [.scalar .u32, .scalar .i32]] }

/-- All built-in functions. -/
def builtinFunctions : List Function := Gen.functions ++ atomicFunctions

/-- The declarations of built-in functions (§17) that a call fits, by the name that is called and its template list. -/
def functionCandidates (Γ : Types) (name : String) (template : List TemplateArgument) (facts : List Fact) : List (Candidate × Signature) :=
  builtinFunctions.flatMap fun f => f.signatures.flatMap fun s =>
    if s.name ≠ name then [] else
    match parametersFor s.parameters facts.length with
    | none => []
    | some (types, σ) => match matchTemplate σ s.template template with
      | none => []
      | some σ =>
        let names := (List.range facts.length).map fun i => (toString i, i)
        let q : Asked := { types := Γ, place := .argument, facts, names, subject := none }
        let own := types.flatMap Ty.names ++ (s.returns.map Ty.names).getD [] ++ s.template.flatMap fun | .type t => t.names | .count n => [n]
        let premises := (types.zipIdx.map fun (type, i) => Premise.typed [toString i] [type]) ++ relevant own f.premises f.premises.length
        (q.askAll premises.length premises ⟨σ, []⟩).filterMap fun w => do
          let returns ← match s.returns with
            | none => some none
            | some t => (w.σ.apply t).map some
          return (← w.candidate name facts.length (returns.getD .allTypes), s)

/-- A call whose parameters have these types: of a function of the module, or of the constructor of a structure (§17.1.2.15). §11.2: “The function call
must supply the same number of argument values as there are formal parameters in the called function. Each argument value must evaluate to
the same type as the corresponding formal parameter, by position.” -/
def fitsParameters (parameters : List Ty) (facts : List Fact) : Option (List Fit) :=
  if parameters.length ≠ facts.length then none
  else (parameters.zip facts).mapM fun (t, fact) => (conversionRank .argument fact.type t).map fun rank =>
    { type := t, rank, loads := match fact.type with
      | .ref _ _ _ | .swizzle _ _ _ _ => t ≠ fact.type
      | _ => false }

/-! ## Overload resolution (§6.1.3) -/

/-- “For each expression position i in P, C1.R(i) ≤ C2.R(i).” “There is at least one expression position i where C1.R(i) < C2.R(i).”

Reading: reading a value from memory has the rank 0 too, and the Load Rule (§6.5.8) is only for where “The only potentially matching type rules
require r to have a value of type T”. So at the same rank, a rule that takes a reference as it is comes before one that reads from it. -/
def Candidate.isPreferred (a b : Candidate) : Bool :=
  let cost (t : Fit) := 2 * t.rank + if t.loads then 1 else 0
  let pairs := (a.choices.map cost).zip (b.choices.map cost)
  pairs.all (fun (x, y) => x ≤ y) ∧ pairs.any fun (x, y) => x < y

/-- Why no rule is chosen. -/
inductive Unresolved where
  /-- §6.1: “No type rules apply to the expression. This results in a type error.” -/
  | noRule
  /-- §6.1: “If overload resolution fails, a type error results.” -/
  | ambiguous
deriving DecidableEq, Repr

/-- “If there is a single candidate C which is preferred over all the others, then overload resolution succeeds, yielding the candidate type rule
C. Otherwise, overload resolution fails.” -/
def resolve (Γ : Types) (facts : List Fact) (all : List Candidate) : Except Unresolved Candidate :=
  -- The text has some rules twice, and the same one is no other candidate.
  let all := all.foldr (init := []) fun c rest =>
    if rest.any fun d => d.choices = c.choices ∧ d.result = c.result then rest else c :: rest
  match all with
  | [] => .error .noRule
  | [one] => .ok one
  | all =>
    -- “Eliminate any candidate where one of its subexpressions resolves to an abstract type after feasible automatic conversions, but another of the
    -- candidate’s subexpressions is not a const-expression.”
    let isAbstract (t : Fit) : Bool := (Γ.traits t.type).abstract
    let all := all.filter fun c => !(c.choices.any isAbstract ∧ (c.choices.zip facts).any fun (t, f) => !isAbstract t ∧ !f.isConst)
    match all.filter fun c => all.all fun d => c.isPreferred d ∨ (c.choices = d.choices ∧ c.result = d.result) with
    | [one] => .ok one
    | _ => match all with
      | [] => .error .noRule
      | [one] => .ok one
      | _ => .error .ambiguous

end Shaders.Wgsl
