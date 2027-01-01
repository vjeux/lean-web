import Shaders.Wgsl.Check.Rejection
import Std.Data.HashMap

/-!
# What a name stands for

The scopes of a module (WGSL §5), the objects that are there before it begins, and the types that names and template lists denote (§6, §8.18).
-/

namespace Shaders.Wgsl

/-- What a call of a user-defined function needs to know. -/
structure Header where
  parameters : List Ty
  returns : Option Ty
  isEntryPoint : Bool
  mustUse : Bool
deriving Repr, Inhabited

/-- “A declaration associates an identifier with one of the following kinds of objects: a type; a type-generator; a value; a variable; a function; a
formal parameter; an enumerant”. -/
inductive Object where
  | type (is : Ty)
  | generator
  | enumerant (is : Enumerant)
  /-- What a const-declaration declares, with its value, which it does not have where it is not evaluated, and which constant that is, if the declaration is one of a function. -/
  | constant (type : Ty) (value : Option Value) (origin : Option Origin := none)
  | override (type : Ty)
  | variable (is : VariableId) (space : AddressSpace) (store : Ty) (access : AccessMode)
  /-- What a let-declaration declares, or a formal parameter. -/
  | value (number : Nat) (type : Ty)
  | function (is : Header)
  | builtin
  /-- Something of an extension that the module does not enable. -/
  | needs (extension : EnableExtension)
deriving Repr, Inhabited

/-- Where an expression or a statement is. -/
structure Env where
  types : Types := {}
  globals : Std.HashMap String Object := {}
  /-- The declarations of the scopes of a function around this place, those of the innermost one first. -/
  locals : List (List (String × Object)) := []
  isInFunction : Bool := false
  /-- §8.1.1: whether an expression that stands here will be evaluated. -/
  isEvaluated : Bool := true
  /-- Whether nothing but a const-expression can stand here. -/
  isConst : Bool := false
  /-- For a profile that sees constants behind names: the integers that are known of each `let` around this place, by its number, with those inside of vectors that it is made of and without them. -/
  lets : List (Nat × (Bool → List (Option Int))) := []
  /-- What the filters around this place make of diagnostics, the innermost one first. -/
  filters : List (TriggeringRule × Severity) := Gen.triggeringRules
deriving Inhabited

/-! ## How types are written -/

/-- The name and the template list of a type. A name of a rule in the place of a number, a type or an enumerant is `.type (.param name)`. -/
def Ty.spelling : Ty → Option (String × List TemplateArgument)
  | .scalar .bool => some ("bool", [])
  | .scalar .i32 => some ("i32", [])
  | .scalar .u32 => some ("u32", [])
  | .scalar .f32 => some ("f32", [])
  | .scalar .f16 => some ("f16", [])
  | .vec (.is n) of => some (s!"vec{n}", [scalar of])
  | .mat (.is c) (.is r) of => some (s!"mat{c}x{r}", [scalar of])
  | .atomic of => some ("atomic", [.type of])
  | .array of none => some ("array", [.type of])
  | .array of (some n) => some ("array", [.type of, count n])
  | .struct name => some (name, [])
  | .buffer none => some ("buffer", [])
  | .buffer (some n) => some ("buffer", [count n])
  | .ptr space store access => some ("ptr", [enumerant .space space, .type store, enumerant .access access])
  | .sampler => some ("sampler", [])
  | .comparisonSampler => some ("sampler_comparison", [])
  | .texture (.sampled d arrayed of) => some ("texture_" ++ dimension d arrayed, [scalar of])
  | .texture (.multisampled of) => some ("texture_multisampled_2d", [scalar of])
  | .texture .depthMultisampled => some ("texture_depth_multisampled_2d", [])
  | .texture .external => some ("texture_external", [])
  | .texture (.storage d arrayed format access) =>
    some ("texture_storage_" ++ dimension d arrayed, [enumerant .format format, enumerant .access access])
  | .texture (.depth d arrayed) => some ("texture_depth_" ++ dimension d arrayed, [])
  | _ => none
where
  scalar : Slot Scalar → TemplateArgument
    | .is s => .type (.scalar s)
    | .param name => .type (.param name)
  count : Slot Nat → TemplateArgument
    | .is n => .count (.is n)
    | .param name => .type (.param name)
  enumerant {α : Type} (make : α → Enumerant) : Slot α → TemplateArgument
    | .is a => .enumerant (make a)
    | .param name => .type (.param name)
  dimension (d : Dimension) (arrayed : Bool) : String :=
    (match d with | .d1 => "1d" | .d2 => "2d" | .d3 => "3d" | .cube => "cube") ++ if arrayed then "_array" else ""

/-- All forms of types that a module can write, with what has to hold of their names: the tables of §6. A number of components stands there once
for each number that it can be. -/
def writtenTypes : List (Ty × List Premise) :=
  let own : List (Ty × List Premise) := [Scalar.bool, .i32, .u32, .f32, .f16].map fun s => (.scalar s, [])
  let views : List (Ty × List Premise) := Gen.viewTypes.filterMap fun (premises, t) => match t with
    | .ptr .. => some (t, premises)
    | _ => none
  -- “The texture is parameterized by a sampled type and must be f32, i32, or u32.”
  let textures : List (Ty × List Premise) := Gen.textureTypes.map fun (t, _, _) => (t, match t with
    | .texture (.sampled ..) | .texture (.multisampled ..) => [Premise.oneOf "T" [.scalar .f32, .scalar .i32, .scalar .u32]]
    | _ => [])
  (own ++ Gen.typeForms ++ views ++ textures).flatMap fun (t, premises) =>
    let numbers := premises.filterMap fun | .count name numbers => some (name, numbers) | _ => none
    let all : List Substitution := numbers.foldl (init := [[]]) fun all (name, numbers) =>
      all.flatMap fun σ => numbers.map fun n => (name, .count (.is n)) :: σ
    all.map fun σ => (instantiate σ t, premises)
where
  /-- Numbers in the place of their names. -/
  instantiate (σ : Substitution) (t : Ty) : Ty :=
    let count (n : Slot Nat) : Slot Nat := (σ.count? n).getD n
    match t with
    | .vec n of => .vec (count n) of
    | .mat c r of => .mat (count c) (count r) of
    | t => t

/-- Compare a template list as it is written with that of a form. -/
def matchWritten (σ : Substitution) : (form own : List TemplateArgument) → Option Substitution
  | [], [] => some σ
  | .type (.param name) :: form, a :: own =>
    let bound : Bound := match a with
      | .type t => .type t
      | .count n => .count n
      | .enumerant (.access a) => .access a
      | .enumerant (.space s) => .space s
      | .enumerant (.format f) => .format f
    (σ.bind name bound).bind (matchWritten · form own)
  | .type t :: form, .type own :: rest => (σ.matchType t own).bind (matchWritten · form rest)
  | _, _ => none

/-- The type that a name and a template list denote, if they denote one. §6.5.3: “A pointer type is spelled with parameterization by: address space, store
type, and sometimes by access mode”. -/
def typeOf (Γ : Types) (name : String) (template : List TemplateArgument) : Option Ty :=
  let template := match name, template with
    -- “For the storage address space, the access mode is optional, and defaults to read.”
    | "ptr", [.enumerant (.space s), t] => match Gen.addressSpaces.find? (·.1 = s) with
      | some (_, _, mode) => [.enumerant (.space s), t, .enumerant (.access mode)]
      | none => template
    | _, _ => template
  writtenTypes.findSome? fun (t, premises) => match t.spelling with
    | some (own, form) => if own ≠ name then none else do
      let σ ← matchWritten [] form template
      let q : Asked := { types := Γ, place := .other, facts := [], names := [], subject := none }
      let premises := premises.filter fun | .count .. => false | _ => true
      let w ← (q.askAll premises.length premises ⟨σ, []⟩).head?
      w.σ.apply t
    | none => none

/-! ## What is declared before a module begins -/

/-- The enumerants, with the feature that one needs (§6.4.1). Reading (`docs/spec-issues/wgsl-slips.md`): the table there has no `immediate`, and §14.3 says: “WGSL
predeclares an enumerant for each address space, except for the handle address space.” -/
def enumerants : List (Enumerant × Option LanguageExtension) :=
  Gen.enumerants.map (·.2) ++ [(.space .immediate, some .immediate_address_space)]

/-- “We say such objects are predeclared.” -/
def predeclared (Γ : Types) (name : String) : Option Object :=
  let hasF16 := Γ.features.enabled.contains .f16
  match Gen.aliases.lookup name with
  | some (t, isF16) => if isF16 ∧ !hasF16 then some (.needs .f16) else some (.type t)
  | none =>
    if name = "f16" ∧ !hasF16 then some (.needs .f16)
    -- §6.3: “These types require the buffer_view language feature.”
    else if name = "buffer" ∧ !Γ.features.supported.contains .buffer_view then none
    else match typeOf Γ name [] with
      | some t => some (.type t)
      | none =>
        if Gen.typeGenerators.contains name then some .generator
        else match enumerants.find? fun (e, _) => e.name = name with
          | some (e, feature) => if feature.all Γ.features.supported.contains then some (.enumerant e) else none
          | none => if builtinFunctions.any fun f => f.signatures.any (·.name = name) then some .builtin else none

/-- “If the token is in scope for at least one non-module-scope declaration, then the token denotes the object associated with the nearest of those
declarations. Otherwise, if there is a module-scope declaration with that name, then the token denotes that declared object. Otherwise, if
there is a predeclared object with that name, then the token denotes that object.” -/
def Env.resolve (env : Env) (name : String) : Option Object :=
  (env.locals.findSome? fun scope => scope.lookup name).or (env.globals[name]?.or (predeclared env.types name))

end Shaders.Wgsl
