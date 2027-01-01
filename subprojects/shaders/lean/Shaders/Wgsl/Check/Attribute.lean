import Shaders.Wgsl.Check.Expression

/-!
# Attributes

WGSL §12: “An attribute modifies an object.” Where each attribute can be is said by what is around it; what its parameters have to be is said by its
table.
-/

namespace Shaders.Wgsl

/-! ## Filters for diagnostics (§2.3.3) -/

/-- The severity and the rule of a filter. The rule is none that this knows if there is none here. -/
def filterOf (place : Place) (names : List Name) : Check (Severity × List String × Option TriggeringRule) := do
  match names with
  | severity :: rule =>
    let some s := Severity.all.find? (·.name = severity.text) | reject severity.place .diagnosticFilter
    let rule := rule.map (·.text)
    match rule with
    | [one] =>
      let known := TriggeringRule.all.find? (·.name = one)
      -- “Using an unrecognized triggering rule consisting of a single diagnostic name-token should trigger a warning from the user agent.”
      if known.isNone then modify fun notes => { notes with unknownRules := (place, one) :: notes.unknownRules }
      return (s, rule, known)
    | _ => return (s, rule, none)
  | [] => reject place .diagnosticFilter

/-- The filters of some attributes, where nothing but filters can be. -/
def withFilters (env : Env) (all : List Attribute) : Check Env := do
  let mut filters : List (TriggeringRule × Severity) := []
  let mut names : List (List String) := []
  for a in all do
    match a.name with
    | none => reject a.place (.unknownAttribute ((a.names.head?.map (·.text)).getD ""))
    | some .diagnostic =>
      let (severity, name, rule) ← filterOf a.place a.names
      -- “More than one diagnostic attribute may be specified on a syntactic form, but they must specify different triggering rules.”
      if names.contains name then reject a.place .diagnosticFilter
      names := name :: names
      if let some rule := rule then filters := (rule, severity) :: filters
    | some name => reject a.place (.attributePlace name)
  return { env with filters := filters ++ env.filters }

/-! ## The parameters of an attribute -/

/-- What the attributes of something say. -/
structure Attributes where
  align : Option Nat := none
  size : Option Nat := none
  group : Option Nat := none
  binding : Option Nat := none
  id : Option Nat := none
  io : IoAttributes := {}
  mustUse : Bool := false
  stage : Option Stage := none
  workgroupSize : List Typed := []
  subgroupSize : Option Typed := none
  /-- The filters for diagnostics. -/
  filters : List Attribute := []

/-- An integer that is known: “Must be a const-expression that resolves to an i32 or u32.” -/
def checkNumber (env : Env) (a : Attribute) (name : AttributeName) (e : Expr) : Check Nat := do
  let wrong := Rejection.attributeParameter name
  let e ← checkExpr env e
  if e.kind ≠ .constant then reject e.place wrong
  let e ← match e.type with
    | .scalar .u32 => pure e
    | _ => e.as env (.scalar .i32) wrong
  let some (.scalar _ (.int n _ _)) := e.value | reject e.place wrong
  let isAllowed : AttributeParameter → Bool
    | .positive => 0 < n
    | .nonNegative => 0 ≤ n
    | .powerOfTwo => 0 < n ∧ 2 ^ n.toNat.log2 = n
    | .oneOf values => n ∈ values.map Int.ofNat
    | _ => true
  let _ := a
  refuseFor e.place e.value (!((Gen.attributes.lookup name).getD []).all isAllowed) wrong
  return n.toNat

/-- A dimension of the grid, or a size: “must be a const-expression or an override-expression that resolves to an i32 or u32.” -/
def checkEarlyNumber (env : Env) (name : AttributeName) (e : Expr) : Check Typed := do
  let wrong := Rejection.attributeParameter name
  let e ← checkExpr env e
  if e.kind = .runtime then reject e.place wrong
  match e.type with
  | .scalar .i32 | .scalar .u32 | .scalar .abstractInt => pure ()
  | _ => reject e.place wrong
  -- “A shader-creation error results if any specified parameter is a const-expression that evaluates to a non-positive value.” “If the value is not a
  -- power of two, then: It is a shader-creation error if the expression is a const-expression.”
  let isTooLarge (n : Int) : Bool := name = .workgroup_size && env.types.features.profile.largestWorkgroup.any fun most => (most : Int) < n
  match e.value with
  | some (.scalar _ (.int n _ _)) => refuseFor e.place e.value (n ≤ 0 ∨ name = .subgroup_size ∧ 2 ^ n.toNat.log2 ≠ n ∨ isTooLarge n) wrong
  | _ => pure ()
  return e

/-- “All parameters must be the same type, either i32 or u32.” -/
def sameIntegerType (env : Env) (name : AttributeName) (all : List Typed) : Check (List Typed) := do
  let concrete := (all.filter fun e => e.type ≠ .scalar .abstractInt).map (·.type)
  let t := concrete.head?.getD (.scalar .i32)
  all.mapM fun e => e.as env t (.attributeParameter name)

/-- The names in the parentheses of an attribute. -/
def nameOf {α : Type} (a : Attribute) (name : AttributeName) (all : List α) (nameOf : α → String) (i : Nat) : Check (Option α) := do
  match a.names[i]? with
  | none => return none
  | some n => match all.find? (nameOf · = n.text) with
    | some is => return some is
    | none => reject n.place (.attributeParameter name)

/-- One attribute more. -/
def checkAttribute (env : Env) (all : Attributes) (a : Attribute) (name : AttributeName) : Check Attributes := do
  let number : Check Nat := match a.arguments with
    | [e] => checkNumber env a name e
    | _ => reject a.place (.attributeParameter name)
  let needs (extension : EnableExtension) : Check Unit :=
    if env.types.features.enabled.contains extension then pure () else reject a.place (.extensionNotEnabled extension)
  match name with
  | .align => return { all with align := some (← number) }
  | .size => return { all with size := some (← number) }
  | .group => return { all with group := some (← number) }
  | .binding => return { all with binding := some (← number) }
  | .id => return { all with id := some (← number) }
  | .location => return { all with io := { all.io with location := some (← number) } }
  -- “The attribute blend_src is valid to use in the WGSL module. Otherwise, using blend_src will result in a shader-creation error.”
  | .blend_src => do needs .dual_source_blending; return { all with io := { all.io with blendSource := some (← number) } }
  | .builtin =>
    let some value ← nameOf a name BuiltinValue.all BuiltinValue.name 0 | reject a.place (.attributeParameter name)
    -- An extension that a built-in value needs is needed in every stage.
    for row in Gen.builtinValues do
      if row.value = value then
        for e in row.extensions do
          match e with
          | .enable is => needs is
          | .language is => if !env.types.features.supported.contains is then reject a.place (.attributeParameter name)
    let depth ← nameOf a name DepthMode.all DepthMode.name 1
    if depth.isSome ∧ (value ≠ .frag_depth ∨ !env.types.features.supported.contains .fragment_depth) then reject a.place (.attributeParameter name)
    return { all with io := { all.io with builtin := some value, depth } }
  | .interpolate =>
    let some type ← nameOf a name InterpolationType.all InterpolationType.name 0 | reject a.place (.attributeParameter name)
    let sampling ← nameOf a name InterpolationSampling.all InterpolationSampling.name 1
    let isAllowed := match type, sampling with
      | _, none => true
      | .flat, some s => s = .first ∨ s = .either
      | _, some s => s = .center ∨ s = .centroid ∨ s = .sample
    if !isAllowed then reject a.place .interpolation
    return { all with io := { all.io with interpolation := some (type, sampling) } }
  | .invariant => return { all with io := { all.io with invariant := true } }
  | .must_use => return { all with mustUse := true }
  | .vertex | .fragment | .compute =>
    -- “at most one may be present on a given function”
    if all.stage.isSome then reject a.place (.functionAttribute name)
    return { all with stage := some (match name with | .vertex => .vertex | .fragment => .fragment | _ => .compute) }
  | .workgroup_size =>
    let sizes ← a.arguments.mapM (checkEarlyNumber env name)
    return { all with workgroupSize := ← sameIntegerType env name sizes }
  | .subgroup_size =>
    needs .subgroup_size_control
    let sizes ← a.arguments.mapM (checkEarlyNumber env name)
    return { all with subgroupSize := (← sameIntegerType env name sizes).head? }
  | .diagnostic => return { all with filters := a :: all.filters }
  | .const => reject a.place (.functionAttribute name)

/-- The attributes of something that can have these. “Unless explicitly permitted in an attribute’s description, an attribute must not be specified more than
once per object or type.” -/
def checkAttributes (env : Env) (allowed : List AttributeName) (attributes : List Attribute) : Check Attributes := do
  let mut all : Attributes := {}
  let mut seen : List AttributeName := []
  for a in attributes do
    match a.name with
    | none => reject a.place (.unknownAttribute ((a.names.head?.map (·.text)).getD ""))
    | some name =>
      if !allowed.contains name then reject a.place (.attributePlace name)
      if name ≠ .diagnostic ∧ seen.contains name then reject a.place (.attributeTwice name)
      seen := name :: seen
      all ← checkAttribute env all a name
  -- What some attributes ask of the others beside them.
  let io := all.io
  let place := (attributes.head?.map (·.place)).getD 0
  -- “Must only be applied to a declaration that has a location attribute applied.”
  if io.interpolation.isSome ∧ io.location.isNone then reject place (.attributePlace .interpolate)
  -- “Must only be applied to a member of a structure type with a location attribute.”
  if io.blendSource.isSome ∧ io.location.isNone then reject place (.attributePlace .blend_src)
  -- “Must only be applied to the position built-in value.”
  if io.invariant ∧ io.builtin ≠ some .position then reject place (.attributePlace .invariant)
  if io.builtin.isSome ∧ io.location.isSome then reject place (.attributePlace .location)
  return all

/-- The attributes of the interface of a shader (§13.3.1). -/
def ioAttributes : List AttributeName := [.builtin, .location, .interpolate, .invariant]

end Shaders.Wgsl
