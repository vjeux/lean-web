import Shaders.Wgsl.Check.Scope
import Shaders.Wgsl.Pure

/-!
# The types of expressions

WGSL §6.1: “Type checking a successfully parsed WGSL module is the process of mapping each expression to its static type, and verifying that type
requirements of each statement are satisfied.” The rules are the text's, by its tables; here an expression and what its parts are is given to
them, and what the chosen rule asks for is done: reading from memory, and conversions. A const-expression is evaluated at once (§8.1.1).
-/

namespace Shaders.Wgsl

open Raster.Real

/-- An expression with what is known of it. -/
structure Typed where
  place : Place
  term : Term
  type : Ty
  kind : ExpressionKind
  /-- Its value, if it is a const-expression that is evaluated. -/
  value : Option Value
  /-- Which constant it is, which only a profile asks for that hides some. -/
  origin : Origin := .whole 0
deriving Repr

/-- §8.1: “An expression is a const-expression if all its identifiers resolve to” constant things, “An expression is an override-expression if” they
are at most overrides, and “A runtime expression is an expression that is neither a const-expression nor an override-expression.” -/
def ExpressionKind.join : ExpressionKind → ExpressionKind → ExpressionKind
  | .runtime, _ | _, .runtime => .runtime
  | .override, _ | _, .override => .override
  | .constant, .constant => .constant

def Typed.fact (e : Typed) : Fact := ⟨e.type, e.kind = .constant⟩

/-- The number of a new constant. -/
def newNumber : Check Nat := modifyGet fun notes => (notes.origins + 1, { notes with origins := notes.origins + 1 })

/-- A part of a constant, or a new one. -/
def Typed.partOrigin (e : Typed) (i : Nat) : Check Origin := do match e.origin.part? i with
  | some part => return part
  | none => return .new (← newNumber) []

/-- An operand. If it is a hidden constant, what is made of it is no const-expression, and nobody works out its value. -/
def Typed.operand (env : Env) (e : Typed) : Check Typed := do
  if env.types.features.profile.hidesConstants ∧ e.kind = .constant ∧ (← get).hidden.contains e.origin.key then return { e with kind := .runtime, value := none }
  return e

/-- The same constant as another one, or one that is made of these parts. -/
def Typed.madeOf (env : Env) (e : Typed) (parts : Check (List Origin)) : Check Typed := do
  if !env.types.features.profile.hidesConstants ∨ e.kind ≠ .constant then return e
  return { e with origin := .made (← newNumber) (← parts) }

/-- The context in which a const-expression is evaluated. -/
def early (env : Env) : Context := { isEarly := true, profile := env.types.features.profile }

/-- Whether one of the components can be any number of its type: an infinite one is among them, which is an error before a shader runs (§15.7.2). -/
def hasNoBounds (v : Value) : Bool := v.scalars.any fun | (_, .float _ none _) => true | _ => false

/-- Note that a module is taken where another implementation can refuse it, for the text allows other numbers there. -/
def noteChoice (place : Place) : Check Unit := modify fun notes => { notes with unsure := place :: notes.unsure }

/-- An integer that something is decided by, a size, an index, a selector or a parameter of an attribute, and what is refused for it. Where the text allows others in its place, each of them can decide otherwise. -/
def refuseFor (place : Place) (v : Option Value) (isRefused : Bool) (why : Rejection) : Check Unit := do
  let isChoice := v.any (!·.isSure)
  if isRefused then throw { place, why, isChoice }
  if isChoice then noteChoice place

/-- An expression whose value is worked out of some others, if it is a const-expression that is evaluated. -/
def known (env : Env) (place : Place) (term : Term) (type : Ty) (kind : ExpressionKind) (value : Evaluated Value) (operands : List (Option Value) := []) : Check Typed := do
  if kind = .constant ∧ env.isEvaluated then
    let v ← value.orReject place (isChoice := operands.any fun v => v.any (!·.isSure))
    if hasNoBounds v then noteChoice place
    return { place, term := .constant type v, type, kind, value := some v, origin := .new (← newNumber) [] }
  else return { place, term, type, kind, value := none }

/-- Do what a rule needs of an expression: read it from memory, and convert it. -/
def Typed.to (env : Env) (e : Typed) (t : Fit) : Check Typed := do
  let e ← if t.loads then
      -- “Inside a function, a reference is automatically dereferenced (read from) to satisfy type rules”.
      if !env.isInFunction then reject e.place .noRule else
      match e.type with
      | .ref _ store _ => pure { e with term := .load e.term store, type := store, kind := .runtime, value := none }
      | .swizzle _ s _ kept => let t := Ty.vec kept s; pure { e with term := .load e.term t, type := t, kind := .runtime, value := none }
      | _ => pure e
    else pure e
  if e.type = t.type then return e
  let e ← e.operand env
  match e.value with
    | some v => known env e.place (.convert e.term t.type) t.type e.kind (v.convert true t.type) [v]
    | none => return { e with term := .convert e.term t.type, type := t.type }

/-- An expression in the concretization of its type (§6.1.2). -/
def Typed.concrete (env : Env) (e : Typed) : Check Typed := do
  -- docs/disagreements.md, `wgsl/types-of-great-integers`.
  let fits (v : Value) (t : Fit) : Bool := match v.convert true t.type with | .ok _ => true | .error _ => false
  let other := if env.types.features.profile.fitsIntegers then e.value.bind fun v => ((concreteTargets env.types e.type).mergeSort fun a b => a.rank ≤ b.rank).find? (fits v) else none
  match other.or ((concretization env.types e.type).bind fun t => (targets e.type).find? (·.type = t)) with
  | some target => e.to env target
  | none => reject e.place .noRule

/-- The same for one without a type, if the profile gives it one where the other operand is no const-expression. -/
def Typed.fitted (env : Env) (e other : Typed) : Check Typed :=
  if env.types.features.profile.fitsIntegers ∧ (env.types.traits e.type).abstract ∧ other.kind ≠ .constant then e.concrete env else pure e

/-- A number without a type as an `f32`, or as an `i32` for the exponent of `ldexp`, for a function that takes none without one (`Profile.floatsOnly`). -/
def Typed.asFloat (env : Env) (e : Typed) (isExponent : Bool) : Check Typed :=
  let s : Scalar := if isExponent then .i32 else .f32
  let type : Option Ty := match e.type with
    | .scalar .abstractInt | .scalar .abstractFloat => some (.scalar s)
    | .vec n (.is .abstractInt) | .vec n (.is .abstractFloat) => some (.vec n (.is s))
    | _ => none
  match type.bind fun t => (targets e.type).find? (·.type = t) with
  | some t => e.to env t
  | none => pure e

/-- An expression that has to be of a type, by a feasible automatic conversion. -/
def Typed.as (env : Env) (e : Typed) (t : Ty) (why : Rejection) : Check Typed := do
  match (targets e.type).find? (·.type = t) with
  | some target => e.to env target
  | none => reject e.place why

/-- The rule for an expression. -/
def choose (env : Env) (place : Place) (phrase : Phrase) : Check Candidate :=
  match resolve env.types phrase.facts (candidates env.types phrase) with
  | .ok c => pure c
  | .error .noRule => reject place .noRule
  | .error .ambiguous => reject place .ambiguous

/-- The scalar type of an expression, or of the components of a vector. -/
private def Term.componentType (e : Term) : Option (Slot Scalar) := match e.type? with
  | some (.scalar s) => some (.is s)
  | some (.vec _ s) => some s
  | _ => none

mutual
/-- The integers that Firefox knows of a value before a shader runs (docs/disagreements.md, `wgsl/constants-behind-names`): those of a constant, of a `let` and of a vector that is made of such. Of one that is
made of several values those that are vectors themselves only count where `isDeep` says so. -/
def Term.seen (lets : List (Nat × (Bool → List (Option Int)))) (isDeep : Bool) : Term → List (Option Int)
  | .constant _ v => v.scalars.map fun (_, x) => x.toInt?
  | .value n _ => ((lets.lookup n).map (· isDeep)).getD [none]
  | .call site (.builtin name template) arguments t =>
    -- A vector of another type is converted, and so is one whose type is written. Then nothing is known.
    let isSame := arguments.all fun e => e.componentType = (Term.call site (.zero (.scalar .bool)) [] t).componentType
    let isConversion := !template.isEmpty && match arguments with | [e] => (match e.type? with | some (.vec ..) => true | _ => false) | _ => false
    if (name = "vec2" ∨ name = "vec3" ∨ name = "vec4") ∧ isSame ∧ !isConversion then seenOf lets isDeep (isDeep || arguments.length = 1) arguments else [none]
  | _ => [none]

def seenOf (lets : List (Nat × (Bool → List (Option Int)))) (isDeep seesVectors : Bool) : List Term → List (Option Int)
  | [] => []
  | e :: rest =>
    let isVector := match e.type? with | some (.vec ..) => true | _ => false
    (if isVector && !seesVectors then [none] else e.seen lets isDeep) ++ seenOf lets isDeep seesVectors rest
end

/-- Refuse operands that are known and that an operator or a function cannot have. -/
def checkOperands (env : Env) (place : Place) (name : String) (all : List Typed) (template : List TemplateArgument := []) : Check Unit :=
  if !env.isEvaluated then pure () else
  let s := match all.head?.map (·.type) with
    | some (.scalar s) | some (.vec _ (.is s)) => s
    | _ => .bool
  let isChoice := all.any fun e => e.value.any (!·.isSure)
  match refuseCall env.types s name template (all.map fun e => some e.type) (all.map (·.value)) with
  | some f => throw { place, why := .fault f, isChoice }
  | none => do
    if env.types.features.profile.seesConstants then
      let known (isDeep : Bool) := ((all.drop 1).head?.map fun e => e.term.seen env.lets isDeep).getD []
      if (name = "/" ∨ name = "%") ∧ s.isInteger ∧ (known true).any (· = some 0) then reject place (.fault .divisionByZero)
      if (name = "<<" ∨ name = ">>") ∧ s ≠ .abstractInt ∧ (known false).any (·.any fun n => (s.bits : Int) ≤ n) then reject place (.fault .shiftTooFar)
    -- Nothing refuses by how many bits an abstract integer is shifted, but what comes of it can overflow (§8.10).
    if isChoice ∧ (canRefuse s name ∨ name = "<<") then noteChoice place

/-! ## Names -/

/-- What a name is as an expression (§8.12, §8.13, §8.16). -/
def checkName (env : Env) (name : Name) : Check Typed := do
  let place := name.place
  match env.resolve name.text with
  | none => reject place (.unresolved name.text)
  | some (.constant t v origin) =>
    let origin := origin.getD (.whole (← newNumber))
    match v with
    | some v => return { place, term := .constant t v, type := t, kind := .constant, value := v, origin }
    | none => return { place, term := .constant t (.struct []), type := t, kind := .constant, value := none, origin }
  | some (.override t) => return { place, term := .override name.text t, type := t, kind := .override, value := none }
  -- “If a variable has store type T, address space AS, and access mode AM, then its reference type is ref<AS,T,AM>.”
  | some (.variable is space store access) =>
    let t := Ty.ref (.is space) store (.is access)
    return { place, term := .variable is t, type := t, kind := .runtime, value := none }
  | some (.value number t) => return { place, term := .value number t, type := t, kind := .runtime, value := none }
  | some (.needs .f16) => reject place .f16NotEnabled
  | some (.needs extension) => reject place (.extensionNotEnabled extension)
  | some _ => reject place (.notAValue name.text)

/-! ## Parts of values and of memory (§8.5, §8.6) -/

/-- Whether an expression is a reference to a component of a vector. -/
def Term.isVectorComponent : Term → Bool
  | .component of _ _ | .index of _ _ => match of.type? with
    | some (.ref _ (.vec _ _) _) | some (.ptr _ (.vec _ _) _) | some (.swizzle ..) => true
    | _ => false
  | _ => false

/-- §4.1.2: what a language extension adds is there if the implementation supports it. -/
def needsLanguage (env : Env) (place : Place) (is : LanguageExtension) : Check Unit :=
  if env.types.features.supported.contains is then pure () else reject place (.languageFeature is)

/-- The language extension that a built-in function belongs to (§4.1.2): “Additionally, adds the textureBarrier built-in function.” “Supports using 32-bit integer
scalars packing 4-component vectors of 8-bit integers as inputs to the dot product instructions with dot4U8Packed and dot4I8Packed built-in functions. Additionally, adds
packing and unpacking instructions with packed 4-component vectors of 8-bit integers with pack4xI8, pack4xU8, pack4xI8Clamp, pack4xU8Clamp, unpack4xI8, and unpack4xU8
built-in functions.” §17.14: “These functions all require the buffer_view language feature.” -/
def languageOf (name : String) : Option LanguageExtension :=
  if name = "textureBarrier" then some .readonly_and_readwrite_storage_textures
  else if name ∈ ["dot4U8Packed", "dot4I8Packed", "pack4xI8", "pack4xU8", "pack4xI8Clamp", "pack4xU8Clamp", "unpack4xI8", "unpack4xU8"] then
    some .packed_4x8_integer_dot_product
  else if name ∈ ["bufferView", "bufferArrayView", "bufferLength"] then some .buffer_view
  else none

/-- `e.x` -/
def checkDot (env : Env) (base : Typed) (name : Name) : Check Typed := do
  let base ← base.operand env
  if let .ptr _ _ _ := base.type then needsLanguage env name.place .pointer_composite_access
  let c ← choose env name.place (.dot base.fact name.text)
  let some target := c.choices.head? | reject name.place .noRule
  let base ← base.to env target
  let part (indices : List Nat) : Check Typed := do
    -- Without swizzle views the vector is read, and the result is made of its components.
    let base := match base.type, c.result with
      | .ref _ store _, .vec _ _ | .ptr _ store _, .vec _ _ => { base with term := Term.load base.term store, type := store }
      | _, _ => base
    match indices, c.result with
    | [i], _ => return { ← known env base.place (.component base.term i c.result) c.result base.kind (base.value.elim (.error .outOfBounds) (·.at i)) with origin := ← base.partOrigin i }
    | _, _ =>
      (← known env base.place (.swizzle base.term indices c.result) c.result base.kind (base.value.elim (.error .outOfBounds) (·.select indices))).madeOf env (indices.mapM base.partOrigin)
  match base.type with
  | .vec .. | .swizzle .. | .ref _ (.vec ..) _ | .ptr _ (.vec ..) _ => match swizzleIndices name.text with
    -- “Letter z is valid only when N is 3 or 4.” “Letter w is valid only when N is 4.” “Letter b is valid only when N is 3 or 4.” “Letter a is valid only when N
    -- is 4.”
    | some indices => if base.type.partCount?.any fun n => indices.any (n ≤ ·) then reject name.place .noRule else part indices
    | none => reject name.place .noRule
  | _ =>
    let i := match base.value with | some (.struct members) => members.findIdx (·.1 = name.text) | _ => 0
    return { ← known env base.place (.member base.term name.text c.result) c.result base.kind (base.value.elim (.error .outOfBounds) (·.member name.text)) with origin := ← base.partOrigin i }

/-- `e[i]` -/
def checkIndex (env : Env) (place : Place) (base index : Typed) : Check Typed := do
  let base ← base.operand env
  let isHidden := (← index.operand env).kind ≠ index.kind
  if let .ptr _ _ _ := base.type then needsLanguage env place .pointer_composite_access
  -- “When an abstract vector value e is indexed by an expression that is not a const-expression, then the vector is concretized before the index is
  -- applied.”
  let base ← base.fitted env index
  let c ← choose env place (.index base.fact index.fact)
  let [first, second] := c.choices | reject place .noRule
  let base ← base.to env first
  let index ← index.to env second
  -- “If i is outside the range [0,N-1]: It is a shader-creation error if i is a const-expression.” “If i is a signed integer, and i is less than 0: It
  -- is a shader-creation error if i is a const-expression.”
  if env.isEvaluated then
    match index.value with
    | some (.scalar _ (.int i _ _)) => refuseFor index.place index.value (i < 0 ∨ base.type.partCount?.any (· ≤ i)) (.fault .outOfBounds)
    | _ =>
      if env.types.features.profile.seesConstants then
        if let [some i] := index.term.seen env.lets false then
          if base.type.partCount?.any fun n => i < 0 ∨ (n : Int) ≤ i then reject index.place (.fault .outOfBounds)
  let kind := if isHidden then .runtime else base.kind.join index.kind
  let (i, value) : Nat × Evaluated Value := match base.value, index.value with
    | some v, some (.scalar _ (.int i _ _)) => (i.toNat, v.at i.toNat)
    | _, _ => (0, .error .outOfBounds)
  return { ← known env base.place (.index base.term index.term c.result) c.result kind value with origin := ← base.partOrigin i }

/-! ## Operators (§8.7 to §8.10, §8.14, §8.15) -/

def checkUnary (env : Env) (place : Place) (operator : String) (operand : Typed) : Check Typed := do
  let operand ← operand.operand env
  let c ← choose env place (.unary operator operand.fact)
  let some target := c.choices.head? | reject place .noRule
  let operand ← operand.to env target
  match operator with
  | "&" => match operand.type with
    | .ref (.is .handle) _ _ => reject place .addressOfHandle
    | _ =>
      if operand.term.isVectorComponent then reject place .addressOfComponent
      return { place, term := .address operand.term c.result, type := c.result, kind := .runtime, value := none }
  | "*" => return { place, term := .content operand.term c.result, type := c.result, kind := .runtime, value := none }
  | _ =>
    let name := if operator = "-" then "neg" else operator
    known env place (.unary operator operand.term c.result) c.result operand.kind (operand.value.elim (.error .outOfBounds) fun v => evaluate (early env) name [v]) [operand.value]

/-- A binary operator, whose right operand is not looked at yet: “evaluates e2 only if e1 is false”, “evaluates e2 only if e1 is true”. -/
def checkBinary (env : Env) (place : Place) (operator : String) (left right : Typed) : Check Typed := do
  let left ← left.operand env
  let right ← right.operand env
  let left ← if operator = "<<" ∨ operator = ">>" then left.fitted env right else pure left
  let c ← choose env place (.binary operator left.fact right.fact)
  let [first, second] := c.choices | reject place .noRule
  let left ← left.to env first
  let right ← right.to env second
  checkOperands env place operator [left, right]
  let profile := env.types.features.profile
  let decided : Option Value := match operator, left.value with
    | "&&", some (.scalar _ (.bool false _)) | "||", some (.scalar _ (.bool true _)) => if profile.evaluatesBothSides then none else left.value
    | _, _ => none
  -- docs/disagreements.md, `wgsl/decided-operators`.
  let isLate := profile.decidesLate ∧ env.isInFunction ∧ !env.isConst ∧ (operator = "&&" ∨ operator = "||")
  let kind := if isLate then .runtime else if decided.isSome ∧ profile.decidedIsConst then left.kind else left.kind.join right.kind
  let value : Evaluated Value := match decided, left.value, right.value with
    | some v, _, _ => .ok v
    | none, some a, some b => evaluate (early env) operator [a, b]
    | _, _, _ => .error .outOfBounds
  -- A comparison that another allowed result would decide otherwise.
  let e ← known env left.place (.binary operator left.term right.term c.result) c.result kind value [left.value, right.value]
  if e.value.any (!·.isSure) ∧ c.result = .scalar .bool then noteChoice place
  return e

/-- Whether the right side of an operator is not evaluated, for the left side decides. -/
def Typed.decides (left : Typed) (operator : String) : Bool := match operator, left.value with
  | "&&", some (.scalar _ (.bool false _)) | "||", some (.scalar _ (.bool true _)) => true
  | _, _ => false

/-! ## Calls (§8.11, §17.1) -/

/-- A call that has been checked: what it is, and its type if it has a value. -/
structure Called where
  place : Place
  name : String
  term : Term
  type : Option Ty
  kind : ExpressionKind
  value : Option Value
  mustUse : Bool
  origin : Origin := .whole 0
deriving Repr

/-- “The use of subgroup and quad built-in functions requires the subgroups extension to be enabled.” -/
def needsSubgroups (name : String) : Bool := name.startsWith "subgroup" ∨ name.startsWith "quad"

/-- Which constant a call gives: a value constructor makes it of its arguments, or gives its only one, and `select` gives one of its two. Whatever else is called, and a constructor whose type is written and
that converts a vector or a matrix, makes a new one. -/
def ofArguments (env : Env) (name : String) (isWritten : Bool) (result : Ty) (arguments : List Typed) (e : Typed) : Check Typed := do
  let scalarsOf (e : Typed) : Check (List Origin) := match e.type with
    | .vec (.is n) _ => (List.range n).mapM e.partOrigin
    | _ => return [e.origin]
  let isScalar (e : Typed) : Bool := match e.type with | .scalar _ => true | _ => false
  match name, result, arguments with
  | "select", _, [no, yes, condition] => match condition.value with
    | some (.scalar _ (.bool holds _)) => return { e with origin := if holds then yes.origin else no.origin }
    | some (.vec _ all) => e.madeOf env (all.zipIdx.mapM fun (x, i) => (if x matches .bool true _ then yes else no).partOrigin i)
    | _ => return e
  | _, _, [one] =>
    if !(name.startsWith "vec" ∨ name.startsWith "mat" ∨ name = "array") then return e
    else if one.type = result ∧ name ≠ "array" then return if isWritten then e else { e with origin := one.origin }
    else match result with
      | .vec (.is n) _ => if isScalar one then e.madeOf env (pure (List.replicate n one.origin)) else return e
      | .array .. => e.madeOf env (pure [one.origin])
      | _ => return e
  | _, .mat (.is columns) (.is rows) _, all =>
    if all.all isScalar then e.madeOf env ((List.range columns).mapM fun i => return .made (← newNumber) ((all.drop (i * rows)).take rows |>.map (·.origin)))
    else e.madeOf env (pure (all.map (·.origin)))
  | _, .vec _ _, all => if name.startsWith "vec" then e.madeOf env (return (← all.mapM scalarsOf).flatten) else return e
  | "array", _, all => e.madeOf env (pure (all.map (·.origin)))
  | _, _, _ => return e

/-- A call of a built-in function, or of a value constructor that is one. -/
def checkBuiltin (env : Env) (callee : Name) (name : String) (template : List TemplateArgument) (arguments : List Typed) : Check Called := do
  let place := callee.place
  if needsSubgroups name ∧ !env.types.features.enabled.contains .subgroups then reject place (.extensionNotEnabled .subgroups)
  if let some is := languageOf name then needsLanguage env place is
  -- docs/disagreements.md, `wgsl/functions-that-only-run` and `wgsl/distances-of-great-numbers`.
  let profile := env.types.features.profile
  let arguments ← arguments.mapM (·.operand env)
  let late := profile.runtimeOnly.lookup name
  let arguments ← if late = some true ∨ profile.floatsOnly.contains name then arguments.zipIdx.mapM fun (e, i) => e.asFloat env (name = "ldexp" ∧ i = 1) else pure arguments
  let facts := arguments.map Typed.fact
  let all := functionCandidates env.types name template facts
  let c ← match resolve env.types facts (all.map (·.1)) with
    | .ok c => pure c
    | .error .noRule => reject place (.arguments callee.text)
    | .error .ambiguous => reject place .ambiguous
  let some (_, signature) := all.find? fun (d, _) => d.choices = c.choices ∧ d.result = c.result | reject place .noRule
  let arguments ← (arguments.zip c.choices).mapM fun (e, t) => e.to env t
  -- Which arguments “must be a const-expression” is not in the table.
  let mustBeConst (e : Typed) (i : Nat) : Bool := match e.type with
    | .vec _ (.is s) => hasOffset name && s.isInteger && i + 1 = arguments.length
    | .scalar _ => name = "textureGather" ∧ i = 0 ∨ (name = "subgroupBroadcast" ∨ name = "quadBroadcast") ∧ i = 1
    | _ => false
  if arguments.zipIdx.any fun (e, i) => mustBeConst e i && e.kind ≠ .constant then
    reject place (.argumentNotConst name)
  checkOperands env place name arguments template
  let returns := signature.returns.map fun _ => c.result
  if late.isSome then
    if returns.any (concretization env.types · ≠ returns) then reject place (.arguments callee.text)
    -- A number without a type is converted before the bits are taken, whether they are or not.
    if let some v := (arguments.head?.filter fun e => name = "bitcast" ∧ e.term.componentType = some (.is .abstractInt)).bind (·.value) then
      let _ ← (bitcast true c.result v).orReject place
  let kind := if signature.attributes.isConst ∧ late.isNone then arguments.foldl (fun k e => k.join e.kind) .constant else .runtime
  let site : Site := { place, filters := env.filters, arguments := arguments.map (·.place) }
  let term : Term := .call site (.builtin name template) (arguments.map (·.term)) returns
  match returns with
  | none => return { place, name := callee.text, term, type := none, kind, value := none, mustUse := false }
  | some t =>
    let value : Evaluated Value := match arguments.mapM (·.value) with
      | some values => callBuiltin (early env) name t values
      | none => .error .outOfBounds
    let e ← ofArguments env name (!template.isEmpty) t arguments (← known env place term t kind value (arguments.map (·.value)))
    return { place, name := callee.text, term := e.term, type := some t, kind, value := e.value, mustUse := signature.attributes.mustUse, origin := e.origin }

/-- The zero value of a type: “a corresponding built-in function written in WGSL as the type followed by an empty pair of parentheses”. -/
def checkZero (env : Env) (callee : Name) (t : Ty) : Check Called := do
  let place := callee.place
  if !(env.types.isIn t .constructible && env.types.isIn t .concrete) then reject place (.arguments callee.text)
  let members (name : String) : Option (List (String × Ty)) := (env.types.structure? name).map fun s => s.members.map fun m => (m.name, m.type)
  let value : Evaluated Value := match Value.zeroWith members ((env.types.traits t).depth + 2) t with
    | some v => .ok v
    | none => .error (.unsupported "a zero value")
  let e ← known env place (.call { place, filters := env.filters } (.zero t) [] (some t)) t .constant value
  return { place, name := callee.text, term := e.term, type := some t, kind := .constant, value := e.value, mustUse := true, origin := .whole (← newNumber) }

/-- A call of a type: a value constructor. -/
def checkConstructor (env : Env) (callee : Name) (t : Ty) (arguments : List Typed) : Check Called := do
  let place := callee.place
  match arguments, t with
  | [], _ => checkZero env callee t
  -- “Construct a structure of type S from members.”
  | _, .struct name => match env.types.structure? name with
    | none => reject place (.notCallable callee.text)
    | some s =>
      if !s.traits.constructible then reject place (.arguments callee.text)
      let some choices := fitsParameters (s.members.map (·.type)) (arguments.map Typed.fact) | reject place (.arguments callee.text)
      let arguments ← (arguments.zip choices).mapM fun (e, t) => do (← e.to env t).operand env
      let kind := arguments.foldl (fun k e => k.join e.kind) .constant
      let value : Evaluated Value := match arguments.mapM (·.value) with
        | some values => .ok (.struct ((s.members.map (·.name)).zip values))
        | none => .error .outOfBounds
      let e ← (← known env place (.call { place, filters := env.filters } (.struct name) (arguments.map (·.term)) (some t)) t kind value).madeOf env (pure (arguments.map (·.origin)))
      return { place, name := callee.text, term := e.term, type := some t, kind, value := e.value, mustUse := true, origin := e.origin }
  | _, _ => match t.constructor? with
    | some (name, template) => checkBuiltin env callee name template arguments
    | none => reject place (.arguments callee.text)

/-- A call of a user-defined function. -/
def checkFunction (env : Env) (callee : Name) (h : Header) (arguments : List Typed) : Check Called := do
  let place := callee.place
  if h.isEntryPoint then reject place (.callsEntryPoint callee.text)
  let some choices := fitsParameters h.parameters (arguments.map Typed.fact) | reject place (.arguments callee.text)
  let arguments ← (arguments.zip choices).mapM fun (e, t) => e.to env t
  let term : Term := .call { place, filters := env.filters } (.function callee.text) (arguments.map (·.term)) h.returns
  return { place, name := callee.text, term, type := h.returns, kind := .runtime, value := none, mustUse := h.mustUse }

/-! ## All expressions -/

/-- §6.2.9, §6.3: the count of elements of an array, or the size of a buffer. -/
def checkCount (env : Env) (e : Typed) (source : Expr) : Check (Slot Nat) := do
  if e.kind = .runtime then reject e.place .countNotEarly
  -- What is abstract gets the type that it has where nothing else asks for one, `i32`.
  let e ← e.concrete env
  if !(e.type = .scalar .i32 ∨ e.type = .scalar .u32) then reject e.place .countNotInteger
  match e.value with
  | some (.scalar _ (.int n _ _)) =>
    refuseFor e.place e.value (n ≤ 0) .countNotPositive
    return .is n.toNat
  | _ =>
    -- “They are both fixed-sized with element counts specified as identifiers resolving to the same declaration of a pipeline-overridable
    -- constant.” Any other expression makes a type of its own, for which its place stands.
    let key := match source with
      | .name is none => is.text
      | _ => s!"@{e.place}"
    modify fun notes => { notes with counts := if (notes.counts.lookup key).isSome then notes.counts else (key, e.term) :: notes.counts }
    return .param key

/-- Whether an array or a structure can have a type in it, by §6.2.9: “a scalar type; a vector type; a matrix type; an atomic type; an array type having
a creation-fixed footprint; a structure type having a creation-fixed footprint.” -/
def isElement (Γ : Types) (t : Ty) : Bool := match t with
  | .scalar _ | .vec _ _ | .mat _ _ _ | .atomic _ => true
  | .array _ _ | .struct _ => (Γ.traits t).creationFixed
  | _ => false

/-- Whether a variable in an address space can have a store type, by the table of §7. -/
def isStoreType (Γ : Types) (space : AddressSpace) (access : AccessMode) (t : Ty) : Bool :=
  Gen.declarations.any fun d => (match d.form with
    | .var [own] mode => own = space ∧ mode = access
    | .var [] mode => space = .handle ∧ mode = access
    | _ => false) && d.types.any fun classes => classes.all (Γ.isIn t)

/-- Why no variable in an address space can have a store type, if none can: what §6.2.8, §6.3, the table of §7 and §14.4.5 say. -/
def refusesVariable (Γ : Types) (space : AddressSpace) (access : AccessMode) (store : Ty) : Option Rejection :=
  let traits := Γ.traits store
  -- “Fixed-size buffers may only be instantiated by variables in the storage, uniform, and workgroup address spaces. In the storage and uniform address spaces, the size must be a
  -- const-expression. Runtime-sized buffers can only be instantiated by variables in the storage address space.”
  let isBufferPlaced := match store with
    | .buffer none => space = .storage
    | .buffer (some (.is _)) => space = .storage ∨ space = .uniform ∨ space = .workgroup
    | .buffer (some (.param _)) => space = .workgroup
    | _ => true
  if traits.hasAtomic ∧ !(space = .workgroup ∨ space = .storage ∧ access = .read_write) then some .atomicPlace
  else if traits.hasWideAtomic ∧ space ≠ .storage then some .atomicPlace
  else if !isBufferPlaced then some .bufferPlace
  else if !isStoreType Γ space access store then
    some (if space = .handle ∧ !(Γ.isIn store .texture || Γ.isIn store .sampler) then .addressSpace else .declaredType)
  else if (space = .storage ∨ space = .uniform ∨ space = .immediate) ∧ !Γ.obeysLayout space false (traits.depth + 1) store then some .layout
  else none

/-- Whether a call of a built-in function can return this pointer type, as those of §17.14 do. -/
def isReturned (Γ : Types) (t : Ty) : Bool := builtinFunctions.any fun f => f.signatures.any fun s => match s.returns with
  | some (.ptr space store access) => (languageOf s.name).all Γ.features.supported.contains && match Substitution.matchType [] (.ptr space store access) t with
    | none => false
    | some σ =>
      let names := (Ty.ptr space store access).names
      let premises := f.premises.filter fun p => (Asked.needs p).all names.contains
      let q : Asked := { types := Γ, place := .argument, facts := [], names := [], subject := none }
      !(q.askAll premises.length premises ⟨σ, []⟩).isEmpty
  | _ => false

/-- What a type has to be where a module writes it. §6.5.3, of a pointer type: “it must also be valid to declare a variable or return that type from a function call, somewhere in the program, with the
pointer type’s address space, store type, and access mode.” By these words there is no `ptr<uniform, buffer>`, and yet §17.14 has functions with such a parameter, and §6.1.2 converts
`ptr<uniform, buffer<64>>` to it for an argument: it is taken here where a buffer with a size can be (`docs/spec-issues/wgsl-pointers-to-buffers.md`). -/
def checkWritten (env : Env) (place : Place) (t : Ty) : Check Unit := do
  let Γ := env.types
  match t with
  | .array of _ => if !isElement Γ of then reject place .elementType
  | .buffer (some (.is n)) =>
    let unit := if Γ.features.enabled.contains .f16 then 2 else 4
    if n % unit ≠ 0 then reject place .bufferSize
  | .ptr (.is space) store (.is access) =>
    let isConverted := match store with
      | .buffer none => space = .uniform ∨ space = .workgroup
      | _ => false
    if !(Asked.isValidAccess space access && ((refusesVariable Γ space access store).isNone || isConverted) || isReturned Γ t) then reject place .pointerType
  | _ => pure ()

/-- The type that a type-generator makes of a template list. -/
def checkGenerated (env : Env) (is : Name) (own : List TemplateArgument) : Check Ty := do
  match env.resolve is.text with
  | none => reject is.place (.unresolved is.text)
  -- `buffer` is a type and a type-generator.
  | some .generator | some (.type (.buffer none)) => pure ()
  | some _ => reject is.place (.notAType is.text)
  match is.text, own with
  | "ptr", [.enumerant (.space space), _, _] => if space ≠ .storage then reject is.place .accessWritten
  | _, _ => pure ()
  match typeOf env.types is.text own with
  | none => reject is.place (.notAType is.text)
  | some t =>
    checkWritten env is.place t
    -- “Allows the use of read and read_write access modes with storage textures.”
    match t with
    | .texture (.storage _ _ _ (.is .write)) => pure ()
    | .texture (.storage _ _ _ _) => needsLanguage env is.place .readonly_and_readwrite_storage_textures
    | _ => pure ()
    return t

/-- A call with its template list and its arguments, whose function may return nothing. -/
def checkCall (env : Env) (callee : Name) (own : Option (List TemplateArgument)) (arguments : List Typed) : Check Called := do
  match env.resolve callee.text with
  | none => reject callee.place (.unresolved callee.text)
  | some (.function h) => match own with
    | none => checkFunction env callee h arguments
    | some _ => reject callee.place (.notCallable callee.text)
  | some .builtin => checkBuiltin env callee callee.text (own.getD []) arguments
  | some (.type t) => match own with
    | none => checkConstructor env callee t arguments
    -- `buffer<64>` is the only type that can be written with a template list and without one, and has no constructor.
    | some _ => reject callee.place (.notCallable callee.text)
  | some .generator => match own with
    | none => checkBuiltin env callee callee.text [] arguments
    | some own => do checkConstructor env callee (← checkGenerated env callee own) arguments
  | some (.needs .f16) => reject callee.place .f16NotEnabled
  | some _ => reject callee.place (.notCallable callee.text)

/-- A call where a value has to be. -/
def Called.typed (c : Called) : Check Typed := match c.type with
  | some type => return { place := c.place, term := c.term, type, kind := c.kind, value := c.value, origin := c.origin }
  | none => reject c.place (.noValue c.name)

mutual
/-- The type of an expression. -/
def checkExpr (env : Env) : Expr → Check Typed
  | .literal place token text => do
    let (s, x) ← (literalValue token text env.types.features.profile).orReject place
    if s = .f16 ∧ !env.types.features.enabled.contains .f16 then reject place .f16NotEnabled
    let v := Value.scalar s x
    return { place, term := .constant (.scalar s) v, type := .scalar s, kind := .constant, value := v, origin := .new (← newNumber) [] }
  | .name is none => checkName env is
  | .name is (some _) => reject is.place (.notAValue is.text)
  | .paren _ inside => checkExpr env inside
  | .unary place operator operand => do checkUnary env place operator (← checkExpr env operand)
  | .binary place operator left right => do
    let left ← checkExpr env left
    let isBoth := env.types.features.profile.evaluatesBothSides
    -- docs/disagreements.md, `wgsl/decided-operators`: where only a const-expression can stand, nobody looks at the right side there.
    if isBoth ∧ env.isConst ∧ left.decides operator then return left
    -- §8.1.1: “the left-hand side evaluates to false, and so the right-hand side is not evaluated.”
    let right ← checkExpr { env with isEvaluated := env.isEvaluated ∧ (isBoth ∨ !left.decides operator) } right
    checkBinary env place operator left right
  | .dot base name => do checkDot env (← checkExpr env base) name
  | .index place base index => do checkIndex env place (← checkExpr env base) (← checkExpr env index)
  | .call callee none arguments => do (← checkCall env callee none (← checkAll env arguments)).typed
  | .call callee (some template) arguments => do
    let own ← checkTemplate env template
    (← checkCall env callee (some own) (← checkAll env arguments)).typed

def checkAll (env : Env) : List Expr → Check (List Typed)
  | [] => return []
  | e :: rest => return (← checkExpr env e) :: (← checkAll env rest)

/-- What is in a template list (§8.18). A const-expression there is evaluated, whatever is around it: “E is a subexpression of an expression OuterE such
that evaluation of E is required to determine the static type of OuterE”. -/
def checkTemplate (env : Env) : List Expr → Check (List TemplateArgument)
  | [] => return []
  | e :: rest => do
    let env := { env with isEvaluated := true, isConst := true }
    let one : TemplateArgument ← match e with
      | .name is none => match env.resolve is.text with
        | some (.type t) => pure (.type t)
        | some (.enumerant is) => pure (.enumerant is)
        | some (.needs .f16) => reject is.place .f16NotEnabled
        | some .generator => reject is.place (.notAType is.text)
        | _ => checkCount env (← checkName env is) e >>= (pure <| .count ·)
      | .name is (some all) => pure (.type (← checkGenerated env is (← checkTemplate env all)))
      | e => checkCount env (← checkExpr env e) e >>= (pure <| .count ·)
    return one :: (← checkTemplate env rest)
end

/-- The type that an expression denotes, where a type has to be. -/
def checkType (env : Env) (e : Expr) : Check Ty := do
  match ← checkTemplate env [e] with
  | [.type t] => return t
  | _ => reject e.place (.notAType "")

end Shaders.Wgsl
