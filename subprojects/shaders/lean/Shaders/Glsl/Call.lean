import Shaders.Glsl.Expression

/-!
# Calling functions

§6.1.1 and §8 of GLSL ES 3.00 and of GLSL ES 1.00: what a call of a built-in function or of one of the shader's own is for the interpreter, and the order in which its arguments are evaluated.
-/

namespace Shaders.Glsl

open Shaders.Wgsl (Scalar Ty Value Term Command Approx)
open Check

/-- An expression with the code that stands in front of it. -/
abbrev Part := Typed × List Command

/-- Put the code of some operands one behind the other, and keep the value of each that something behind it could change. -/
def inOrder : List Part → Check (List Typed)
  | [] => return []
  | (e, code) :: rest => do
    emitAll code
    let e ← if rest.all (·.2.isEmpty) then pure e else settledIn e
    return e :: (← inOrder rest)

/-! ## Texture lookups (§8.8; GLSL ES 1.00, §8.7) -/

/-- The name that a kind of texture has for the interpreter. Textures of several kinds can be bound to one unit. -/
def SamplerType.target (s : SamplerType) : String := match s.dimension, s.isArrayed with
  | .d3, _ => "3D"
  | .cube, _ => "Cube"
  | _, true => "2DArray"
  | _, false => "2D"

/-- What the texture of a sampler is for the functions of WGSL. -/
def SamplerType.texture (s : SamplerType) : Ty :=
  .texture (if s.isShadow then .depth s.dimension s.isArrayed else .sampled s.dimension s.isArrayed (.is s.of))

/-- The texture that is bound to the unit that a sampler is. -/
def textureTerm (s : SamplerType) (e : Typed) : Term := callTerm s!"handle texture {s.target}" [e.read] s.texture

def samplerTerm (s : SamplerType) (e : Typed) : Term := callTerm s!"handle sampler {s.target}" [e.read] (if s.isShadow then .comparisonSampler else .sampler)

/-- Some components of a vector from one on, or a scalar if it is only one. -/
def componentsOf (v : Term) (s : Scalar) (first count : Nat) : Term :=
  if count = 1 then .component v first (.scalar s) else .swizzle v ((List.range count).map (first + ·)) (.vec (.is count) (.is s))

/-- An offset has to be a constant expression in the range that the context has (§8.8; WebGL 2.0, §6.11). -/
def checkOffset (line : Nat) (e : Typed) : Check Unit := do
  let limits := (← read).options.limits
  match e.value with
  | none => fail line "S0012" "the offset of a texture lookup is no constant"
  | some v =>
    let isInside := (Value.scalars v).all fun (_, x) => match x with | .int n _ _ => limits.leastTexelOffset ≤ n && n ≤ limits.greatestTexelOffset | _ => false
    if !isInside then fail line "S0012" "the offset of a texture lookup is out of its range"

/-- A lookup. In a vertex shader a function without a level has the base level. -/
def lookupOf (line : Nat) (l : Lookup) (t : GlslType) (all : List Typed) : Check Typed := do
  let sampler :: point :: rest := all | lack line "a texture lookup"
  let s := l.sampler
  let n := s.coordinates
  let result (name : String) (arguments : List Term) : Check Typed := do
    rounded { line, type := t, precision := sampler.precision, term := callTerm name arguments t.lowered }
  let offset? := if l.hasOffset then rest.getLast? else none
  if let some e := offset? then checkOffset line e
  let point ← settledIn point
  let p := point.read
  if l.isFetch then
    let at_ := componentsOf p .i32 0 n
    let at_ := match offset? with
      | some e => callTerm "glsl:+" [at_, e.read] (.vec (.is n) (.is .i32))
      | none => at_
    let layer := if s.isArrayed then [componentsOf p .i32 n 1] else []
    let level := (rest.head?.map Typed.read).toList
    return ← result "textureFetch" ([textureTerm s sampler, at_] ++ layer ++ level)
  let float (v : Term) (count : Nat) : Term := match l.isProjected with
    | true => callTerm "glsl:/" [v, componentsOf p .f32 (l.size - 1) 1] (if count = 1 then .scalar .f32 else .vec (.is count) (.is .f32))
    | false => v
  let at_ := float (componentsOf p .f32 0 n) n
  let layer := if s.isArrayed then [callTerm "glsl:layer" [componentsOf p .f32 n 1] (.scalar .i32)] else []
  -- What is compared is the last component, or the one in front of what all are divided by.
  let compared := if s.isShadow then [float (componentsOf p .f32 (if l.isProjected then l.size - 2 else l.size - 1) 1) 1] else []
  let offset := (offset?.map Typed.read).toList
  let others := (if l.hasOffset ∧ !l.hasBias then rest.dropLast else if l.hasOffset then rest.eraseIdx 0 else rest).map Typed.read
  let front := [textureTerm s sampler, samplerTerm s sampler, at_] ++ layer ++ compared
  let isVertex := !(← isFragment)
  let (name, others) := if l.hasLevel then (if s.isShadow then "textureSampleCompareLod" else "textureSampleLevel", others)
    else if l.hasGradients then (if s.isShadow then "textureSampleCompareGrad" else "textureSampleGrad", others)
    else if isVertex then (if s.isShadow then "textureSampleCompareLod" else "textureSampleLevel", [Term.constant (.scalar .f32) (.scalar .f32 (.ofFloat 0))])
    else if l.hasBias then (if s.isShadow then "textureSampleCompareBias" else "textureSampleBias", others)
    else (if s.isShadow then "textureSampleCompare" else "textureSample", others)
  result name (front ++ others ++ offset)

/-- `textureSize` (§8.8): the size of a level, with the number of layers behind it. -/
def sizeOf (line : Nat) (s : SamplerType) (t : GlslType) (all : List Typed) : Check Typed := do
  let [sampler, level] := all | lack line "textureSize"
  let n := if s.dimension = .d3 then 3 else 2
  let texture := textureTerm s sampler
  let whole := callTerm "textureDimensions" [texture, level.read] (.vec (.is n) (.is .u32))
  let layers := if s.isArrayed then [callTerm "textureNumLayers" [texture] (.scalar .u32)] else []
  return { line, type := t, precision := some .high, term := callTerm "glsl:construct" (whole :: layers) t.lowered }

/-- A call of a built-in function, whose arguments are evaluated. -/
def builtinOf (line : Nat) (c : BuiltinCall) (all : List Typed) : Check Typed := do
  let highest := c.precision.or (highestOf all)
  match c.lowering with
  | .function name => rounded (← applied line name c.result (if c.result.component? = some .bool then none else highest) all)
  | .lookup l => lookupOf line l c.result all
  | .size s => sizeOf line s c.result all
  -- §4.3.3: the derivative of a constant is 0.
  | .derivative name =>
    if all.all (·.value.isSome) then return { Typed.ofValue line c.result (zeroOf c.result) with precision := highest }
    return { line, type := c.result, precision := highest, term := callTerm name (all.map Typed.read) c.result.lowered }
  | .modf =>
    let [x, whole] := all | lack line "modf"
    checkTarget line whole
    let x ← settledIn x
    let part ← settledIn { line, type := c.result, precision := x.precision, term := callTerm "trunc" [x.read] c.result.lowered }
    emit (.assign whole.term part.read)
    return { line, type := c.result, precision := x.precision, term := callTerm "glsl:-" [x.read, part.read] c.result.lowered }
where
  zeroOf : GlslType → Value
    | .vec n s => .vec s (List.replicate n (.zero s))
    | .scalar s => .scalar s (.zero s)
    | _ => .array []

/-! ## The shader's own functions (§6.1) -/

/-- The name that a function has for the interpreter: with the types of its parameters, by which functions of one name are told apart. -/
def functionKey (name : String) (types : List GlslType) : String := s!"{name}({",".intercalate (types.map GlslType.key)})"

/-- The variable that a parameter is in which is copied out. -/
def parameterName (key : String) (i : Nat) : String := s!"{key} {i}"

def find? (name : String) (types : List GlslType) : Check (Option FunctionInfo) :=
  return (← get).functions.find? fun f => f.name = name ∧ f.parameters.map (·.type) = types

/-- Call a function of the shader: values go in from the left to the right, the places of the others are found before the call, and what the function has left is copied to them behind it. -/
def callOwn (line : Nat) (f : FunctionInfo) (all : List Part) : Check Typed := do
  modify fun s => { s with current := s.current.map fun g => { g with calls := if g.calls.contains f.key then g.calls else f.key :: g.calls } }
  let own := f.parameters.zip all
  -- Of each parameter: the place that it is copied to, and the value that goes in. Both are found when its turn comes.
  let (arguments, _) ← own.foldlM (init := (([] : List (FormalParameter × Nat × Typed × Typed)), 0)) fun (done, i) (p, e, code) => do
    emitAll code
    let hasLater := (all.drop (i + 1)).any (!·.2.isEmpty)
    let e ← if p.direction = .input then pure e else do
      checkTarget line e
      settledPlace e
    let v ← if p.direction = .output ∨ !p.type.takesPrecision then pure e else rounded { e with precision := p.precision }
    let v ← if hasLater ∧ p.direction ≠ .output ∧ !(p.type matches .sampler _) then settledIn v else pure v
    return ((p, i, e, v) :: done, i + 1)
  let arguments := arguments.reverse
  for (p, i, _, v) in arguments do
    if p.direction = .inout then emit (.assign (globalTerm (parameterName f.key i) p.type) v.read)
  let values := (arguments.filter (·.1.direction = .input)).map fun (_, _, _, v) => v.read
  let isVoid := f.returns = .void
  let term : Term := .call site (.function f.key) values (if isVoid then none else some f.returns.lowered)
  let n ← number
  emit (if isVoid then .call term else .bind n term)
  for (p, i, e, _) in arguments do
    if p.direction ≠ .input then
      let v ← rounded { line, type := p.type, precision := e.precision, term := globalTerm (parameterName f.key i) p.type, isReference := true }
      emit (.assign e.term v.read)
  return { line, type := f.returns, precision := f.precision, term := if isVoid then .constant .allTypes (.array []) else .value n f.returns.lowered, whyNot := "it is a call" }

end Shaders.Glsl
