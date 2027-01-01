import Shaders.Glsl.Values

/-!
# The built-in functions of GLSL ES

§8 of GLSL ES 3.00 and of GLSL ES 1.00, with the functions of WebGL's extensions: which types a function takes, what it gives, and what it is for the interpreter.
-/

namespace Shaders.Glsl

open Shaders.Wgsl (Scalar)

/-- What a function of §8.8 (GLSL ES 1.00, §8.7) does with its arguments behind the sampler. -/
structure Lookup where
  sampler : SamplerType
  /-- The coordinate has this many components. -/
  size : Nat
  /-- All are divided by the last one. -/
  isProjected : Bool := false
  hasBias : Bool := false
  hasLevel : Bool := false
  hasGradients : Bool := false
  hasOffset : Bool := false
  /-- `texelFetch`. -/
  isFetch : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- How a function is called for the interpreter. -/
inductive Lowering where
  /-- By this name with the same arguments. -/
  | function (name : String)
  | lookup (is : Lookup)
  /-- `textureSize`. -/
  | size (is : SamplerType)
  /-- `modf`, whose second argument gets the whole part. -/
  | modf
  /-- `dFdx`, `dFdy`, `fwidth`. -/
  | derivative (name : String)
deriving DecidableEq, Repr, Inhabited

structure BuiltinCall where
  result : GlslType
  lowering : Lowering
  /-- A precision that the function gives its result (§8). -/
  precision : Option Precision := none
deriving Repr, Inhabited

/-- What a built-in function depends on. -/
structure Where where
  version : Version
  kind : ShaderKind
  /-- The extensions that the shader has enabled. -/
  enabled : List String
deriving Repr, Inhabited

def Where.has (w : Where) (extension : String) : Bool := w.enabled.contains extension

/-! ## Texture lookups -/

/-- The functions of §8.8 by their names: projected, level, gradients, offset, fetch. -/
def lookupNames : List (String × Lookup) :=
  let z : Lookup := { sampler := {}, size := 0 }
  [("texture", z), ("textureProj", { z with isProjected := true }), ("textureLod", { z with hasLevel := true }), ("textureOffset", { z with hasOffset := true }), ("texelFetch", { z with isFetch := true }),
   ("texelFetchOffset", { z with isFetch := true, hasOffset := true }), ("textureProjOffset", { z with isProjected := true, hasOffset := true }), ("textureLodOffset", { z with hasLevel := true, hasOffset := true }),
   ("textureProjLod", { z with isProjected := true, hasLevel := true }), ("textureProjLodOffset", { z with isProjected := true, hasLevel := true, hasOffset := true }), ("textureGrad", { z with hasGradients := true }),
   ("textureGradOffset", { z with hasGradients := true, hasOffset := true }), ("textureProjGrad", { z with isProjected := true, hasGradients := true }),
   ("textureProjGradOffset", { z with isProjected := true, hasGradients := true, hasOffset := true })]

/-- How many coordinates a texture has, without the layer of an array. -/
def SamplerType.coordinates (s : SamplerType) : Nat := if s.dimension = .d2 then 2 else 3

/-- The sizes that a coordinate can have: with the layer, with what is compared, and with what all are divided by. -/
def coordinateSizes (s : SamplerType) (isProjected : Bool) : List Nat :=
  let own := s.coordinates + (if s.isArrayed then 1 else 0) + (if s.isShadow then 1 else 0)
  if isProjected then
    if s.dimension = .cube ∨ s.isArrayed then [] else if s.dimension = .d2 ∧ !s.isShadow then [3, 4] else [4]
  else [own]

/-- Whether a kind of texture has a function of this sort: the prototypes of §8.8 leave some out. -/
def isThere (l : Lookup) : Bool :=
  let s := l.sampler
  let isCube := s.dimension = .cube
  if l.isFetch then !isCube ∧ !s.isShadow
  else if l.hasOffset ∧ isCube then false
  else if l.hasLevel then !(isCube ∧ s.isShadow) ∧ !(s.isArrayed ∧ s.isShadow)
  else if l.hasOffset ∧ !l.hasGradients then !(s.isArrayed ∧ s.isShadow)
  else true

/-- The types behind the sampler for a coordinate with this many components, without a bias. -/
def argumentTypes (l : Lookup) : List GlslType :=
  let of (n : Nat) (s : Scalar) : GlslType := if n = 1 then .scalar s else .vec n s
  let gradients : GlslType := of l.sampler.coordinates .f32
  [of l.size (if l.isFetch then .i32 else .f32)] ++ (if l.isFetch then [.scalar .i32] else []) ++ (if l.hasLevel then [.scalar .f32] else []) ++ (if l.hasGradients then [gradients, gradients] else []) ++
    if l.hasOffset then [of l.sampler.coordinates .i32] else []

/-- What a lookup gives. -/
def Lookup.result (l : Lookup) : GlslType := if l.sampler.isShadow then .scalar .f32 else .vec 4 l.sampler.of

private def lookup? (w : Where) (s : SamplerType) (l : Lookup) (rest : List GlslType) : Option BuiltinCall :=
  let l := { l with sampler := s }
  if !isThere l then none
  else (coordinateSizes s l.isProjected).findSome? fun size =>
    let size := if l.isFetch then s.coordinates + (if s.isArrayed then 1 else 0) else size
    let l := { l with size }
    let own := argumentTypes l
    if rest = own then some { result := l.result, lowering := .lookup l }
    -- A bias is the last argument, and only a fragment shader can have one.
    else if w.kind = .fragment ∧ !l.isFetch ∧ !l.hasLevel ∧ !l.hasGradients ∧ !(s.isArrayed ∧ s.isShadow) ∧ rest = own ++ [.scalar .f32] then
      some { result := l.result, lowering := .lookup { l with hasBias := true } }
    else none

/-- The functions of GLSL ES 1.00 (§8.7) and of `EXT_shader_texture_lod`: for which sampler, where they are, and what they do. -/
private def oldLookup? (w : Where) (name : String) (s : SamplerType) (rest : List GlslType) : Option BuiltinCall :=
  let isLodThere := w.kind = .vertex
  let isExtension := w.kind = .fragment ∧ w.has "GL_EXT_shader_texture_lod"
  let (base, isIt) := if s.dimension = .cube then ("textureCube", name.startsWith "textureCube") else ("texture2D", name.startsWith "texture2D")
  if !isIt then none
  else
    let isCube := s.dimension = .cube
    let z : Lookup := { sampler := s, size := 0 }
    let found : Option Lookup := match (name.drop base.length).toString with
      | "" => some z
      | "Proj" => if isCube then none else some { z with isProjected := true }
      | "Lod" => if isLodThere then some { z with hasLevel := true } else none
      | "ProjLod" => if isLodThere ∧ !isCube then some { z with isProjected := true, hasLevel := true } else none
      | "LodEXT" => if isExtension then some { z with hasLevel := true } else none
      | "ProjLodEXT" => if isExtension ∧ !isCube then some { z with isProjected := true, hasLevel := true } else none
      | "GradEXT" => if isExtension then some { z with hasGradients := true } else none
      | "ProjGradEXT" => if isExtension ∧ !isCube then some { z with isProjected := true, hasGradients := true } else none
      | _ => none
    found.bind fun l => lookup? w s l rest

/-! ## The other functions -/

private def floats? : GlslType → Option Nat
  | .scalar .f32 => some 1
  | .vec n .f32 => some n
  | _ => none

/-- A scalar or a vector with its type and its size. -/
private def shape? : GlslType → Option (Scalar × Nat)
  | .scalar s => some (s, 1)
  | .vec n s => some (s, n)
  | _ => none

private def ofShape (s : Scalar) (n : Nat) : GlslType := if n = 1 then .scalar s else .vec n s

/-- The functions of one floating point number, which go by components, with the names that WGSL has for them. -/
def ofOne (v : Version) : List (String × String) :=
  [("radians", "radians"), ("degrees", "degrees"), ("sin", "sin"), ("cos", "cos"), ("tan", "tan"), ("asin", "asin"), ("acos", "acos"), ("atan", "atan"), ("exp", "exp"), ("log", "log"), ("exp2", "exp2"), ("log2", "log2"),
   ("sqrt", "sqrt"), ("inversesqrt", "inverseSqrt"), ("abs", "abs"), ("sign", "sign"), ("floor", "floor"), ("ceil", "ceil"), ("fract", "fract")] ++
  if v = .es100 then [] else
    [("sinh", "sinh"), ("cosh", "cosh"), ("tanh", "tanh"), ("asinh", "asinh"), ("acosh", "acosh"), ("atanh", "atanh"), ("trunc", "trunc"), ("round", "glsl:round"), ("roundEven", "glsl:roundEven")]

/-- The comparisons of vectors (§8.7), by what they do for a component. -/
def comparisons : List (String × String) := [("lessThan", "<"), ("lessThanEqual", "<="), ("greaterThan", ">"), ("greaterThanEqual", ">="), ("equal", "=="), ("notEqual", "!=")]

/-- All names, for a function that is called with other types and for one that a shader declares again. -/
def builtinNames (w : Where) : List String :=
  let common := (ofOne w.version).map (·.1) ++ comparisons.map (·.1) ++
    ["pow", "mod", "min", "max", "clamp", "mix", "step", "smoothstep", "length", "distance", "dot", "cross", "normalize", "faceforward", "reflect", "refract", "matrixCompMult", "any", "all", "not"]
  let derivatives := if w.kind = .fragment ∧ (w.version = .es300 ∨ w.has "GL_OES_standard_derivatives") then ["dFdx", "dFdy", "fwidth"] else []
  match w.version with
  | .es300 => common ++ derivatives ++ lookupNames.map (·.1) ++
      ["textureSize", "modf", "isnan", "isinf", "floatBitsToInt", "floatBitsToUint", "intBitsToFloat", "uintBitsToFloat", "packSnorm2x16", "unpackSnorm2x16", "packUnorm2x16", "unpackUnorm2x16", "packHalf2x16",
       "unpackHalf2x16", "outerProduct", "transpose", "determinant", "inverse"]
  | .es100 => common ++ derivatives ++ ["texture2D", "texture2DProj", "textureCube"] ++
      (if w.kind = .vertex then ["texture2DLod", "texture2DProjLod", "textureCubeLod"]
       else if w.has "GL_EXT_shader_texture_lod" then ["texture2DLodEXT", "texture2DProjLodEXT", "textureCubeLodEXT", "texture2DGradEXT", "texture2DProjGradEXT", "textureCubeGradEXT"] else [])

/-- A call of a built-in function with arguments of some types, if there is one. -/
def builtin? (w : Where) (name : String) (types : List GlslType) : Option BuiltinCall :=
  if !(builtinNames w).contains name then none else
  let f (result : GlslType) (lowered : String) (precision : Option Precision := none) : Option BuiltinCall := some { result, lowering := .function lowered, precision }
  let isNew := w.version = .es300
  /- Each argument behind the first is like it, or a scalar where `scalars` lets it be one. -/
  let alike (first : Nat) (scalars : Bool) (rest : List GlslType) (s : Scalar := .f32) : Bool :=
    rest.all (· = ofShape s first) || (scalars && rest.all (· = GlslType.scalar s))
  match name, types with
  | _, .sampler s :: rest =>
    if isNew then
      if name = "textureSize" then
        if rest = [.scalar .i32] then some { result := .vec (if s.dimension = .d3 ∨ s.isArrayed then 3 else 2) .i32, lowering := .size s, precision := some .high } else none
      else (lookupNames.lookup name).bind fun l => lookup? w s l rest
    else oldLookup? w name s rest
  | "atan", [y, x] => (floats? y).bind fun n => if x = y then f (ofShape .f32 n) "atan2" else none
  | "pow", [x, y] => if (floats? x).isSome ∧ x = y then f x "pow" else none
  | "mod", [x, y] => (floats? x).bind fun n => if alike n true [y] then f x "glsl:mod" else none
  | "min", [x, y] | "max", [x, y] => (shape? x).bind fun (s, n) => if s ≠ .bool ∧ (isNew ∨ s = .f32) ∧ alike n true [y] s then f x name else none
  | "clamp", [x, y, z] => (shape? x).bind fun (s, n) => if s ≠ .bool ∧ (isNew ∨ s = .f32) ∧ alike n true [y, z] s then f x name else none
  | "mix", [x, y, a] => (floats? x).bind fun n =>
      if x ≠ y then none
      else if a = ofShape .f32 n ∨ a = .scalar .f32 then f x "mix"
      else if isNew ∧ a = ofShape .bool n then f x "glsl:mix"
      else none
  | "step", [e, x] => (floats? x).bind fun n => if alike n true [e] then f x "step" else none
  | "smoothstep", [a, b, x] => (floats? x).bind fun n => if alike n true [a, b] then f x "smoothstep" else none
  | "length", [x] => (floats? x).bind fun _ => f (.scalar .f32) "length"
  | "distance", [x, y] => if (floats? x).isSome ∧ x = y then f (.scalar .f32) (if x = .scalar .f32 then "glsl:one:distance" else "distance") else none
  | "dot", [x, y] => if (floats? x).isSome ∧ x = y then f (.scalar .f32) (if x = .scalar .f32 then "glsl:*" else "dot") else none
  | "cross", [x, y] => if x = .vec 3 .f32 ∧ x = y then f x "cross" else none
  | "normalize", [x] => (floats? x).bind fun n => f x (if n = 1 then "glsl:one:normalize" else "normalize")
  | "faceforward", [n, i, r] => if (floats? n).isSome ∧ n = i ∧ i = r then f n (if n = .scalar .f32 then "glsl:one:faceForward" else "faceForward") else none
  | "reflect", [i, n] => if (floats? i).isSome ∧ n = i then f n (if n = .scalar .f32 then "glsl:one:reflect" else "reflect") else none
  | "refract", [i, n, eta] => if (floats? i).isSome ∧ n = i ∧ eta = .scalar .f32 then f n (if n = .scalar .f32 then "glsl:one:refract" else "refract") else none
  | "matrixCompMult", [.mat c r, .mat c' r'] => if c = c' ∧ r = r' then f (.mat c r) "glsl:matrixCompMult" else none
  | "any", [.vec _ .bool] | "all", [.vec _ .bool] => f (.scalar .bool) name
  | "not", [.vec n .bool] => f (.vec n .bool) "!"
  | "dFdx", [x] => (floats? x).bind fun _ => some { result := x, lowering := .derivative "dpdx" }
  | "dFdy", [x] => (floats? x).bind fun _ => some { result := x, lowering := .derivative "dpdy" }
  | "fwidth", [x] => (floats? x).bind fun _ => some { result := x, lowering := .derivative "fwidth" }
  | "modf", [x, i] => if (floats? x).isSome ∧ x = i then some { result := x, lowering := .modf } else none
  | "isnan", [x] | "isinf", [x] => (floats? x).bind fun n => f (ofShape .bool n) s!"glsl:{name}"
  | "floatBitsToInt", [x] => (floats? x).bind fun n => f (ofShape .i32 n) "bitcast" (some .high)
  | "floatBitsToUint", [x] => (floats? x).bind fun n => f (ofShape .u32 n) "bitcast" (some .high)
  | "intBitsToFloat", [x] => (shape? x).bind fun (s, n) => if s = .i32 then f (ofShape .f32 n) "bitcast" (some .high) else none
  | "uintBitsToFloat", [x] => (shape? x).bind fun (s, n) => if s = .u32 then f (ofShape .f32 n) "bitcast" (some .high) else none
  | "packSnorm2x16", [.vec 2 .f32] | "packUnorm2x16", [.vec 2 .f32] => f (.scalar .u32) s!"glsl:{name}" (some .high)
  | "packHalf2x16", [.vec 2 .f32] => f (.scalar .u32) "pack2x16float" (some .high)
  | "unpackSnorm2x16", [.scalar .u32] => f (.vec 2 .f32) "unpack2x16snorm" (some .high)
  | "unpackUnorm2x16", [.scalar .u32] => f (.vec 2 .f32) "unpack2x16unorm" (some .high)
  | "unpackHalf2x16", [.scalar .u32] => f (.vec 2 .f32) "unpack2x16float" (some .medium)
  -- As many columns as the row has components, each with those of the column.
  | "outerProduct", [.vec r .f32, .vec c .f32] => f (.mat c r) "glsl:outerProduct"
  | "transpose", [.mat c r] => f (.mat r c) "transpose"
  | "determinant", [.mat c r] => if c = r then f (.scalar .f32) "determinant" else none
  | "inverse", [.mat c r] => if c = r then f (.mat c r) "glsl:inverse" else none
  | _, [x] => match (ofOne w.version).lookup name with
    | some lowered => if (floats? x).isSome then f x lowered else match x with
      | .scalar .i32 | .vec _ .i32 => if isNew ∧ (name = "abs" ∨ name = "sign") then f x name else none
      | _ => none
    | none => none
  | _, [.vec n s, .vec m t] => (comparisons.lookup name).bind fun operator =>
      if n = m ∧ s = t ∧ (s ≠ .bool ∨ name = "equal" ∨ name = "notEqual") then f (.vec n .bool) operator else none
  | _, _ => none

end Shaders.Glsl
