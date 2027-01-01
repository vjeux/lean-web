import Shaders.Wgsl.Run.Task
import Shaders.Wgsl.Sample

/-!
# The texture built-in functions

WGSL §17.7, for the textures and samplers that a shader's variables are bound to: what each function reads and gives for the values of its arguments. A read of a texture that invocations write to goes
through the shared memory in `Group.lean`, which knows what races.
-/

namespace Shaders.Wgsl

open Raster.Real

/-- What a resource variable in the address space `handle` holds (§6.6): “a shader does not have direct access to the texel memory within a texture variable. Instead, access is mediated through an opaque
handle”. An external texture is an image too, that of the video frame in the color space that was asked for (WebGPU §6.4.1). -/
inductive Handle where
  | texture (is : Image)
  | external (is : Image)
  | sampler (is : SamplerState)
deriving Repr, Inhabited

namespace TextureCall

/-- The arguments of a call as what they are for, from the declaration that it has: “Parameter values must be valid for the respective texture types.” -/
structure Arguments where
  image : Image
  isExternal : Bool := false
  sampler : SamplerState := {}
  coordinates : Value := .array []
  /-- What stands behind the coordinates, in its order. -/
  rest : List Value := []
deriving Repr, Inhabited

/-- Whether the shader sees the texture as one of depths, for which its functions give one number (§6.6.6): “Depth textures only have one channel.” -/
def isDepth (types : List (Option Ty)) : Bool := types.any fun
  | some (.texture (.depth ..)) | some (.texture .depthMultisampled) => true
  | _ => false

/-- Whether a texture has an array index, which comes behind the coordinates. -/
def isArrayed (types : List (Option Ty)) : Bool := types.any fun
  | some (.texture (.sampled _ isArrayed _)) | some (.texture (.depth _ isArrayed)) | some (.texture (.storage _ isArrayed _ _)) => isArrayed
  | _ => false

/-- An integer with all that it can be. -/
private def integerOf : Value → Int × Int × Int
  | .scalar _ (.int n low high) => (n, low, high)
  | _ => (0, 0, 0)

private def integersOf : Value → List (Int × Int × Int)
  | .vec s all => all.map fun x => integerOf (.scalar s x)
  | v => [integerOf v]

private def numberOf (v : Value) : Sampling.Coordinate := ((Sampling.coordinatesOf v).head?).getD (0, none)

/-- “The 0-based texture array index to sample. This value will be clamped to the range [0, textureNumLayers(t) - 1].” -/
private def layerOf (t : Image) (v : Option Value) : List Int := match v with
  | none => [0]
  | some v =>
    let (n, low, high) := integerOf v
    let last : Int := (t.arraySize - 1 : Nat)
    let of (n : Int) : Int := max 0 (min last n)
    of n :: (Sampling.numbersFrom (of low) (of high - of low + 1).toNat).filter (· ≠ of n)

/-! ## Loading and storing (§17.7.4, §17.7.15) -/

/-- The addresses that the integers of a call can be: the one that is taken, and all others. -/
def addressesOf (dimension : Dimension) (coordinates : Value) (layer level sample : Option Value) : Address × List Address :=
  let all := integersOf coordinates
  let one (v : Option Value) : Int × Int × Int := (v.map integerOf).getD (0, 0, 0)
  let own (i : Nat) : Int × Int × Int := all.getD i (0, 0, 0)
  let _ := dimension
  let parts := [own 0, own 1, own 2, one layer, one level, one sample]
  let make (n : List Int) : Address := { x := n.getD 0 0, y := n.getD 1 0, z := n.getD 2 0, layer := n.getD 3 0, level := n.getD 4 0, sample := n.getD 5 0 }
  -- More than a few numbers are not gone through: then it can be any address, which an invalid one stands for.
  let isFew := parts.all fun (_, low, high) => high - low < 16
  let others := if isFew then parts.foldl (init := [[]]) fun (all : List (List Int)) (_, low, high) => all.flatMap fun a => (Sampling.numbersFrom low (high - low + 1).toNat).map (a ++ [·]) else [[-1]]
  (make (parts.map (·.1)), others.map make)

/-- What a load gives for an address that is not in the texture: “If the logical texel address is invalid, the built-in function returns one of: The data for some texel within bounds of the texture.
For non-depth textures, either: The vector (0,0,0,0) or (0,0,0,1) of the appropriate type, with the texture view swizzle applied, or The vector (0,0,0,0) or (0,0,0,1) of the appropriate type, without the
texture view swizzle applied. 0.0 for depth textures.” The first of them is taken; the bounds have them all, with any texel that the format can have. -/
def invalidTexel (t : Image) (isDepth : Bool) : List Approx :=
  let s := t.layout.value.1
  let zero : Approx := .zero s
  let one : Approx := if s.isInteger then .ofInt 1 else .ofFloat 1
  let others := if isDepth then [] else [[zero, zero, zero, one], t.swizzled [zero, zero, zero, zero], t.swizzled [zero, zero, zero, one]]
  (t.swizzled t.layout.extent :: others).foldl (fun sum all => (sum.zip all).map fun (x, y) => x.join s y) [zero, zero, zero, zero]

/-- “Reads a single texel from a texture without sampling or filtering.” “The unfiltered texel data.” -/
def load (t : Image) (isDepth : Bool) (addresses : Address × List Address) : List Approx :=
  let read (a : Address) : List Approx := (t.read? a).getD (invalidTexel t isDepth)
  (addresses.2.filter (· ≠ addresses.1)).foldl (fun sum a => (sum.zip (read a)).map fun (x, y) => x.join t.layout.value.1 y) (read addresses.1)

/-- The texel at an address, and zeros where there is none. A texture that is not complete in the sense of OpenGL ES has one texel, which is at every address. -/
def fetch (t : Image) (address : Address) : List Approx :=
  (t.read? (if t.isIncomplete then {} else address)).getD (List.replicate 4 (.zero t.layout.value.1))

/-- The arguments of `textureLoad` and `textureStore` behind the texture: “coords: The 0-based texel coordinate. array_index: The 0-based texture array index. level: The mip level, with level 0 containing
a full size version of the texture. sample_index: The 0-based sample index of the multisampled texture.” `value` is the last one of `textureStore`. -/
def loadArguments (t : Image) (types : List (Option Ty)) (all : List Value) : Address × List Address :=
  let (layer, rest) := if isArrayed types then (all[1]?, all.drop 2) else (none, all.drop 1)
  let isMultisampled := types.any fun | some (.texture (.multisampled _)) | some (.texture .depthMultisampled) => true | _ => false
  addressesOf t.dimension (all.headD (.array [])) layer (if isMultisampled then none else rest.head?) (if isMultisampled then rest.head? else none)

/-- The value that a list of numbers is for the type of the result: a vector, or a depth alone. -/
def ofResult (s : Scalar) (isDepth : Bool) (all : List Approx) : Value := if isDepth then .scalar s (all.headD (.any s)) else .vec s all

/-! ## Queries (§17.7.1, §17.7.5 to §17.7.7) -/

private def u32 (n : Nat) : Approx := .ofInt n

/-- “Returns the dimensions of a texture, or texture's mip level in texels.” “That is, the result provides the integer bounds on the coordinates of the logical texel address, excluding the mip level count, array
size, and sample count. For textures based on cubes, the results are the dimensions of each face of the cube. Cube faces are square, so the x and y components of the result are equal.” “If level is outside
the range [0, textureNumLevels(t)) then an indeterminate value for the return type may be returned.” “If omitted, the dimensions of level 0 are returned.” -/
def dimensions (t : Image) (level : Option Value) : Value :=
  let (n, low, high) := (level.map integerOf).getD (0, 0, 0)
  let of (n : Int) : Option Value := (t.level? n).map fun l =>
    let (w, h, d) := l.size
    match t.dimension with
    | .d1 => .scalar .u32 (u32 w)
    | .d3 => .vec .u32 [u32 w, u32 h, u32 d]
    | _ => .vec .u32 [u32 w, u32 h]
  let any : Value := match t.dimension with
    | .d1 => .scalar .u32 (.any .u32)
    | .d3 => .vec .u32 (List.replicate 3 (.any .u32))
    | _ => .vec .u32 (List.replicate 2 (.any .u32))
  if high - low ≥ 64 then ((of n).getD any).unsure
  else (Sampling.numbersFrom low (high - low + 1).toNat).foldl (fun v i => if i = n then v else v.join ((of i).getD any)) ((of n).getD any)

/-- The functions that ask what a texture is, and access no texel. -/
def query (name : String) (t : Image) (rest : List Value) : Option Value := match name with
  | "textureDimensions" => some (dimensions t rest.head?)
  -- “If the texture is based on cubes, returns the number of cubes in the cube arrayed texture. Otherwise returns the number of layers (homogeneous grids of texels) in the arrayed texture.”
  | "textureNumLayers" => some (.scalar .u32 (u32 t.arraySize))
  -- “The mip level count for the texture.”
  | "textureNumLevels" => some (.scalar .u32 (u32 t.levels.size))
  -- “The sample count for the multisampled texture.”
  | "textureNumSamples" => some (.scalar .u32 (u32 t.samples))
  | _ => none

/-! ## Sampling (§17.7.2, §17.7.3, §17.7.8 to §17.7.14) -/

/-- The arguments of a function that samples, behind the texture, the sampler and the coordinates. -/
structure Sampled where
  layers : List Int := [0]
  offset : List Int := []
  /-- The other arguments, in their order. -/
  rest : List Value := []
deriving Repr, Inhabited

/-- “offset: The optional texel offset”, which is the last argument and the only vector of integers behind the coordinates. -/
def sampledOf (t : Image) (types : List (Option Ty)) (all : List Value) : Sampled :=
  let (layer, all) := if isArrayed types then (all.head?, all.drop 1) else (none, all)
  let isOffset : Value → Bool := fun | .vec s _ => s.isInteger | _ => false
  { layers := layerOf t layer, offset := ((all.find? isOffset).map fun v => (integersOf v).map (·.1)).getD [], rest := all.filter (!isOffset ·) }

/-- Do something for each grid that an array index can name, and join what it gives. -/
private def overLayers (s : Scalar) (layers : List Int) (f : Int → List Approx) : List Approx := match layers with
  | [] => f 0
  | first :: others => others.foldl (fun sum n => (sum.zip (f n)).map fun (x, y) => x.join s y) (f first)

/-- The level of detail that is asked for: “The mip level, with level 0 containing a full size version of the texture. For the functions where level is a f32, fractional values may interpolate between two
levels if the format is filterable according to the Texture Format Capabilities.” -/
def explicitDetail (t : Image) (v : Value) : Sampling.Detail :=
  let (value, range) := numberOf v
  let whole (x : Dyadic) : Dyadic := if t.isFilterable then x else (floor (x + twoTo (-1)) : Dyadic)
  { value := whole value, range := (range.getD ⟨-1000, 1000⟩).rising whole }

/-- “The bias to apply to the mip level before sampling. This value will be clamped in the range [-16.0, 15.99].” -/
def biasOf (v : Option Value) : Dyadic := match v with
  | none => 0
  | some v => greatest (-16) (least (ofRat 40 (1599 / 100)).middle (numberOf v).1)

/-- The sizes of level 0 along the coordinates, for a level of detail. On a cube the three coordinates are a direction, whose longest part is half of an edge. -/
def sizesOf (t : Image) : List Nat :=
  let (w, h, d) := t.size 0
  if t.dimension = .cube then [w, w, w] else [w, h, d]

/-- “Samples a texture.” `gradients` are the derivatives of the coordinates, for a function that does not get its level of detail in another way: “ddx: The x direction derivative vector used to compute the
sampling locations.” “ddy: The y direction derivative vector used to compute the sampling locations.” -/
def sample (name : String) (t : Image) (s : SamplerState) (types : List (Option Ty)) (coordinates : Value) (all : List Value) (gradients : Option (List Dyadic × List Dyadic)) : Value :=
  let a := sampledOf t types all
  -- OpenGL ES 3.0, §3.9.2.1: of a texture that is not complete.
  if t.isIncomplete then
    let type := t.layout.value.1
    if name.startsWith "textureSampleCompare" ∨ isDepth types then .scalar .f32 (.ofFloat 0) else .vec type [.zero type, .zero type, .zero type, if type.isInteger then .ofInt 1 else .ofFloat 1] else
  let coordinates := Sampling.coordinatesOf coordinates
  -- Where nothing is known of a coordinate, the bounds are those of any texel, on whatever layer.
  let layers := if Sampling.isUnknown coordinates then a.layers.take 1 else a.layers
  let depth := isDepth types
  let isCompared := name.startsWith "textureSampleCompare" ∨ name = "textureGatherCompare"
  -- “Each sampled texel is compared against the reference value using the comparison operator defined by the sampler_comparison, resulting in either a 0 or 1 value for each texel.”
  let reference : Approx := match a.rest.head? with
    | some (.scalar _ x) => x
    | _ => .any .f32
  let read (address : Address) : List Approx :=
    if isCompared then
      -- What is compared is the depth of the texture, and the swizzle of the view is one of (result, 0, 0, 1). Neither text says which of the two comes first; Chromium and WebGPU's suite have it so
      -- (`docs/open-points.md`, WebGPU §6.2.1).
      let depth := ((t.texel? address).bind fun texel => (t.layout.read texel).head?).getD (.any .f32)
      (t.swizzled [(s.compare.getD .always).test reference depth, .ofFloat 0, .ofFloat 0, .ofFloat 1]).take 1
    else (t.read? address).getD (List.replicate 4 (.any t.layout.value.1))
  let anywhere : List Approx := if isCompared then [.float (.finite 0) (some ⟨0, 1⟩) none] else t.swizzled t.layout.extent
  if name.startsWith "textureGather" then
    -- “For non-depth textures, a zero-based component parameter specifies the channel to use.” “Yield scalar value v[component] when the texel value is v.” A format without the channel has 0 or 1 there.
    let component := if depth ∨ isCompared then 0 else ((a.rest.getLast?.map fun v => (integerOf v).1).getD 0).toNat
    let type := if isCompared then Scalar.f32 else t.layout.value.1
    .vec type (overLayers type layers fun layer => Sampling.gather t s coordinates layer a.offset (fun address => (read address).getD component (.any type)) (anywhere.getD component (.any type)))
  else
    let ofDerivatives (dx dy : List Dyadic) (bias : Dyadic) : Sampling.Detail × Sampling.Footprint :=
      Sampling.Footprint.ofDerivatives (sizesOf t) dx dy (if t.dimension = .cube then 1 else max s.mostAnisotropy 1) bias
    -- GLSL ES compares with a level, with a bias and with gradients too (its §8.8), which WGSL has no functions for.
    let rest := if isCompared then a.rest.drop 1 else a.rest
    let (detail, footprint) : Option Sampling.Detail × Sampling.Footprint := match name with
      | "textureSampleLevel" | "textureSampleCompareLod" => (rest.head?.map (explicitDetail t), {})
      -- “textureSampleCompareLevel always samples texels from mip level 0.”
      | "textureSampleCompareLevel" => (none, {})
      | "textureSampleGrad" | "textureSampleCompareGrad" => match rest with
        | [dx, dy] =>
          let (d, f) := ofDerivatives ((Sampling.coordinatesOf dx).map (·.1)) ((Sampling.coordinatesOf dy).map (·.1)) 0
          (some d, f)
        | _ => (none, {})
      | _ => match gradients with
        | some (dx, dy) =>
          let (d, f) := ofDerivatives dx dy (biasOf (if name = "textureSampleBias" ∨ name = "textureSampleCompareBias" then rest.head? else none))
          (some d, f)
        | none => (none, {})
    let count := if isCompared ∨ depth then 1 else 4
    -- Only GLSL ES samples a texture of integers, which has no filter but the nearest texel.
    let type := if isCompared ∨ depth then Scalar.f32 else t.layout.value.1
    let result := overLayers type layers fun layer => Sampling.run t s coordinates layer a.offset detail count read anywhere footprint
    -- “Filtering should behave as usual, however it may be computed with lower precision or not mix results at all.” (WebGPU §7.1.1) What texels give 0 or 1 have a blend between them.
    ofResult type (isCompared || depth) result

/-- “Samples a texture view at its base level, with texture coordinates clamped to the edge as described below.” “Before sampling, the given coordinates will be clamped to the rectangle [ half_texel, 1 -
half_texel ] where half_texel = vec2(0.5) / vec2<f32>(textureDimensions(t))”, so that “independent of the sampler’s addressing and filter modes, wrapping will not occur.” For an external texture the sampler can be used before or after the conversion of its colors (WebGPU §6.5): the bounds have
every blend of the texels that are near. -/
def sampleBaseClampToEdge (t : Image) (s : SamplerState) (coordinates : Value) : Value :=
  let (w, h, _) := t.size 0
  let clamped := ((Sampling.coordinatesOf coordinates).zip [w, h]).map fun (c, n) =>
    let half := quotient 64 (twoTo (-1)) (n : Dyadic)
    let of (x : Dyadic) : Dyadic := greatest half.middle (least (1 - half.middle) x)
    (of c.1, c.2.map (·.rising of))
  .vec .f32 (Sampling.run t { s with addressModes := (.clampToEdge, .clampToEdge, .clampToEdge) } clamped 0 [] none 4 (fun a => (t.read? a).getD (List.replicate 4 (.any .f32))) (t.swizzled t.layout.extent))

/-- Which functions need the coordinates of the other invocations of a quad: “Partial derivatives of the fragment coordinate are computed implicitly as part of operation of the following built-in functions:
textureSample, textureSampleBias, and textureSampleCompare.” (§15.6.2) “For these, the derivatives help determine the mip levels of texels to be sampled, or in the case of textureSampleCompare, sampled and
compared against a reference value.” -/
def needsQuad (name : String) : Bool := name ∈ ["textureSample", "textureSampleBias", "textureSampleCompare", "textureSampleCompareBias"]

/-- What a function gives that only reads. `gradients` are those of `needsQuad`. -/
def read (name : String) (handles : String → Option Handle) (types : List (Option Ty)) (all : List Item) (gradients : Option (List Dyadic × List Dyadic) := none) : Evaluated Value :=
  let values := all.filterMap fun | .value v => some v | _ => none
  let held := all.filterMap fun | .handle n => handles n | _ => none
  let image? := held.findSome? fun | .texture t | .external t => some t | _ => none
  let sampler := (held.findSome? fun | .sampler s => some s | _ => none).getD {}
  -- The component of a gather stands in front of the texture, and goes behind the others here.
  let values := match types with
    | some (.scalar _) :: _ => values.drop 1 ++ values.take 1
    | _ => values
  match image? with
  | none => .error (.unsupported s!"the function {name} without its texture")
  | some t =>
    if let some v := query name t values then .ok v
    else match name, values with
      | "textureLoad", all => .ok (ofResult t.layout.value.1 (isDepth types) (load t (isDepth types) (loadArguments t types all)))
      -- `texelFetch` of GLSL ES, for which WebGL 2.0 (§6.12) has one answer where there is no texel.
      | "textureFetch", all => .ok (.vec t.layout.value.1 (fetch t (loadArguments t types all).1))
      | "textureSampleBaseClampToEdge", [c] => .ok (sampleBaseClampToEdge t sampler c)
      | _, c :: rest => .ok (sample name t sampler types c rest gradients)
      | _, [] => .error (.unsupported s!"the function {name}")

/-- “Writes a single texel to a texture.” “The new texel value. value is converted using the inverse channel transfer function.” “If the logical texel address is invalid, the built-in function will not be
executed.” Where the address could be another one, no other texel is marked, and the result says so. -/
def store (t : Image) (types : List (Option Ty)) (all : List Value) : Image × Address × Bool :=
  let (address, others) := loadArguments t types all.dropLast
  let texel := match all.getLast? with
    | some (.vec _ parts) => t.layout.write parts
    | _ => .codes (t.layout.channels.map fun (_, _, c) => c.any)
  (t.set address texel, address, others.all (· = address))

end TextureCall

end Shaders.Wgsl
