import Shaders.Wgsl.Texel

/-!
# Textures and samplers

What a texture is that a shader has a handle to, with the addresses of its texels, and which texels a coordinate is near to (WGSL §6.6). What the properties of a sampler mean is said by the
texts of the interfaces that make one, WebGPU's §7.1 here. Sampling itself is in `Sample.lean`.
-/

namespace Shaders.Wgsl

open Raster.Real

/-! ## Textures -/

/-- One mip level of what a shader sees of a texture: “Each successive mip level contains a filtered version of the previous mip level at half the size (within rounding) of the previous mip level.” -/
structure Level where
  /-- “The extent of grid coordinates along each dimension. This is a function of mip level.” A dimension that the texture does not have is 1. -/
  size : Nat × Nat × Nat
  /-- The texels, the samples of each beside each other; then along x, y and z, and the layers last. -/
  texels : Array Texel
deriving Repr, Inhabited

/-- What a component of a texture's view is (WebGPU §6.2.1, `swizzle`). -/
inductive ViewChannel where
  /-- The component with this number of what the format gives. -/
  | component (index : Nat)
  | constant (is : Nat)
deriving DecidableEq, Repr, Inhabited

/-- “A texture is a collection of texels supporting special operations useful for rendering.” This is a view of one, with only the levels and layers that a shader can reach. -/
structure Image where
  layout : TexelFormatLayout
  /-- “The number of dimensions is 1, 2, or 3. Most textures use cartesian coordinates. Cube textures have six square faces, and are sampled with a three dimensional coordinate interpreted as a direction
  vector from the origin toward the cube centered on the origin.” -/
  dimension : Dimension := .d2
  /-- “An arrayed texture is a homogeneous array of grids of texels.” Of a cube, each face is a grid here, in the order +X, -X, +Y, -Y, +Z, -Z (WebGPU §6.2.1). -/
  layers : Nat := 1
  /-- “The number of samples, if the texture is multisampled.” -/
  samples : Nat := 1
  /-- “The mip level count is at least 1 for sampled textures and depth textures, and equal to 1 for storage textures. Mip level 0 contains a full size version of the texture.” -/
  levels : Array Level
  /-- Whether the format can be used with filtering (WebGPU §26.1). -/
  isFilterable : Bool := true
  /-- Whether it only stands for a texture that is not complete (OpenGL ES 3.0, §3.8.13), with the one color that such a texture has. -/
  isIncomplete : Bool := false
  swizzle : List ViewChannel := [.component 0, .component 1, .component 2, .component 3]
deriving Repr

instance : Inhabited Image := ⟨{ layout := default, levels := #[] }⟩

/-- “Each texel in a texture is associated with a unique logical texel address, which is an integer tuple having: A mip level in [0, mip level count). A number of components, controlled by the
dimensionality, with each component value in [0, S_i), where S_i is the size in the i'th component. An array index in [0, array size), if the texture is arrayed. Note that size is a function of mip
level. A sample index in [0, sample count), if the texture is multisampled.” The array index is the number of a grid here, with the face of a cube. -/
structure Address where
  level : Int := 0
  x : Int := 0
  y : Int := 0
  z : Int := 0
  layer : Int := 0
  sample : Int := 0
deriving DecidableEq, Hashable, Repr, Inhabited

/-- An address with another component. -/
def Address.set (a : Address) (axis : Nat) (i : Int) : Address :=
  if axis = 0 then { a with x := i } else if axis = 1 then { a with y := i } else { a with z := i }

namespace Image

def level? (t : Image) (i : Int) : Option Level := if i < 0 then none else t.levels[i.toNat]?

/-- The size of a mip level. -/
def size (t : Image) (level : Nat) : Nat × Nat × Nat := ((t.levels[level]?).map (·.size)).getD (1, 1, 1)

/-- “The 0-based texture array index. This value will be clamped to the range [0, textureNumLayers(t) - 1].” -/
def arraySize (t : Image) : Nat := if t.dimension = .cube then t.layers / 6 else t.layers

/-- Where a texel is in the array of its level: none if “the logical texel address is invalid”, because “any element of coords is outside the range [0, textureDimensions(t, level)) for the corresponding
element, or array_index is outside the range [0, textureNumLayers(t)), or level is outside the range [0, textureNumLevels(t)), or sample_index is outside the range [0, textureNumSamples(s))”. -/
def place? (t : Image) (a : Address) : Option Nat := do
  let level ← t.level? a.level
  let (w, h, d) := level.size
  let isInside (n : Int) (count : Nat) : Bool := 0 ≤ n ∧ n < count
  if isInside a.x w ∧ isInside a.y h ∧ isInside a.z d ∧ isInside a.layer t.layers ∧ isInside a.sample t.samples then
    some ((((a.layer.toNat * d + a.z.toNat) * h + a.y.toNat) * w + a.x.toNat) * t.samples + a.sample.toNat)
  else none

/-- The texel at an address. -/
def texel? (t : Image) (a : Address) : Option Texel := do (← t.level? a.level).texels[← t.place? a]?

/-- What a view makes of the four components of a texel. -/
def swizzled (t : Image) (all : List Approx) : List Approx := t.swizzle.map fun
  | .component i => all.getD i (.zero t.layout.value.1)
  | .constant n => if t.layout.value.1.isInteger then .ofInt n else .ofFloat (n : Dyadic)

/-- What a shader reads of the texel at an address (§6.6.1). -/
def read? (t : Image) (a : Address) : Option (List Approx) := (t.texel? a).map fun texel => t.swizzled (t.layout.read texel)

/-- The texture with another texel. -/
def set (t : Image) (a : Address) (texel : Texel) : Image := match t.place? a with
  | some i => { t with levels := t.levels.modify a.level.toNat fun l => { l with texels := l.texels.setIfInBounds i texel } }
  | none => t

/-- The size of a level of a texture with this size at level 0 (WebGPU §6.1, `Logical miplevel-specific texture extent`). The layers of a texture do not become fewer. -/
def sizeAt (size : Nat × Nat × Nat) (level : Nat) : Nat × Nat × Nat := (max 1 (size.1 >>> level), max 1 (size.2.1 >>> level), max 1 (size.2.2 >>> level))

/-- A texture whose texels are all the same bits. -/
def filled (layout : TexelFormatLayout) (dimension : Dimension) (size : Nat × Nat × Nat) (layers levels samples bits : Nat) : Image where
  layout; dimension; layers; samples
  levels := ((List.range levels).map fun i =>
    let own := sizeAt size i
    { size := own, texels := .replicate (own.1 * own.2.1 * own.2.2 * layers * samples) (.bits bits) }).toArray

end Image

/-! ## Samplers -/

/-- “Controls how texture boundaries and out-of-bounds coordinates are resolved. The addressing mode for each texture dimension can be set independently.” -/
inductive AddressMode where
  /-- WebGPU §7.1.1: “Texture coordinates are clamped between 0.0 and 1.0, inclusive.” -/
  | clampToEdge
  /-- WebGPU §7.1.1: “Texture coordinates wrap to the other side of the texture.” -/
  | «repeat»
  /-- WebGPU §7.1.1: “Texture coordinates wrap to the other side of the texture, but the texture is flipped when the integer part of the coordinate is odd.” -/
  | mirrorRepeat
deriving DecidableEq, Repr, Inhabited

/-- The texel for a place outside of a grid of `size` texels. -/
def AddressMode.wrap (mode : AddressMode) (size : Nat) (i : Int) : Int :=
  let n : Int := size
  match mode with
  | .clampToEdge => max 0 (min (n - 1) i)
  | .«repeat» => i % n
  | .mirrorRepeat => let k := i % (2 * n); if k < n then k else 2 * n - 1 - k

/-- “Controls which texels are accessed to produce the final result. Filtering can either use the nearest texel or interpolate between multiple texels.” -/
inductive FilterMode where
  /-- WebGPU §7.1.1: “Return the value of the texel nearest to the texture coordinates.” -/
  | nearest
  /-- WebGPU §7.1.1: “Select two texels in each dimension and return a linear interpolation between their values.” -/
  | linear
deriving DecidableEq, Repr, Inhabited

/-- “Controls the type of comparison done for comparison sampler.” The names are those of WebGPU's `GPUCompareFunction`. -/
inductive CompareFunction where
  | never
  | less
  | equal
  | lessEqual
  | greater
  | notEqual
  | greaterEqual
  | always
deriving DecidableEq, Repr, Inhabited

/-- “A sampler is an opaque handle that controls how texels are accessed from a sampled texture or a depth texture.” “Texel access is controlled via several properties of the sampler”. -/
structure SamplerState where
  addressModes : AddressMode × AddressMode × AddressMode := (.clampToEdge, .clampToEdge, .clampToEdge)
  /-- WebGPU §7.1.1: “Specifies the sampling behavior when the sampled area is smaller than or equal to one texel.” -/
  magnify : FilterMode := .nearest
  /-- WebGPU §7.1.1: “Specifies the sampling behavior when the sampled area is larger than one texel.” -/
  minify : FilterMode := .nearest
  /-- WebGPU §7.1.1: “Specifies behavior for sampling between mipmap levels.” -/
  mipmap : FilterMode := .nearest
  /-- “Controls the min and max levels of details that are accessed.” -/
  leastLevel : Dyadic := 0
  greatestLevel : Dyadic := 32
  /-- WebGPU §7.1.1: “When provided the sampler will be a comparison sampler with the specified GPUCompareFunction.” -/
  compare : Option CompareFunction := none
  /-- “Controls the maximum anisotropy value used by the sampler.” -/
  mostAnisotropy : Nat := 1
deriving Repr, Inhabited

/-- What a comparison gives, “1.0f for pass, or 0.0f for fail” (WebGPU §7.1.1), of a value beside the sampled one: “A provided value passes the comparison test if it is less than the sampled value”, and so
on. Between two numbers that are not known well enough it is one of both. -/
def CompareFunction.test (f : CompareFunction) (reference sampled : Approx) : Approx :=
  let ofBool : Bool → Approx := fun b => .ofFloat (if b then 1 else 0)
  let name := match f with
    | .less => "<"
    | .equal => "=="
    | .lessEqual => "<="
    | .greater => ">"
    | .notEqual => "!="
    | _ => ">="
  match f, reference, sampled with
  | .never, _, _ => ofBool false
  | .always, _, _ => ofBool true
  | _, .float a (some i) _, .float b (some j) _ =>
    let holds := compareBy name (a.compare b)
    if isDecided name i.low i.high j.low j.high then ofBool holds else .float (.finite (if holds then 1 else 0)) (some ⟨0, 1⟩) none
  | _, .float a _ _, .float b _ _ => .float (.finite (if compareBy name (a.compare b) then 1 else 0)) (some ⟨0, 1⟩) none
  | _, _, _ => .float (.finite 0) (some ⟨0, 1⟩) none

end Shaders.Wgsl
