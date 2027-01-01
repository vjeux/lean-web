import Shaders.Wgsl.Check.Program
import Shaders.Wgsl.Run.Dispatch

/-!
# Tests of textures in shaders

The functions of WGSL §17.7, called by shaders with small textures whose texels are known.
-/

namespace Shaders.Test.Wgsl.Texture

open Shaders.Wgsl Raster.Real

/-- The number that is taken for a scalar. -/
def taken : Approx → Rat
  | .float (.finite x) _ _ => x.toRat
  | .int n _ _ => n
  | _ => -99

/-! ## Textures in shaders -/

/-- A texture of `r32float` with its texels, level by level. -/
def image (size : Nat × Nat × Nat) (levels : List (List Rat)) (dimension : Dimension := .d2) (layers : Nat := 1) : Image where
  layout := .ofFormat .r32float
  dimension; layers
  levels := (levels.zipIdx.map fun (texels, i) => ({ size := Image.sizeAt size i, texels := (texels.map fun q => .bits (binary32.bitsOf (ofRat 60 q).middle)).toArray } : Level)).toArray

/-- What a fragment shader gives in the four invocations of a quad for an expression that has the texture `t`, the sampler `s` and the coordinate `p`: the numbers that are taken, with their bounds. -/
def sampled (type expression : String) (t : Image) (s : SamplerState) (at_ : List (Rat × Rat)) : Option (List (List (Rat × Option (Rat × Rat)))) :=
  let sampler := if s.compare.isSome then "sampler_comparison" else "sampler"
  let text := s!"@group(0) @binding(0) var t: {type}; @group(0) @binding(1) var s: {sampler};
    @fragment fn main(@location(0) p: vec2f) -> @location(0) vec4f \{ return vec4f({expression}); }"
  match createModule text with
  | .error _ => none
  | .ok c => match createStage c.program "main" with
    | .error _ => none
    | .ok stage =>
      let number (q : Rat) : Approx := .ofFloat (ofRat 60 q).middle
      let o := invoke stage (at_.map fun (x, y) => { located := [(0, .vec .f32 [number x, number y])] }) [] {} [("t", .texture t), ("s", .sampler s)]
      if o.stopped.isSome then none
      else o.results.toList.mapM fun
        | some (.vec _ all) => some (all.map fun x => (taken x, match x with | .float _ (some i) _ => some (i.low.toRat, i.high.toRat) | _ => none))
        | _ => none

/-- The first number of the first invocation. -/
def first (type expression : String) (t : Image) (s : SamplerState) (p : Rat × Rat) : Option (Rat × Option (Rat × Rat)) :=
  (sampled type expression t s (List.replicate 4 p)).bind fun all => all.head?.bind (·.head?)

private def linear : SamplerState := { magnify := .linear, minify := .linear, mipmap := .linear }
private def small : Image := image (2, 2, 1) [[0, 10, 20, 30], [50]]

/-- Expressions with the texture `small`, whose texels are 0 and 10 above 20 and 30, with one of 50 in the next level, and the number that each gives with its bounds. -/
def samples : List (String × SamplerState × (Rat × Rat) × Rat × Option (Rat × Rat)) := [
    ("textureSampleLevel(t, s, p, 0)", {}, (3 / 4, 1 / 4), 10, some (10, 10)), ("textureSampleLevel(t, s, p, 0)", linear, (1 / 2, 1 / 2), 15, some (0, 30)),
    ("textureSampleLevel(t, s, p, 1)", {}, (3 / 4, 1 / 4), 50, some (50, 50)), ("textureSampleLevel(t, s, p, 0.5)", linear, (1 / 2, 1 / 2), 65 / 2, some (0, 50)),
    -- On the border of two texels either is as near.
    ("textureSampleLevel(t, s, p, 0)", {}, (1 / 2, 1 / 4), 10, some (0, 10)),
    ("textureSampleLevel(t, s, p, 0, vec2i(1, 0))", { addressModes := (.«repeat», .clampToEdge, .clampToEdge) }, (3 / 4, 1 / 4), 0, some (0, 0)),
    ("textureSampleLevel(t, s, p, 9)", {}, (1 / 4, 1 / 4), 50, some (50, 50)), ("textureSampleLevel(t, s, p, 0)", { leastLevel := 1 }, (1 / 4, 1 / 4), 50, some (50, 50)),
    -- Exactly in the middle of a texel its neighbors have no share, but may be selected; nothing wraps to the other side.
    ("textureSampleBaseClampToEdge(t, s, p)", { addressModes := (.«repeat», .«repeat», .«repeat») }, (0, 1), 20, some (20, 20)),
    ("textureSampleBaseClampToEdge(t, s, p)", { addressModes := (.«repeat», .«repeat», .«repeat»), magnify := .linear }, (0, 1), 20, some (0, 30)),
    ("textureLoad(t, vec2u(p * 4), 0)", {}, (1 / 4, 1 / 4), 30, some (30, 30)), ("textureLoad(t, vec2i(0, 1), 0)", {}, (0, 0), 20, some (20, 20)),
    ("f32(textureDimensions(t, 1).x * 10 + textureNumLevels(t))", {}, (0, 0), 12, some (12, 12)),
    -- All invocations have the same coordinates, so that the area is less than a texel, but any level is allowed.
    ("textureSample(t, s, p)", {}, (3 / 4, 1 / 4), 10, some (10, 50)), ("textureSampleGrad(t, s, p, vec2f(1, 0), vec2f(0, 0.25))", {}, (3 / 4, 1 / 4), 50, some (10, 50))
  ]

/-- spec 067 FR9: a sampled value is the one of exact numbers, between those of all texels that can have been selected. -/
def textures_are_sampled : Bool := samples.all fun (expression, s, p, value, range) => first "texture_2d<f32>" expression small s p = some (value, range)

#guard textures_are_sampled

/-- spec 067 FR9: a gather has its four texels in the order that §17.7.2 says, and a comparison is 0 or 1 for each. -/
def gathers_have_their_order : Bool :=
  let all (type expression : String) (s : SamplerState) (numbers : List Rat) : Bool :=
    (sampled type expression small s (List.replicate 4 (1 / 2, 1 / 2))).bind (·.head?) == some (numbers.map fun n => (n, some (n, n)))
  let depth (expression : String) (s : SamplerState) (p : Rat × Rat) (is : Rat × Option (Rat × Rat)) : Bool := first "texture_depth_2d" expression small s p == some is
  all "texture_2d<f32>" "textureGather(0, t, s, p)" {} [20, 30, 10, 0] && all "texture_2d<f32>" "textureGather(3, t, s, p)" {} [1, 1, 1, 1] &&
  all "texture_depth_2d" "textureGatherCompare(t, s, p, 15)" { compare := some .less } [1, 1, 0, 0] &&
  depth "textureSampleCompareLevel(t, s, p, 15)" { compare := some .less, magnify := .linear } (1 / 2, 1 / 2) (1 / 2, some (0, 1)) &&
  depth "textureSampleCompareLevel(t, s, p, 5)" { compare := some .greaterEqual } (1 / 4, 1 / 4) (1, some (1, 1))

#guard gathers_have_their_order

/-- spec 067 FR9, FR13: where nothing is known of a coordinate, any texel can be selected. The bounds are then those that the format has, through the swizzle, however many texels there are, and the number that is taken stays. -/
def unknown_coordinates_select_anything : Bool :=
  -- A coordinate of 0 / 0 is any number (§15.7.2, “the implementation may assume that NaNs and infinities are not present”).
  let unknown := "(p / (p - p))"
  let of (layout : TexelFormatLayout) (swizzle : List ViewChannel) (size : Nat) (expression : String) : Option (List (Option (Rat × Rat))) :=
    let t : Image := { Image.filled layout .d2 (size, size, 1) 2 1 1 0 with swizzle }
    ((sampled "texture_2d_array<f32>" expression t {} (List.replicate 4 (1 / 2, 1 / 2))).bind (·.head?)).map (·.map (·.2))
  let same : List ViewChannel := [.component 0, .component 1, .component 2, .component 3]
  let unorm := some (0, 1)
  [1, 4, 300].all fun size =>
    of (.ofFormat .rg8unorm) same size s!"textureSampleLevel(t, s, {unknown}, 0, 0)" = some [unorm, unorm, some (0, 0), some (1, 1)] ∧
    of (.ofFormat .rg8unorm) same size s!"textureGather(0, t, s, {unknown}, 1)" = some [unorm, unorm, unorm, unorm] ∧
    of (.ofFormat .rg8unorm) same size s!"textureGather(3, t, s, {unknown}, 1)" = some (.replicate 4 (some (1, 1))) ∧
    of (.ofFormat .rgba8snorm) [.component 2, .constant 1, .component 0, .constant 0] size s!"textureSampleLevel(t, s, {unknown}, 0, 0)" = some [some (-1, 1), some (1, 1), some (-1, 1), some (0, 0)] ∧
    of (.ofFormat .r32float) same size s!"textureSampleLevel(t, s, {unknown}, 0, 0)" = some [none, some (0, 0), some (0, 0), some (1, 1)]

#guard unknown_coordinates_select_anything

/-- spec 067 FR9: a comparison is of the texture's own depth, and the swizzle of the view is one of its result (`docs/open-points.md`, WebGPU §6.2.1). -/
def comparisons_come_before_the_swizzle : Bool :=
  let deep (swizzle : List ViewChannel) : Image := { image (1, 1, 1) [[1 / 4]] with swizzle }
  let less : SamplerState := { compare := some .less }
  let greater : SamplerState := { compare := some .greater }
  let of (swizzle : List ViewChannel) (s : SamplerState) : Option Rat := (first "texture_depth_2d" "textureSampleCompareLevel(t, s, p, 0.5)" (deep swizzle) s (1 / 2, 1 / 2)).map (·.1)
  let same := [.component 0, .component 1, .component 2, .component 3]
  of same less = some 0 ∧ of same greater = some 1 ∧ of (.replicate 4 (.constant 0)) greater = some 0 ∧ of (.replicate 4 (.constant 1)) less = some 1 ∧
  of (.replicate 4 (.component 1)) greater = some 0 ∧ of (.replicate 4 (.component 3)) less = some 1

#guard comparisons_come_before_the_swizzle

/-- spec 067 FR9: a pixel that is four texels wide and one high has four samples at level 0 with an anisotropy of 4, two at level 1 with 2, and one at level 2 without (`EXT_texture_filter_anisotropic`). -/
def pixels_have_a_footprint : Bool :=
  let of (most : Nat) : Int × Nat :=
    let (detail, footprint) := Sampling.Footprint.ofDerivatives [16, 16] [twoTo (-2), 0] [0, twoTo (-4)] most
    (roundEven (detail.value * 16), footprint.samples)
  of 1 = (32, 1) ∧ of 2 = (16, 2) ∧ of 4 = (0, 4) ∧ of 16 = (0, 4) ∧
  -- The mean of the four texels beside each other, where one sample alone has the third one.
  let row : Image := image (4, 1, 1) [[0, 10, 20, 90]]
  let wide (most : Nat) : Option Rat := (first "texture_2d<f32>" "textureSampleGrad(t, s, p, vec2f(1, 0), vec2f(0, 0.25))" row { mostAnisotropy := most } (1 / 2, 1 / 2)).map (·.1)
  wide 4 = some 30 ∧ wide 1 = some 20

#guard pixels_have_a_footprint

/-- spec 067 FR9: a direction selects a face of a cube, and an array index one of the layers, held to those that are there. -/
def cubes_and_arrays_are_sampled : Bool :=
  let cube := image (1, 1, 1) [[0, 1, 2, 3, 4, 5]] .cube 6
  let layers := image (1, 1, 1) [[7, 8, 9]] .d2 3
  let onCube := [("vec3f(1, 0, 0)", (0, 0, 0)), ("vec3f(0, -3, 1)", (3, 3, 3)), ("vec3f(0.5, 0, -1)", (5, 5, 5)),
    -- Two axes are as long, and either face is allowed.
    ("vec3f(0, 1, 1)", ((4, 2, 4) : Rat × Rat × Rat))]
  let onLayer := [("1", (8 : Rat)), ("-5", 7), ("99u", 9)]
  onCube.all (fun (direction, (n, low, high)) => first "texture_cube<f32>" s!"textureSampleLevel(t, s, {direction}, 0)" cube {} (0, 0) == some (n, some (low, high))) &&
  onLayer.all (fun (index, n) => first "texture_2d_array<f32>" s!"textureSampleLevel(t, s, p, {index}, 0)" layers {} (0, 0) == some (n, some (n, n))) &&
  first "texture_2d_array<f32>" "f32(textureNumLayers(t))" layers {} (0, 0) == some (3, some (3, 3)) && first "texture_cube<f32>" "f32(textureDimensions(t).y)" cube {} (0, 0) == some (1, some (1, 1))

#guard cubes_and_arrays_are_sampled

/-- What a compute shader does to a storage texture of `r32uint` with four texels, which has 1, 2, 3 and 4 before. -/
def stored (body : String) (access : String := "read_write") : Option (List DynamicError × List Nat) :=
  let text := s!"@group(0) @binding(0) var t: texture_storage_2d<r32uint, {access}>; @compute @workgroup_size(4) fn main(@builtin(local_invocation_index) i: u32) \{ {body} }"
  let t : Image := { layout := .ofFormat .r32uint, levels := #[{ size := (2, 2, 1), texels := #[.bits 1, .bits 2, .bits 3, .bits 4] }] }
  match createModule text with
  | .error _ => none
  | .ok c => (createStage c.program "main").toOption.bind fun stage =>
    let o := dispatch stage (1, 1, 1) [] {} [("t", .texture t)]
    if o.stopped.isSome then none else (o.textures.lookup "t").map fun t => (o.errors, ((t.levels[0]?).map fun l => l.texels.toList.map t.layout.bitsOf).getD [])

/-- spec 067 FR9: texels are written and read by several invocations, a store outside of the texture is not executed, and `textureBarrier` orders the accesses to texels. -/
def texels_are_shared : Bool :=
  stored "textureStore(t, vec2u(i % 2, i / 2), vec4u(i * 10));" = some ([], [0, 10, 20, 30]) ∧
  stored "textureStore(t, vec2u(i, 7), vec4u(9));" = some ([], [1, 2, 3, 4]) ∧
  stored "let x = textureLoad(t, vec2u(i % 2, i / 2)).x; textureStore(t, vec2u(i % 2, i / 2), vec4u(x * 2));" = some ([], [2, 4, 6, 8]) ∧
  stored "if i == 0 { textureStore(t, vec2u(0), vec4u(8)); } textureBarrier(); let x = textureLoad(t, vec2u(0)).x; if i == 3 { textureStore(t, vec2u(1), vec4u(x)); }" = some ([], [8, 2, 3, 8]) ∧
  (stored "if i == 0 { textureStore(t, vec2u(0), vec4u(8)); } let x = textureLoad(t, vec2u(0)).x; if i == 3 { textureStore(t, vec2u(1), vec4u(x)); }").map (·.1) = some [.dataRace "t"]

#guard texels_are_shared

end Shaders.Test.Wgsl.Texture
