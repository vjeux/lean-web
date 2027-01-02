import Shaders.Gles.State
import Shaders.Glsl.Derivative

/-!
# Texture functions

What the functions of GLSL ES 3.00 §8.8 ask of a texture, and what they give. The units are those of GLSL ES 3.00; one of OpenGL ES 3.0 has its name in front.
-/

namespace Shaders.Glsl

open Raster.Real
open Shaders.Gles (Detail Lookup Real' Texture Parameters Internal)

/-- What a name of a texture function has in it: `textureProjLodOffset` is a lookup with projection, an explicit level and an offset [8.8/50, 55 to 59, 60, 65 to 73, 77 to 93, 94 to 123]. -/
structure Form where
  isProjected : Bool
  hasLevel : Bool
  hasGradients : Bool
  hasOffset : Bool
  isFetch : Bool
  isSize : Bool

def formOf (name : String) : Form :=
  let parts := name.splitOn "Proj"
  let has (part : String) : Bool := (name.splitOn part).length > 1
  { isProjected := parts.length > 1, hasLevel := has "Lod", hasGradients := has "Grad", hasOffset := has "Offset", isFetch := has "Fetch", isSize := name = "textureSize" }

/-- Whether an undefined result comes of it [8.8/10, 13, 27 to 30]. -/
private def undefined (t : Ty) : Value := t.ofScalars (List.replicate t.size (match t.basic? with
  | some .int => .any .i32
  | some .uint => .any .u32
  | _ => .any .f32))

/-- A number as a coordinate. -/
private def real (x : Approx) : Real' := match x with
  | .float (.finite v) range _ => (v, range)
  | .int n low high => ((n : Dyadic), some ⟨(low : Dyadic), (high : Dyadic)⟩)
  | _ => (0, none)

private def rangeOf (x : Approx) : Interval := let (v, i) := real x; i.getD ⟨least v (-10000), greatest v 10000⟩

/-- Whether a sampler may look at a texture of a format, by the table: one for floating point numbers at these and at normalized integers, and one for integers at those of its kind [8.8/6, 7, 9 to 19]. One for shadows needs a
depth texture whose comparisons are turned on, and any other one a depth texture where they are not [8.8/25, 27 to 30; OpenGL ES 3.0: 2.12.9.4/16 to 20; 3.9.2.1/17, 22 to 26]. -/
def Internal.fits (isShadow : Bool) (of : Basic) (format : Internal) (s : Parameters) : Bool :=
  let isDepth := Gles.isDepthBase format.base
  let isComparing := s.enum "TEXTURE_COMPARE_MODE" ≠ "NONE"
  if isShadow then isDepth && isComparing
  else if isDepth then of = .float && !isComparing
  else match of with
    | .int => format.isInteger && format.isSigned
    | .uint => format.isInteger && !format.isSigned
    | _ => !format.isInteger

/-- The target of the textures that a sampler is for [8.8/3, 4]. -/
def Shape.target : Shape → Gles.Enumerant
  | .d2 => "TEXTURE_2D"
  | .d3 => "TEXTURE_3D"
  | .cube => "TEXTURE_CUBE_MAP"
  | .d2Array => "TEXTURE_2D_ARRAY"

/-- How many of the components of `P` are coordinates on an array of texels. -/
def Shape.coordinates : Shape → Nat
  | .d2 | .d2Array => 2
  | _ => 3

/-- The result of a lookup in the type of the function [8.8/20 to 24]. -/
private def given (t : Ty) (all : List Approx) : Value := t.ofScalars ((List.range t.size).map fun i => all.getD i (.any .f32))

/-- One texel by its place, without a filter, a wrap mode or a limit of its level, and with an offset [8.8/65 to 72; OpenGL ES 3.0: 2.12.9.2/1 to 16]. -/
private def fetched (t : Texture) (s : Parameters) (shape : Shape) (all : List Value) (offset : List Int) : Option (List Approx) := do
  let number (x : Approx) : Option Int := match x with | .int n low high => if low = high then some n else none | _ => none
  let p ← (scalarsOf (all.headD (.array []))).mapM number
  let lod ← (all[1]?).bind fun v => ((scalarsOf v).head?).bind number
  let level := (t.baseLevel : Int) + lod
  if level < t.baseLevel ∨ level > t.lastLevel ∨ !t.isComplete s then none
  if level ≠ t.baseLevel ∧ !Texture.isMipmapped (s.enum "TEXTURE_MIN_FILTER") then none
  let size := (t.image 0 level.toNat).size
  -- The layer of an array texture has no offset [8.8/62].
  let moved : List Int := p.zipIdx.map fun ((n : Int), i) => if i < shape.coordinates then n + offset.getD i 0 else n
  let isInside := (moved.zip [size.1, size.2.1, size.2.2]).all fun (n, most) => 0 ≤ n ∧ n < most
  if !isInside then none
  let format := (t.image 0 t.baseLevel).format
  some (Gles.swizzled format s (Gles.baseColor format (t.read { level := level.toNat, x := moved.getD 0 0, y := moved.getD 1 0, z := moved.getD 2 0 })))

/-- The size of a level, in as many numbers as the function has; the last one of an array texture is the number of its layers [8.8/43 to 45; OpenGL ES 3.0: 2.12.9.3/1 to 5]. -/
private def sizes (t : Texture) (s : Parameters) (all : List Value) : Option (List Approx) := do
  let .int lod low high ← (scalarsOf (all.headD (.array []))).head? | none
  let level := (t.baseLevel : Int) + lod
  if low < high ∨ level < t.baseLevel ∨ level > t.lastLevel then none
  -- One that is not complete has no levels but the first.
  if level ≠ t.baseLevel ∧ !t.isComplete s then none
  let size := (t.image 0 level.toNat).size
  some ([size.1, size.2.1, size.2.2].map fun (n : Nat) => .ofInt n)

/-- The change of a coordinate over a face, for a cube map: its derivatives are in the coordinates from before the projection onto the face [8.8/103]. With `c` on an axis of the face and `m` on its own one, `c / |m|` changes by
`(c' - c / |m| * |m|') / |m|`. -/
private def onFace (size : Nat) (direction change : List Interval) : List Interval := match (Gles.facesOf (direction.map fun i => .point i.middle)).head? with
  | none => []
  | some (face, _, _) => match Gles.Gen.cubeFaces[face]? with
    | none => []
    | some (_, major, s, t) =>
      let on (axis : Nat × Bool) (v : List Interval) : Interval := let i := v.getD axis.1 (.point 0); if axis.2 then i.neg else i
      let (m, m') := (on major direction, on major change)
      let m : Interval := ⟨greatest m.low (m.high * twoTo (-32)), m.high⟩
      [s, t].map fun axis => ((on axis change).sub (((on axis direction).div 64 m).mul m')).div 64 m |>.mul (.point ((size : Dyadic) * twoTo (-1)))

/-- How much the coordinates of a lookup change in texels of the first array, for changes of its `P` [8.8/95 to 102; OpenGL ES 3.0: 3.8.10.1/14 to 20]. -/
private def inTexels (t : Texture) (shape : Shape) (p change : List Interval) : List Interval :=
  let size := (t.image 0 t.baseLevel).size
  if shape = .cube then onFace size.1 p change
  else ((change.take shape.coordinates).zip [size.1, size.2.1, size.2.2]).map fun (i, n) => i.mul (.point (n : Dyadic))

/-- The components of `P` as they are used: with a projection they are divided by the last one; of two for a picture with four, the third is left out [8.8/50 to 54]. What is not divided stays as it is. -/
def projected (shape : Shape) (isShadow isProjected : Bool) (p : List Approx) : List Approx :=
  if !isProjected then p
  else
    let last := p.getLast?.getD (.ofFloat 1)
    let count := if isShadow then 3 else shape.coordinates
    (p.take count).map fun x => operation .highp "/" [x, last]

/-- How a lookup gets its level of detail. -/
inductive Changes where
  /-- In a vertex shader: there are none, and the first array is used [8.8/2, 36; OpenGL ES 3.0: 2.12.9.4/8, 9, 12, 13]. -/
  | none
  /-- The changes of `P` in x and y, as it is used, and whether all fragments asked for them [8.8/35, 37, 38]. -/
  | of (x y : List Interval)
  | unknown

/-- What a texture function gives. `p` is `P` as it is used. [8.8/3 to 5, 46, 54; OpenGL ES 3.0: 2.12.9.4/1, 6, 7; 3.9.2.1/1, 2, 13] -/
def lookup (t : Texture) (s : Parameters) (name : String) (type : Ty) (arguments : List Value) (result : Ty) (changes : Changes) : Value := match type with
  | .sampler shape isShadow of =>
    let f := formOf name
    let size := result.size
    let integers (v : Value) : List Int := (scalarsOf v).map fun | .int n _ _ => n | _ => 0
    -- The offset is behind the coordinates, the reference value being one of these, the level and the gradients; a bias comes last [8.8/60, 61, 73 to 77, 105 to 111, 118 to 123].
    let behind := arguments.drop (1 + (if f.hasLevel ∨ f.isFetch then 1 else 0) + (if f.hasGradients then 2 else 0))
    let offset := if f.hasOffset then (behind.head?.map integers).getD [] else []
    let bias := if f.isFetch ∨ f.isSize then none else if f.hasOffset then behind[1]? else behind[0]?
    if f.isSize then (sizes t s arguments).elim (undefined result) fun all => given result (all.take size)
    else if !t.isComplete s ∧ !f.isFetch then
      -- [OpenGL ES 3.0: 2.12.9.4/22; 3.9.2.1/28]
      if isShadow then result.ofScalars [.ofFloat 0] else given result (if of = .float then [.ofFloat 0, .ofFloat 0, .ofFloat 0, .ofFloat 1] else [.ofInt 0, .ofInt 0, .ofInt 0, .ofInt 1])
    else if !Internal.fits isShadow of (t.image 0 t.baseLevel).format s then undefined result
    else if f.isFetch then (fetched t s shape arguments offset).elim (undefined result) (given result)
    else
      let p := projected shape isShadow f.isProjected (scalarsOf (arguments.headD (.array [])))
      -- The reference value is the last of `P`, and the layer of an array texture the one behind the two coordinates [8.8/26, 40 to 42, 47 to 49, 52].
      let reference := if isShadow then p.getLast? else none
      let layer := if shape = .d2Array then (p[2]?).map real else none
      let coordinates := (p.take shape.coordinates).map real
      let number (i : Nat) : List Interval := ((arguments[i]?).map fun v => (scalarsOf v).map rangeOf).getD []
      let place := (p.take shape.coordinates).map rangeOf
      let explicit (x y : List Interval) : Detail := .ofChanges (inTexels t shape place x) (inTexels t shape place y)
      let detail : Detail :=
        -- `lod` is λ_base itself [8.8/56 to 59; OpenGL ES 3.0: 2.12.9.4/10, 11].
        if f.hasLevel then match (arguments[1]?).bind fun v => (scalarsOf v).head? with
          | some l => let (v, range) := real l; ⟨v, range.getD ⟨-10000, 10000⟩⟩
          | none => .point 0
        -- Gradients are already those behind a projection [8.8/94 to 102, 112 to 117].
        else if f.hasGradients then explicit (number 1) (number 2)
        else match changes with
          | .none => .point 0
          | .of x y => explicit x y
          | .unknown => ⟨0, ⟨-10000, 10000⟩⟩
      -- [8.8/31 to 33]
      let bias : Interval := (bias.bind fun v => ((scalarsOf v).head?).map rangeOf).getD (.point 0)
      let found := t.filtered s { coordinates, layer, offset, reference, detail, bias }
      let format := (t.image 0 t.baseLevel).format
      let color := Gles.swizzled format s (Gles.baseColor format found)
      -- An offset that is too great is an error of the shader [OpenGL ES 3.0: 3.8.10.1/23]. Of a comparison only the first component is returned.
      given result color
  | _ => undefined result

/-- Whether a function takes its level of detail from the fragments around it [8.8/34, 37]. -/
def needsChanges (name : String) : Bool := let f := formOf name; !(f.hasLevel ∨ f.hasGradients ∨ f.isFetch ∨ f.isSize)

/-- The derivatives of `P` as it is used, from those of the fragments around. -/
def changesOf (type : Ty) (name : String) (isEven : Bool × Bool) (at_ : Int → Int → List Value) : Changes := match type with
  | .sampler shape isShadow _ =>
    let p (x y : Int) : Value := .vec .f32 ((projected shape isShadow (formOf name).isProjected (scalarsOf ((at_ x y).headD (.array [])))).take shape.coordinates)
    let t : Ty := .vec .float shape.coordinates
    let of (name : String) : List Interval := (scalarsOf (derivativeOf name t .highp isEven p)).map rangeOf
    .of (of "dFdx") (of "dFdy")
  | _ => .unknown

end Shaders.Glsl
