import Shaders.Gles.Pixels
import Shaders.Wgsl.Blocks

/-!
# Internal formats

Which internal formats there are, what a texel has in one of them, and what a shader gets of it (OpenGL ES 3.0, §3.8.3, §3.8.16, §3.8.17). A number in brackets is that of a sentence of OpenGL ES 3.0.
-/

namespace Shaders.Gles

open Raster.Real
open Shaders.Wgsl (Approx Code)

/-- An internal format as an image has it, which says what kind of numbers its components are [3.8/4 to 6]. -/
structure Internal where
  /-- The effective one, by which textures are complete and copies are made [3.8.3/28 to 32]. -/
  effective : Enumerant
  base : Enumerant
  /-- The components by the letters of table 3.11, in their order; what is decoded from blocks or has a shared exponent has no others. -/
  components : List (Char × Component)
  allocation : Allocation
  isRenderable : Bool
  isFilterable : Bool
  /-- Its colors are those of sRGB. -/
  isSRGB : Bool := false
  hasSharedExponent : Bool := false
  isCompressed : Bool := false
  /-- It was asked for as a base format. -/
  isUnsized : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- The components of a base format by their letters, each with that of the element of a pixel that it gets [3.8.3/17 to 22]. -/
def componentsOf (base : Enumerant) : List (Char × Char) := ((Gen.baseFormats.find? (·.name = base)).map (·.components)).getD []
def lettersOf (base : Enumerant) : List Char := (componentsOf base).map (·.1)

def isDepthBase (base : Enumerant) : Bool := base = "DEPTH_COMPONENT" ∨ base = "DEPTH_STENCIL"

/-- A format with the bits of each component [3.8.3/26, 28, 37; 3.8.3.1/1 to 17; 3.8.3.2/24 to 29, 40 to 43]. Those of sRGB have it in their names [3.8.16/1]. -/
def Internal.sized (a : Allocation) (name : Enumerant) : Option Internal :=
  match Gen.colorFormats.find? (·.name = name), Gen.depthFormats.find? (·.name = name) with
  | some c, _ => some {
      effective := name, base := c.base, allocation := a, isRenderable := c.isRenderable, isFilterable := c.isFilterable
      components := (lettersOf c.base).zip (c.components.filterMap id)
      isSRGB := name.startsWith "SRGB", hasSharedExponent := c.shared > 0 }
  | none, some d => some {
      effective := name, base := d.base, allocation := a, isRenderable := false, isFilterable := false
      components := (lettersOf d.base).zip ([d.depth, d.stencil].filterMap id) }
  | none, none => none

/-- A base format with the format and the type of its pixels: how many bits it has the GL chooses [3.8.3/27, 29 to 36]. -/
def Internal.unsized (a : Allocation) (base format type : Enumerant) : Option Internal := do
  let { effective, .. } ← Gen.effectiveFormats.find? fun own => own.format = format ∧ own.type = type
  let free : Allocation := if a = .exactly then a else .any
  match Internal.sized a effective with
  | some own => some { own with base, allocation := free, isUnsized := true }
  | none => some { effective, base, allocation := free, isRenderable := false, isFilterable := true, isUnsized := true, components := (lettersOf base).map fun c => (c, ⟨.unsignedNormalized, 8⟩) }

/-- The name that WebGPU has for the same blocks, by which the decoders of the Data Format Specification are found; sRGB is made linear behind them. -/
def blocksOf (name : Enumerant) : Option Wgsl.Blocks := Wgsl.Blocks.named? (match name with
  | "COMPRESSED_R11_EAC" => "eac-r11unorm"
  | "COMPRESSED_SIGNED_R11_EAC" => "eac-r11snorm"
  | "COMPRESSED_RG11_EAC" => "eac-rg11unorm"
  | "COMPRESSED_SIGNED_RG11_EAC" => "eac-rg11snorm"
  | "COMPRESSED_RGB8_ETC2" | "COMPRESSED_SRGB8_ETC2" => "etc2-rgb8unorm"
  | "COMPRESSED_RGB8_PUNCHTHROUGH_ALPHA1_ETC2" | "COMPRESSED_SRGB8_PUNCHTHROUGH_ALPHA1_ETC2" => "etc2-rgb8a1unorm"
  | "COMPRESSED_RGBA8_ETC2_EAC" | "COMPRESSED_SRGB8_ALPHA8_ETC2_EAC" => "etc2-rgba8unorm"
  | other => other)

/-- A format in blocks [3.8.6/5, 21 to 24]. -/
def Internal.compressed (name : Enumerant) : Option Internal := (Gen.compressedFormats.find? (·.name = name)).map fun { base, .. } => {
  effective := name, base, allocation := .exactly, isRenderable := false, isFilterable := true, isCompressed := true, isSRGB := name.startsWith "COMPRESSED_SRGB"
  components := (lettersOf base).map fun c => (c, ⟨.unsignedNormalized, 8⟩) }

/-- The kind of its components, if they have one: what a sampler has to be for. -/
def Internal.isInteger (f : Internal) : Bool := f.components.any (·.2.kind.isInteger) && !isDepthBase f.base
def Internal.isSigned (f : Internal) : Bool := f.components.any (·.2.kind = .signedInteger)

/-- A texel: what is kept of each component, or the numbers that were decoded. -/
inductive Texel where
  | codes (all : List Code)
  | numbers (all : List Approx)
deriving DecidableEq, Repr, Inhabited

/-- A number that is brought between 0 and 1. -/
def Number.within01 : Number → Number
  | .finite x low high => let of (x : Dyadic) : Dyadic := greatest 0 (least 1 x); .finite (of x) (of low) (of high)
  | .infinity isNegative => if isNegative then .finite 0 0 0 else .finite 1 1 1
  | x => x

/-- A group as a texel of a format: the components that the base format has are taken, and a luminance is the red one [3.8.3/12, 20 to 22; 3.8.3.2/35]. A depth is brought between 0 and 1 [3.8.3/15]. -/
def Internal.store (f : Internal) (g : Group) : Texel :=
  let of (letter : Char) : Number := (((componentsOf f.base).lookup letter).bind (List.lookup · g)).getD .anything
  let approx : Number → Approx
    | .finite x low high => .float (.finite x) (some ⟨low, high⟩) none
    | _ => .any .f32
  if f.hasSharedExponent then .numbers ((toShared (f.components.map fun (c, _) => of c)).map approx)
  else .codes (f.components.map fun (c, own) => own.store (if c = 'D' then (of c).within01 else of c))

/-- A texel that nobody has given [3.8.3.2/84]. -/
def Internal.unspecified (f : Internal) : Texel :=
  if f.hasSharedExponent ∨ f.isCompressed then .numbers (f.components.map fun _ => .any .f32) else .codes (f.components.map fun (_, c) => c.store .anything)

/-- An sRGB component as a linear one [3.8.16/1, 4 to 6]. -/
private def linear : Approx → Approx
  | .float (.finite x) range _ =>
    let of (x : Dyadic) : Interval := Wgsl.fromSRGB (greatest 0 (least 1 x))
    let range := (range.getD (.point x))
    nearly (of x).middle ⟨(of range.low).low, (of range.high).high⟩
  | x => x

/-- A component as a shader gets it: of a format with sRGB the colors are made linear, and alpha is not [3.8.16/1, 2]. -/
def Internal.decoded (f : Internal) (letter : Char) (x : Approx) : Approx := if f.isSRGB ∧ letter ≠ 'A' then linear x else x

/-- The components of a texel by their letters: as they are filtered, or with `isLinear` off as they are stored. -/
def Internal.read (f : Internal) (t : Texel) (isLinear : Bool := true) : List (Char × Approx) :=
  let all : List (Char × Approx) := match t with
    | .numbers all => (f.components.map (·.1)).zip all
    | .codes all => (f.components.zip all).map fun ((letter, c), code) => (letter, c.read f.allocation code)
  if isLinear then all.map fun (letter, x) => (letter, f.decoded letter x) else all

end Shaders.Gles
