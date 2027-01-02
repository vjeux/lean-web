import Shaders.Gles.Format

/-!
# Textures

What a texture and a sampler have, and when a texture is complete (OpenGL ES 3.0, §3.8.7, §3.8.10.4, §3.8.13, §3.8.14). A number in brackets is that of a sentence of OpenGL ES 3.0.
-/

namespace Shaders.Gles

open Raster.Real

/-- A value of a parameter. -/
inductive Setting where
  | enum (name : Enumerant)
  | int (n : Int)
  | float (x : Dyadic)
deriving DecidableEq, Repr, Inhabited

/-- The parameters of a texture or a sampler by their names. -/
abbrev Parameters := List (Enumerant × Setting)

/-- The values that the parameters of sampling begin with [3.8.14/7, 8, 12], which are those of a sampler [3.8.2/2, 3, 11, 23, 31]. -/
def Parameters.ofSampler : Parameters := [
    ("TEXTURE_MIN_FILTER", .enum "NEAREST_MIPMAP_LINEAR"), ("TEXTURE_MAG_FILTER", .enum "LINEAR"),
    ("TEXTURE_WRAP_S", .enum "REPEAT"), ("TEXTURE_WRAP_T", .enum "REPEAT"), ("TEXTURE_WRAP_R", .enum "REPEAT"),
    ("TEXTURE_MIN_LOD", .float (-1000)), ("TEXTURE_MAX_LOD", .float 1000),
    ("TEXTURE_COMPARE_MODE", .enum "NONE"), ("TEXTURE_COMPARE_FUNC", .enum "LEQUAL")
  ]

/-- Those of a texture have these as well [3.8.14/5, 6, 9, 13]. -/
def Parameters.ofTexture : Parameters := Parameters.ofSampler ++ [
    ("TEXTURE_BASE_LEVEL", .int 0), ("TEXTURE_MAX_LEVEL", .int 1000),
    ("TEXTURE_SWIZZLE_R", .enum "RED"), ("TEXTURE_SWIZZLE_G", .enum "GREEN"), ("TEXTURE_SWIZZLE_B", .enum "BLUE"), ("TEXTURE_SWIZZLE_A", .enum "ALPHA")
  ]

def Parameters.enum (p : Parameters) (name : Enumerant) : Enumerant := match p.lookup name with | some (.enum e) => e | _ => ""
def Parameters.int (p : Parameters) (name : Enumerant) : Int := match p.lookup name with | some (.int n) => n | _ => 0
def Parameters.float (p : Parameters) (name : Enumerant) : Dyadic := match p.lookup name with | some (.float x) => x | _ => 0
def Parameters.set (p : Parameters) (name : Enumerant) (x : Setting) : Parameters := p.map fun (own, old) => (own, if own = name then x else old)

/-- An array of texels: one of no size until somebody gives one [3.8.10.4/14; 3.8.14/2 to 4]. -/
structure Image where
  format : Internal := (Internal.unsized .exactly "RGBA" "RGBA" "UNSIGNED_BYTE").getD default
  size : Nat × Nat × Nat := (0, 0, 0)
  /-- Along the rows, then the rows, then the images or layers [3.8/8 to 10; 3.8.3.2/33 to 39, 44, 77 to 81]. -/
  texels : Array Texel := #[]
deriving Inhabited

/-- Whether a filter needs more than the first array [3.8.10.4/1]. -/
def isMipmapped (filter : Enumerant) : Bool := !(filter = "NEAREST" ∨ filter = "LINEAR")

/-- A texture object [3.8.1/1, 12, 13; 3.8.14/1]. -/
structure Texture where
  /-- The target that it was bound to first, which says what dimensions it has. -/
  target : Enumerant
  /-- Its arrays by the face of a cube map, which is 0 for all others, and by the level. -/
  images : Std.HashMap (Nat × Nat) Image := {}
  parameters : Parameters := .ofTexture
  /-- How many levels it was made with, if its format cannot change any more [3.8.14/10, 11]. -/
  immutableLevels : Option Nat := none
deriving Inhabited

namespace Texture

def isCube (t : Texture) : Bool := t.target = "TEXTURE_CUBE_MAP"
def isVolume (t : Texture) : Bool := t.target = "TEXTURE_3D"
def isArray (t : Texture) : Bool := t.target = "TEXTURE_2D_ARRAY"

/-- The array of a level, which is there always. -/
def image (t : Texture) (face level : Nat) : Image := (t.images[(face, level)]?).getD {}

/-- Equation 3.14 [3.8.7/28 to 30]. -/
def baseLevel (t : Texture) : Nat :=
  let own := (t.parameters.int "TEXTURE_BASE_LEVEL").toNat
  match t.immutableLevels with
  | some n => min own (n - 1)
  | none => own

/-- Equation 3.15 [3.8.7/32]. -/
def maxLevel (t : Texture) : Nat :=
  let own := (t.parameters.int "TEXTURE_MAX_LEVEL").toNat
  match t.immutableLevels with
  | some n => min (max t.baseLevel own) (n - 1)
  | none => own

/-- The greatest dimension that gets less with the level [3.8.10.4/3 to 5]. -/
def most (t : Texture) (size : Nat × Nat × Nat) : Nat := max (max size.1 size.2.1) (if t.isVolume then size.2.2 else 1)

/-- The size that an array has so many levels behind another one; an array texture keeps its layers [3.8.10.4/2, 6 to 13, 15]. -/
def smaller (t : Texture) (size : Nat × Nat × Nat) (levels : Nat) : Nat × Nat × Nat :=
  (max 1 (size.1 >>> levels), max 1 (size.2.1 >>> levels), if t.isVolume then max 1 (size.2.2 >>> levels) else size.2.2)

/-- The last level of the mipmap, `q` [3.8.10.4/16, 17]. -/
def lastLevel (t : Texture) : Nat :=
  let p := match t.immutableLevels with
    | some n => n - 1
    | none => Nat.log2 (t.most (t.image 0 t.baseLevel).size) + t.baseLevel
  min p t.maxLevel

def isPositive (size : Nat × Nat × Nat) : Bool := 0 < size.1 ∧ 0 < size.2.1 ∧ 0 < size.2.2

/-- Whether the arrays of a face that a mipmap needs have the same format and the sizes that follow [3.8.13/1, 3 to 7]. -/
private def isMipmapOf (t : Texture) (face : Nat) : Bool :=
  let first := t.image face t.baseLevel
  t.baseLevel ≤ t.maxLevel && (List.range (t.lastLevel + 1 - t.baseLevel)).all fun i =>
    let own := t.image face (t.baseLevel + i)
    own.format.effective = first.format.effective && own.size = t.smaller first.size i

/-- [3.8.13/2, 8] -/
def isMipmapComplete (t : Texture) : Bool := (List.range (if t.isCube then 6 else 1)).all t.isMipmapOf

/-- Whether the six first arrays of a cube map are squares of one size and one format [3.8.13/9 to 11]. -/
def isCubeComplete (t : Texture) : Bool :=
  let first := t.image 0 t.baseLevel
  isPositive first.size && first.size.1 = first.size.2.1 && (List.range 6).all fun face =>
    let own := t.image face t.baseLevel
    own.size = first.size && own.format.effective = first.format.effective

/-- The format of the first array, which all have that are used. -/
def format (t : Texture) : Internal := (t.image 0 t.baseLevel).format

/-- Whether a texture can be used with the parameters of a sampler, which are its own if there is none [3.8.13/12 to 17; 3.8.13.1/1 to 5; 3.8.13.2/1]. -/
def isComplete (t : Texture) (s : Parameters) : Bool :=
  let first := t.image 0 t.baseLevel
  let (small, large) := (s.enum "TEXTURE_MIN_FILTER", s.enum "TEXTURE_MAG_FILTER")
  let isFiltered : Bool := large ≠ "NEAREST" ∨ small ≠ "NEAREST" ∧ small ≠ "NEAREST_MIPMAP_NEAREST"
  let isColor := !isDepthBase first.format.base
  isPositive first.size && (!t.isCube || t.isCubeComplete) && (!isMipmapped small || t.isMipmapComplete)
    && !(isFiltered && isColor && !first.format.isFilterable) && !(isFiltered && !isColor && s.enum "TEXTURE_COMPARE_MODE" = "NONE")

end Texture

end Shaders.Gles
