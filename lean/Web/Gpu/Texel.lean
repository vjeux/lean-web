import Shaders.Render.Vertex
import Shaders.Wgsl.Blocks
import Shaders.Wgsl.Formats
import Web.Gpu.Module

/-!
# Numbers as the texels of a format

“Convert _wgslColor_ to _format_ using the same conversion rules as the § 23.2.7 Output Merging step” (WebGPU §24.2): the channels of a texel format, and what each number is there, are WGSL's
(`Shaders.Wgsl.TexelFormatLayout`). “If the format has the `-srgb` suffix, then sRGB conversions from gamma to linear and vice versa are applied during the reading and writing of color values in the shader”
(§6.3), which is the transfer function of its channels. The texels of a compressed format and of `rgb9e5ufloat` are only read, and nobody writes one alone: “texel block formats … are defined by the
Khronos Data Format Specification” (`Shaders.Wgsl.Blocks`).
-/

namespace Web.Gpu

open Ecma Shaders.Wgsl

variable {M : Model}

/-- A component of a color. One that is divided by the alpha (§19.2) can have digits without an end. Then it is the next number above it that has 64 of them, less than 2⁻⁶³ of its size away. -/
def componentOf (v : Value M) : Option Dyadic := match scalarOf.dyadicOf v, v with
  | some x, _ => some x
  | none, .math (.frac q _) => some (Raster.Real.quotient 64 (q.num : Dyadic) (q.den : Dyadic)).high
  | none, _ => none

/-- The same for a component that can be an infinity, as one of a clear color beyond `f32` is. -/
def floatOf (v : Value M) : Option Approx := match componentOf v, v with
  | some x, _ => some (.ofFloat x)
  | none, .num x => match Ecma.Machine.extendedValue x with
    | some .posInf => some (.float (.infinity false) none none)
    | some .negInf => some (.float (.infinity true) none none)
    | _ => none
  | none, _ => none

/-- The four numbers of a WGSL value of the steps. -/
def componentsOf (σ : M.Store) (v : Ref) : Option (List Approx) := match M.field σ v n%"type", M.field σ v n%"components" with
  | .str type, .list r => (M.elems σ r).mapM fun
    | n => match text type with
      | "f32" => floatOf n
      | _ => (scalarOf.integerOf n).map .ofInt
  | _, _ => none

/-- `TexelOfTheValue ( value, format )`: the bytes of a texel with these four components. -/
def texelOfTheValue (value : Ref) (format : M.Str) : StoreOp M := fun σ => match TexelFormatLayout.named? (text format), componentsOf σ value with
  | none, _ => .stop (.unsupported n%"the texels of a format that WGSL does not name")
  | _, none => .stop (.stuck n%"TexelOfTheValue" 0 n%"argument types")
  | some l, some components => match newList ((l.bytesOf (l.write components)).map ofNat) σ with
    | (v, σ) => .value v σ ()

/-- `ComponentsOfATexel ( bytes, format )`: the four components of a texel, each a mathematical value: the number that the text takes, of those that it allows. -/
def componentsOfATexel (bytes : Ref) (format : M.Str) : StoreOp M := fun σ => match TexelFormatLayout.named? (text format), (M.elems σ bytes).mapM natOf with
  | none, _ => .stop (.unsupported n%"the texels of a format that WGSL does not name")
  | _, none => .stop (.stuck n%"ComponentsOfATexel" 0 n%"no bytes")
  | some l, some bytes =>
    let bits := bytes.foldr (fun b n => n * 256 + b) 0
    match (l.read (.bits bits)).mapM numberOf with
    | some all => match newList all σ with
      | (v, σ) => .value v σ ()
    | none => .stop (.unsupported n%"a texel that is no finite number")
where
  natOf : Value M → Option Nat
    | .math (.int (.ofNat n)) => some n
    | _ => none
  numberOf : Approx → Option (Value M)
    | .int n _ _ => some (.math (.int n))
    | .float (.finite x) _ _ => some (.math (.ofRat x.toRat))
    | _ => none

/-- `LinearFromSRGBOfAnySize ( c )`: “the sRGB non-linear-to-linear conversion” (WebGPU §19.2) of a component, which can be below zero there: its size is converted (CSS Color 4 §10.2, “let sign = val < 0? -1 : 1; let abs =
Math.abs(val)”). -/
def linearFromSRGB (c : Value M) : StoreOp M := fun σ => match (componentOf c).map fun x => if x < 0 then -(fromSRGB (-x)).middle else (fromSRGB x).middle with
  | some y => .value (.math (.ofRat y.toRat)) σ ()
  | none => .stop (.stuck n%"LinearFromSRGBOfAnySize" 0 n%"no number")

/-- The operations of WebGPU on texels, by their names and arguments. -/
def texelOps : StoreOps M
  | alg, [c] => storeOps.find alg [(n%"LinearFromSRGBOfAnySize", linearFromSRGB c)]
  | alg, [.record value, .str format] => storeOps.find alg [(n%"TexelOfTheValue", texelOfTheValue value format)]
  | alg, [.list bytes, .str format] => storeOps.find alg [(n%"ComponentsOfATexel", componentsOfATexel bytes format)]
  | _, _ => none

end Web.Gpu
