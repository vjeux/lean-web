import Shaders.Glsl.Tree
import Shaders.Wgsl.Join
import Shaders.Wgsl.Accuracy

/-!
# Types

The types of GLSL ES 3.00 §4.1, and what their values are: numbers with bounds of all that the text allows in their place, as in the library's WGSL.
-/

namespace Shaders.Glsl

export Shaders.Wgsl (Value Approx Extended)

/-- The scalar types [4.1/5 to 8]. [4.1.2/3; 4.1.3/1] -/
inductive Basic where
  | bool
  | int
  | uint
  | float
deriving DecidableEq, Repr, Inhabited

/-- What kind of texture a sampler is for [4.1/36 to 54]. -/
inductive Shape where
  | d2
  | d3
  | cube
  | d2Array
deriving DecidableEq, Repr, Inhabited

/-- [4.1/55, 56; 4.1.5/1; 4.1.6/1; 4.1.9/32] -/
inductive Ty where
  /-- Of a function that gives no value [4.1/4]. -/
  | void
  | scalar (of : Basic)
  | vec (of : Basic) (size : Nat)
  /-- Of floating point numbers alone; the first number is that of the columns [4.1.6/2]. -/
  | mat (columns rows : Nat)
  | sampler (shape : Shape) (isShadow : Bool) (of : Basic)
  /-- A structure by the number of its declaration, for another one with the same name is another type [5.7/11; 12.10/3; 12.10/2]. -/
  | struct (number : Nat) (name : String)
  | array (of : Ty) (count : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A member of a structure or of a block. -/
structure Field where
  name : String
  type : Ty
  precision : Option Precision := none
deriving DecidableEq, Repr, Inhabited

/-- The structures of a shader by their numbers. -/
abbrev Structures := Array (String × List Field)

/-- The type of a keyword. `mat2` is another name of `mat2x2`, and so are the others [4.1/25, 29, 33; 4.1.6/6, 7]. [4.1/9 to 19, 21 to 24, 26 to 28, 30 to 32; 4.1.6/8] -/
def Ty.ofToken : Token → Option Ty
  | .VOID => some .void
  | .FLOAT => some (.scalar .float) | .INT => some (.scalar .int) | .UINT => some (.scalar .uint) | .BOOL => some (.scalar .bool)
  | .VEC2 => some (.vec .float 2) | .VEC3 => some (.vec .float 3) | .VEC4 => some (.vec .float 4) | .BVEC2 => some (.vec .bool 2) | .BVEC3 => some (.vec .bool 3) | .BVEC4 => some (.vec .bool 4)
  | .IVEC2 => some (.vec .int 2) | .IVEC3 => some (.vec .int 3) | .IVEC4 => some (.vec .int 4) | .UVEC2 => some (.vec .uint 2) | .UVEC3 => some (.vec .uint 3) | .UVEC4 => some (.vec .uint 4)
  | .MAT2 | .MAT2X2 => some (.mat 2 2) | .MAT3 | .MAT3X3 => some (.mat 3 3) | .MAT4 | .MAT4X4 => some (.mat 4 4)
  | .MAT2X3 => some (.mat 2 3) | .MAT2X4 => some (.mat 2 4) | .MAT3X2 => some (.mat 3 2) | .MAT3X4 => some (.mat 3 4) | .MAT4X2 => some (.mat 4 2) | .MAT4X3 => some (.mat 4 3)
  | .SAMPLER2D => some (.sampler .d2 false .float) | .SAMPLER3D => some (.sampler .d3 false .float) | .SAMPLERCUBE => some (.sampler .cube false .float)
  | .SAMPLER2DSHADOW => some (.sampler .d2 true .float) | .SAMPLERCUBESHADOW => some (.sampler .cube true .float)
  | .SAMPLER2DARRAY => some (.sampler .d2Array false .float) | .SAMPLER2DARRAYSHADOW => some (.sampler .d2Array true .float)
  | .ISAMPLER2D => some (.sampler .d2 false .int) | .ISAMPLER3D => some (.sampler .d3 false .int) | .ISAMPLERCUBE => some (.sampler .cube false .int) | .ISAMPLER2DARRAY => some (.sampler .d2Array false .int)
  | .USAMPLER2D => some (.sampler .d2 false .uint) | .USAMPLER3D => some (.sampler .d3 false .uint) | .USAMPLERCUBE => some (.sampler .cube false .uint)
  | .USAMPLER2DARRAY => some (.sampler .d2Array false .uint)
  | _ => none

/-- The tokens by the keywords that the prototypes are written with. -/
def Ty.ofName (name : String) : Option Ty := (Es300.keywords.lookup name).bind Ty.ofToken

namespace Ty

/-- The type of the components of a scalar, a vector or a matrix. -/
def basic? : Ty → Option Basic
  | scalar b | vec b _ => some b
  | mat _ _ => some .float
  | _ => none

/-- How many scalars it consists of. -/
def size : Ty → Nat
  | scalar _ => 1
  | vec _ n => n
  | mat c r => c * r
  | _ => 0

/-- A vector with so many components, or for one the scalar. -/
def ofSize (b : Basic) (n : Nat) : Ty := if n = 1 then scalar b else vec b n

/-- A signed or unsigned integer, or a vector of them [4.1.10/2, 3, 5 to 7]. [4.1.10/12 to 14] -/
def isIntegral : Ty → Bool
  | scalar b | vec b _ => b = .int || b = .uint
  | _ => false

/-- `int` or `uint` [4.1.10/9, 10]. -/
def isScalarIntegral : Ty → Bool
  | scalar b => b = .int || b = .uint
  | _ => false

/-- A floating point number, or a vector or matrix of them [4.1.10/16, 17, 19 to 24]. -/
def isFloating : Ty → Bool
  | scalar b | vec b _ => b = .float
  | mat _ _ => true
  | _ => false

/-- `bool` or a vector of them [4.1.10/26, 27, 29, 30]. -/
def isBoolean : Ty → Bool
  | scalar b | vec b _ => b = .bool
  | _ => false

/-- The opaque types, which are the samplers [4.1.7/1; 4.1.7.1/1; 4.1.10/32, 34 to 41]. -/
def isOpaque : Ty → Bool
  | sampler .. => true
  | _ => false

def isArray : Ty → Bool
  | array .. => true
  | _ => false

def isStruct : Ty → Bool
  | struct .. => true
  | _ => false

/-- A sampler, or an array of some. -/
def isSampler : Ty → Bool
  | array of _ => of.isSampler
  | t => t.isOpaque

/-- What has a precision: floating point numbers, integers and samplers [4.5.3/1], and no truth values [4.5.3/12]. -/
def hasPrecision : Ty → Bool
  | scalar b | vec b _ => b ≠ .bool
  | mat _ _ | sampler .. => true
  | array of _ => of.hasPrecision
  | _ => false

end Ty

/-- A type and all that are in it, through structures and arrays [4.1.8/31, 32]. `fuel` is as much as there are structures and one more. -/
def Structures.within (s : Structures) : (fuel : Nat) → Ty → List Ty
  | fuel + 1, .struct n name => .struct n name :: (((s[n]?).map (·.2)).getD []).flatMap fun f => within s fuel f.type
  | fuel + 1, .array of n => .array of n :: within s fuel of
  | _, t => [t]

def Structures.all (s : Structures) (t : Ty) : List Ty := s.within (2 * s.size + 4) t

/-- What the library calls the scalar types. -/
def Basic.scalar : Basic → Wgsl.Scalar
  | .bool => .bool
  | .int => .i32
  | .uint => .u32
  | .float => .f32

/-- The value of a type whose scalars all are one: for the zero that uniforms begin with [4.3.5/3], and with any number for what has no value yet. -/
def Structures.filled (s : Structures) (x : Basic → Approx) : (fuel : Nat) → Ty → Value
  | _, .scalar b => .scalar b.scalar (x b)
  | _, .vec b n => .vec b.scalar (List.replicate n (x b))
  | _, .mat c r => .mat .f32 (List.replicate c (List.replicate r (x .float)))
  | fuel + 1, .array of n => .array (List.replicate n (filled s x fuel of))
  | fuel + 1, .struct n _ => .struct ((((s[n]?).map (·.2)).getD []).map fun f => (f.name, filled s x fuel f.type))
  | _, _ => .array []

def Structures.zero (s : Structures) (t : Ty) : Value := s.filled (fun b => .zero b.scalar) (2 * s.size + 4) t

/-- What a variable has before something is written to it: any value of its type [5.8/28; 4.3/24; 1.3/20, 22]. -/
def Structures.undefined (s : Structures) (t : Ty) : Value := s.filled (fun b => .any b.scalar) (2 * s.size + 4) t

end Shaders.Glsl
