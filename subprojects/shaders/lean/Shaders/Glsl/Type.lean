import Shaders.Glsl.Tree
import Shaders.Wgsl.Term

/-!
# The types of GLSL ES

§4.1 of GLSL ES 3.00 and of GLSL ES 1.00, what each is for the interpreter that runs a shader (`Shaders.Wgsl.Term`), and how uniform blocks lie in a buffer (OpenGL ES 3.0, §2.12.6.4, the layout std140).
-/

namespace Shaders.Glsl

open Shaders.Wgsl (Scalar Dimension Ty)

/-- A sampler (§4.1.7.1): what it looks into, and what a look gives. -/
structure SamplerType where
  dimension : Dimension := .d2
  isArrayed : Bool := false
  isShadow : Bool := false
  /-- `f32` for `sampler2D`, `i32` for `isampler2D`, `u32` for `usampler2D`. -/
  of : Scalar := .f32
deriving DecidableEq, Repr, Inhabited

/-- A type. A structure is known by its number, for two can have one name (§4.2). -/
inductive GlslType where
  | void
  | scalar (is : Scalar)
  | vec (size : Nat) (of : Scalar)
  | mat (columns rows : Nat)
  | sampler (is : SamplerType)
  | struct (id : Nat)
  | array (of : GlslType) (count : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A member of a structure or of a uniform block. -/
structure Field where
  name : String
  type : GlslType
  precision : Option Precision := none
  /-- Of a member of a block: whether its matrices lie by rows (§4.3.8.3). -/
  isRowMajor : Bool := false
deriving DecidableEq, Repr, Inhabited

structure StructType where
  /-- Empty if it has none. -/
  name : String
  fields : List Field
deriving DecidableEq, Repr, Inhabited

abbrev Structs := Array StructType

namespace GlslType

/-- The type that a word of the language is. -/
def named? (version : Version) (name : String) : Option GlslType :=
  if !(typeNames version).contains name then none else
  let size (c : Char) : Option Nat := if c = '2' then some 2 else if c = '3' then some 3 else if c = '4' then some 4 else none
  let sampler (of : Scalar) (rest : String) : Option GlslType := match rest with
    | "2D" => some (.sampler { of })
    | "3D" => some (.sampler { of, dimension := .d3 })
    | "Cube" => some (.sampler { of, dimension := .cube })
    | "2DArray" => some (.sampler { of, isArrayed := true })
    | "2DShadow" => some (.sampler { of, isShadow := true })
    | "CubeShadow" => some (.sampler { of, dimension := .cube, isShadow := true })
    | "2DArrayShadow" => some (.sampler { of, isArrayed := true, isShadow := true })
    | _ => none
  match name.toList with
  | ['v', 'o', 'i', 'd'] => some .void
  | ['b', 'o', 'o', 'l'] => some (.scalar .bool)
  | ['i', 'n', 't'] => some (.scalar .i32)
  | ['u', 'i', 'n', 't'] => some (.scalar .u32)
  | ['f', 'l', 'o', 'a', 't'] => some (.scalar .f32)
  | ['v', 'e', 'c', n] => (size n).map (.vec · .f32)
  | ['b', 'v', 'e', 'c', n] => (size n).map (.vec · .bool)
  | ['i', 'v', 'e', 'c', n] => (size n).map (.vec · .i32)
  | ['u', 'v', 'e', 'c', n] => (size n).map (.vec · .u32)
  | ['m', 'a', 't', n] => (size n).map fun n => .mat n n
  | ['m', 'a', 't', c, 'x', r] => do return .mat (← size c) (← size r)
  | 's' :: 'a' :: 'm' :: 'p' :: 'l' :: 'e' :: 'r' :: rest => sampler .f32 (String.ofList rest)
  | 'i' :: 's' :: 'a' :: 'm' :: 'p' :: 'l' :: 'e' :: 'r' :: rest => sampler .i32 (String.ofList rest)
  | 'u' :: 's' :: 'a' :: 'm' :: 'p' :: 'l' :: 'e' :: 'r' :: rest => sampler .u32 (String.ofList rest)
  | _ => none

/-- How many steps it takes to go into the deepest part of a type. The structures come after those that they have. -/
def mostDepth : Nat := 64

/-- Something that is true of a part of a type: of itself, of its elements or of its members. -/
def hasPart (structs : Structs) (p : GlslType → Bool) : (fuel : Nat) → GlslType → Bool
  | 0, _ => false
  | fuel + 1, t => p t || match t with
    | .array of _ => hasPart structs p fuel of
    | .struct id => ((structs[id]?.map (·.fields)).getD []).any fun f => hasPart structs p fuel f.type
    | _ => false

def hasSampler (structs : Structs) (t : GlslType) : Bool := t.hasPart structs (fun | .sampler _ => true | _ => false) mostDepth
def hasArray (structs : Structs) (t : GlslType) : Bool := t.hasPart structs (fun | .array .. => true | _ => false) mostDepth
def hasStruct (structs : Structs) (t : GlslType) : Bool := t.hasPart structs (fun | .struct _ => true | _ => false) mostDepth
/-- Whether it has an integer in it (§4.3.4). -/
def hasInteger (structs : Structs) (t : GlslType) : Bool := t.hasPart structs (fun | .scalar s | .vec _ s => s = .i32 || s = .u32 | _ => false) mostDepth
def hasBool (structs : Structs) (t : GlslType) : Bool := t.hasPart structs (fun | .scalar s | .vec _ s => s = .bool | _ => false) mostDepth

/-- How deep structures are in each other, where the members of the outermost are at 1 (WebGL 1.0, §6.22). -/
def nesting (structs : Structs) : (fuel : Nat) → GlslType → Nat
  | 0, _ => 0
  | fuel + 1, t => match t with
    | .array of _ => nesting structs fuel of
    | .struct id => 1 + (((structs[id]?.map (·.fields)).getD []).map fun f => nesting structs fuel f.type).foldl max 0
    | _ => 0

/-- The type of the numbers of a scalar, a vector or a matrix. -/
def component? : GlslType → Option Scalar
  | .scalar s | .vec _ s => some s
  | .mat _ _ => some .f32
  | _ => none

/-- How many numbers a scalar, a vector or a matrix has. -/
def count? : GlslType → Option Nat
  | .scalar _ => some 1
  | .vec n _ => some n
  | .mat c r => some (c * r)
  | _ => none

/-- Whether a precision can be said of it (§4.5.3). -/
def takesPrecision : GlslType → Bool
  | .scalar s | .vec _ s => s ≠ .bool
  | .mat _ _ | .sampler _ => true
  | .array of _ => of.takesPrecision
  | _ => false

/-- The name of a structure for the interpreter. -/
def structName (id : Nat) : String := s!"struct {id}"

/-- A name that no other type has. -/
def key : GlslType → String
  | .struct id => structName id
  | .array of n => s!"{of.key}[{n}]"
  | .scalar s => reprStr s
  | .vec n s => s!"{reprStr s}x{n}"
  | .mat c r => s!"mat{c}x{r}"
  | .sampler s => reprStr s
  | .void => "void"

/-- The type for the interpreter. A sampler is the number of its texture unit there. -/
def lowered : GlslType → Ty
  | .void => .allTypes
  | .scalar s => .scalar s
  | .vec n s => .vec (.is n) (.is s)
  | .mat c r => .mat (.is c) (.is r) (.is .f32)
  | .sampler _ => .scalar .i32
  | .struct id => .struct (structName id)
  | .array of n => .array of.lowered (some (.is n))

/-- The name that a message, and the API, has for a type. -/
def nameIn (structs : Structs) : GlslType → String
  | .void => "void"
  | .scalar .bool => "bool"
  | .scalar .i32 => "int"
  | .scalar .u32 => "uint"
  | .scalar _ => "float"
  | .vec n .bool => s!"bvec{n}"
  | .vec n .i32 => s!"ivec{n}"
  | .vec n .u32 => s!"uvec{n}"
  | .vec n _ => s!"vec{n}"
  | .mat c r => if c = r then s!"mat{c}" else s!"mat{c}x{r}"
  | .sampler s =>
    (match s.of with | .i32 => "i" | .u32 => "u" | _ => "") ++ "sampler" ++ (match s.dimension with | .d3 => "3D" | .cube => "Cube" | _ => "2D") ++ (if s.isArrayed then "Array" else "") ++
      if s.isShadow then "Shadow" else ""
  | .struct id => (structs[id]?.map (·.name)).getD ""
  | .array of n => s!"{of.nameIn structs}[{n}]"

end GlslType

/-- The structures as the interpreter has them: it asks only for the names and the types of their members. -/
def typesOf (structs : Structs) : Shaders.Wgsl.Types :=
  structs.toList.zipIdx.foldl (init := {}) fun Γ (s, id) =>
    let members : List Shaders.Wgsl.Member := s.fields.map fun f => { name := f.name, type := f.type.lowered }
    let traits := Shaders.Wgsl.Types.ofMembers (members.map fun m => Γ.traits m.type)
    -- No member has a place in a buffer here: a block is read from its buffer before the shader runs.
    { Γ with structures := Γ.structures ++ [{ name := GlslType.structName id, members, traits, layout := none, offsets := members.map fun _ => 0 }] }

/-! ## The leaves of a type -/

/-- A step into a value. -/
inductive Step where
  | element (index : Nat)
  | field (name : String)
deriving DecidableEq, Repr, Inhabited

/-- The scalars, vectors and matrices in a type, each with the way to it. Of a matrix each column is one, if `hasColumns`. -/
def leaves (structs : Structs) (hasColumns : Bool) : (fuel : Nat) → GlslType → List (List Step × GlslType)
  | 0, _ => []
  | fuel + 1, t => match t with
    | .array of n =>
      let inner := leaves structs hasColumns fuel of
      (List.range n).flatMap fun i => inner.map fun (path, t) => (.element i :: path, t)
    | .struct id => ((structs[id]?.map (·.fields)).getD []).flatMap fun f => (leaves structs hasColumns fuel f.type).map fun (path, t) => (.field f.name :: path, t)
    | .mat c r => if hasColumns then (List.range c).map fun i => ([.element i], .vec r .f32) else [([], t)]
    | .void => []
    | t => [([], t)]

/-! ## The layout std140 (OpenGL ES 3.0, §2.12.6.4) -/

/-- The next multiple of a number. -/
def roundUp (n to : Nat) : Nat := (n + to - 1) / to * to

/-- How a type lies in a buffer: on which multiples it begins, and how many bytes it has. -/
def layoutOf (structs : Structs) (isRowMajor : Bool) : (fuel : Nat) → GlslType → Nat × Nat
  | 0, _ => (16, 16)
  | fuel + 1, t => match t with
    -- Rule 1 to 3.
    | .scalar _ => (4, 4)
    | .vec 2 _ => (8, 8)
    | .vec 3 _ => (16, 12)
    | .vec _ _ => (16, 16)
    -- Rule 5 and 7: as an array of its columns or its rows.
    | .mat c r => (16, 16 * if isRowMajor then r else c)
    -- Rule 4, 6, 8 and 10.
    | .array of n =>
      let (align, size) := layoutOf structs isRowMajor fuel of
      let align := roundUp align 16
      (align, roundUp size align * n)
    -- Rule 9.
    | .struct id =>
      let (align, size) := ((structs[id]?.map (·.fields)).getD []).foldl (init := (16, 0)) fun (most, at_) f =>
        let (align, size) := layoutOf structs isRowMajor fuel f.type
        (max most align, roundUp at_ align + size)
      (align, roundUp size align)
    | _ => (16, 16)

/-- Where each member of a structure or a block begins. -/
def offsetsOf (structs : Structs) (fields : List Field) (isRowMajor : Option Bool := none) : List Nat × Nat :=
  let (all, size) := fields.foldl (init := (([] : List Nat), 0)) fun (all, at_) f =>
    let (align, size) := layoutOf structs (isRowMajor.getD f.isRowMajor) GlslType.mostDepth f.type
    let start := roundUp at_ align
    (start :: all, start + size)
  (all.reverse, size)

end Shaders.Glsl
