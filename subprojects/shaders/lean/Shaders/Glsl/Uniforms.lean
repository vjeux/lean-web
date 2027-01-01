import Shaders.Glsl.Link
import Shaders.Wgsl.Run.Memory

/-!
# The values of uniforms

What an application gives a program (OpenGL ES 3.0, §2.12.6): the variables of the default block, which are set one by one, and the blocks, which are read from buffers in the layout std140.
-/

namespace Shaders.Glsl

open Raster.Real Shaders.Wgsl

/-- The variables that the application gives, by the names that a shader has for them. -/
abbrev UniformValues := List (String × Value)

def Step.lowered : Step → Shaders.Wgsl.Step
  | .element i => .at i
  | .field name => .member name

/-- The value of some components in the type of a uniform, whose matrices are given by columns (§2.12.6.1). -/
def valueOf (t : GlslType) (all : List Approx) : Value := match t with
  | .scalar s => .scalar s (all.headD (.zero s))
  | .vec _ s => .vec s all
  | .mat _ r => .mat .f32 (columnsOf r all)
  | _ => .scalar .i32 (all.headD (.ofInt 0))

/-- All uniforms with zeros, as a program has them when it is linked. -/
def Executable.initial (e : Executable) : UniformValues :=
  let of (s : Shader) : UniformValues := (s.interface.filter (·.role = .uniform)).map fun i => (i.name, zeroOf s.structs GlslType.mostDepth i.type)
  let first := of e.vertex
  first ++ (of e.fragment).filter fun (name, _) => (first.lookup name).isNone

/-- Where an element of a uniform is in its variable. -/
def Uniform.place (u : Uniform) (element : Nat) : List Shaders.Wgsl.Step := (u.path ++ if u.isArray then [Step.element element] else []).map Step.lowered

/-- Set one element of a uniform. -/
def UniformValues.set (all : UniformValues) (u : Uniform) (element : Nat) (v : Value) : UniformValues := all.map fun (name, old) =>
  if name = u.root then (name, (Value.replace (u.place element) v old).getD old) else (name, old)

def UniformValues.get? (all : UniformValues) (u : Uniform) (element : Nat) : Option Value := (all.lookup u.root).bind (Value.follow (u.place element))

/-- The uniform that a name is for, and which of its elements (§2.12.3): that of the whole array is the first one's. -/
def Executable.uniform? (e : Executable) (name : String) : Option (Nat × Nat) :=
  e.uniforms.toList.zipIdx.findSome? fun (u, i) =>
    if u.name = name then some (i, 0)
    else if !u.isArray then none
    else
      let base := (u.name.dropEnd 3).toString
      if base = name then some (i, 0) else ((List.range u.size).find? fun k => s!"{base}[{k}]" = name).map (i, ·)

/-! ## Blocks (§2.12.6.3) -/

/-- The value of a type at a byte of a buffer. A bool is a number there. -/
def readAt (structs : Structs) (b : Buffer) (isRowMajor : Bool) : (fuel : Nat) → (offset : Nat) → GlslType → Value
  | 0, _, _ => .array []
  | fuel + 1, offset, t =>
    let scalar (s : Scalar) (at_ : Nat) : Approx := if s = .bool then match b.scalar .u32 (at_ / 2) with
        | .int n low high => .bool (n ≠ 0) (low = high)
        | _ => .bool false false
      else b.scalar s (at_ / 2)
    match t with
    | .scalar s => .scalar s (scalar s offset)
    | .vec n s => .vec s ((List.range n).map fun i => scalar s (offset + 4 * i))
    | .mat c r => .mat .f32 ((List.range c).map fun i => (List.range r).map fun j => scalar .f32 (offset + if isRowMajor then 16 * j + 4 * i else 16 * i + 4 * j))
    | .array of n =>
      let (align, size) := layoutOf structs isRowMajor GlslType.mostDepth of
      let stride := roundUp size (roundUp align 16)
      .array ((List.range n).map fun i => readAt structs b isRowMajor fuel (offset + i * stride) of)
    | .struct id =>
      let fields := ((structs[id]?).map (·.fields)).getD []
      .struct ((fields.zip (offsetsOf structs fields (some isRowMajor)).1).map fun (f, at_) => (f.name, readAt structs b isRowMajor fuel (offset + at_) f.type))
    | _ => .array []

/-- The value of a block's variable, where `part` has the bytes of each of its elements. -/
def readBlock (structs : Structs) (b : Block) (part : Nat → Buffer) : Value :=
  let one (buffer : Buffer) : Value := .struct ((b.fields.zip (offsetsOf structs b.fields).1).map fun (f, at_) => (f.name, readAt structs buffer f.isRowMajor GlslType.mostDepth at_ f.type))
  match b.count with
  | none => one (part 0)
  | some n => .array ((List.range n).map fun i => one (part i))

end Shaders.Glsl
