import Shaders.Wgsl.Join
import Shaders.Wgsl.Layout
import Shaders.Wgsl.Pack
import Shaders.Wgsl.Reorder

/-!
# Memory

The two kinds of memory that a shader has: values of variables that one invocation has for itself, and bytes that several share. Bytes are laid out as
WGSL §14.4.4 says, but a scalar that a shader wrote stays the scalar that it is, with the bounds of what it can be, until its bits are read as something else.
-/

namespace Shaders.Wgsl

open Raster.Real

/-- Two bytes of a buffer. -/
inductive Cell where
  /-- Bits that come from outside, or that were a part of something else. -/
  | bits (n : Nat)
  /-- The first half of a scalar with 32 bits. -/
  | first (type : Scalar) (is : Approx)
  /-- The second half of the scalar in the cell before. -/
  | second
  /-- A number of type `f16`. -/
  | half (is : Approx)
deriving Repr, Inhabited

/-- The contents of a buffer, two bytes in each cell. -/
abbrev Buffer := Array Cell

namespace Buffer

/-- A buffer of zero bytes: §7.3, “the zero value is all zero bytes.” -/
def zero (bytes : Nat) : Buffer := Array.replicate ((bytes + 1) / 2) (.bits 0)

/-- The bits of a cell, with all that they can be. -/
def bitsAt (b : Buffer) (i : Nat) : Bits := match b.getD i (.bits 0) with
  | .bits n => { width := 16, value := n, within := [(n, n)] }
  | .half x => bitsOf .f16 x
  | .first t x => half (bitsOf t x) 0
  | .second => match b.getD (i - 1) (.bits 0) with
    | .first t x => half (bitsOf t x) 1
    | _ => { width := 16, value := 0, within := [(0, 0)] }
where
  half (all : Bits) (i : Nat) : Bits := ((all.split 16)[i]?).getD { width := 16, value := 0, within := [(0, 0)] }

/-- The bits of a cell that are taken, without what else they can be. -/
def valueAt (b : Buffer) (i : Nat) : Nat := match b.getD i (.bits 0) with
  | .bits n => n
  | .half x => (valueOf .f16 x).2
  | .first t x => (valueOf t x).2 % 2 ^ 16
  | .second => match b.getD (i - 1) (.bits 0) with
    | .first t x => let (width, n) := valueOf t x; if 32 ≤ width then n >>> 16 % 2 ^ 16 else 0
    | _ => 0
where
  valueOf (s : Scalar) : Approx → Nat × Nat
    | .int n _ _ => (32, (n % 2 ^ 32).toNat)
    | .float x _ _ => let f := s.format?.getD binary32; (1 + f.exponentBits + f.fractionBits, Bits.valueOfFloat f x)
    | .bool b _ => (32, if b then 1 else 0)

private theorem valueOf_eq (s : Scalar) (x : Approx) : valueAt.valueOf s x = ((bitsOf s x).width, (bitsOf s x).value) := by
  cases x with
  | int n low high => rfl
  | float x range made => rfl
  | bool b isSure => cases b <;> rfl

private theorem width_says (s : Scalar) (x : Approx) : (bitsOf s x).width = 16 ∨ 32 ≤ (bitsOf s x).width := by
  cases x with
  | int n low high => exact .inr (Nat.le_refl 32)
  | bool b isSure => exact .inr (Nat.le_refl 32)
  | float x range made => cases s <;> first | exact .inl rfl | exact .inr (show 32 ≤ 32 by omega) | exact .inr (show 32 ≤ 64 by omega)

private theorem half_value (f : Bits) (i : Nat) (hi : i < 2) (h : f.width = 16 ∨ 32 ≤ f.width) :
    (bitsAt.half f i).value = if i = 0 ∨ 32 ≤ f.width then f.value >>> (i * 16) % 2 ^ 16 else 0 := by
  have len : i < f.width / 16 ↔ i = 0 ∨ 32 ≤ f.width := by omega
  simp only [bitsAt.half, Bits.split, List.getElem?_map]
  split
  · next c => rw [List.getElem?_range (len.mpr c)]; rfl
  · next c => rw [List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt fun e => c (len.mp e))]; rfl

/-- spec 067 FR2: the bits that are taken are those of the cell, though what else they can be isn't worked out. -/
theorem valueAt_eq (b : Buffer) (i : Nat) : b.valueAt i = (b.bitsAt i).value := by
  unfold valueAt bitsAt
  split
  · rfl
  · next x _ => rw [valueOf_eq]
  · next t x _ => rw [valueOf_eq, half_value _ 0 (by omega) (width_says t x)]; simp
  · split
    · next t x _ => rw [valueOf_eq, half_value _ 1 (by omega) (width_says t x)]; simp
    · rfl

/-- The scalar at a cell. “When a value V of type u32 or i32 is placed at byte offset k of a host-shared buffer, then: Byte k contains bits 0 through 7 of V; Byte
k+1 contains bits 8 through 15 of V; Byte k+2 contains bits 16 through 23 of V; Byte k+3 contains bits 24 through 31 of V”. “A value V of type f32 is
represented in IEEE-754 binary32 format.” “A value V of type f16 is represented in IEEE-754 binary16 format.” -/
def scalar (b : Buffer) (s : Scalar) (i : Nat) : Approx :=
  match b.getD i (.bits 0), s with
  | .half x, .f16 => x
  | .first t x, _ => if t = s then x else other
  | _, _ => other
where
  other : Approx := scalarOf s (if s = .f16 then b.bitsAt i else .join [b.bitsAt i, b.bitsAt (i + 1)])

/-- Make bits of a scalar of which one half will be written over. -/
private def free (b : Buffer) (i : Nat) : Buffer := match b.getD i (.bits 0) with
  | .first _ _ =>
    let low := (b.bitsAt i).value
    let high := (b.bitsAt (i + 1)).value
    (b.setIfInBounds i (.bits low)).setIfInBounds (i + 1) (.bits high)
  | .second =>
    let low := (b.bitsAt (i - 1)).value
    let high := (b.bitsAt i).value
    (b.setIfInBounds (i - 1) (.bits low)).setIfInBounds i (.bits high)
  | _ => b

/-- Write a scalar. -/
def setScalar (b : Buffer) (s : Scalar) (i : Nat) (x : Approx) : Buffer :=
  if s = .f16 then (b.free i).setIfInBounds i (.half x)
  else
    -- A scalar with 32 bits begins at an even cell, so only two numbers of 16 bits can be where it goes.
    (b.setIfInBounds i (.first s x)).setIfInBounds (i + 1) .second

/-- Write two bytes. The other half of a scalar that had one of them is bits from then on. -/
def setBits (b : Buffer) (i n : Nat) : Buffer := (b.free i).setIfInBounds i (.bits n)

/-- “64-bit integer layout: Some features of the WebGPU API write 64-bit unsigned integer values into buffers. When such a value V appears at byte offset k of a host-shared buffer, then: Byte k contains bits 0
through 7 of V”, and so on to “Byte k+7 contains bits 56 through 63 of V”. -/
def setWide (b : Buffer) (offset n : Nat) : Buffer :=
  (List.range 4).foldl (fun b i => b.setBits (offset / 2 + i) (n >>> (16 * i) % 2 ^ 16)) b

end Buffer

/-- How many bytes a scalar has. “bool” has the size of `u32` in the table of §14.4.1. -/
def Scalar.size (s : Scalar) : Nat := if s = .f16 then 2 else 4

namespace Types

/-- How far the columns of a matrix are apart: “Column vector i of V is placed at byte offset k + i × AlignOf(vecR<T>)”. -/
def columnStride (Γ : Types) (rows : Nat) (s : Scalar) : Nat := ((Γ.measure (.vec (.is rows) (.is s))).map (·.1)).getD (4 * s.size)

/-- Where a member of a structure is: “The i'th member of the structure value is placed at byte offset k + OffsetOfMember(S,i).” -/
def memberOffset (Γ : Types) (struct name : String) : Option (Nat × Ty) := (Γ.structure? struct).bind fun s => among s.members s.offsets
where
  among : List Member → List Nat → Option (Nat × Ty)
    | m :: members, offset :: offsets => if m.name = name then some (offset, m.type) else among members offsets
    | _, _ => none

/-- The value of a type at an offset in a buffer (§14.4.4). -/
def read (Γ : Types) (b : Buffer) : (fuel : Nat) → Ty → (offset : Nat) → Value
  | 0, _, _ => .array []
  | fuel + 1, t, offset =>
    let vec (s : Scalar) (n offset : Nat) : List Approx := (List.range n).map fun i => b.scalar s ((offset + i * s.size) / 2)
    match t with
    | .scalar s => .scalar s (b.scalar s (offset / 2))
    -- “V.x is placed at byte offset k; V.y is placed at byte offset k + SizeOf(T)” and so on.
    | .vec (.is n) (.is s) => .vec s (vec s n offset)
    | .mat (.is c) (.is r) (.is s) => .mat s ((List.range c).map fun i => vec s r (offset + i * Γ.columnStride r s))
    -- “it has the same internal layout as a value of the underlying type T.”
    | .atomic of => Γ.read b fuel of offset
    -- “Element i of the array is placed at byte offset k + i × StrideOf(A)”
    | .array of (some (.is n)) =>
      let stride := (Γ.strideOf of).getD 0
      .array ((List.range n).map fun i => Γ.read b fuel of (offset + i * stride))
    | .struct name => match Γ.structure? name with
      | some s => .struct ((s.members.zip s.offsets).map fun (m, own) => (m.name, Γ.read b fuel m.type (offset + own)))
      | none => .struct []
    | _ => .array []

/-- Write a value of a type at an offset. -/
def write (Γ : Types) : (fuel : Nat) → Ty → (offset : Nat) → Value → Buffer → Buffer
  | 0, _, _, _, b => b
  | fuel + 1, t, offset, v, b =>
    let vec (s : Scalar) (all : List Approx) (offset : Nat) (b : Buffer) : Buffer :=
      all.zipIdx.foldl (fun b (x, i) => b.setScalar s ((offset + i * s.size) / 2) x) b
    match t, v with
    | .scalar s, .scalar _ x => b.setScalar s (offset / 2) x
    | .vec _ (.is s), .vec _ all => vec s all offset b
    | .mat _ (.is r) (.is s), .mat _ columns =>
      columns.zipIdx.foldl (fun b (column, i) => vec s column (offset + i * Γ.columnStride r s) b) b
    | .atomic of, v => Γ.write fuel of offset v b
    | .array of _, .array all =>
      let stride := (Γ.strideOf of).getD 0
      all.zipIdx.foldl (fun b (v, i) => Γ.write fuel of (offset + i * stride) v b) b
    | .struct name, .struct members => match Γ.structure? name with
      | some s => ((s.members.zip s.offsets).zip members).foldl (fun b ((m, own), (_, v)) => Γ.write fuel m.type (offset + own) v b) b
      | none => b
    | _, _ => b

/-- The bytes that a value of a type has, as pairs of the first one and how many there are: “AccessibleBytes(T) is the set of byte offsets within an instance of
type T that contain data.” -/
def accessible (Γ : Types) : (fuel : Nat) → Ty → (offset : Nat) → List (Nat × Nat)
  | 0, _, _ => []
  | fuel + 1, t, offset => match t with
    | .scalar s => [(offset, s.size)]
    | .vec (.is n) (.is s) => [(offset, n * s.size)]
    | .mat (.is c) (.is r) (.is s) => (List.range c).map fun i => (offset + i * Γ.columnStride r s, r * s.size)
    | .atomic of => Γ.accessible fuel of offset
    | .array of (some (.is n)) =>
      let stride := (Γ.strideOf of).getD 0
      (List.range n).flatMap fun i => Γ.accessible fuel of (offset + i * stride)
    | .struct name => match Γ.structure? name with
      | some s => (s.members.zip s.offsets).flatMap fun (m, own) => Γ.accessible fuel m.type (offset + own)
      | none => []
    | _ => []

/-- “AccessibleSlots(T) is the set of integers i such that the intersection of the interval [4*i, 4*i+4) and AccessibleBytes(T) is not empty.” Of immediate data, “Only the accessible slots need to be
initialized via the WebGPU API before the immediate data variable is accessed in a shader.” (§7.3) -/
def accessibleSlots (Γ : Types) (t : Ty) : List Nat :=
  ((Γ.accessible ((Γ.traits t).depth + 2) t 0).flatMap fun (first, count) => (List.range ((first + count + 3) / 4 - first / 4)).map (first / 4 + ·)).eraseDups

/-- More than the steps that go through the parts of a type. -/
def depthOf (Γ : Types) (t : Ty) : Nat := (Γ.traits t).depth + 2

end Types

/-! ## References -/

/-- A step into a composite value. -/
inductive Step where
  | at (index : Nat)
  | member (name : String)
deriving DecidableEq, Repr

/-- The memory that a reference is to. -/
inductive Base where
  /-- An instance of a function-scope variable: §7.3, “each new iteration creates a new instance of the variable”. -/
  | «local» (instance_ : Nat)
  | «private» (name : String)
  /-- Memory that several invocations share: a variable of the workgroup, or a buffer. -/
  | shared (name : String)
deriving DecidableEq, Repr, Inhabited

/-- A reference, a pointer or a swizzle view: a place in memory. -/
structure Reference where
  base : Base
  /-- The way into the value of a variable, for memory that one invocation has for itself. -/
  path : List Step := []
  /-- The first byte, for memory that is shared, and how many bytes there are from there to the end of the view. -/
  offset : Nat := 0
  bytes : Nat := 0
  /-- §6.5.5: “A reference value is either valid or invalid.” -/
  isValid : Bool := true
  /-- Whether no other place is allowed, for an index had more than one value that it could have. -/
  isSure : Bool := true
  /-- Of a component of a vector, the first byte of the vector and how many it has: “a write access to a component of a vector may access all memory locations associated with
  that vector.” (§14.5.1) -/
  vector : Option (Nat × Nat) := none
  /-- The components of the vector that a swizzle view has. -/
  indices : Option (List Nat) := none
deriving Repr, Inhabited

namespace Value

/-- What is at the end of a way into a value. -/
def follow : List Step → Value → Option Value
  | [], v => some v
  | .at i :: rest, v => v.elements[i]?.bind (follow rest)
  | .member name :: rest, .struct members => (members.lookup name).bind (follow rest)
  | _, _ => none

/-- A value with something else at the end of a way into it. -/
def replace : List Step → Value → Value → Option Value
  | [], new, _ => some new
  | .at i :: rest, new, v => match v with
    | .vec s all => match rest, new with
      | [], .scalar _ x => if i < all.length then some (.vec s (all.set i x)) else none
      | _, _ => none
    | .mat s columns => do
      let column ← columns[i]?
      match ← replace rest new (.vec s column) with
      | .vec _ all => return .mat s (columns.set i all)
      | _ => none
    | .array all => do return .array (all.set i (← replace rest new (← all[i]?)))
    | _ => none
  | .member name :: rest, new, .struct members => do
    let new ← replace rest new (← members.lookup name)
    return .struct (members.map fun (own, v) => if own = name then (own, new) else (own, v))
  | _, _, _ => none

end Value

/-- “v[i] = u[Idx_i]”, the reading of a swizzle view (§6.5.4). -/
def swizzleRead (indices : List Nat) : Value → Value
  | .vec s all => .vec s (indices.map fun i => all.getD i (.zero s))
  | v => v

/-- “Initialize variable new to old_contents. For each i in 0..K-1: Set component Idx_i of new to the value of component i of update.” -/
def swizzleWrite (indices : List Nat) (old update : Value) : Value := match old, update with
  | .vec s all, .vec _ new => .vec s ((indices.zip new).foldl (fun all (i, x) => all.set i x) all)
  | v, _ => v

end Shaders.Wgsl
