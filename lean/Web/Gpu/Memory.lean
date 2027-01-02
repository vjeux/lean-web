import Ecma.Machine.Memory
import Web.Gpu.Module

/-!
# The memory of a device

“Create a device allocation for _b_ where each byte is zero” (WebGPU §5.1.3): buffers of a quarter of a gigabyte are common, and most of their bytes are never touched. So an allocation is a Record with its size and
a List of pages, each a Data Block that is made when something other than zeros is written to it, and null before that (`MemoryOfZeros` in `spec-data/webgpu/20261116/timelines.notation`).
-/

namespace Web.Gpu

open Ecma

variable {M : Model}

/-- How many bytes a page has. The last one of an allocation has what is left. -/
def pageBytes : Nat := 65536

/-- An allocation: how many bytes it has, and where the List of its pages is. -/
structure Memory where
  size : Nat
  pages : Ref

def memoryOf (σ : M.Store) (r : Ref) : Option Memory := match M.field σ r n%"size", M.field σ r n%"pages" with
  | .math (.int (.ofNat size)), .list pages => some { size, pages }
  | .num x, .list pages => match Ecma.Machine.Prim.intOfNum x with
    | some (.ofNat size) => some { size, pages }
    | _ => none
  | _, _ => none

/-- A byte as an item of a Data Block. -/
def byteOf : Value M → Option Nat
  | .math (.int (.ofNat n)) => some n
  | _ => none

/-- The pieces of a range, each in one page: the page, where the piece begins in it, and how many bytes it has. -/
def piecesOf : (fuel offset count : Nat) → List (Nat × Nat × Nat)
  | 0, _, _ => []
  | fuel + 1, offset, count =>
    if count = 0 then [] else
      let first := offset % pageBytes
      let here := min count (pageBytes - first)
      (offset / pageBytes, first, here) :: piecesOf fuel (offset + here) (count - here)

/-- All pieces of a range. -/
def Memory.pieces (offset count : Nat) : List (Nat × Nat × Nat) := piecesOf (count / pageBytes + 2) offset count

/-- Some bytes, or `none` when the allocation ends before. -/
def Memory.read (m : Memory) (σ : M.Store) (offset count : Nat) : Option (List Nat) :=
  if m.size < offset + count then none else do
    let all ← (Memory.pieces offset count).mapM fun (page, first, here) => match M.elem σ m.pages page with
      | some (.record block) => (Ecma.Machine.Prim.elementsAt σ block here first).bind (·.mapM byteOf)
      | some .null => some (List.replicate here 0)
      | _ => none
    return all.flatten

/-- The store with other bytes from a place on, and `none` when they do not fit. -/
def Memory.write (m : Memory) (offset : Nat) (bytes : List Nat) (σ : M.Store) : Option M.Store :=
  let count := bytes.length
  if m.size < offset + count then none else
    (go (Memory.pieces offset count) bytes σ)
where
  go : List (Nat × Nat × Nat) → List Nat → M.Store → Option M.Store
    | [], _, σ => some σ
    | (page, first, here) :: more, bytes, σ => match M.elem σ m.pages page with
      | some (.record block) => go more (bytes.drop here) (Ecma.Machine.Memory.storeElems block first ((bytes.take here).map ofNat) σ)
      | some .null =>
        if (bytes.take here).all (· == 0) then go more (bytes.drop here) σ
        else
          let length := min pageBytes (m.size - page * pageBytes)
          match M.alloc σ n%"Data Block" [] with
          | (block, σ) =>
            let σ := M.setElems σ block ((List.replicate first 0 ++ bytes.take here ++ List.replicate (length - first - here) 0).map ofNat)
            go more (bytes.drop here) (M.setElem σ m.pages page (.record block))
      | _ => none

/-- A place or a count: a mathematical value of the steps, or the Number that a page gave. -/
private def countOf : Value M → Option Nat
  | .math (.int (.ofNat n)) => some n
  | .num x => match Ecma.Machine.Prim.intOfNum x with
    | some (.ofNat n) => some n
    | _ => none
  | _ => none

/-- `BytesOfMemory ( memory, offset, size )`: a List of the bytes. -/
def bytesOfMemory (memory : Ref) (offset size : Value M) : StoreOp M := fun σ => match memoryOf σ memory, countOf offset, countOf size with
  | some m, some offset, some size => match m.read σ offset size with
    | some bytes => match newList (bytes.map ofNat) σ with
      | (v, σ) => .value v σ ()
    | none => .stop (.stuck n%"BytesOfMemory" 0 n%"bytes that are not there")
  | _, _, _ => .stop (.stuck n%"BytesOfMemory" 0 n%"argument types")

/-- `BytesOfASequence ( sequence, offset, size )`: a List of some bytes of a byte sequence, as far as it has them. A copy into a texture takes those of one texel block after the other, and the List of all bytes
would be made for each of them. -/
def bytesOfASequence (sequence : M.Str) (offset size : Value M) : StoreOp M := fun σ => match countOf offset, countOf size with
  | some offset, some size => match bytesOf (.text (M.strSub sequence offset (offset + size))) with
    | some bytes => match newList (bytes.map ofNat) σ with
      | (v, σ) => .value v σ ()
    | none => .stop (.stuck n%"BytesOfASequence" 0 n%"not a byte sequence")
  | _, _ => .stop (.stuck n%"BytesOfASequence" 0 n%"argument types")

/-- spec 026 FR9: these are the bytes at the places from `offset` on, of all that `BytesOf` gives. -/
theorem bytes_of_a_part {sequence : M.Str} {bytes : List Nat} (h : bytesOf (.text sequence : Value M) = some bytes) (offset size : Nat) :
    bytesOf (.text (M.strSub sequence offset (offset + size)) : Value M) = some ((bytes.drop offset).take size) := by
  have all : (M.strUnits sequence).all (fun b => Nat.blt b 256) = true ∧ M.strUnits sequence = bytes := by
    simp only [bytesOf] at h
    split at h
    · next small => exact ⟨small, Option.some.inj h⟩
    · cases h
  have units : M.strUnits (M.strSub sequence offset (offset + size)) = (bytes.drop offset).take size := by
    rw [M.laws.strUnits_sub, all.2, List.drop_take, Nat.add_sub_cancel_left]
  have small : (M.strUnits (M.strSub sequence offset (offset + size))).all (fun b => Nat.blt b 256) = true := by
    rw [units, List.all_eq_true]
    intro b hb
    exact List.all_eq_true.mp (all.2 ▸ all.1) b (List.mem_of_mem_drop (List.mem_of_mem_take hb))
  rw [units] at small
  simp only [bytesOf, units, small]

/-- `WriteToMemory ( memory, offset, bytes )`. -/
def writeToMemory (memory : Ref) (offset : Value M) (bytes : Ref) : StoreOp M := fun σ => match memoryOf σ memory, countOf offset, (M.elems σ bytes).mapM byteOf with
  | some m, some offset, some bytes => match m.write offset bytes σ with
    | some σ => .value (.enum n%"unused") σ ()
    | none => .stop (.stuck n%"WriteToMemory" 0 n%"bytes that are not there")
  | _, _, _ => .stop (.stuck n%"WriteToMemory" 0 n%"argument types")

/-- The operations on the memory of a device, by their names and arguments. -/
def memoryOps : StoreOps M
  | alg, [.record memory, offset, .list bytes] => storeOps.find alg [(n%"WriteToMemory", writeToMemory memory offset bytes)]
  | alg, [.record memory, offset, size] => storeOps.find alg [(n%"BytesOfMemory", bytesOfMemory memory offset size)]
  | alg, [.text sequence, offset, size] => storeOps.find alg [(n%"BytesOfASequence", bytesOfASequence sequence offset size)]
  | _, _ => none

end Web.Gpu
