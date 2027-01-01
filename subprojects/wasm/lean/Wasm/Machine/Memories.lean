import Wasm.Machine.Numeric

/-!
# The instructions on memories and tables

Each says what comes next, and none if the values on the stack are not those that validation promises. A memory is only looked at for its size before it is changed, so the array that is changed is nobody else's
and stays where it is (spec 016 FR11, FR14).
-/

namespace Wasm.Machine

namespace Config

/-- With these values on the stack, the last one first. -/
def put (c : Config) (vs : List Val) : Config := { c with frame := { c.frame with vals := vs } }

/-- The store taken apart before a part of it is changed: so nobody else holds the part, and it is changed in its place. -/
@[inline] def mapMems (c : Config) (g : Array Memory → Array Memory) : Config :=
  let ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  ⟨⟨tags, globals, g mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩

@[inline] def mapTables (c : Config) (g : Array Table → Array Table) : Config :=
  let ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  ⟨⟨tags, globals, mems, g tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩

@[inline] def mapStructs (c : Config) (g : Array Struct → Array Struct) : Config :=
  let ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  ⟨⟨tags, globals, mems, tables, funcs, datas, elems, g structs, arrays, exns, instances⟩, frame, callers, depth⟩

@[inline] def mapArrays (c : Config) (g : Array Arr → Array Arr) : Config :=
  let ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, g arrays, exns, instances⟩, frame, callers, depth⟩

@[inline] def mapGlobals (c : Config) (g : Array GlobalInst → Array GlobalInst) : Config :=
  let ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  ⟨⟨tags, g globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩

@[inline] def withMem (c : Config) (a : Nat) (f : ByteArray → ByteArray) : Config := c.mapMems (·.modify a fun ⟨type, bytes⟩ => ⟨type, f bytes⟩)

@[inline] def withTable (c : Config) (a : Nat) (f : Array Ref → Array Ref) : Config := c.mapTables (·.modify a fun ⟨type, refs⟩ => ⟨type, f refs⟩)

/-- The address of a memory, and how many bytes it has. -/
def mem? (c : Config) (x : Idx) : Option (Nat × Nat) := do
  let a ← c.frame.home.mems[x.toNat]?
  some (a, (← c.store.mems[a]?).bytes.size)

/-- The address of a table, and how many entries it has. -/
def table? (c : Config) (x : Idx) : Option (Nat × Nat) := do
  let a ← c.frame.home.tables[x.toNat]?
  some (a, (← c.store.tables[a]?).refs.size)

/-- Whether a reference is of a type that the module writes so. Nothing is of a type that the module does not have. -/
def isOf (c : Config) (r : Ref) (rt : RefType) : Bool := match Types.closeRef c.frame.home.types rt with
  | some rt => hasRefType c.store r rt
  | none => false

def trap (c : Config) (why : Trap) : Option Next := some (.done c.store (.trap why))

/-- With these values on the stack, and these instructions in front of the others. -/
def go (c : Config) (vs : List Val) (is : List Instr) : Config := { c with frame := { c.frame with vals := vs, code := is ++ c.frame.code } }

end Config

/-- How many bits a load reads, and how they are extended. -/
def loadBits : (nt : NumType) → Option (LoadOp nt) → Nat × Sx
  | nt, none => (Spec.size nt, .U)
  | .I32, some (op : LoadOp.Inn .I32) => (op.sz.i, op.sx)
  | .I64, some (op : LoadOp.Inn .I64) => (op.sz.i, op.sx)
  | .F32, some op => nomatch op
  | .F64, some op => nomatch op

/-- How many bits a store writes. -/
def storeBits : (nt : NumType) → Option (StoreOp nt) → Nat
  | nt, none => Spec.size nt
  | .I32, some (op : StoreOp.Inn .I32) => op.sz.i
  | .I64, some (op : StoreOp.Inn .I64) => op.sz.i
  | .F32, some op => nomatch op
  | .F64, some op => nomatch op

/-- The number that a load gives, from `n` bytes that are there. -/
def loaded (bytes : ByteArray) (i : Nat) (nt : NumType) (op : Option (LoadOp nt)) : Option (Num_ nt) :=
  let (bits, sx) := loadBits nt op
  match nt with
  | .I32 => some (BitVec.ofNat 32 (extendNat bits 32 sx (natAt bytes i (bits / 8))))
  | .I64 => some (BitVec.ofNat 64 (extendNat bits 64 sx (natAt bytes i (bits / 8))))
  | .F32 => numAt bytes i .F32
  | .F64 => numAt bytes i .F64

/-- How many bytes a load of a vector reads. -/
def vloadBytes {vt : VecType} : Option (VLoadOp vt) → Nat
  | none => 16
  | some (.SHAPE_X sz M _ _) => sz.i * M.i / 8
  | some (.SPLAT sz) | some (.ZERO sz _) => sz.i / 8

/-- Numbers of `bits` bits side by side, the first one lowest. -/
def sideBySide (bits : Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => n + 2 ^ bits * sideBySide bits ns

def vloaded {vt : VecType} (bytes : ByteArray) (i : Nat) : Option (VLoadOp vt) → V128
  | none => BitVec.ofNat 128 (natAt bytes i 16)
  | some (.SHAPE_X sz M sx _) => BitVec.ofNat 128 (sideBySide (2 * sz.i) ((List.range M.i).map fun k => extendNat sz.i (2 * sz.i) sx (natAt bytes (i + k * (sz.i / 8)) (sz.i / 8))))
  | some (.SPLAT sz) => BitVec.ofNat 128 (sideBySide sz.i (List.replicate (128 / sz.i) (natAt bytes i (sz.i / 8))))
  | some (.ZERO sz _) => BitVec.ofNat 128 (natAt bytes i (sz.i / 8))

/-- The lane `k` of `bits` bits. -/
def laneOf (bits : Nat) (c : V128) (k : Nat) : Nat := c.toNat / 2 ^ (k * bits) % 2 ^ bits

/-- How many numbers an address type has. -/
def reach (at_ : AddrType) : Nat := 2 ^ Spec.size at_.toNumType

def load8 (x : Idx) : Instr := .LOAD .I32 (some (show LoadOp.Inn .I32 from ⟨⟨8, by decide⟩, .U, by decide⟩)) x Spec.memarg0
def store8 (x : Idx) : Instr := .STORE .I32 (some (show StoreOp.Inn .I32 from ⟨⟨8, by decide⟩, by decide⟩)) x Spec.memarg0

/-- The address behind this one. The one behind the last is 0 again. -/
def following (at_ : AddrType) (i : Nat) : Instr := (address at_ (i + 1)).toInstr

/-- A growth, which the specification lets fail, too: "growing may fail" (`exec/instructions.rst`). -/
def growth (at_ : AddrType) (old : Nat) (fits : Bool) (failed : Config) (vs : List Val) (grown : Config → Config) : Option Next :=
  let no := failed.put (address at_ (reach at_ - 1) :: vs)
  if fits then some (.ask ⟨2, fun k => some (if k = 0 then (grown failed).put (address at_ old :: vs) else no)⟩) else some (.step no)

/-! ## Many places

The rules take each place for itself: one is read or written, and the instruction is there again for the others. The functions with `One` in their name say what such a rule does. Those with `All` say where the machine can do
all of it at once, because the rules come to the same end: no place is beyond the last one and no address comes to the end of its type, which none of a valid module does. -/

def fillOne (c : Config) (x : Idx) : List Val → Option Next
  | n :: w :: v :: vs => do
    let (at_, i) ← addr? v
    let n ← natOf at_.toNumType n
    if (c.mem? x).any fun (_, size) => i + n > size then c.trap .memoryBounds
    else if n = 0 then some (.step (c.put vs))
    else some (.step (c.go (w :: v :: vs) [store8 x, following at_ i, w.toInstr, (address at_ (n - 1)).toInstr, .MEMORY_FILL x]))
  | _ => none

/-- The memory, the place, the byte and how many there are. -/
def fillAll (c : Config) (x : Idx) : List Val → Option (Nat × Nat × Byte × Nat × List Val)
  | n :: .CONST .I32 b :: v :: vs => do
    let (a, size) ← c.mem? x
    let (at_, i) ← addr? v
    let n ← natOf at_.toNumType n
    if i + n ≤ size ∧ i + n ≤ reach at_ then some (a, i, UInt8.ofNat b.toNat, n, vs) else none
  | _ => none

/-- Whether one of two parts with `n` places is not all there. -/
def outside (one other : Option (Nat × Nat)) (i_1 i_2 n : Nat) : Bool := match one, other with
  | some (_, size_1), some (_, size_2) => i_1 + n > size_1 ∨ i_2 + n > size_2
  | _, _ => false

/-- The first one is copied first, or the last one if the places behind the first are still to be read. -/
def copyOne (c : Config) (x_1 x_2 : Idx) : List Val → Option Next
  | n :: v_2 :: v_1 :: vs => do
    let (at_1, i_1) ← addr? v_1
    let (at_2, i_2) ← addr? v_2
    let (at', n) ← addr? n
    if outside (c.mem? x_1) (c.mem? x_2) i_1 i_2 n then c.trap .memoryBounds
    else if n = 0 then some (.step (c.put vs))
    else if i_1 ≤ i_2 then
      some (.step (c.go (v_2 :: v_1 :: vs) [load8 x_2, store8 x_1, following at_1 i_1, following at_2 i_2, (address at' (n - 1)).toInstr, .MEMORY_COPY x_1 x_2]))
    else if i_1 + n ≤ reach at_1 ∧ i_2 + n ≤ reach at_2 then
      some (.step (c.go (address at_2 (i_2 + n - 1) :: address at_1 (i_1 + n - 1) :: vs) [load8 x_2, store8 x_1, v_1.toInstr, v_2.toInstr, (address at' (n - 1)).toInstr, .MEMORY_COPY x_1 x_2]))
    else none
  | _ => none

/-- Both memories and places, and how many there are. -/
def copyAll (c : Config) (x_1 x_2 : Idx) : List Val → Option (Nat × Nat × Nat × Nat × Nat × List Val)
  | n :: v_2 :: v_1 :: vs => do
    let (a_1, size_1) ← c.mem? x_1
    let (a_2, size_2) ← c.mem? x_2
    let (at_1, i_1) ← addr? v_1
    let (at_2, i_2) ← addr? v_2
    let (_, n) ← addr? n
    if (i_1 + n ≤ size_1 ∧ i_2 + n ≤ size_2) ∧ i_1 + n ≤ reach at_1 ∧ i_2 + n ≤ reach at_2 then some (a_1, a_2, i_1, i_2, n, vs) else none
  | _ => none

/-- The address and the size of a data segment. -/
def data? (c : Config) (y : Idx) : Option (Nat × Nat) := do
  let a ← c.frame.home.datas[y.toNat]?
  some (a, (← c.store.datas[a]?).size)

def initOne (c : Config) (x y : Idx) : List Val → Option Next
  | n :: j :: v :: vs => do
    let (at_, i) ← addr? v
    let j ← natOf .I32 j
    let n ← natOf .I32 n
    if outside (c.mem? x) (data? c y) i j n then c.trap (if (c.mem? x).any fun (_, size) => i + n > size then .memoryBounds else .dataBounds)
    else if n = 0 then some (.step (c.put vs))
    else do
      let (b, size) ← data? c y
      if j < size then
        some (.step (c.go (i32 (natAt (← c.store.datas[b]?) j 1) :: v :: vs) [store8 x, following at_ i, following .I32 j, (i32 (n - 1)).toInstr, .MEMORY_INIT x y]))
      else none
  | _ => none

/-- The memory, the segment, both places and how many there are. -/
def initAll (c : Config) (x y : Idx) : List Val → Option (Nat × Nat × Nat × Nat × Nat × List Val)
  | n :: j :: v :: vs => do
    let (a, size_1) ← c.mem? x
    let (b, size_2) ← data? c y
    let (at_, i) ← addr? v
    let j ← natOf .I32 j
    let n ← natOf .I32 n
    if (i + n ≤ size_1 ∧ j + n ≤ size_2) ∧ i + n ≤ reach at_ ∧ j + n ≤ reach .I32 then some (a, b, i, j, n, vs) else none
  | _ => none

/-- The instructions on memories. -/
def memory (P : Profile) (i : Instr) (c : Config) : Option Next := do
  match i, c.frame.vals with
  | .LOAD nt op x ao, v :: vs => do
    let (a, size) ← c.mem? x
    let i := (← nat? v) + ao.OFFSET.toNat
    if i + (loadBits nt op).1 / 8 > size then c.trap .memoryBounds
    else do let n ← loaded (← c.store.mems[a]?).bytes i nt op; some (.step (c.put (.CONST nt n :: vs)))
  | .STORE nt op x ao, w :: v :: vs => do
    let (a, size) ← c.mem? x
    let i := (← nat? v) + ao.OFFSET.toNat
    let n := storeBits nt op / 8
    let bits ← (num? nt w).bind (bitsOf nt)
    if i + n > size then c.trap .memoryBounds else some (.step ((c.put vs).withMem a fun bytes => putNat bytes i n bits))
  | .VLOAD _ op x ao, v :: vs => do
    let (a, size) ← c.mem? x
    let i := (← nat? v) + ao.OFFSET.toNat
    if i + vloadBytes op > size then c.trap .memoryBounds
    else do let w := vloaded (← c.store.mems[a]?).bytes i op; some (.step (c.put (.VCONST .V128 w :: vs)))
  | .VLOAD_LANE _ sz x ao j, .VCONST _ w :: v :: vs => do
    let (a, size) ← c.mem? x
    let i := (← nat? v) + ao.OFFSET.toNat
    let k := j.toNat
    if i + sz.i / 8 > size then c.trap .memoryBounds else if k ≥ 128 / sz.i then none
    else do
      let n := natAt (← c.store.mems[a]?).bytes i (sz.i / 8)
      let w := w.toNat - laneOf sz.i w k * 2 ^ (k * sz.i) + n * 2 ^ (k * sz.i)
      some (.step (c.put (.VCONST .V128 (BitVec.ofNat 128 w) :: vs)))
  | .VSTORE _ x ao, .VCONST _ w :: v :: vs => do
    let (a, size) ← c.mem? x
    let i := (← nat? v) + ao.OFFSET.toNat
    if i + 16 > size then c.trap .memoryBounds else some (.step ((c.put vs).withMem a fun bytes => putNat bytes i 16 w.toNat))
  | .VSTORE_LANE _ sz x ao j, .VCONST _ w :: v :: vs => do
    let (a, size) ← c.mem? x
    let i := (← nat? v) + ao.OFFSET.toNat
    if i + sz.i / 8 > size then c.trap .memoryBounds else if j.toNat ≥ 128 / sz.i then none
    else some (.step ((c.put vs).withMem a fun bytes => putNat bytes i (sz.i / 8) (laneOf sz.i w j.toNat)))
  | .MEMORY_SIZE x, vs => do
    let (a, size) ← c.mem? x
    let at_ := (← c.store.mems[a]?).type.addrtype
    if size % 65536 = 0 ∧ size / 65536 < reach at_ then some (.step (c.put (address at_ (size / 65536) :: vs))) else none
  | .MEMORY_GROW x, v :: vs => do
    let (at', n) ← addr? v
    match c.mem? x with
    | none => some (.step (c.put (address at' (reach at' - 1) :: vs)))
    | some (a, size) => do
      let ⟨at_, lim, share?⟩ := (← c.store.mems[a]?).type
      let new := size / 65536 + n
      let fits := size % 65536 = 0 ∧ size / 65536 < reach at' ∧ new ≤ 2 ^ (Spec.size at_.toNumType - 16) ∧ ¬exceeds new (lim.u64?.map (·.toNat)) ∧ ¬exceeds new P.pages
      growth at' (size / 65536) fits c vs fun c => c.mapMems (·.modify a fun m => ⟨.PAGE at_ ⟨BitVec.ofNat 64 new, lim.u64?⟩ share?, m.bytes ++ zeros (n * 65536)⟩)
  | .MEMORY_FILL x, vals => match fillAll c x vals with
    | some (a, i, b, n, vs) => some (.step ((c.put vs).withMem a fun bytes => n.fold (init := bytes) fun k _ bytes => putByte bytes (i + k) b))
    | none => fillOne c x vals
  | .MEMORY_COPY x_1 x_2, vals => match copyAll c x_1 x_2 vals with
    | some (a_1, a_2, i_1, i_2, n, vs) => do
      let part := (← c.store.mems[a_2]?).bytes.extract i_2 (i_2 + n)
      some (.step ((c.put vs).withMem a_1 fun bytes => part.copySlice 0 bytes i_1 n))
    | none => copyOne c x_1 x_2 vals
  | .MEMORY_INIT x y, vals => match initAll c x y vals with
    | some (a, b, i, j, n, vs) => do
      let data := (← c.store.datas[b]?).extract j (j + n)
      some (.step ((c.put vs).withMem a fun bytes => data.copySlice 0 bytes i n))
    | none => initOne c x y vals
  | .DATA_DROP y, _ => do
    let a ← c.frame.home.datas[y.toNat]?
    if a < c.store.datas.size then some (.step { c with store := { c.store with datas := c.store.datas.set! a ByteArray.empty } }) else none
  | _, _ => none

/-! ## Atomic instructions

Each is one step here, on the bytes that are there. What other orders several threads can see is not for one of them to say. -/

/-- The address of a memory and the place of an atomic access of so many bits in it. The address has to be a multiple of the width, which is asked before there has to be a memory. -/
def atomicPlace (c : Config) (x : Idx) (ao : MemArg) (v : Val) (bits : Nat) : Option (Except Trap (MemAddr × Nat)) := do
  let i := (← nat? v) + ao.OFFSET.toNat
  if i % (bits / 8) ≠ 0 then some (.error .unaligned) else do
    let (a, size) ← c.mem? x
    some (if i + bits / 8 > size then .error .memoryBounds else .ok (a, i))

/-- The integers of a type, if it has some. -/
def inn? : NumType → Option Inn
  | .I32 => some .I32
  | .I64 => some .I64
  | _ => none

/-- An integer of a type. -/
def integer (inn : Inn) (n : Nat) : Val := .CONST inn.toNumType (cast (Num__of_Inn inn) (BitVec.ofNat (Spec.size inn.toNumType) n))

def isShared (c : Config) (a : MemAddr) : Bool := (c.store.mems[a]?.map (·.type.share?.isSome)).getD false

/-- An atomic access of so many bits: its operands, then its place, then what it does there. -/
def access {α : Type} (c : Config) (x : Idx) (ao : MemArg) (bits : Nat) (operands : Option α) (v : Val) (at_ : α → MemAddr → Nat → Option Next) : Option Next := do
  let w ← operands
  match ← atomicPlace c x ao v bits with
  | .error why => c.trap why
  | .ok (a, i) => at_ w a i

def atomics (i : Instr) (c : Config) : Option Next :=
  match i, c.frame.vals with
  | .ATOMIC_LOAD nt op x ao, v :: vs => access c x ao (storeBits nt op) (inn? nt) v fun inn a i => do
    some (.step (c.put (integer inn (natAt (← c.store.mems[a]?).bytes i (storeBits nt op / 8)) :: vs)))
  | .ATOMIC_STORE nt op x ao, w :: v :: vs => access c x ao (storeBits nt op) (natOf nt w) v fun new a i =>
    some (.step ((c.put vs).withMem a fun bytes => putNat bytes i (storeBits nt op / 8) new))
  | .ATOMIC_RMW nt op f x ao, w :: v :: vs => access c x ao (storeBits nt op) (do some (← inn? nt, ← natOf nt w)) v fun (inn, w) a i => do
    let old := natAt (← c.store.mems[a]?).bytes i (storeBits nt op / 8)
    let new ← Spec.atop_ (Spec.size inn.toNumType) f (BitVec.ofNat _ old) (BitVec.ofNat _ w)
    some (.step ((c.put (integer inn old :: vs)).withMem a fun bytes => putNat bytes i (storeBits nt op / 8) new.toNat))
  | .ATOMIC_CMPXCHG nt op x ao, w :: e :: v :: vs => access c x ao (storeBits nt op) (do some (← inn? nt, ← natOf nt e, ← natOf nt w)) v fun (inn, expected, new) a i => do
    let old := natAt (← c.store.mems[a]?).bytes i (storeBits nt op / 8)
    let c := c.put (integer inn old :: vs)
    -- Only the bits that are read are compared.
    some (.step (if old = expected % 2 ^ storeBits nt op then c.withMem a fun bytes => putNat bytes i (storeBits nt op / 8) new else c))
  | .MEMORY_NOTIFY x ao, k :: v :: vs => access c x ao 32 (natOf .I32 k) v fun most a i =>
    some (if isShared c a then .notify a i most (c.put vs) else .step (c.put (i32 0 :: vs)))
  | .MEMORY_WAIT nt x ao, t :: e :: v :: vs => do
    let time ← natOf .I64 t
    let expected ← natOf nt e
    match ← atomicPlace c x ao v (Spec.size nt) with
    | .error .unaligned => c.trap .unaligned
    | place => do
      let (a, _) ← c.mem? x
      if ¬isShared c a then c.trap .unshared else match place with
        | .error why => c.trap why
        | .ok (_, i) => some (.wait a i (Spec.size nt) expected (if time < 2 ^ 63 then some time else none) (c.put vs))
  | .ATOMIC_FENCE, _ => some (.step c)
  | _, _ => none

/-- An array with these at the places from `i` on. -/
def putEach {α : Type} (into : Array α) (i : Nat) (part : Array α) : Array α := (part.foldl (init := (into, i)) fun (into, i) a => (into.set! i a, i + 1)).1

/-- There has to be an address behind each entry, also behind the last one: that is how the rules go on. -/
def fillTableOne (c : Config) (x : Idx) : List Val → Option Next
  | n :: w :: v :: vs => do
    let (at_, i) ← addr? v
    let n ← natOf at_.toNumType n
    if (c.table? x).any fun (_, size) => i + n > size then c.trap .tableBounds
    else if n = 0 then some (.step (c.put vs))
    else if i + 1 < reach at_ then some (.step (c.go (w :: v :: vs) [.TABLE_SET x, following at_ i, w.toInstr, (address at_ (n - 1)).toInstr, .TABLE_FILL x]))
    else none
  | _ => none

def fillTable (c : Config) (x : Idx) : List Val → Option (Nat × Nat × Ref × Nat × List Val)
  | n :: w :: v :: vs => do
    let (a, size) ← c.table? x
    let (at_, i) ← addr? v
    let r ← ref? w
    let n ← natOf at_.toNumType n
    if i + n ≤ size ∧ i + n < reach at_ then some (a, i, r, n, vs) else none
  | _ => none

def copyTableOne (c : Config) (x_1 x_2 : Idx) : List Val → Option Next
  | n :: v_2 :: v_1 :: vs => do
    let (at_1, i_1) ← addr? v_1
    let (at_2, i_2) ← addr? v_2
    let (at', n) ← addr? n
    if outside (c.table? x_1) (c.table? x_2) i_1 i_2 n then c.trap .tableBounds
    else if n = 0 then some (.step (c.put vs))
    else if i_1 ≤ i_2 then
      if i_1 + 1 < reach at_1 ∧ i_2 + 1 < reach at_2 then
        some (.step (c.go (v_2 :: v_1 :: vs) [.TABLE_GET x_2, .TABLE_SET x_1, following at_1 i_1, following at_2 i_2, (address at' (n - 1)).toInstr, .TABLE_COPY x_1 x_2]))
      else none
    else if i_1 + n ≤ reach at_1 ∧ i_2 + n ≤ reach at_2 then
      some (.step (c.go (address at_2 (i_2 + n - 1) :: address at_1 (i_1 + n - 1) :: vs) [.TABLE_GET x_2, .TABLE_SET x_1, v_1.toInstr, v_2.toInstr, (address at' (n - 1)).toInstr, .TABLE_COPY x_1 x_2]))
    else none
  | _ => none

def copyTable (c : Config) (x_1 x_2 : Idx) : List Val → Option (Nat × Nat × Nat × Nat × Nat × List Val)
  | n :: v_2 :: v_1 :: vs => do
    let (a_1, size_1) ← c.table? x_1
    let (a_2, size_2) ← c.table? x_2
    let (at_1, i_1) ← addr? v_1
    let (at_2, i_2) ← addr? v_2
    let (_, n) ← addr? n
    if (i_1 + n ≤ size_1 ∧ i_2 + n ≤ size_2) ∧ i_1 + n < reach at_1 ∧ i_2 + n < reach at_2 then some (a_1, a_2, i_1, i_2, n, vs) else none
  | _ => none

/-- The address and the size of an element segment. -/
def elem? (c : Config) (y : Idx) : Option (Nat × Nat) := do
  let a ← c.frame.home.elems[y.toNat]?
  some (a, (← c.store.elems[a]?).refs.size)

def initTableOne (c : Config) (x y : Idx) : List Val → Option Next
  | n :: j :: v :: vs => do
    let (at_, i) ← addr? v
    let j ← natOf .I32 j
    let n ← natOf .I32 n
    if outside (c.table? x) (elem? c y) i j n then c.trap (if (c.table? x).any fun (_, size) => i + n > size then .tableBounds else .elemBounds)
    else if n = 0 then some (.step (c.put vs))
    else if i + 1 < reach at_ ∧ j + 1 < reach .I32 then do
      let r ← (← c.store.elems[← c.frame.home.elems[y.toNat]?]?).refs[j]?
      some (.step (c.go (r.toVal :: v :: vs) [.TABLE_SET x, following at_ i, following .I32 j, (i32 (n - 1)).toInstr, .TABLE_INIT x y]))
    else none
  | _ => none

def initTable (c : Config) (x y : Idx) : List Val → Option (Nat × Nat × Nat × Nat × Nat × List Val)
  | n :: j :: v :: vs => do
    let (a, size_1) ← c.table? x
    let (b, size_2) ← elem? c y
    let (at_, i) ← addr? v
    let j ← natOf .I32 j
    let n ← natOf .I32 n
    if (i + n ≤ size_1 ∧ j + n ≤ size_2) ∧ i + n < reach at_ ∧ j + n < reach .I32 then some (a, b, i, j, n, vs) else none
  | _ => none

/-- The instructions on tables. -/
def tables (P : Profile) (i : Instr) (c : Config) : Option Next := do
  match i, c.frame.vals with
  | .TABLE_GET x, v :: vs => do
    let (a, _) ← c.table? x
    match (← c.store.tables[a]?).refs[← nat? v]? with
    | some r => some (.step (c.put (r.toVal :: vs)))
    | none => c.trap .tableBounds
  | .TABLE_SET x, w :: v :: vs => do
    let (a, size) ← c.table? x
    let i ← nat? v
    let r ← ref? w
    if i < size then some (.step ((c.put vs).withTable a (·.set! i r))) else c.trap .tableBounds
  | .TABLE_SIZE x, vs => do
    let (a, size) ← c.table? x
    let at_ := (← c.store.tables[a]?).type.addrtype
    if size < reach at_ then some (.step (c.put (address at_ size :: vs))) else none
  | .TABLE_GROW x, n :: w :: vs => do
    let r ← ref? w
    let (at', n) ← addr? n
    match c.table? x with
    | none => some (.step (c.put (address at' (reach at' - 1) :: vs)))
    | some (a, size) => do
      let ⟨at_, lim, rt⟩ := (← c.store.tables[a]?).type
      let new := size + n
      let fits := size < reach at' ∧ new < reach at_ ∧ ¬exceeds new (lim.u64?.map (·.toNat)) ∧ ¬exceeds new P.entries
      growth at' size fits c vs fun c => c.mapTables (·.modify a fun t => ⟨.mk at_ ⟨BitVec.ofNat 64 new, lim.u64?⟩ rt, t.refs ++ Array.replicate n r⟩)
  | .TABLE_FILL x, vals => match fillTable c x vals with
    | some (a, i, r, n, vs) => some (.step ((c.put vs).withTable a fun refs => n.fold (init := refs) fun k _ refs => refs.set! (i + k) r))
    | none => fillTableOne c x vals
  | .TABLE_COPY x_1 x_2, vals => match copyTable c x_1 x_2 vals with
    | some (a_1, a_2, i_1, i_2, n, vs) => do
      let part := (← c.store.tables[a_2]?).refs.extract i_2 (i_2 + n)
      some (.step ((c.put vs).withTable a_1 (putEach · i_1 part)))
    | none => copyTableOne c x_1 x_2 vals
  | .TABLE_INIT x y, vals => match initTable c x y vals with
    | some (a, b, i, j, n, vs) => do
      let part := (← c.store.elems[b]?).refs.extract j (j + n)
      some (.step ((c.put vs).withTable a (putEach · i part)))
    | none => initTableOne c x y vals
  | .ELEM_DROP y, _ => do
    let a ← c.frame.home.elems[y.toNat]?
    let type := (← c.store.elems[a]?).type
    some (.step { c with store := { c.store with elems := c.store.elems.set! a ⟨type, #[]⟩ } })
  | _, _ => none
end Wasm.Machine
