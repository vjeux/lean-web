import Wasm.Limits.Execution
import Wasm.Machine.Results
import Wasm.Matching

/-!
# The configurations of the machine

The store has arrays where the source has lists, and a memory is an array of bytes. The instructions that are left to do are a list for each block that is open, with the values below it, so a step changes only
what its instruction is about (spec 016 FR14).
-/

namespace Wasm.Machine

/-- Why a run ends in a trap (spec 016 FR11). -/
inductive Trap where
  | unreachable
  | divideByZero
  | integerOverflow
  | invalidConversion
  | memoryBounds
  | tableBounds
  | arrayBounds
  | dataBounds
  | elemBounds
  /-- With the place in the table. -/
  | undefinedElement (i : Nat)
  | uninitializedElement (i : Nat)
  | signature
  | cast
  | nullFunction
  | nullReference
  | nullException
  | nullI31
  | nullStructure
  | nullArray
  /-- An atomic access whose address is no multiple of its width. -/
  | unaligned
  /-- A wait on a memory that no other thread can have. -/
  | unshared
  /-- An operator on vectors that the source gives an empty list for. -/
  | noResult
deriving Repr, DecidableEq

/-- Why it is a trap, in words (spec 016 FR12). -/
def Trap.text : Trap → String
  | .unreachable => "an instruction is reached that must not be"
  | .divideByZero => "an integer is divided by 0"
  | .integerOverflow => "the result does not fit its type"
  | .invalidConversion => "a NaN is no integer"
  | .memoryBounds => "the memory ends before this address"
  | .tableBounds => "the table ends before this index"
  | .arrayBounds => "the array ends before this index"
  | .dataBounds => "the data segment ends before this place"
  | .elemBounds => "the element segment ends before this place"
  | .undefinedElement i => s!"the table has no entry {i}"
  | .uninitializedElement i => s!"entry {i} of the table is null"
  | .signature => "the function has another type than the call"
  | .cast => "the reference is not of the type of the cast"
  | .nullFunction => "null is no function"
  | .nullReference => "the reference is null"
  | .nullException => "null is no exception"
  | .nullI31 => "null is no integer"
  | .nullStructure => "null is no structure"
  | .nullArray => "null is no array"
  | .unaligned => "the address of an atomic access is no multiple of its width"
  | .unshared => "a thread waits on a memory that is not shared"
  | .noResult => "the operator has no result for these operands"

structure Memory where
  type : MemType
  bytes : ByteArray

structure Table where
  type : TableType
  refs : Array Ref

/-- An instance of a module: the addresses of what it has, by index. -/
structure Instance where
  types : Array DefType := #[]
  /-- What each of the types stands for. -/
  shapes : Array CompType := #[]
  tags : Array TagAddr := #[]
  globals : Array GlobalAddr := #[]
  mems : Array MemAddr := #[]
  tables : Array TableAddr := #[]
  funcs : Array FuncAddr := #[]
  datas : Array DataAddr := #[]
  elems : Array ElemAddr := #[]
  exports : List ExportInst := []

structure Function where
  type : DefType
  /-- How many parameters and results it has. -/
  params : Nat
  results : Nat
  /-- Its module's instance, which a host function does not have. -/
  home : Nat
  code : FuncCode

structure Struct where
  type : DefType
  fields : Array FieldVal

structure Arr where
  type : DefType
  fields : Array FieldVal

/-- An element segment. -/
structure Elem where
  type : ElemType
  refs : Array Ref

structure Exn where
  tag : TagAddr
  fields : List Val

structure Store where
  tags : Array DefType := #[]
  globals : Array GlobalInst := #[]
  mems : Array Memory := #[]
  tables : Array Table := #[]
  funcs : Array Function := #[]
  datas : Array ByteArray := #[]
  elems : Array Elem := #[]
  structs : Array Struct := #[]
  arrays : Array Arr := #[]
  exns : Array Exn := #[]
  instances : Array Instance := #[]

/-- What is around the instructions of a block beside its label, for an exception that comes out of them. -/
inductive Handler where
  | none
  /-- The clauses of a `try_table`, which branch to labels outside of the block. -/
  | table (clauses : List Catch)
  /-- The clauses of a legacy `try`, which run inside of its label. -/
  | legacy (clauses : List Clause)
  /-- A legacy `try` that leaves its exceptions to the block with this label, counted from outside of it. -/
  | delegate (l : LabelIdx)
  /-- A clause of a legacy `try` that runs, with the exception that it caught. -/
  | caught (a : ExnAddr)

/-- A label, with what handles the exceptions in it. -/
structure Block where
  /-- How many values a branch to it takes along. -/
  arity : Nat
  /-- What a branch goes on with, in front of what is behind the block: the block itself if it is a loop. -/
  again : List Instr
  /-- The values below the block, the last one first. -/
  below : List Val
  /-- The instructions behind the block. -/
  rest : List Instr
  handler : Handler := .none

/-- The activation of a function. -/
structure Frame where
  arity : Nat
  locals : Array (Option Val) := #[]
  home : Instance := {}
  blocks : List Block := []
  /-- The values of the innermost block, the last one first. -/
  vals : List Val := []
  code : List Instr

structure Config where
  store : Store
  frame : Frame
  callers : List Frame := []
  /-- How many callers there are. -/
  depth : Nat := 0

/-- Whether something is more than there is room for. -/
def exceeds (n : Nat) (most : Option Nat) : Bool := (most.map fun m => decide (m < n)).getD false

/-- How a run ends. -/
inductive Outcome where
  | values (vs : List Val)
  | trap (why : Trap)
  | exception (a : ExnAddr)
  /-- There is more of a dimension than the profile allows, which is `most`. -/
  | exhausted (d : Limit.Execution) (most : Nat)
deriving DecidableEq

/-- What comes next. -/
inductive Next where
  | step (c : Config)
  /-- The specification leaves open which one of them. -/
  | ask (cs : Results Config)
  /-- A call of a host function: the configuration goes on once its results are on the stack. -/
  | host (name : String) (arguments : List Val) (c : Config)
  /-- The thread waits at a byte of a shared memory, if so many bits there are this number, for so many nanoseconds or without an end. The configuration goes on once a number is on its stack: 0 if somebody
  woke it, 1 if another value was there, and 2 if the time is over. Whoever has the other threads compares, so that nobody changes the value between that and the wait. -/
  | wait (a : MemAddr) (place width expected : Nat) (time : Option Nat) (c : Config)
  /-- At most so many threads that wait at a byte of a shared memory are woken. The configuration goes on once their number is on its stack. -/
  | notify (a : MemAddr) (place : Nat) (most : Nat) (c : Config)
  | done (s : Store) (o : Outcome)
  /-- No rule applies, which cannot happen to a valid module. -/
  | stuck (what : String)

/-- What the specification leaves open, and what there is room for: without a number, for everything (spec 016 FR13). -/
structure Profile where
  choices : Choices
  /-- How many calls there can be in one another. -/
  frames : Option Nat := none
  /-- The most of every other dimension of the appendix: a run ends where there is more. Nobody counts where this is none. -/
  most : Option (Limit.Execution → Option Nat) := none
  /-- A memory or a table has no more pages or entries than these: growing beyond them fails, and a module that defines one has no instance. -/
  pages : Option Nat := none
  entries : Option Nat := none

/-- The same choices, with room for everything. -/
def Profile.unlimited (P : Profile) : Profile := { choices := P.choices }

/-- The deterministic profile of the document's appendix: every operator has one result, the first one of those that it can have. Whether growing succeeds stays open. -/
def Profile.deterministic : Profile where
  choices := {
    ND := false, R_fmadd := ⟨0, by decide⟩, R_fmax := ⟨0, by decide⟩, R_fmin := ⟨0, by decide⟩, R_idot := ⟨0, by decide⟩, R_idot_add := ⟨0, by decide⟩, R_iq15mulr := ⟨0, by decide⟩,
    R_laneselect := ⟨0, by decide⟩, R_swizzle := ⟨0, by decide⟩, R_trunc_s := ⟨0, by decide⟩, R_trunc_u := ⟨0, by decide⟩, dots := () }

/-! ## Values -/

/-- The number of this type that a value is. -/
def num? (nt : NumType) : Val → Option (Num_ nt)
  | .CONST nt' c => if h : nt' = nt then some (h ▸ c) else none
  | _ => none

def vec? : Val → Option V128
  | .VCONST _ c => some c
  | _ => none

/-- An address or a length, of either size. -/
def nat? : Val → Option Nat
  | .CONST .I32 c => some c.toNat
  | .CONST .I64 c => some c.toNat
  | _ => none

def ref? : Val → Option Ref
  | .REF_I31_NUM i => some (.REF_I31_NUM i)
  | .REF_NULL_ADDR => some .REF_NULL_ADDR
  | .REF_STRUCT_ADDR a => some (.REF_STRUCT_ADDR a)
  | .REF_ARRAY_ADDR a => some (.REF_ARRAY_ADDR a)
  | .REF_FUNC_ADDR a => some (.REF_FUNC_ADDR a)
  | .REF_EXN_ADDR a => some (.REF_EXN_ADDR a)
  | .REF_HOST_ADDR a => some (.REF_HOST_ADDR a)
  | .REF_EXTERN r => some (.REF_EXTERN r)
  | _ => none

/-- An address or a length, with its type. -/
def addr? : Val → Option (AddrType × Nat)
  | .CONST .I32 c => some (.I32, c.toNat)
  | .CONST .I64 c => some (.I64, c.toNat)
  | _ => none

/-- So many values from the top of the stack, and those below them. Without as many there is no rule that takes them. -/
def split : Nat → List Val → Option (List Val × List Val)
  | 0, vs => some ([], vs)
  | _ + 1, [] => none
  | n + 1, v :: vs => (split n vs).map fun (taken, below) => (v :: taken, below)

/-- The number of this type of integers that a value is. -/
def natOf (nt : NumType) : Val → Option Nat
  | .CONST .I32 c => if nt = .I32 then some c.toNat else none
  | .CONST .I64 c => if nt = .I64 then some c.toNat else none
  | _ => none

def isRef : Val → Bool
  | .CONST .. | .VCONST .. => false
  | _ => true

def i32 (n : Nat) : Val := .CONST .I32 (BitVec.ofNat 32 n)
def bool (b : Bool) : Val := i32 (if b then 1 else 0)
def address (at_ : AddrType) (n : Nat) : Val := match at_ with
  | .I32 => .CONST .I32 (BitVec.ofNat 32 n)
  | .I64 => .CONST .I64 (BitVec.ofNat 64 n)

/-- The type of a reference, which every other type that it has is above of (`Ref_ok`). -/
def typeOfRef (s : Store) : Ref → Option RefType
  | .REF_NULL_ADDR => some (.REF (some .NULL) .BOT)
  | .REF_I31_NUM _ => some (.REF none .I31)
  | .REF_STRUCT_ADDR a => s.structs[a]?.map (.REF none ·.type.toHeapType)
  | .REF_ARRAY_ADDR a => s.arrays[a]?.map (.REF none ·.type.toHeapType)
  | .REF_FUNC_ADDR a => s.funcs[a]?.map (.REF none ·.type.toHeapType)
  | .REF_EXN_ADDR a => s.exns[a]?.map fun _ => .REF none .EXN
  | .REF_HOST_ADDR _ => some (.REF none .ANY)
  | .REF_EXTERN r => if isInternal s r then some (.REF none .EXTERN) else none
where
  /-- What an external reference can have in it: a reference of type `any` that is not null. -/
  isInternal (s : Store) : Ref → Bool
    | .REF_I31_NUM _ | .REF_HOST_ADDR _ => true
    | .REF_STRUCT_ADDR a => a < s.structs.size
    | .REF_ARRAY_ADDR a => a < s.arrays.size
    | _ => false

/-- `Ref_ok` for a closed type. -/
def hasRefType (s : Store) (r : Ref) (rt : RefType) : Bool := ((typeOfRef s r).map (Types.matchesRef · rt)).getD false

/-- `Val_ok` for a closed type. -/
def hasType (s : Store) (v : Val) (t : ValType) : Bool := match v, t with
  | .CONST .I32 _, .I32 | .CONST .I64 _, .I64 | .CONST .F32 _, .F32 | .CONST .F64 _, .F64 | .VCONST _ _, .V128 => true
  | v, .REF n ht => match ref? v with
    | some r => hasRefType s r (.REF n ht)
    | none => false
  | _, _ => false

/-! ## Bytes -/

/-- The number that `n` bytes from `i` on spell, the least one first. They are there: every instruction asks for the size first. -/
def natAt (bytes : ByteArray) (i : Nat) : (n : Nat) → Nat
  | 0 => 0
  | n + 1 => bytes[i]!.toNat + 256 * natAt bytes (i + 1) n

/-- Bytes with one of them changed, if it is there. -/
def putByte (bytes : ByteArray) (i : Nat) (b : Byte) : ByteArray := if h : i < bytes.size then bytes.set i b h else bytes

/-- Bytes with `n` of them from `i` on changed to those of a number. -/
def putNat (bytes : ByteArray) (i : Nat) : (n : Nat) → Nat → ByteArray
  | 0, _ => bytes
  | n + 1, v => putNat (putByte bytes i (UInt8.ofNat v)) (i + 1) n (v / 256)

/-- `n` zeros, by doubling what is there. -/
def zeros (n : Nat) : ByteArray := (go (n.log2 + 1) (ByteArray.empty.push 0)).extract 0 n
where
  go : Nat → ByteArray → ByteArray
    | 0, a => a
    | k + 1, a => go k (a ++ a)

/-- The number of the type `nt` that some bytes are. -/
def numAt (bytes : ByteArray) (i : Nat) : (nt : NumType) → Option (Num_ nt)
  | .I32 => some (BitVec.ofNat 32 (natAt bytes i 4))
  | .I64 => some (BitVec.ofNat 64 (natAt bytes i 8))
  | .F32 => Spec.inv_fbytes_ 32 (bytes.extract i (i + 4)).data.toList
  | .F64 => Spec.inv_fbytes_ 64 (bytes.extract i (i + 8)).data.toList

/-- The bits of a number, as a natural number. -/
def bitsOf : (nt : NumType) → Num_ nt → Option Nat
  | .I32, c => some c.toNat
  | .I64, c => some c.toNat
  | .F32, c => (Spec.fbytes_ 32 c).map fun bs => bs.foldr (fun b n => b.toNat + 256 * n) 0
  | .F64, c => (Spec.fbytes_ 64 c).map fun bs => bs.foldr (fun b n => b.toNat + 256 * n) 0

/-- `n` bits as a number of `m`, by its sign. -/
def extendNat (n m : Nat) (sx : Sx) (v : Nat) : Nat := match sx with
  | .U => v
  | .S => if v < 2 ^ (n - 1) then v else v + 2 ^ m - 2 ^ n

/-- The field value of this storage type that some bytes are. -/
def fieldAt (bytes : ByteArray) (i : Nat) : StorageType → Option FieldVal
  | .I8 => some (.PACK .I8 (BitVec.ofNat 8 (natAt bytes i 1)))
  | .I16 => some (.PACK .I16 (BitVec.ofNat 16 (natAt bytes i 2)))
  | .I32 => (numAt bytes i .I32).map (.CONST .I32)
  | .I64 => (numAt bytes i .I64).map (.CONST .I64)
  | .F32 => (numAt bytes i .F32).map (.CONST .F32)
  | .F64 => (numAt bytes i .F64).map (.CONST .F64)
  | .V128 => some (.VCONST .V128 (BitVec.ofNat 128 (natAt bytes i 16)))
  | _ => none

end Wasm.Machine
