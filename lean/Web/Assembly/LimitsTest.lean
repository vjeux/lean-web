import Wasm.Embedding
import Web.Assembly.Limits

/-!
# The limits of the JavaScript API, each at its value and one above it

“An implementation must reject a module that exceeds one of the following limits” (WebAssembly JavaScript Interface, 9). The modules here are made in Lean and not from bytes, so that one with a million functions takes no time.
-/

namespace Web.Assembly.LimitsTest

open Wasm

def empty : Module := ⟨[], [], [], [], [], [], [], [], [], none, []⟩

def function (params results : Nat) : SubType := .SUB (some .FINAL) [] (.FUNC (List.replicate params .I32) (List.replicate results .I32))
def struct (fields : Nat) : SubType := .SUB (some .FINAL) [] (.STRUCT (List.replicate fields (.mk none .I32)))
def group (sts : List SubType) : TypeDef := .TYPE (.REC sts)
def u64 (n : Nat) : U64 := BitVec.ofNat 64 n

/-- A chain of types, each below the one before it: the last one has so many above it. -/
def chain (depth : Nat) : List TypeDef := (List.range (depth + 1)).map fun i => group [.SUB none (if i = 0 then [] else [.IDX (BitVec.ofNat 32 (i - 1))]) (.STRUCT [])]

/-- A module with `n` of what each sentence limits, and the most that the sentence allows. -/
def measured : List (String × Nat × (Nat → Module)) :=
  let func : Func := .FUNC 0 [] []
  let memory (at_ : AddrType) (lim : Limits) : Mem := .MEMORY (.PAGE at_ lim none)
  let table (n : Nat) : Table := .TABLE ⟨.I32, ⟨u64 n, none⟩, .REF (some .NULL) .FUNC⟩ [.REF_NULL .FUNC]
  let import_ (xt : ExternType) : Import := ⟨[], [], xt⟩
  let mt : MemType := .PAGE .I32 ⟨0, none⟩ none
  let tt : TableType := ⟨.I32, ⟨0, none⟩, .REF (some .NULL) .FUNC⟩
  [("types", 1000000, fun n => { empty with types := List.replicate n (group [function 0 0]) }),
   ("types of a group", 1000000, fun n => { empty with types := [group (List.replicate n (function 0 0))] }),
   ("subtypes", 63, fun n => { empty with types := chain n }),
   ("functions", 1000000, fun n => { empty with funcs := List.replicate n func }),
   ("imports", 1000000, fun n => { empty with imports := List.replicate n (import_ (.FUNC (.IDX 0))) }),
   ("exports", 1000000, fun n => { empty with exports := List.replicate n (.EXPORT [] (.FUNC 0)) }),
   ("globals", 1000000, fun n => { empty with globals := List.replicate n (.GLOBAL ⟨none, .I32⟩ []) }),
   ("tags", 1000000, fun n => { empty with tags := List.replicate n (.TAG (.IDX 0)) }),
   ("data segments", 100000, fun n => { empty with datas := List.replicate n (.DATA [] .PASSIVE) }),
   ("tables", 100000, fun n => { empty with tables := List.replicate n (table 0) }),
   ("tables, one imported", 100000, fun n => { empty with tables := List.replicate (n - 1) (table 0), imports := [import_ (.TABLE tt)] }),
   ("entries of a table", 10000000, fun n => { empty with tables := [table n] }),
   ("memories", 100, fun n => { empty with mems := List.replicate n (.MEMORY mt) }),
   ("memories, one imported", 100, fun n => { empty with mems := List.replicate (n - 1) (.MEMORY mt), imports := [import_ (.MEM mt)] }),
   ("pages of a 32-bit memory", 65536, fun n => { empty with mems := [memory .I32 ⟨u64 n, none⟩] }),
   ("pages that a 32-bit memory can have", 65536, fun n => { empty with mems := [memory .I32 ⟨0, some (u64 n)⟩] }),
   ("pages of a 64-bit memory", 137438953471, fun n => { empty with mems := [memory .I64 ⟨u64 n, none⟩] }),
   ("pages that a 64-bit memory can have", 137438953471, fun n => { empty with mems := [memory .I64 ⟨0, some (u64 n)⟩] }),
   ("parameters", 1000, fun n => { empty with types := [group [function n 0]] }),
   ("results", 1000, fun n => { empty with types := [group [function 0 n]] }),
   ("locals", 50000, fun n => { empty with types := [group [function 0 0]], funcs := [.FUNC 0 (List.replicate n (.LOCAL .I32)) []] }),
   ("locals, three of them parameters", 50000, fun n => { empty with types := [group [function 3 0]], funcs := [.FUNC 0 (List.replicate (n - 3) (.LOCAL .I32)) []] }),
   ("fields", 10000, fun n => { empty with types := [group [struct n]] }),
   ("operands of `array.new_fixed`", 10000, fun n => { empty with funcs := [.FUNC 0 [] [.BLOCK (.RESULT none) [.ARRAY_NEW_FIXED 0 (BitVec.ofNat 32 n)]]] })]

/-- spec 016 FR13: **each limit of a module at its value, and one above it.** Two more are in `limits_of_bytes`. Only the bytes of a module, 2^30 of them, are in none. -/
def limits_of_the_js_api : Bool := measured.all fun (_, most, make) => isWithinTheLimits ByteArray.empty (make most) && !isWithinTheLimits ByteArray.empty (make (most + 1))

#guard limits_of_the_js_api

/-- A module with one function whose body has `n` bytes: the count of its groups of locals, which is 0, `nop`s and an `end`. -/
def withBody (n : Nat) : ByteArray :=
  let leb (n : Nat) : List UInt8 := [UInt8.ofNat (n % 128 + 128), UInt8.ofNat (n / 128 % 128 + 128), UInt8.ofNat (n / 16384 % 128 + 128), UInt8.ofNat (n / 2097152)]
  let head : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00, 0x01, 0x04, 0x01, 0x60, 0x00, 0x00, 0x03, 0x02, 0x01, 0x00, 0x0A] ++ leb (n + 5) ++ [0x01] ++ leb n ++ [0x00]
  ⟨(head.toArray ++ Array.replicate (n - 2) 0x01).push 0x0B⟩

/-- spec 016 FR13: a body has 7,654,321 bytes at most, and a table gets ten million entries from a segment. -/
def limits_of_bytes : Bool :=
  Wasm.Limit.Binary.of (withBody 7654321) .code = 7654321 ∧ isWithinTheLimits (withBody 7654321) empty ∧ !isWithinTheLimits (withBody 7654322) empty ∧
  isWithinTheLimits ByteArray.empty { empty with elems := [.ELEM (.REF none .FUNC) (List.replicate 10000000 []) .PASSIVE] } ∧
    !isWithinTheLimits ByteArray.empty { empty with elems := [.ELEM (.REF none .FUNC) (List.replicate 10000001 []) .PASSIVE] }

#guard limits_of_bytes

/-- spec 016 FR13 (JS API, 9): “The maximum size of a table is 10,000,000”, and a 64-bit memory has 262,144 pages at most, when a module gets an instance or something grows. A 32-bit memory can't have more than its type allows. -/
def limits_of_a_run : Bool :=
  let P := profile 100
  let has (m : Module) : Bool := (Machine.roomFor P m).toBool
  let table (n : Nat) : Module := { empty with tables := [.TABLE ⟨.I32, ⟨u64 n, none⟩, .REF (some .NULL) .FUNC⟩ []] }
  let memory (n : Nat) : Module := { empty with mems := [.MEMORY (.PAGE .I64 ⟨u64 n, none⟩ none)] }
  let grown (n : Nat) : Bool := (Embedding.table_grow P { tables := #[⟨⟨.I32, ⟨1, none⟩, .REF (some .NULL) .FUNC⟩, #[.REF_NULL_ADDR]⟩] } 0 n .REF_NULL_ADDR).isSome
  has (table 10000000) ∧ !has (table 10000001) ∧ has (memory 262144) ∧ !has (memory 262145) ∧ grown 9999999 ∧ !grown 10000000

#guard limits_of_a_run

end Web.Assembly.LimitsTest
