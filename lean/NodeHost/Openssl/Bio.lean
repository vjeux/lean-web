import NodeHost.Asked
import NodeHost.Openssl.Basic

/-!
# BIO, OpenSSL's streams of bytes

By the pages `BIO_new(3)`, `BIO_meth_new(3)`, `BIO_read(3)`, `BIO_ctrl(3)`, `BIO_set_flags(3)`, `BIO_get_data(3)`, `BIO_s_mem(3)` and `BIO_s_file(3)`. A kind of BIO is a list of functions, and Node has one of its own; the library has
two in memory and one for files. A BIO is 64 bytes that nobody reads but this file, for its type is only declared in OpenSSL's headers: its kind at 0, the data of its kind at 8, and from 16 on its flags, whether it is ready, whether it
closes and what an empty one gives, four bytes each. One in memory has two `BUF_MEM` besides, at 32 and 40: one with what it was given, and one with what of that nobody has read. One for a file has that file as its data. A chain of BIOs
has one here, for nobody pushes another one.
-/

namespace NodeHost.Openssl.Bio

open Node.Cpp (M Ptr Byte load store alloc writeBytes missing undefined toInt)
open Node.Cpp.Library (bytesFrom bytesAt)
open NodeProgram.Gen (at_buf_mem_st_length at_buf_mem_st_data size_of_buf_mem_st)

/-! ## Kinds -/

/-- `BIO_meth_new()`: its functions are null at first. They stand one behind the other: to write, to read, `puts`, `gets`, `ctrl`, `create` and `destroy`, and behind them the type. -/
def newKind (type : Int32) (_name : Ptr) : M Ptr := do
  let p ← alloc 64
  Node.Cpp.zero 64 p
  store (p +ₚ 56) type
  return p
/-- `BIO_meth_set_write()` and the others -/
def setFunction (i : Nat) (kind f : Ptr) : M Int32 := do
  store (kind +ₚ 8 * i) f
  return 1
def functionOf (bio : Ptr) (i : Nat) : M Ptr := do load Ptr ((← load Ptr bio) +ₚ 8 * i)

/-- The kinds of the library itself: `BIO_s_mem()`, `BIO_s_secmem()`, which is the same without a secure heap, and `BIO_s_file()`. -/
def memory : Ptr := constant 0 1
def secureMemory : Ptr := constant 0 2
def file : Ptr := constant 0 3
/-- The filters that compress certificates (`BIO_f_zlib()`, `BIO_f_brotli()`, `BIO_f_zstd()`): Node asks only whether they are there. -/
def filter (i : Nat) : Ptr := constant 0 (4 + i)

def isMemory (bio : Ptr) : M Bool := do let kind ← load Ptr bio; return kind == memory || kind == secureMemory
def isFile (bio : Ptr) : M Bool := return (← load Ptr bio) == file
/-- Whether its kind is one that Node has made. -/
def isOwn (bio : Ptr) : M Bool := do return (constant? 0 (← load Ptr bio)).isNone

/-- The reasons of this part of the library that come here (`openssl/bioerr.h`). -/
def ofStreams : Nat := 32
def uninitialized : Nat := 120
def unsupportedMethod : Nat := 121
def readOnlyReason : Nat := 126
def noSuchFile : Nat := 128

/-! ## The fields of a BIO -/

def data (bio : Ptr) : M Ptr := load Ptr (bio +ₚ 8)
def setData (bio p : Ptr) : M Unit := store (bio +ₚ 8) p
def flags (bio : Ptr) : M Int32 := load Int32 (bio +ₚ 16)
def setFlags (bio : Ptr) (more : Int32) : M Unit := do store (bio +ₚ 16) ((← flags bio) ||| more)
def clearFlags (bio : Ptr) (less : Int32) : M Unit := do store (bio +ₚ 16) ((← flags bio) &&& ~~~less)
def isReady (bio : Ptr) : M Int32 := load Int32 (bio +ₚ 20)
def setReady (bio : Ptr) (n : Int32) : M Unit := store (bio +ₚ 20) n
def closes (bio : Ptr) : M Int32 := load Int32 (bio +ₚ 24)
def setCloses (bio : Ptr) (n : Int32) : M Unit := store (bio +ₚ 24) n

/-! ## Memory (`BIO_s_mem(3)`)

What nobody has read stands behind what somebody has. Each write moves it to the front, and so does a look at it in a BIO that is not only to be read (NOTES there; "Calling BIO_get_mem_ptr() prior to a BIO_reset() call … has the same effect
as a write operation"). A `BUF_MEM` has its length and its bytes, and then how many there is room for (`openssl/buffer.h`). -/

def readOnly : Int32 := 0x200
/-- `BIO_FLAGS_NONCLEAR_RST` -/
def keepsAll : Int32 := 0x400
def isReadOnly (bio : Ptr) : M Bool := return (← flags bio) &&& readOnly != 0

structure Buffer where
  length : Nat
  data : Ptr
def bufferAt (b : Ptr) : M Buffer := return ⟨(← load UInt64 (b +ₚ at_buf_mem_st_length)).toNat, ← load Ptr (b +ₚ at_buf_mem_st_data)⟩
def setBuffer (b : Ptr) (own : Buffer) : M Unit := do
  store (b +ₚ at_buf_mem_st_length) (UInt64.ofNat own.length)
  store (b +ₚ at_buf_mem_st_data) own.data
/-- What it was given, and what of it is left. -/
def given (bio : Ptr) : M Ptr := load Ptr (bio +ₚ 32)
def left (bio : Ptr) : M Ptr := load Ptr (bio +ₚ 40)

/-- What nobody has read, at the front of the memory. -/
def atFront (bio : Ptr) : M Unit := do
  if ← isReadOnly bio then return
  let (b, r) := (← given bio, ← left bio)
  let (all, rest) := (← bufferAt b, ← bufferAt r)
  if rest.data != all.data then
    Node.Cpp.copy rest.length all.data rest.data
    setBuffer b ⟨rest.length, all.data⟩
    setBuffer r ⟨rest.length, all.data⟩

/-- `BIO_write()` -/
def writeMemory (bio from_ : Ptr) (n : Int32) : M Int32 := do
  clearFlags bio 0xF
  if ← isReadOnly bio then
    raise ofStreams readOnlyReason
    return -1
  atFront bio
  let b ← given bio
  let (old, count) := (← bufferAt b, n.toNatClampNeg)
  let whole := old.length + count
  let data ← if whole ≤ (← load UInt64 (b +ₚ 16)).toNat then pure old.data else do
    let room := 2 * whole
    let p ← alloc room
    if old.length > 0 then Node.Cpp.copy old.length p old.data
    Node.Cpp.free old.data
    store (b +ₚ 16) (UInt64.ofNat room)
    pure p
  Node.Cpp.copy count (data +ₚ old.length) from_
  setBuffer b ⟨whole, data⟩
  setBuffer (← left bio) ⟨whole, data⟩
  return n

def take (bio : Ptr) (n : Nat) : M Unit := do
  let r ← left bio
  let rest ← bufferAt r
  setBuffer r ⟨rest.length - n, rest.data +ₚ n⟩

/-- `BIO_gets()`: up to the end of a line, and a zero behind that. -/
def lineOfMemory (bio to_ : Ptr) (size : Int32) : M Int32 := do
  let rest ← bufferAt (← left bio)
  let all ← bytesFrom rest.data (min rest.length (size.toNatClampNeg - 1))
  let line := all.takeWhile (· != 10)
  let n := if line.length < all.length then line.length + 1 else line.length
  writeBytes to_ ((all.take n ++ [0]).map Byte.number)
  take bio n
  return Int32.ofNat n

/-- `BIO_ctrl()`, by the numbers of `openssl/bio.h`: "Source/sink BIOs return an 0 if they do not recognize the BIO_ctrl() operation". -/
def controlMemory (bio : Ptr) (command : Int32) (number : Int64) (place : Ptr) : M Int64 := do
  let (b, r) := (← given bio, ← left bio)
  match command with
  | 1 => -- BIO_reset
    let all ← bufferAt b
    if !(← isReadOnly bio) && (← flags bio) &&& keepsAll == 0 then setBuffer b ⟨0, all.data⟩
    setBuffer r (← bufferAt b)
    return 1
  | 2 => return if (← bufferAt r).length = 0 then 1 else 0 -- BIO_eof
  | 3 => -- BIO_get_mem_data
    let rest ← bufferAt r
    if place != .null then store place rest.data
    return Int64.ofNat rest.length
  | 8 => return (← closes bio).toInt64
  | 9 => setCloses bio number.toInt32; return 1
  | 10 => return Int64.ofNat (← bufferAt r).length -- BIO_pending
  | 11 | 12 => return 1 -- BIO_flush
  | 130 => store (bio +ₚ 28) number.toInt32; return 1 -- BIO_set_mem_eof_return
  | 115 => -- BIO_get_mem_ptr
    atFront bio
    if place != .null then store place (if ← isReadOnly bio then r else b)
    return 1
  | 114 => missing "BIO_set_mem_buf"
  | _ => return 0

/-! ## Files (`BIO_s_file(3)`): a `FILE` of C, whose end is known once somebody has read there -/

/-- `BIO_gets()` -/
def lineOfFile (bio to_ : Ptr) (size : Int32) : M Int32 := do
  let p ← C.fgets to_ size (← data bio)
  if p == .null then
    store (bio +ₚ 28) (1 : Int32)
    writeBytes to_ [.number 0]
    return 0
  return Int32.ofNat (← bytesAt to_).length

def writeFile (bio from_ : Ptr) (n : Int32) : M Int32 := do
  return if (← C.fwrite from_ 1 (UInt64.ofNat n.toNatClampNeg) (← data bio)) == 0 then 0 else n

def controlFile (bio : Ptr) (command : Int32) (number : Int64) (_place : Ptr) : M Int64 := do
  match command with
  | 1 => -- BIO_reset: "they return 0 for success and -1 for failure"
    let fd := toInt (← load Int32 (← data bio))
    match ← onFiles fd (Disk.seek fd 0 0) with
    | .ok _ => store (bio +ₚ 28) (0 : Int32); return 0
    | .error _ => return -1
  | 2 => return (← load Int32 (bio +ₚ 28)).toInt64
  | 8 => return (← closes bio).toInt64
  | 9 => setCloses bio number.toInt32; return 1
  | 11 | 12 => return 1
  | _ => return 0

/-! ## What the program calls -/

def newEmpty (kind : Ptr) : M Ptr := do
  let bio ← alloc 64
  Node.Cpp.zero 64 bio
  store bio kind
  setCloses bio 1
  return bio

/-- A BIO in memory with two buffers over the same bytes. -/
def newMemory (kind : Ptr) (own : Buffer) (room : Nat) : M Ptr := do
  let bio ← newEmpty kind
  for place in [32, 40] do
    let b ← alloc size_of_buf_mem_st
    Node.Cpp.zero size_of_buf_mem_st b
    setBuffer b own
    store (b +ₚ 16) (UInt64.ofNat room)
    store (bio +ₚ place) b
  setReady bio 1
  return bio

/-- `BIO_new_mem_buf()`: one that reads bytes where they are. -/
def newOn (from_ : Ptr) (n : Int32) : M Ptr := do
  if from_ == .null then
    raise ofStreams 786690  -- `ERR_R_PASSED_NULL_PARAMETER`
    return .null
  let n ← if n < 0 then (do return (← bytesAt from_).length) else pure n.toNatClampNeg
  let bio ← newMemory memory ⟨n, from_⟩ n
  setFlags bio readOnly
  return bio

/-- `BIO_new_fp()` -/
def newOnFile (own : Ptr) (closes : Int32) : M Ptr := do
  let bio ← newEmpty file
  setCloses bio (closes &&& 1)
  setData bio own
  setReady bio 1
  return bio

/-- `BIO_new_file()` -/
def newFile (name mode : Ptr) : M Ptr := do
  let own ← C.fopen name mode
  if own == .null then
    let n := (← load Int32 (← C.errno_location)).toNatClampNeg
    raise 2 n s!"calling fopen({← C.pathAt name}, {← C.pathAt mode})"
    raise ofStreams (if n == 2 || n == 6 then noSuchFile else 524290)  -- `ERR_R_SYS_LIB`
    return .null
  newOnFile own 1

section
variable (asked : Asked)

/-- `BIO_new()`: a kind with a `create` function says by itself when a BIO is ready. -/
def new (kind : Ptr) : M Ptr := do
  if kind == memory || kind == secureMemory then
    let bio ← newMemory kind ⟨0, .null⟩ 0
    store (bio +ₚ 28) (-1 : Int32)
    return bio
  let bio ← newEmpty kind
  if !(← isOwn bio) then missing "a BIO of this kind"
  let create ← functionOf bio 5
  if create == .null then setReady bio 1 else if (← asked.choose create bio) ≤ 0 then
    raise ofStreams 786693  -- `ERR_R_INIT_FAIL`
    Node.Cpp.free bio
    return .null
  return bio

/-- `BIO_free()`, `BIO_free_all()`: with the flag `BIO_CLOSE` what the BIO is on goes as well. -/
def free (bio : Ptr) : M Unit := do
  if bio == .null then return
  if ← isOwn bio then
    let destroy ← functionOf bio 6
    if destroy != .null then let _ ← asked.choose destroy bio
  else if ← isFile bio then
    if (← closes bio) != 0 then let _ ← C.fclose (← data bio)
  else
    let b ← given bio
    if (← closes bio) != 0 then
      if !(← isReadOnly bio) then Node.Cpp.free (← bufferAt b).data
      Node.Cpp.free b
    Node.Cpp.free (← left bio)
  Node.Cpp.free bio

/-- A BIO that isn't ready yet, or has no function for what it is asked: no page names the errors. -/
def refused (reason : Nat) (value : Int32) : M Int32 := do
  raise ofStreams reason
  return value

/-- `BIO_write()` -/
def write (bio from_ : Ptr) (n : Int32) : M Int32 := do
  if bio == .null || n ≤ 0 then return 0
  if ← isOwn bio then
    let f ← functionOf bio 0
    if f == .null then return ← refused unsupportedMethod (-2)
    if (← isReady bio) == 0 then return ← refused uninitialized (-1)
    return ← asked.bytes f bio from_ n
  if ← isFile bio then writeFile bio from_ n else writeMemory bio from_ n

/-- `BIO_gets()` -/
def line (bio to_ : Ptr) (size : Int32) : M Int32 := do
  if ← isOwn bio then
    let f ← functionOf bio 3
    if f == .null then return ← refused unsupportedMethod (-2)
    if (← isReady bio) == 0 then return ← refused uninitialized (-1)
    return ← asked.bytes f bio to_ size
  if ← isFile bio then lineOfFile bio to_ size else lineOfMemory bio to_ size

/-- `BIO_ctrl()` -/
def control (bio : Ptr) (command : Int32) (number : Int64) (place : Ptr) : M Int64 := do
  if bio == .null then return -1
  if ← isOwn bio then
    let f ← functionOf bio 4
    if f == .null then return (← refused unsupportedMethod (-2)).toInt64
    return ← asked.control f bio command number place
  if ← isFile bio then controlFile bio command number place else controlMemory bio command number place

/-- `BIO_printf()` -/
def print (bio format rest : Ptr) : M Int32 := do
  let list ← alloc 24
  Node.Cpp.Library.vaStart list rest
  let all ← Node.Cpp.Library.printed list (← bytesAt format) []
  Node.Cpp.free list
  if all.isEmpty then return 0
  let p ← Node.Cpp.allocWith (all.map Byte.number).toArray
  let n ← write asked bio p (Int32.ofNat all.length)
  Node.Cpp.free p
  return n

end

end NodeHost.Openssl.Bio
