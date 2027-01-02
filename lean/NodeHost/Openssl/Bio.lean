import NodeHost.Asked
import NodeHost.Openssl.Memory

/-!
# BIO, OpenSSL's streams of bytes

By the pages `BIO_new(3)`, `BIO_meth_new(3)`, `BIO_read(3)`, `BIO_ctrl(3)`, `BIO_set_flags(3)`, `BIO_get_data(3)`, `BIO_s_mem(3)` and `BIO_s_file(3)`; and where they leave something open, by the library's own files: what every BIO does in
[`crypto/bio/bio_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/bio/bio_lib.c) and [`crypto/bio/bio_meth.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/bio/bio_meth.c), one in memory in [`crypto/bio/bss_mem.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/bio/bss_mem.c), and one over a file in
[`crypto/bio/bss_file.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/bio/bss_file.c).

A kind of BIO is a list of functions, and Node has one of its own; the library has two in memory and one for files. A BIO is 32 bytes that nobody reads but this file, for its type is only declared in OpenSSL's headers: its kind at 0, the
data of its kind at 8, and from 16 on four bytes each for its flags, whether it is ready, whether it closes, and what an empty one gives. A chain of BIOs has one here, for nobody pushes another one.
-/

namespace NodeHost.Openssl.Bio

open Node.Cpp (M Ptr Byte load store alloc writeBytes unsupported toInt)
open Node.Cpp.Library (bytesFrom bytesAt)
open NodeProgram.Gen (at_buf_mem_st_length at_buf_mem_st_data size_of_buf_mem_st)

/-! ## Kinds -/

/-- `BIO_meth_new(3)`: its functions are null at first. They stand one behind the other: to write, to read, `puts`, `gets`, `ctrl`, `create` and `destroy`, and behind them the type. -/
def newKind (type : Int32) (_name : Ptr) : M Ptr := do
  let p ← alloc 64
  Node.Cpp.zero 64 p
  store (p +ₚ 56) type
  return p
/-- `BIO_meth_set_write(3)` and the others -/
def setFunction (i : Nat) (kind f : Ptr) : M Int32 := do
  store (kind +ₚ 8 * i) f
  return 1
def functionOf (bio : Ptr) (i : Nat) : M Ptr := do load Ptr ((← load Ptr bio) +ₚ 8 * i)

/-- The kinds of the library itself: `BIO_s_mem(3)`, `BIO_s_secmem(3)`, whose bytes are on the heap for secrets, and `BIO_s_file(3)`. -/
def memory : Ptr := constant 0 1
def secureMemory : Ptr := constant 0 2
def file : Ptr := constant 0 3
/-- The filters that compress certificates (`BIO_f_zlib(3)`, `BIO_f_brotli(3)`, `BIO_f_zstd(3)`): Node asks only whether they are there. -/
def filter (i : Nat) : Ptr := constant 0 (4 + i)

def isMemory (bio : Ptr) : M Bool := do let kind ← load Ptr bio; return kind == memory || kind == secureMemory
def isFile (bio : Ptr) : M Bool := return (← load Ptr bio) == file
/-- Whether its kind is one that Node has made. -/
def isOwn (bio : Ptr) : M Bool := do return (constant? 0 (← load Ptr bio)).isNone

/-- `ERR_LIB_BIO` and its reasons `BIO_R_…` that come here (`openssl/bioerr.h`). -/
def ofStreams : Nat := 32
def uninitialized : Nat := 120
def unsupportedMethod : Nat := 121
def invalidArgument : Nat := 125
def writeToReadOnly : Nat := 126
def noSuchFile : Nat := 128
/-- `ERR_R_PASSED_NULL_PARAMETER`, `ERR_R_SYS_LIB` -/
def passedNull : Nat := fatal 258
def ofSystem : Nat := common 2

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
/-- What an empty one gives (`BIO_set_mem_eof_return(3)`). -/
def ofEmpty (bio : Ptr) : M Int32 := load Int32 (bio +ₚ 28)
def setOfEmpty (bio : Ptr) (n : Int32) : M Unit := store (bio +ₚ 28) n

/-- `BIO_clear_retry_flags(3)` and `BIO_set_retry_read(3)` -/
def clearRetry (bio : Ptr) : M Unit := clearFlags bio 0xF
def setRetryRead (bio : Ptr) : M Unit := setFlags bio 0x9

/-! ## `BUF_MEM`, by [`crypto/buffer/buffer.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/buffer/buffer.c)

It has its length and its bytes, and then how many there is room for and its flags, of which there is one: that its bytes are on the heap for secrets (`openssl/buffer.h`). -/

structure Buffer where
  length : Nat := 0
  data : Ptr := .null
  room : Nat := 0
  isSecure : Bool := false
def bufferAt (b : Ptr) : M Buffer :=
  return ⟨(← load UInt64 (b +ₚ at_buf_mem_st_length)).toNat, ← load Ptr (b +ₚ at_buf_mem_st_data), (← load UInt64 (b +ₚ 16)).toNat, (← load UInt64 (b +ₚ 24)) != 0⟩
def setBuffer (b : Ptr) (own : Buffer) : M Unit := do
  store (b +ₚ at_buf_mem_st_length) (UInt64.ofNat own.length)
  store (b +ₚ at_buf_mem_st_data) own.data
  store (b +ₚ 16) (UInt64.ofNat own.room)
  store (b +ₚ 24) (if own.isSecure then (1 : UInt64) else 0)
def newBuffer (isSecure : Bool) : M Ptr := do
  let b ← alloc size_of_buf_mem_st
  setBuffer b { isSecure }
  return b

def freeBytes (own : Buffer) : M Unit := (if own.isSecure then secureClearFree else clearFree) own.data (UInt64.ofNat own.room)
/-- `BUF_MEM_grow_clean(3)`: another length, with zeros in what comes to it and in what goes. When there is no room, there is for a third more than asked. -/
def grow (b : Ptr) (n : Nat) : M Bool := do
  let own ← bufferAt b
  if n ≤ own.length then
    if own.data != .null then Node.Cpp.zero (own.length - n) (own.data +ₚ n)
    setBuffer b { own with length := n }
    return true
  let own ← if n ≤ own.room then pure own else do
    if n > 0x5FFFFFFC then
      raise 7 (common 262)  -- `ERR_LIB_BUF`, `ERR_R_PASSED_INVALID_ARGUMENT`
      return false
    let room := (n + 3) / 3 * 4
    let p ← if own.isSecure then newSecure (UInt64.ofNat room) newMemory else newMemory (UInt64.ofNat room)
    if p == .null then return false
    if own.data != .null then
      Node.Cpp.copy own.length p own.data
      freeBytes own
    pure { own with data := p, room }
  Node.Cpp.zero (n - own.length) (own.data +ₚ own.length)
  setBuffer b { own with length := n }
  return true
/-- `BUF_MEM_free(3)` -/
def freeBuffer (b : Ptr) : M Unit := do
  freeBytes (← bufferAt b)
  Node.Cpp.free b

/-! ## Memory (`BIO_s_mem(3)`)

Its data are two `BUF_MEM`. What a BIO that can be written to has is in the first, and what of it nobody has read in the second; each write moves that to the front, and so does a look at it. One that can only be read has it the other way
round: it reads from the first, and the second keeps what it began with. -/

/-- `BIO_FLAGS_MEM_RDONLY` and `BIO_FLAGS_NONCLEAR_RST` -/
def readOnly : Int32 := 0x200
def keepsAll : Int32 := 0x400
def isReadOnly (bio : Ptr) : M Bool := return (← flags bio) &&& readOnly != 0

def buffers (bio : Ptr) : M (Ptr × Ptr) := do
  let both ← data bio
  return (← load Ptr both, ← load Ptr (both +ₚ 8))
/-- The one that it reads from, and the other one. -/
def sides (bio : Ptr) : M (Ptr × Ptr) := do
  let (b, r) ← buffers bio
  return if ← isReadOnly bio then (b, r) else (r, b)

/-- `mem_buf_sync`: what nobody has read, at the front of the memory. -/
def atFront (bio : Ptr) : M Unit := do
  let (b, r) ← buffers bio
  let (all, rest) := (← bufferAt b, ← bufferAt r)
  if rest.data != all.data then
    Node.Cpp.copy rest.length all.data rest.data
    setBuffer b { all with length := rest.length }
    setBuffer r { rest with data := all.data }

/-- `mem_read`: as much as there is, and when there is nothing, what it was told to give then. -/
def readMemory (bio to_ : Ptr) (n : Int32) : M Int32 := do
  let (from_, _) ← sides bio
  clearRetry bio
  let own ← bufferAt from_
  let count := if 0 ≤ n && own.length < n.toNatClampNeg then Int32.ofNat own.length else n
  if to_ != .null && count > 0 then
    Node.Cpp.copy count.toNatClampNeg to_ own.data
    setBuffer from_ { own with length := own.length - count.toNatClampNeg, data := own.data +ₚ count.toNatClampNeg, room := own.room - count.toNatClampNeg }
    return count
  if own.length ≠ 0 then return count
  let n ← ofEmpty bio
  if n != 0 then setRetryRead bio
  return n

/-- `mem_write` -/
def writeMemory (bio from_ : Ptr) (n : Int32) : M Int32 := do
  if ← isReadOnly bio then
    raise ofStreams writeToReadOnly
    return -1
  clearRetry bio
  if n == 0 then return 0
  if from_ == .null then
    raise ofStreams passedNull
    return -1
  let (b, r) ← buffers bio
  let old := (← bufferAt r).length
  atFront bio
  if !(← grow b (old + n.toNatClampNeg)) then return -1
  let own ← bufferAt b
  Node.Cpp.copy n.toNatClampNeg (own.data +ₚ old) from_
  setBuffer r own
  return n

/-- `mem_gets`: up to the end of a line, and a zero behind that. -/
def lineOfMemory (bio to_ : Ptr) (size : Int32) : M Int32 := do
  let (from_, _) ← sides bio
  clearRetry bio
  let own ← bufferAt from_
  let count := min own.length (size.toNatClampNeg - 1)
  if count = 0 then
    store to_ (0 : UInt8)
    return 0
  let all ← bytesFrom own.data count
  let n := min count ((all.takeWhile (· != 10)).length + 1)
  let n ← readMemory bio to_ (Int32.ofNat n)
  if n > 0 then store (to_ +ₚ n.toNatClampNeg) (0 : UInt8)
  return n

/-- `mem_ctrl`, by the numbers of `openssl/bio.h`; what it doesn't know it answers with 0. -/
def controlMemory (bio : Ptr) (command : Int32) (number : Int64) (place : Ptr) : M Int64 := do
  let (b, r) ← buffers bio
  let (from_, other) ← sides bio
  let own ← bufferAt from_
  match command with
  | 1 => -- `BIO_CTRL_RESET`
    let all ← bufferAt b
    if all.data != .null then
      if ← isReadOnly bio then setBuffer b (← bufferAt r)
      else
        if (← flags bio) &&& keepsAll == 0 then
          Node.Cpp.zero all.room all.data
          setBuffer b { all with length := 0 }
        setBuffer r (← bufferAt b)
    return 1
  | 128 | 133 => -- `BIO_C_FILE_SEEK`, `BIO_C_FILE_TELL`
    let whole ← bufferAt other
    let read ← if own.data == whole.data then pure 0 else Node.Cpp.distance own.data whole.data 1
    if command == 133 then return Int64.ofInt read
    if number < 0 || toInt number > read + own.length then return -1
    let n := number.toNatClampNeg
    setBuffer from_ { own with length := whole.length - n, data := whole.data +ₚ n, room := whole.room - n }
    return number
  | 2 => return if own.length = 0 then 1 else 0 -- `BIO_CTRL_EOF`
  | 130 => setOfEmpty bio number.toInt32; return 1 -- `BIO_C_SET_BUF_MEM_EOF_RETURN`
  | 3 => -- `BIO_CTRL_INFO`
    if place != .null then store place own.data
    return Int64.ofNat own.length
  | 114 => -- `BIO_C_SET_BUF_MEM`
    if (← closes bio) != 0 && (← isReady bio) != 0 then
      if ← isReadOnly bio then setBuffer b { ← bufferAt b with data := .null }
      freeBuffer b
    setCloses bio number.toInt32
    store (← data bio) place
    setBuffer r (← bufferAt place)
    return 1
  | 115 => -- `BIO_C_GET_BUF_MEM_PTR`
    if place != .null then
      if !(← isReadOnly bio) then atFront bio
      store place b
    return 1
  | 8 => return (← closes bio).toInt64 -- `BIO_CTRL_GET_CLOSE`
  | 9 => setCloses bio number.toInt32; return 1 -- `BIO_CTRL_SET_CLOSE`
  | 10 => return Int64.ofNat own.length -- `BIO_CTRL_PENDING`
  | 11 | 12 => return 1 -- `BIO_CTRL_FLUSH`, `BIO_CTRL_DUP`
  | _ => return 0

/-! ## Files (`BIO_s_file(3)`): a `FILE` of C -/

/-- An error of the system in a call of C, and one of this part of the library behind it. -/
def ofCall (text : String) (reason : Nat := ofSystem) : M Unit := do
  raise 2 (← load Int32 (← C.errno_location)).toNatClampNeg text
  raise ofStreams reason

/-- `file_read` -/
def readFile (bio to_ : Ptr) (n : Int32) : M Int32 := do
  if (← isReady bio) == 0 || to_ == .null then return 0
  let own ← data bio
  let count ← C.fread to_ 1 (UInt64.ofNat n.toNatClampNeg) own
  if count == 0 && (← C.ferror own) != 0 then
    ofCall "calling fread()"
    return -1
  return Int32.ofNat count.toNat
/-- `file_write`: all of it or nothing. -/
def writeFile (bio from_ : Ptr) (n : Int32) : M Int32 := do
  if (← isReady bio) == 0 || from_ == .null then return 0
  return if (← C.fwrite from_ (UInt64.ofNat n.toNatClampNeg) 1 (← data bio)) == 0 then 0 else n
/-- `file_gets` -/
def lineOfFile (bio to_ : Ptr) (size : Int32) : M Int32 := do
  store to_ (0 : UInt8)
  if (← C.fgets to_ size (← data bio)) == .null then return 0
  return Int32.ofNat (← bytesAt to_).length

/-- `file_free` -/
def closeFile (bio : Ptr) : M Unit := do
  if (← closes bio) == 0 then return
  if (← isReady bio) != 0 && (← data bio) != .null then
    let _ ← C.fclose (← data bio)
    setData bio .null
  setReady bio 0

/-- `file_ctrl` -/
def controlFile (bio : Ptr) (command : Int32) (number : Int64) (place : Ptr) : M Int64 := do
  match command with
  | 1 | 128 => return (← C.fseek (← data bio) number 0).toInt64 -- `BIO_CTRL_RESET`, `BIO_C_FILE_SEEK`
  | 2 => return (← C.feof (← data bio)).toInt64 -- `BIO_CTRL_EOF`
  | 3 | 133 => C.ftell (← data bio) -- `BIO_CTRL_INFO`, `BIO_C_FILE_TELL`
  | 106 => -- `BIO_C_SET_FILE_PTR`
    closeFile bio
    setCloses bio (number.toInt32 &&& 1)
    setData bio place
    setReady bio 1
    return 1
  | 107 => -- `BIO_C_GET_FILE_PTR`
    if place != .null then store place (← data bio)
    return 1
  | 108 => -- `BIO_C_SET_FILENAME`
    closeFile bio
    let how := number.toInt32
    setCloses bio (how &&& 1)
    let some mode := (if how &&& 8 != 0 then some (if how &&& 2 != 0 then "a+" else "a") else if how &&& 6 == 6 then some "r+" else if how &&& 4 != 0 then some "w" else if how &&& 2 != 0 then some "r" else none)
      | raise ofStreams 101  -- `BIO_R_BAD_FOPEN_MODE`
        return 0
    let own ← C.fopen place (← textOf mode)
    if own == .null then
      ofCall s!"calling fopen({← C.pathAt place}, {mode})"
      return 0
    setData bio own
    setReady bio 1
    return 1
  | 8 => return (← closes bio).toInt64
  | 9 => setCloses bio number.toInt32; return 1
  | 11 => -- `BIO_CTRL_FLUSH`
    if (← C.fflush (← data bio)) == -1 then
      ofCall "calling fflush()"
      return 0
    return 1
  | 12 => return 1
  | _ => return 0

/-! ## What the program calls -/

def newEmpty (kind : Ptr) : M Ptr := do
  let bio ← alloc 32
  Node.Cpp.zero 32 bio
  store bio kind
  setCloses bio 1
  return bio

/-- `mem_init`: a BIO in memory with its two buffers, and -1 for an empty one. -/
def newInMemory (kind : Ptr) : M Ptr := do
  let bio ← newEmpty kind
  let both ← alloc 16
  for place in [both, both +ₚ 8] do store place (← newBuffer (kind == secureMemory))
  setData bio both
  setReady bio 1
  setOfEmpty bio (-1)
  return bio

/-- `BIO_new_mem_buf(3)`: one that reads bytes where they are. -/
def newOn (from_ : Ptr) (n : Int32) : M Ptr := do
  if from_ == .null then
    raise ofStreams passedNull
    return .null
  let n ← if n < 0 then (do return (← bytesAt from_).length) else pure n.toNatClampNeg
  let bio ← newInMemory memory
  let (b, r) ← buffers bio
  for p in [b, r] do setBuffer p { length := n, data := from_, room := n }
  setFlags bio readOnly
  setOfEmpty bio 0
  return bio

/-- `BIO_new_fp(3)` -/
def newOnFile (own : Ptr) (closes : Int32) : M Ptr := do
  let bio ← newEmpty file
  let _ ← controlFile bio 106 closes.toInt64 own
  return bio

/-- `BIO_new_file(3)`: for a file that isn't there an error of its own. -/
def newFile (name mode : Ptr) : M Ptr := do
  let own ← C.fopen name mode
  if own == .null then
    let n ← load Int32 (← C.errno_location)
    ofCall s!"calling fopen({← C.pathAt name}, {← C.pathAt mode})" (if n == 2 || n == 6 then noSuchFile else ofSystem)
    return .null
  newOnFile own 1

section
variable (asked : Asked)

/-- `BIO_new(3)`: a kind with a `create` function says by itself when a BIO is ready. -/
def new (kind : Ptr) : M Ptr := do
  if kind == memory || kind == secureMemory then return ← newInMemory kind
  let bio ← newEmpty kind
  if kind == file then return bio
  if !(← isOwn bio) then unsupported "a filter of OpenSSL's for streams"
  let create ← functionOf bio 5
  if create == .null then setReady bio 1 else if (← asked.choose create bio) == 0 then
    raise ofStreams (fatal 261)  -- `ERR_R_INIT_FAIL`
    Node.Cpp.free bio
    return .null
  return bio

/-- `BIO_free(3)`, `BIO_free_all(3)`: with the flag `BIO_CLOSE` what the BIO is on goes as well. -/
def free (bio : Ptr) : M Unit := do
  if bio == .null then return
  if ← isOwn bio then
    let destroy ← functionOf bio 6
    if destroy != .null then let _ ← asked.choose destroy bio
  else if ← isFile bio then closeFile bio
  else
    let (b, r) ← buffers bio
    if (← closes bio) != 0 && (← isReady bio) != 0 then
      if ← isReadOnly bio then setBuffer b { ← bufferAt b with data := .null }
      freeBuffer b
    Node.Cpp.free r
    Node.Cpp.free (← data bio)
  Node.Cpp.free bio

def refused (reason : Nat) (value : Int32) : M Int32 := do
  raise ofStreams reason
  return value

/-- What every BIO asks before it does something: whether its kind has the function with this number, and whether it is ready. -/
def asking (bio : Ptr) (i : Nat) (own : Ptr → M Int32) (ofMemory ofFile : M Int32) : M Int32 := do
  let f ← if ← isOwn bio then functionOf bio i else pure .null
  if (← isOwn bio) && f == .null then return ← refused unsupportedMethod (-2)
  if (← isReady bio) == 0 then return ← refused uninitialized (-1)
  if ← isOwn bio then own f else if ← isFile bio then ofFile else ofMemory

/-- `BIO_write(3)`: nothing and no BIO are no error. -/
def write (bio from_ : Ptr) (n : Int32) : M Int32 := do
  if n ≤ 0 || bio == .null then return 0
  asking bio 0 (fun f => asked.bytes f bio from_ n) (writeMemory bio from_ n) (writeFile bio from_ n)

/-- `BIO_read(3)`: one that gives more than there is room for has an error. -/
def read (bio to_ : Ptr) (n : Int32) : M Int32 := do
  if n < 0 then return 0
  if bio == .null then return ← refused passedNull (-1)
  let count ← asking bio 1 (fun f => asked.bytes f bio to_ n) (readMemory bio to_ n) (readFile bio to_ n)
  if count > n then return ← refused (fatal 259) (-1)  -- `ERR_R_INTERNAL_ERROR`
  return count

/-- `BIO_gets(3)` -/
def line (bio to_ : Ptr) (size : Int32) : M Int32 := do
  if bio == .null then return ← refused passedNull (-1)
  if size < 0 then
    if ← isOwn bio then if (← functionOf bio 3) == .null then return ← refused unsupportedMethod (-2)
    return ← refused invalidArgument (-1)
  let n ← asking bio 3 (fun f => asked.bytes f bio to_ size) (lineOfMemory bio to_ size) (lineOfFile bio to_ size)
  return if n > size then -1 else n

/-- `BIO_ctrl(3)` -/
def control (bio : Ptr) (command : Int32) (number : Int64) (place : Ptr) : M Int64 := do
  if bio == .null then return -1
  if ← isOwn bio then
    let f ← functionOf bio 4
    if f == .null then return (← refused unsupportedMethod (-2)).toInt64
    return ← asked.control f bio command number place
  if ← isFile bio then controlFile bio command number place else controlMemory bio command number place

/-- `BIO_printf(3)` -/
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
