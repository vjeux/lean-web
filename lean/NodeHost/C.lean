import NodeHost.Gen.Errors
import NodeHost.System
import NodeProgram.Gen.All

/-!
# The C library on Linux

What the functions of C's library and the calls of Linux do that Node's C++ calls, by their pages in the Linux manual (`man7.org`, man-pages 6) and the numbers of x86-64. They work on the process that
`Kernel` keeps. What nobody has written yet stops with its name.
-/

namespace NodeHost.C

open Ecma Ecma.Machine
open Node.Cpp (M Ptr Byte Stop State Answer Scalar Double load store alloc missing undefined writeBytes cast toInt broken limit)
open Node.Cpp.Library (bytesAt bytesFrom)
open NodeProgram.Gen
open NodeHost.Disk (EINVAL ENOENT EBADF ENOTTY EPERM)

/-! ## Results and texts -/

def setErrno (n : Nat) : M Unit := do
  let p := (← inner).errno
  if p == .null then
    let p ← alloc 4
    store p (Int32.ofNat n)
    modify fun w => { w with errno := p }
  else store p (Int32.ofNat n)

/-- What a call gives that failed. -/
def failed {α : Type} (number : Nat) (value : α) : M α := do
  setErrno number
  return value

def pathAt (p : Ptr) : M String := return .ofList ((← bytesAt p).map fun b => Char.ofNat b.toNat)
def bytesOfText (s : String) : List Byte := s.toList.map fun c => Byte.number c.toNat.toUInt8
/-- A text with a zero behind it. -/
def putText (p : Ptr) (s : String) : M Unit := writeBytes p (bytesOfText s ++ [Byte.number 0])
def newText (s : String) : M Ptr := Node.Cpp.allocWith (bytesOfText s ++ [Byte.number 0]).toArray

/-- A call on files that gives a whole number, or -1 with the number of the error. -/
def onNumber (fd : Int) (act : Disk.Action Nat) : M Int32 := do
  match ← onFiles fd act with
  | .ok n => return Int32.ofNat n
  | .error n => failed n (-1)
/-- One that gives nothing. -/
def onNothing (fd : Int) (act : Disk.Action Unit) : M Int32 := onNumber fd (do act; return 0)

/-! ## `errno.h`, `stdlib.h` -/

def errno_location : M Ptr := do
  let p := (← inner).errno
  if p != .null then return p
  setErrno 0
  return (← inner).errno

def atexit (f : Ptr) : M Int32 := do
  modifyKernel fun k => { k with atExit := f :: k.atExit }
  return 0

/-- `exit`, `_exit`: nobody comes back from there. -/
def leave (how : AlgId) (code : Int32) : M Unit := do
  let _ ← ask ⟨how, [num (toInt code)]⟩
  broken "a process that has ended goes on"
def exit (code : Int32) : M Unit := leave n%"cpp::exit" code
def quickExit (code : Int32) : M Unit := leave n%"cpp::end" code

/-- The variables of the environment: where each text is. -/
def variablesFrom : (fuel : Nat) → Ptr → M (List Ptr)
  | 0, _ => return []
  | fuel + 1, p => do
    let one ← load Ptr p
    if one == .null then return []
    return one :: (← variablesFrom fuel (p +ₚ 8))

def environ : M (List Ptr) := do
  let p ← load Ptr (← kernel).environ
  if p == .null then return [] else variablesFrom 100000 p

def getenv (name : Ptr) : M Ptr := do
  let start := (← bytesAt name) ++ [61]
  for one in ← environ do
    if (← bytesAt one).take start.length == start then return one +ₚ start.length
  return .null

/-- Gives the process another list of its variables. -/
def setEnviron (all : List Ptr) : M Unit := do
  let p ← alloc (8 * (all.length + 1))
  for (one, i) in all.zipIdx do store (p +ₚ 8 * i) one
  store (p +ₚ 8 * all.length) Ptr.null
  store (← kernel).environ p

def isName (name : List UInt8) : Bool := !name.isEmpty && !name.contains 61

def unsetenv (name : Ptr) : M Int32 := do
  let text ← bytesAt name
  if !isName text then return ← failed EINVAL (-1)
  let start := text ++ [61]
  let all ← environ
  let kept ← all.filterM fun one => return (← bytesAt one).take start.length != start
  if kept.length != all.length then setEnviron kept
  return 0

def setenv (name value : Ptr) (overwrite : Int32) : M Int32 := do
  let text ← bytesAt name
  if !isName text then return ← failed EINVAL (-1)
  if overwrite == 0 && (← getenv name) != .null then return 0
  let _ ← unsetenv name
  let one ← Node.Cpp.allocWith ((text ++ [61] ++ (← bytesAt value) ++ [0]).map Byte.number).toArray
  setEnviron ((← environ) ++ [one])
  return 0

def llabs (n : Int64) : M Int64 := if n < 0 then Node.Cpp.negate n else return n
def atoll (p : Ptr) : M Int64 := do Node.Cpp.exact (Node.Cpp.Library.number (← bytesAt p) 10).1

/-- `strtoull`: the largest number when there are too many digits. -/
def strtoull (p end_ : Ptr) (base : Int32) : M UInt64 := do
  let all ← bytesAt p
  let (n, used) := Node.Cpp.Library.number all (toInt base).toNat
  if end_ != .null then store end_ (p +ₚ used)
  if n.natAbs ≥ 2 ^ 64 then return ← failed 34 (UInt64.ofNat (2 ^ 64 - 1))
  return UInt64.ofInt n

/-! ### Numbers with a point, and `sscanf` -/

def isBlank (b : UInt8) : Bool := b == 32 || (9 ≤ b && b ≤ 13)
def digitsIn (all : List UInt8) : List UInt8 := all.takeWhile fun b => 48 ≤ b && b ≤ 57
def valueOfDigits (all : List UInt8) : Nat := all.foldl (fun n b => 10 * n + (b.toNat - 48)) 0

/-- strtod(3) for a number that is written with decimal digits: its value, and how many characters it takes. White space may stand before it. -/
def decimal (all : List UInt8) : Double × Nat :=
  let blank := (all.takeWhile isBlank).length
  let rest := all.drop blank
  let isNegative := rest.head? == some 45
  let sign := if isNegative || rest.head? == some 43 then 1 else 0
  let rest := rest.drop sign
  let whole := digitsIn rest
  let behind := rest.drop whole.length
  let part := match behind with | 46 :: more => digitsIn more | _ => []
  let point := if behind.head? == some 46 && !(whole.isEmpty && part.isEmpty) then 1 else 0
  if whole.isEmpty && part.isEmpty then (default, 0) else
  let behind := behind.drop (point + part.length)
  let (power, taken) : Int × Nat := match behind with
    | 101 :: more | 69 :: more =>
      let sign := if more.head? == some 45 || more.head? == some 43 then 1 else 0
      let digits := digitsIn (more.drop sign)
      if digits.isEmpty then (0, 0) else ((if more.head? == some 45 then -1 else 1) * (valueOfDigits digits : Int), 1 + sign + digits.length)
    | _ => (0, 0)
  let n := valueOfDigits (whole ++ part)
  let power := power - part.length
  -- Beyond these every number is zero or infinity.
  let power := max (-2000) (min 2000 power)
  let x := if power < 0 then Node.Cpp.Double.ofFraction n (10 ^ power.natAbs) else Node.Cpp.Double.ofFraction (n * 10 ^ power.toNat : Nat) 1
  (if isNegative then x.neg else x, blank + sign + whole.length + point + part.length + taken)

def strtod (p end_ : Ptr) : M Double := do
  let (x, used) := decimal (← bytesAt p)
  if end_ != .null then store end_ (p +ₚ used)
  return x

/-- scanf(3): what a format takes from a text. The places for the values stand one behind the other. How many values there were, or -1 when the text ended before the first one, and how many characters
were taken. -/
def scanned (places : Ptr) : (fuel : Nat) → (format text : List UInt8) → (count at_ : Nat) → M (Int32 × Nat)
  | 0, _, _, _, _ => limit "such a long format"
  | fuel + 1, format, text, count, at_ =>
    let over : M (Int32 × Nat) := return (if count == 0 && text.all isBlank then -1 else Int32.ofNat count, at_)
    match format with
    | [] => return (Int32.ofNat count, at_)
    | 37 :: format => do
      let isKept := format.head? != some 42
      let format := if isKept then format else format.drop 1
      let width := digitsIn format
      let format := format.drop width.length
      let size := (format.takeWhile (· == 108)).length
      let what := format.drop size
      -- Each of these may have white space before it.
      let blank := (text.takeWhile isBlank).length
      let rest := text.drop blank
      let place ← if isKept then load Ptr (places +ₚ 8 * count) else pure .null
      let next (used : Nat) (isStored : Bool) := scanned places fuel (what.drop 1) (rest.drop used) (if isStored then count + 1 else count) (at_ + blank + used)
      match what.head? with
      | some 115 =>
        let word := rest.takeWhile (!isBlank ·)
        if word.isEmpty then return ← over
        if isKept then writeBytes place ((word ++ [0]).map .number)
        next word.length isKept
      | some 102 =>
        let (x, used) := decimal rest
        if used == 0 then return ← over
        if size == 0 then missing "scanf of a float"
        store place x
        next used true
      | some 117 | some 100 =>
        let (n, used) := Node.Cpp.Library.number rest 10
        if used == 0 then return ← over
        writeBytes place (Node.Cpp.digits (n % (2 ^ 64 : Nat)).toNat (if size == 0 then 4 else 8))
        next used true
      | some 120 =>
        let most := if width.isEmpty then rest.length else valueOfDigits width
        let digits := (rest.take most).takeWhile fun b => (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 70) || (97 ≤ b && b ≤ 102)
        if digits.isEmpty then return ← over
        let n := digits.foldl (fun n b => 16 * n + (if b ≤ 57 then b.toNat - 48 else b.toNat % 32 + 9)) 0
        store place (UInt32.ofNat n)
        next digits.length true
      | _ => missing "a conversion of scanf"
    | c :: format =>
      if isBlank c then
        let blank := (text.takeWhile isBlank).length
        scanned places fuel format (text.drop blank) count (at_ + blank)
      else match text with
        | b :: text => if b == c then scanned places fuel format text count (at_ + 1) else over
        | [] => over

def sscanf (text format places : Ptr) : M Int32 := do return (← scanned places 10000 (← bytesAt format) (← bytesAt text) 0 0).1

/-! ## `string.h` -/

def strnlen (p : Ptr) (n : UInt64) : M UInt64 := return UInt64.ofNat (← bytesAt p (some n.toNat)).length
def strdup (p : Ptr) : M Ptr := do Node.Cpp.allocWith (((← bytesAt p) ++ [0]).map Byte.number).toArray
def strncpy (to_ from_ : Ptr) (n : UInt64) : M Ptr := do
  let all := (← bytesAt from_ (some n.toNat))
  writeBytes to_ ((all ++ List.replicate (n.toNat - all.length) 0).map .number)
  return to_
def strcspn (p reject : Ptr) : M UInt64 := do
  let none_ ← bytesAt reject
  return UInt64.ofNat ((← bytesAt p).takeWhile (!none_.contains ·)).length
/-- The first place of a text in another one. -/
def find (what : List UInt8) : (at_ : Nat) → List UInt8 → Option Nat
  | i, [] => if what.isEmpty then some i else none
  | i, b :: rest => if (b :: rest).take what.length == what then some i else find what (i + 1) rest
def strstr (p what : Ptr) : M Ptr := do
  match find (← bytesAt what) 0 (← bytesAt p) with
  | some i => return p +ₚ i
  | none => return .null
def memmem (p : Ptr) (n : UInt64) (what : Ptr) (m : UInt64) : M Ptr := do
  match find (← bytesFrom what m.toNat) 0 (← bytesFrom p n.toNat) with
  | some i => return p +ₚ i
  | none => return .null
def memrchr (p : Ptr) (c : Int32) (n : UInt64) : M Ptr := do
  let all ← bytesFrom p n.toNat
  match all.reverse.findIdx? (· == cast UInt8 c) with
  | some i => return p +ₚ (all.length - 1 - i)
  | none => return .null

/-- The text of an error of the system. strerror(3) leaves it to the library, and these are glibc's (`docs/open-points.md`). -/
def errorTexts : Std.HashMap Nat String := .ofList Gen.errors
def errorText (n : Nat) : Option String := errorTexts[n]?
def strerror (n : Int32) : M Ptr := newText ((if n < 0 then none else errorText n.toNatClampNeg).getD s!"Unknown error {n}")

def isxdigit (c : Int32) : M Int32 :=
  let n := toInt c
  return if (48 ≤ n ∧ n ≤ 57) ∨ (65 ≤ n ∧ n ≤ 70) ∨ (97 ≤ n ∧ n ≤ 102) then 1 else 0

/-! ## `math.h`: what has one right answer -/

def trunc (x : Double) : M Double := return Node.Cpp.Library.rounded (fun q => if q < 0 then q.ceil else q.floor) x
def llround (x : Double) : M Int64 := Node.Cpp.Library.lround x

/-! ## Files: `fcntl.h`, `unistd.h`, `sys/stat.h` -/

/-- The first of the values behind the named parameters, when there is one. -/
def more (rest : Ptr) : M Nat := fun σ => match rest with
  | .to o k => match Node.Cpp.sizeAt σ o with
    | .ok n => if k + 8 ≤ n then ((return (← load UInt32 rest).toNat) : M Nat) σ else .ok 0 σ
    | .error _ => .ok 0 σ
  | _ => .ok 0 σ

def open_ (path : Ptr) (flags : Int32) (rest : Ptr) : M Int32 := do
  let mode ← more rest
  onNumber (-1) (Disk.openFile (← pathAt path) flags.toNatClampNeg mode)
def close (fd : Int32) : M Int32 := onNothing (toInt fd) (Disk.close (toInt fd))
def dup (fd : Int32) : M Int32 := onNumber (-1) (Disk.another (toInt fd) 0 false)
def dup2 (fd to_ : Int32) : M Int32 := onNumber (-1) (Disk.duplicate (toInt fd) (toInt to_) false)
def dup3 (fd to_ flags : Int32) : M Int32 := onNumber (-1) (Disk.duplicate (toInt fd) (toInt to_) (Disk.hasFlag flags.toNatClampNeg 0o2000000))

/-- `fcntl`: `F_DUPFD`, `F_DUPFD_CLOEXEC`, `F_GETFL`, `F_SETFL`, `F_GETFD`, `F_SETFD`. -/
def fcntl (fd command : Int32) (rest : Ptr) : M Int32 := do
  let fd := toInt fd
  let n ← more rest
  if command == 0 then return ← onNumber (-1) (Disk.another fd n false)
  if command == 1030 then return ← onNumber (-1) (Disk.another fd n true)
  if command == 3 then return ← onNumber (-1) (do return (← Disk.description fd).2.flags)
  if command == 4 then return ← onNothing (-1) (do
    let (i, d) ← Disk.description fd
    Disk.setDescription i { d with flags := d.flags % 4 + n / 4 * 4 })
  if command == 1 then return ← onNumber (-1) (do
    let _ ← Disk.numberOfDescriptor fd
    return if ((← Disk.Action.get).descriptors.find? (·.1 == fd.toNat)).any (·.2.2) then 1 else 0)
  if command == 2 then return ← onNothing (-1) (do
    let _ ← Disk.numberOfDescriptor fd
    Disk.Action.modify fun f => { f with descriptors := f.descriptors.map fun (i, o, c) => if i == fd.toNat then (i, o, n % 2 == 1) else (i, o, c) })
  missing s!"fcntl with the command {command}"

/-- Bytes that a call has read, at a place. -/
def got (to_ : Ptr) (r : Except Nat ByteArray) : M Int64 := do match r with
  | .ok bytes =>
    writeBytes to_ (bytes.toList.map .number)
    return Int64.ofNat bytes.size
  | .error n => failed n (-1)
def read_ (fd : Int32) (to_ : Ptr) (n : UInt64) : M Int64 := do got to_ (← onFiles (toInt fd) (Disk.readOpen (toInt fd) n.toNat none))
def pread (fd : Int32) (to_ : Ptr) (n : UInt64) (at_ : Int64) : M Int64 := do got to_ (← onFiles (toInt fd) (Disk.readOpen (toInt fd) n.toNat (some (toInt at_).toNat)))

/-- What a call has written. -/
def put (fd : Int) (bytes : List UInt8) (at_ : Option Nat) : M Int64 := do
  match ← onFiles fd (Disk.writeOpen fd ⟨bytes.toArray⟩ at_) with
  | .ok (.inside n) => return Int64.ofNat n
  | .ok (.outside stream bytes) =>
    logged (.write stream bytes)
    return Int64.ofNat bytes.size
  | .error n => failed n (-1)
def write_ (fd : Int32) (from_ : Ptr) (n : UInt64) : M Int64 := do put (toInt fd) (← bytesFrom from_ n.toNat) none
def pwrite (fd : Int32) (from_ : Ptr) (n : UInt64) (at_ : Int64) : M Int64 := do put (toInt fd) (← bytesFrom from_ n.toNat) (some (toInt at_).toNat)

/-- The parts of an `iovec` list: where each is, and its length. -/
def parts (list : Ptr) : (n : Nat) → M (List (Ptr × Nat))
  | 0 => return []
  | n + 1 => do return (← load Ptr (list +ₚ at_iovec_iov_base), (← load UInt64 (list +ₚ at_iovec_iov_len)).toNat) :: (← parts (list +ₚ 16) n)
def writev (fd : Int32) (list : Ptr) (n : Int32) : M Int64 := do
  let all ← (← parts list n.toNatClampNeg).mapM fun (p, n) => bytesFrom p n
  put (toInt fd) all.flatten none
def readv (fd : Int32) (list : Ptr) (n : Int32) : M Int64 := do
  let all ← parts list n.toNatClampNeg
  match ← onFiles (toInt fd) (Disk.readOpen (toInt fd) (all.foldl (fun n p => n + p.2) 0) none) with
  | .ok bytes =>
    let mut rest := bytes.toList
    for (p, n) in all do
      writeBytes p ((rest.take n).map .number)
      rest := rest.drop n
    return Int64.ofNat bytes.size
  | .error n => failed n (-1)

def putTime (p : Ptr) (ns : Nat) : M Unit := do
  store (p +ₚ at_timespec_tv_sec) (Int64.ofNat (ns / 1000000000))
  store (p +ₚ at_timespec_tv_nsec) (Int64.ofNat (ns % 1000000000))

/-- `struct stat`, from what `Disk.statOf` says. -/
def putStat (p : Ptr) : List Nat → M Unit
  | [device, number, mode, links, uid, gid, rdev, size, block, blocks, read, written, changed, _] => do
    Node.Cpp.zero size_of_stat p
    store (p +ₚ at_stat_st_dev) (UInt64.ofNat device)
    store (p +ₚ at_stat_st_ino) (UInt64.ofNat number)
    store (p +ₚ at_stat_st_nlink) (UInt64.ofNat links)
    store (p +ₚ at_stat_st_mode) (UInt32.ofNat mode)
    store (p +ₚ at_stat_st_uid) (UInt32.ofNat uid)
    store (p +ₚ at_stat_st_gid) (UInt32.ofNat gid)
    store (p +ₚ at_stat_st_rdev) (UInt64.ofNat rdev)
    store (p +ₚ at_stat_st_size) (Int64.ofNat size)
    store (p +ₚ at_stat_st_blksize) (Int64.ofNat block)
    store (p +ₚ at_stat_st_blocks) (Int64.ofNat blocks)
    putTime (p +ₚ at_stat_st_atim) read
    putTime (p +ₚ at_stat_st_mtim) written
    putTime (p +ₚ at_stat_st_ctim) changed
  | _ => undefined "what a file has"
def onStat (to_ : Ptr) (act : Disk.Action (List Nat)) : M Int32 := do
  match ← onFiles (-1) act with
  | .ok all => putStat to_ all; return 0
  | .error n => failed n (-1)
def fstat (fd : Int32) (to_ : Ptr) : M Int32 := onStat to_ (Disk.statOpen (toInt fd))
/-- `makedev(3)`: the number of a device from its two parts, as the kernel's `new_encode_dev` and glibc lay them out: the lowest 8 bits of the minor one, 12 of the major one, and the rest of each above these. -/
def makedev (major minor : UInt32) : M UInt64 :=
  let (a, b) := (major.toNat, minor.toNat)
  return UInt64.ofNat (b % 2 ^ 8 + a % 2 ^ 12 * 2 ^ 8 + b / 2 ^ 8 * 2 ^ 20 + a / 2 ^ 12 * 2 ^ 44)

def stat (path to_ : Ptr) : M Int32 := do let path ← pathAt path; onStat to_ (do Disk.statOf (← Disk.numberOf path))
def lstat (path to_ : Ptr) : M Int32 := do let path ← pathAt path; onStat to_ (do Disk.statOf (← Disk.numberOf path false))
def access (path : Ptr) (_mode : Int32) : M Int32 := do let path ← pathAt path; onNothing (-1) (do let _ ← Disk.numberOf path)
def chdir (path : Ptr) : M Int32 := do
  let path ← pathAt path
  onNothing (-1) (do
    let n ← Disk.numberOf path
    match (← Disk.inode n).content with
    | .directory .. => Disk.Action.modify fun f => { f with cwd := n }
    | _ => Disk.Action.fail Disk.ENOTDIR)
def getcwd (to_ : Ptr) (n : UInt64) : M Ptr := do
  match ← onFiles (-1) (do Disk.pathOf 4096 (← Disk.Action.get).cwd) with
  | .ok path =>
    let path := if path.isEmpty then "/" else path
    if path.length ≥ n.toNat then return ← failed 34 .null
    putText to_ path
    return to_
  | .error n => failed n .null
def readlink (path to_ : Ptr) (n : UInt64) : M Int64 := do
  let path ← pathAt path
  match ← onFiles (-1) (do match (← Disk.inode (← Disk.numberOf path false)).content with | .link to => return to | _ => Disk.Action.fail EINVAL) with
  | .ok text =>
    let all := (bytesOfText text).take n.toNat
    writeBytes to_ all
    return Int64.ofNat all.length
  | .error n => failed n (-1)
def realpath (path to_ : Ptr) : M Ptr := do
  let path ← pathAt path
  match ← onFiles (-1) (Disk.realPath path) with
  | .ok text => if to_ == .null then newText text else putText to_ text; return to_
  | .error n => failed n .null
/-- pathconf(3): what holds for a path. `_PC_NAME_MAX` and `_PC_PATH_MAX` are Linux's own, 255 and 4096, `_PC_PIPE_BUF` is pipe(7)'s, and `_PC_NO_TRUNC` says that a longer name is an error. -/
def pathconf (path : Ptr) (name : Int32) : M Int64 := do
  let p ← pathAt path
  match ← onFiles (-1) (Disk.numberOf p) with
  | .error n => failed n (-1)
  | .ok _ =>
    if name == 3 then return 255
    if name == 4 || name == 5 then return 4096
    if name == 6 || name == 7 then return 1
    missing s!"pathconf with the name {name}"

/-- A time of `utimensat` and its `tv_nsec`: none leaves it as it is, and some number in the place of the nanoseconds stands for now. -/
def timeAt (p : Ptr) (now : Nat) : M (Option Nat) := do
  let (seconds, rest) := (← load Int64 p, ← load Int64 (p +ₚ 8))
  if rest == 0x3ffffffe then return none
  if rest == 0x3fffffff then return some now
  return some (toInt seconds * 1000000000 + toInt rest).toNat
def timesAt (p : Ptr) : M (Option Nat × Option Nat) := do
  let now := (← kernel).now
  if p == .null then return (some now, some now)
  return (← timeAt p now, ← timeAt (p +ₚ 16) now)
/-- utimensat(2), for a path from where the process is, for that is all that libuv asks for. `AT_SYMLINK_NOFOLLOW` means the link itself. -/
def utimensat (directory : Int32) (path times : Ptr) (flags : Int32) : M Int32 := do
  let p ← pathAt path
  if directory != -100 && !p.startsWith "/" then missing "utimensat in another directory"
  let (read, written) ← timesAt times
  onNothing (-1) (do Disk.setTimes (← Disk.numberOf p (!Disk.hasFlag flags.toNatClampNeg 0x100)) read written)
def futimens (fd : Int32) (times : Ptr) : M Int32 := do
  let (read, written) ← timesAt times
  onNothing (-1) (do Disk.setTimes (← Disk.fileOf (toInt fd)) read written)

def unlink (path : Ptr) : M Int32 := do let p ← pathAt path; onNothing (-1) (Disk.removeName p false)
def rmdir (path : Ptr) : M Int32 := do let p ← pathAt path; onNothing (-1) (Disk.removeName p true)
def mkdir (path : Ptr) (mode : UInt32) : M Int32 := do let p ← pathAt path; onNothing (-1) (Disk.makeDirectory p mode.toNat)
def rename (from_ to_ : Ptr) : M Int32 := do let (p, q) := (← pathAt from_, ← pathAt to_); onNothing (-1) (Disk.rename p q)
def link (from_ to_ : Ptr) : M Int32 := do let (p, q) := (← pathAt from_, ← pathAt to_); onNothing (-1) (Disk.makeName p q)
def symlink (from_ to_ : Ptr) : M Int32 := do let (p, q) := (← pathAt from_, ← pathAt to_); onNothing (-1) (Disk.makeLink p q)
def chmod (path : Ptr) (mode : UInt32) : M Int32 := do let p ← pathAt path; onNothing (-1) (do Disk.setMode (← Disk.numberOf p) mode.toNat)
def fchmod (fd : Int32) (mode : UInt32) : M Int32 := onNothing (-1) (do Disk.setMode (← Disk.fileOf (toInt fd)) mode.toNat)
def chown (path : Ptr) (u g : UInt32) : M Int32 := do let p ← pathAt path; onNothing (-1) (do Disk.setOwner (← Disk.numberOf p) u.toNat g.toNat)
def lchown (path : Ptr) (u g : UInt32) : M Int32 := do let p ← pathAt path; onNothing (-1) (do Disk.setOwner (← Disk.numberOf p false) u.toNat g.toNat)
def fchown (fd : Int32) (u g : UInt32) : M Int32 := onNothing (-1) (do Disk.setOwner (← Disk.fileOf (toInt fd)) u.toNat g.toNat)
def ftruncate (fd : Int32) (n : Int64) : M Int32 := onNothing (-1) (do Disk.truncate (← Disk.fileOf (toInt fd)) (toInt n).toNat)
/-- Nothing is kept back from a file here. -/
def fsync (fd : Int32) : M Int32 := onNothing (-1) (do let _ ← Disk.description (toInt fd))
def umask (mask : UInt32) : M UInt32 := do
  let old := (← kernel).files.umask
  modifyKernel fun k => { k with files := { k.files with umask := mask.toNat % 512 } }
  return UInt32.ofNat old
def isatty (fd : Int32) : M Int32 := do
  match ← onFiles (-1) (Disk.description (toInt fd)) with
  | .ok _ => failed ENOTTY 0
  | .error n => failed n 0

def newFlags (flags : Int32) : Nat := if Disk.hasFlag flags.toNatClampNeg 0o4000 then 0o4000 else 0
def closes (flags : Int32) : Bool := Disk.hasFlag flags.toNatClampNeg 0o2000000
def pipe2 (to_ : Ptr) (flags : Int32) : M Int32 := do
  match ← onFiles (-1) (do
    let f ← Disk.Action.get
    Disk.Action.set { f with buffers := f.buffers.push (.empty, 1) }
    let one ← Disk.newDescriptor { what := .channel (some f.buffers.size) none, flags := newFlags flags } (closes flags)
    let two ← Disk.newDescriptor { what := .channel none (some f.buffers.size), flags := newFlags flags + 1 } (closes flags)
    return (one, two)) with
  | .ok (one, two) =>
    store to_ (Int32.ofNat one)
    store (to_ +ₚ 4) (Int32.ofNat two)
    return 0
  | .error n => failed n (-1)
def eventfd (start : UInt32) (flags : Int32) : M Int32 := onNumber (-1) (Disk.newDescriptor { what := .event start.toNat, flags := 2 + newFlags flags } (closes flags))

/-- `ioctl`: `FIONBIO`. Nothing here is a terminal. -/
def ioctl (fd : Int32) (request : UInt64) (rest : Ptr) : M Int32 := do
  if request == 21537 then
    let on ← load Int32 (← load Ptr rest)
    return ← onNothing (-1) (do
      let (i, d) ← Disk.description (toInt fd)
      let flags := if Disk.hasFlag d.flags 2048 then d.flags - 2048 else d.flags
      Disk.setDescription i { d with flags := if on != 0 then flags + 2048 else flags })
  match ← onFiles (-1) (Disk.description (toInt fd)) with
  | .ok _ => failed (if request == 1074041865 then 95 else ENOTTY) (-1)
  | .error n => failed n (-1)

/-! ## `epoll(7)`, `poll(2)` -/

def epoll_create1 (flags : Int32) : M Int32 := onNumber (-1) (Disk.newDescriptor { what := .epoll [] } (closes flags))
def epoll_ctl (epoll operation fd : Int32) (event : Ptr) : M Int32 := do
  let (events, data) ← if event == .null then pure (0, 0) else do pure ((← load UInt32 event).toNat, (← load UInt32 (event +ₚ at_epoll_event_data)).toNat)
  onNothing (-1) (Disk.control (toInt epoll) operation.toNatClampNeg (toInt fd) events data)
/-- When something has to have happened: so many milliseconds from now, or none for as long as it takes. -/
def untilOf (timeout : Int32) : M Val := do
  if timeout < 0 then return empty
  return num ((← kernel).now + timeout.toNatClampNeg * 1000000)
/-- The rows of a List of Lists of numbers. -/
def rowsOf (v : Val) : M (List (List Nat)) := do
  let σ := (← inner).store
  let .list r := v | notSo v "a List"
  return (Js.elems σ r).map fun | .list q => (Js.elems σ q).map (fun | .math (.int n) => n.toNat | _ => 0) | _ => []
def epoll_pwait (epoll : Int32) (events : Ptr) (n timeout : Int32) (_mask : Ptr) : M Int32 := do
  let _ ← clock
  let now := timeout == 0
  let v : Val ← match ← readyIn (toInt epoll) n.toNatClampNeg with
    | some v => pure v
    | none => if now then newList [] else askSystem n%"ready" [num (toInt epoll), num (toInt n), ← untilOf timeout]
  let rows ← rowsOf v
  for (row, i) in rows.zipIdx do
    let event := events +ₚ 12 * i
    store event (UInt32.ofNat (row.getD 0 0))
    store (event +ₚ 4) (UInt64.ofNat (row.getD 1 0))
  return Int32.ofNat rows.length
def poll (fds : Ptr) (n : UInt64) (timeout : Int32) : M Int32 := do
  let mut asked : List Val := []
  for i in List.range n.toNat do
    let one := fds +ₚ 8 * i
    store (one +ₚ at_pollfd_revents) (0 : Int16)
    asked := asked ++ [num (toInt (← load Int32 one)), num (← load UInt16 (one +ₚ at_pollfd_events)).toNat]
  let rows ← polled asked
  let rows : List (List Nat) ← if rows.isEmpty && timeout != 0 then rowsOf (← askSystem n%"poll" ((← untilOf timeout) :: asked)) else pure (rows.map fun (i, e) => [i, e])
  for row in rows do store (fds +ₚ (8 * row.getD 0 0 + at_pollfd_revents)) (UInt16.ofNat (row.getD 1 0))
  return Int32.ofNat rows.length

/-! ## `stdio.h`: a `FILE` is 8 bytes, its descriptor first. Nothing is kept back.

Behind the descriptor is what ferror(3) speaks of: 1 when somebody has read to the end, and 2 when a call has failed. -/

def fileOf (fd : Nat) : M Ptr := do
  let p ← alloc 8
  store p (Int32.ofNat fd)
  store (p +ₚ 4) (0 : Int32)
  return p
def marks (file : Ptr) : M Int32 := load Int32 (file +ₚ 4)
def setMark (file : Ptr) (n : Int32) : M Unit := do store (file +ₚ 4) ((← marks file) ||| n)
def feof (file : Ptr) : M Int32 := return (← marks file) &&& 1
def ferror (file : Ptr) : M Int32 := return (← marks file) &&& 2
def fprintf (file format rest : Ptr) : M Int32 := do
  let list ← alloc 24
  Node.Cpp.Library.vaStart list rest
  let all ← Node.Cpp.Library.printed list (← bytesAt format) []
  let fd ← load Int32 file
  let n ← put (toInt fd) all none
  return cast Int32 n
def printf (format rest : Ptr) : M Int32 := do fprintf (← load Ptr (← kernel).stdout) format rest
/-- fwrite(3): how many things were written whole. -/
def fwrite (from_ : Ptr) (size n : UInt64) (file : Ptr) : M UInt64 := do
  if size == 0 || n == 0 then return 0
  let fd ← load Int32 file
  let r ← put (toInt fd) (← bytesFrom from_ (size.toNat * n.toNat)) none
  if r < 0 then
    setMark file 2
    return 0
  return UInt64.ofNat (r.toNatClampNeg / size.toNat)
/-- The flags of open(2) for a mode of fopen(3): what its first letter says, `+` for reading and writing, and glibc's `e` and `x`. -/
def flagsOfMode (mode : List UInt8) : Option Nat := do
  let (how, rest) ← match mode with
    | 114 :: rest => some (0, rest)
    | 119 :: rest => some (0o1100, rest)
    | 97 :: rest => some (0o2100, rest)
    | _ => none
  let way := if rest.contains 43 then 2 else if how = 0 then 0 else 1
  return how + way + (if rest.contains 101 then 0o2000000 else 0) + (if rest.contains 120 then 0o200 else 0)
def fopen (path mode : Ptr) : M Ptr := do
  let some flags := flagsOfMode (← bytesAt mode) | return ← failed 22 .null
  let path ← pathAt path
  match ← onFiles (-1) (Disk.openFile path flags 438) with
  | .ok fd => fileOf fd
  | .error n => failed n .null
def fdopen (fd : Int32) (_mode : Ptr) : M Ptr := fileOf fd.toNatClampNeg
def fclose (file : Ptr) : M Int32 := do close (← load Int32 file)
def fflush (_file : Ptr) : M Int32 := return 0
def setvbuf (_file _buffer : Ptr) (_mode : Int32) (_n : UInt64) : M Int32 := return 0
/-- fread(3): what there is up to so many bytes, and how many things that is. -/
def fread (to_ : Ptr) (size n : UInt64) (file : Ptr) : M UInt64 := do
  let count := size.toNat * n.toNat
  if count = 0 then return 0
  let bytes ← go (toInt (← load Int32 file)) count count .empty
  writeBytes to_ (bytes.toList.map .number)
  return UInt64.ofNat (bytes.size / size.toNat)
where
  go (fd : Int) (count : Nat) : Nat → ByteArray → M ByteArray
    | 0, all => return all
    | fuel + 1, all => do
      if all.size ≥ count then return all
      match ← onFiles fd (Disk.readOpen fd (count - all.size) none) with
      | .ok bytes =>
        if bytes.isEmpty then
          setMark file 1
          return all
        go fd count fuel (all ++ bytes)
      | .error n =>
        setMark file 2
        failed n all
/-- fseek(3): with it nobody is at the end any more. -/
def fseek (file : Ptr) (n : Int64) (whence : Int32) : M Int32 := do
  let fd := toInt (← load Int32 file)
  if whence < 0 || 2 < whence then return ← failed 22 (-1)
  match ← onFiles fd (Disk.seek fd (toInt n) whence.toNatClampNeg) with
  | .ok _ =>
    store (file +ₚ 4) ((← marks file) &&& 2)
    return 0
  | .error n => failed n (-1)
/-- ftell(3) -/
def ftell (file : Ptr) : M Int64 := do
  let fd := toInt (← load Int32 file)
  match ← onFiles fd (Disk.seek fd 0 1) with
  | .ok n => return Int64.ofNat n
  | .error n => failed n (-1)
/-- fgets(3): a line, byte by byte, so that the next read goes on behind it; nothing when there is none, and after an error. -/
def fgets (to_ : Ptr) (n : Int32) (file : Ptr) : M Ptr := do
  if n ≤ 0 then return .null
  let some line ← go (toInt (← load Int32 file)) (n.toNatClampNeg - 1) [] | return .null
  if line.isEmpty && n ≠ 1 then return .null
  writeBytes to_ ((line ++ [0]).map .number)
  return to_
where
  go (fd : Int) : Nat → List UInt8 → M (Option (List UInt8))
    | 0, out => return some out.reverse
    | n + 1, out => do
      match ← onFiles fd (Disk.readOpen fd 1 none) with
      | .ok bytes => match bytes.toList with
        | 10 :: _ => return some (10 :: out).reverse
        | b :: _ => go fd n (b :: out)
        | [] =>
          setMark file 1
          return some out.reverse
      | .error n =>
        setMark file 2
        failed n none

/-- `fscanf`: what follows in the file is looked at, and only what the format takes is read. -/
def fscanf (file format places : Ptr) : M Int32 := do
  let fd := toInt (← load Int32 file)
  match ← onFiles fd (do
    let (n, d) ← Disk.description fd
    let bytes ← Disk.readOpen fd 1000000 none
    Disk.setDescription n d
    return (d.offset, bytes)) with
  | .error n => failed n (-1)
  | .ok (at_, bytes) =>
    let (count, used) ← scanned places 10000 (← bytesAt format) bytes.toList 0 0
    let _ ← onFiles fd (Disk.seek fd (at_ + used : Nat) 0)
    return count

/-! ## Directories: a `DIR` has its descriptor, where its entries are, how many, and the next one -/

/-- `struct dirent` with a name: 280 bytes, the number first, the kind at 18 and the name at 19. -/
def putEntry (p : Ptr) (name : String) (number kind : Nat) : M Unit := do
  Node.Cpp.zero 280 p
  store p (UInt64.ofNat number)
  store (p +ₚ 16) (280 : UInt16)
  store (p +ₚ 18) (UInt8.ofNat kind)
  putText (p +ₚ 19) name
def opendir (path : Ptr) : M Ptr := do
  let path ← pathAt path
  match ← onFiles (-1) (do let fd ← Disk.openFile path 589824 0; return (fd, ← Disk.namesIn (← Disk.numberOf path))) with
  | .ok (fd, rows) =>
    let all ← alloc (280 * rows.length)
    for ((name, number, kind), i) in rows.zipIdx do putEntry (all +ₚ 280 * i) name number kind
    let p ← alloc 32
    store p (Int32.ofNat fd)
    store (p +ₚ 8) all
    store (p +ₚ 16) (UInt64.ofNat rows.length)
    store (p +ₚ 24) (0 : UInt64)
    return p
  | .error n => failed n .null
def readdir (directory : Ptr) : M Ptr := do
  let next ← load UInt64 (directory +ₚ 24)
  if next ≥ (← load UInt64 (directory +ₚ 16)) then return .null
  store (directory +ₚ 24) (next + 1)
  return (← load Ptr (directory +ₚ 8)) +ₚ 280 * next.toNat
def closedir (directory : Ptr) : M Int32 := do close (← load Int32 directory)

/-! ## Networks -/

/-- An address of the loopback and the mask of its network, each as a `sockaddr`: 127.0.0.1/8 for IPv4 (ip(7)), ::1/128 for IPv6 (ipv6(7)). -/
def loopback (is6 : Bool) : M (Ptr × Ptr) := do
  let make (bytes : List UInt8) : M Ptr := Node.Cpp.allocWith (bytes.map Byte.number).toArray
  let zeros (n : Nat) : List UInt8 := List.replicate n 0
  if is6 then return (← make ([10, 0] ++ zeros 6 ++ zeros 15 ++ [1] ++ zeros 4), ← make ([10, 0] ++ zeros 6 ++ List.replicate 16 255 ++ zeros 4))
  return (← make ([2, 0, 0, 0, 127, 0, 0, 1] ++ zeros 8), ← make ([2, 0, 0, 0, 255, 0, 0, 0] ++ zeros 8))

/-- getifaddrs(3): a run has the loopback and no other network (`docs/open-points.md`). Its flags are `IFF_UP`, `IFF_LOOPBACK` and `IFF_RUNNING` of netdevice(7). -/
def getifaddrs (place : Ptr) : M Int32 := do
  let mut next := Ptr.null
  for is6 in [true, false] do
    let (address, mask) ← loopback is6
    let p ← alloc size_of_ifaddrs
    Node.Cpp.zero size_of_ifaddrs p
    store (p +ₚ at_ifaddrs_ifa_next) next
    store (p +ₚ at_ifaddrs_ifa_name) (← newText "lo")
    store (p +ₚ at_ifaddrs_ifa_flags) (0x49 : UInt32)
    store (p +ₚ at_ifaddrs_ifa_addr) address
    store (p +ₚ at_ifaddrs_ifa_netmask) mask
    next := p
  store place next
  return 0
def freeifaddrs (list : Ptr) : M Unit := do
  let mut p := list
  for _ in [true, false] do
    if p == .null then return
    for k in [at_ifaddrs_ifa_name, at_ifaddrs_ifa_addr, at_ifaddrs_ifa_netmask] do Node.Cpp.free (← load Ptr (p +ₚ k))
    let next ← load Ptr (p +ₚ at_ifaddrs_ifa_next)
    Node.Cpp.free p
    p := next

/-- scandir(3): the entries of a directory that a filter chooses, each in memory of its own, in an array that `qsort` has put into the order of a comparison. `isChosen` and `compare` call the two functions. -/
def scandir (isChosen : (filter entry : Ptr) → M Int32) (compare : (compar a b : Ptr) → M Int32) (path list filter compar : Ptr) : M Int32 := do
  let path ← pathAt path
  match ← onFiles (-1) (do let d ← Disk.numberOf path; Disk.namesIn d) with
  | .error n => failed n (-1)
  | .ok rows =>
    let mut chosen := []
    for (name, number, kind) in rows do
      let entry ← alloc 280
      putEntry entry name number kind
      if filter == .null || (← isChosen filter entry) != 0 then chosen := entry :: chosen else Node.Cpp.free entry
    let p ← alloc (8 * chosen.length)
    for (entry, i) in chosen.reverse.zipIdx do store (p +ₚ 8 * i) entry
    if compar != .null then Node.Cpp.Library.qsort p (UInt64.ofNat chosen.length) 8 (compare compar)
    store list p
    return Int32.ofNat chosen.length

/-! ## The process: `/proc` says it (proc(5)) -/

/-- All that a file has. -/
def wholeFile (path : String) : M String := do
  match ← onFiles (-1) (do match (← Disk.inode (← Disk.numberOf path)).content with | .file bytes => return bytes | _ => Disk.Action.fail EINVAL) with
  | .ok bytes => return .ofList (bytes.toList.map fun b => Char.ofNat b.toNat)
  | .error _ => broken s!"{path}, which the outside doesn't have"
def lineOf (path : String) : M String := return ((← wholeFile path).splitOn "\n").headD ""
def wordsOf (line : String) : List String := (line.split fun c => c == ' ' || c == '\t').toList.map (·.toString) |>.filter (· ≠ "")
/-- The words behind a name in `/proc/self/status`. -/
def statusOf (name : String) : M (List String) := do
  for line in (← wholeFile "/proc/self/status").splitOn "\n" do
    match wordsOf line with
    | first :: rest => if first == name then return rest
    | [] => pure ()
  broken s!"{name} of /proc/self/status"
def numbersOf (name : String) : M (List Nat) := return (← statusOf name).filterMap (·.toNat?)
def getpid : M Int32 := return Int32.ofNat ((← numbersOf "Tgid:").headD 0)
def getppid : M Int32 := return Int32.ofNat ((← numbersOf "PPid:").headD 0)
def getuid : M UInt32 := return UInt32.ofNat ((← numbersOf "Uid:").getD 0 0)
def geteuid : M UInt32 := return UInt32.ofNat ((← numbersOf "Uid:").getD 1 0)
def getgid : M UInt32 := return UInt32.ofNat ((← numbersOf "Gid:").getD 0 0)
def getegid : M UInt32 := return UInt32.ofNat ((← numbersOf "Gid:").getD 1 0)
def getgroups (n : Int32) (to_ : Ptr) : M Int32 := do
  let all ← numbersOf "Groups:"
  if n == 0 then return Int32.ofNat all.length
  if n.toNatClampNeg < all.length then return ← failed EINVAL (-1)
  for (g, i) in all.zipIdx do store (to_ +ₚ 4 * i) (UInt32.ofNat g)
  return Int32.ofNat all.length

/-- proc_pid_auxv(5): pairs of a type and a value, 8 bytes each. -/
def getauxval (type : UInt64) : M UInt64 := do
  let all := (← wholeFile "/proc/self/auxv").toList.map (·.toNat)
  let wordAt (i : Nat) : Nat := ((all.drop i).take 8).foldr (fun b n => 256 * n + b) 0
  for i in List.range (all.length / 16) do
    if wordAt (16 * i) == type.toNat then return UInt64.ofNat (wordAt (16 * i + 8))
  failed ENOENT 0
def getpagesize : M Int32 := return cast Int32 (← getauxval 6)
/-- The numbers of processors in a list as `0-3,8`. -/
def processors (text : String) : List Nat := (text.splitOn ",").flatMap fun part => match (part.splitOn "-").map (·.trimAscii.toString.toNat?) with
  | [some a] => [a]
  | [some a, some b] => (List.range (b + 1 - a)).map (· + a)
  | _ => []
def sysconf (name : Int32) : M Int64 := do
  if name == 30 then return cast Int64 (← getpagesize)
  if name == 84 then return Int64.ofNat (processors (← lineOf "/sys/devices/system/cpu/online")).length
  missing s!"sysconf with the name {name}"
def sched_getaffinity (_process : Int32) (size : UInt64) (to_ : Ptr) : M Int32 := do
  Node.Cpp.zero size.toNat to_
  for n in processors ((← statusOf "Cpus_allowed_list:").headD "") do
    if n / 8 ≥ size.toNat then return ← failed EINVAL (-1)
    store (to_ +ₚ n / 8) ((← load UInt8 (to_ +ₚ n / 8)) ||| (1 <<< (n % 8).toUInt8))
  return 0
def sched_cpucount (size : UInt64) (set : Ptr) : M Int32 := do
  return Int32.ofNat ((← bytesFrom set size.toNat).foldl (fun n b => n + ((List.range 8).filter fun i => b.toNat.testBit i).length) 0)
def uname (to_ : Ptr) : M Int32 := do
  for (file, i) in ["ostype", "hostname", "osrelease", "version", "arch"].zipIdx do putText (to_ +ₚ 65 * i) (← lineOf s!"/proc/sys/kernel/{file}")
  putText (to_ +ₚ 65 * 5) ""
  return 0
def gethostname (to_ : Ptr) (n : UInt64) : M Int32 := do
  let name ← lineOf "/proc/sys/kernel/hostname"
  if name.length ≥ n.toNat then return ← failed 36 (-1)
  putText to_ name
  return 0

/-- proc_pid_limits(5): a line for each resource, with what the process has now and the most that it can ask for. -/
def limitNames : List String := ["cpu time", "file size", "data size", "stack size", "core file size", "resident set", "processes", "open files", "locked memory", "address space", "file locks",
  "pending signals", "msgqueue size", "nice priority", "realtime priority", "realtime timeout"]
def unlimited : Nat := 2 ^ 64 - 1
def limitOf (resource : Nat) : M (Option (Nat × Nat)) := do
  if let some (_, now, most) := (← kernel).limits.find? (·.1 == resource) then return some (now, most)
  let some name := limitNames[resource]? | return none
  let start := s!"Max {name} "
  let number (w : String) : Nat := if w == "unlimited" then unlimited else w.toNat?.getD 0
  for line in (← wholeFile "/proc/self/limits").splitOn "\n" do
    if let some rest := line.dropPrefix? start then
      let words := wordsOf rest.toString
      return some (number (words.getD 0 ""), number (words.getD 1 ""))
  broken s!"{start}of /proc/self/limits"
def getrlimit (resource : Nat) (to_ : Ptr) : M Int32 := do
  match ← limitOf resource with
  | some (now, most) =>
    store (to_ +ₚ at_rlimit_rlim_cur) (UInt64.ofNat now)
    store (to_ +ₚ at_rlimit_rlim_max) (UInt64.ofNat most)
    return 0
  | none => failed EINVAL (-1)
def setrlimit (resource : Nat) (from_ : Ptr) : M Int32 := do
  let some (_, most) ← limitOf resource | failed EINVAL (-1)
  let (now, new) := ((← load UInt64 (from_ +ₚ at_rlimit_rlim_cur)).toNat, (← load UInt64 (from_ +ₚ at_rlimit_rlim_max)).toNat)
  if now > new then return ← failed EINVAL (-1)
  if new > most then return ← failed EPERM (-1)
  modifyKernel fun k => { k with limits := (resource, now, new) :: k.limits.filter (·.1 != resource) }
  return 0

/-! ## Time -/

def clock_gettime (which : Int32) (to_ : Ptr) : M Int32 := do
  let now ← clock
  let booted := (← kernel).booted
  putTime to_ (if which == 0 || which == 5 then now else now - booted)
  return 0
def clock_getres (which : Int32) (to_ : Ptr) : M Int32 := do
  putTime to_ (if which == 5 || which == 6 then 4000000 else 1)
  return 0
def gettimeofday (to_ _zone : Ptr) : M Int32 := do
  let now ← clock
  store (to_ +ₚ at_timeval_tv_sec) (Int64.ofNat (now / 1000000000))
  store (to_ +ₚ at_timeval_tv_usec) (Int64.ofNat (now / 1000 % 1000000))
  return 0
def tzset : M Unit := return ()

/-! ## Signals -/

def sigemptyset (set : Ptr) : M Int32 := do Node.Cpp.zero 128 set; return 0
def sigfillset (set : Ptr) : M Int32 := do writeBytes set (List.replicate 128 (.number 255)); return 0
/-- Changes the bit of a signal in its word of 8 bytes. -/
def changeSet (set : Ptr) (signal : Int32) (change : UInt64 → UInt64 → UInt64) : M Int32 := do
  if signal < 1 || signal > 64 then return ← failed EINVAL (-1)
  store set (change (← load UInt64 set) ((1 : UInt64) <<< UInt64.ofNat (signal.toNatClampNeg - 1)))
  return 0
def sigaddset (set : Ptr) (signal : Int32) : M Int32 := changeSet set signal (· ||| ·)
def sigdelset (set : Ptr) (signal : Int32) : M Int32 := changeSet set signal fun a b => a &&& ~~~b
/-- `sigaction`: what stands there for a signal is 152 bytes, all zeros before somebody sets one. -/
def sigaction (signal : Int32) (next before : Ptr) : M Int32 := do
  if signal < 1 || signal > 64 then return ← failed EINVAL (-1)
  let n := signal.toNatClampNeg
  if before != .null then writeBytes before (((← kernel).signals.lookup n).getD (List.replicate size_of_sigaction (.number 0)))
  if next != .null then
    if n == 9 || n == 19 then return ← failed EINVAL (-1)
    -- What nobody has written of it is zero.
    let bytes := (← Node.Cpp.readBytes next size_of_sigaction).map fun | .blank => Byte.number 0 | b => b
    modifyKernel fun k => { k with signals := (n, bytes) :: k.signals.filter (·.1 != n) }
  return 0
def signal (number : Int32) (handler : Ptr) : M Ptr := do
  let (old, new) := (← alloc size_of_sigaction, ← alloc size_of_sigaction)
  Node.Cpp.zero size_of_sigaction new
  store new handler
  if (← sigaction number new old) != 0 then return .address (2 ^ 64 - 1)
  load Ptr old
/-- No signal reaches the process here, so nothing of a mask is ever asked. -/
def pthread_sigmask (_how : Int32) (_set before : Ptr) : M Int32 := do
  if before != .null then Node.Cpp.zero 128 before
  return 0
/-- What a signal does to the process itself isn't written yet. -/
def kill (process signal : Int32) : M Int32 := do
  if signal < 0 || signal > 64 then return ← failed EINVAL (-1)
  let own ← getpid
  if process != own && process != 0 then missing "kill of another process"
  if signal == 0 then return 0
  missing s!"the signal {signal} to the process itself"

/-! ## Terminals: none -/

def tcgetattr (fd : Int32) (_to : Ptr) : M Int32 := do let _ ← isatty fd; return -1
def tcsetattr (fd _how : Int32) (_from : Ptr) : M Int32 := do let _ ← isatty fd; return -1

/-! ## Threads: `pthread.h`, `semaphore.h` -/

/-- Takes something at once, or waits for it. -/
def takes (now : M Bool) (what : Name) (p : Ptr) : M Int32 := do
  if !(← now) then let _ ← askSystem what [ofPtr p]
  return 0
def pthread_self : M UInt64 := return UInt64.ofNat ((← inner).thread)
def pthread_mutex_init (p attributes : Ptr) : M Int32 := do
  if attributes != .null then missing "a mutex with attributes"
  Node.Cpp.zero 40 p
  return 0
def pthread_mutex_destroy (_p : Ptr) : M Int32 := return 0
def pthread_mutex_lock (p : Ptr) : M Int32 := takes (takesMutex p) n%"lock" p
def pthread_mutex_unlock (p : Ptr) : M Int32 := do store p (0 : UInt32); return 0
def pthread_rwlock_init (p _attributes : Ptr) : M Int32 := do Node.Cpp.zero 56 p; return 0
def pthread_rwlock_rdlock (p : Ptr) : M Int32 := takes (takesToRead p) n%"read lock" p
def pthread_rwlock_wrlock (p : Ptr) : M Int32 := takes (takesToWrite p) n%"write lock" p
def pthread_rwlock_unlock (p : Ptr) : M Int32 := do
  let n ← load Int32 p
  store p (if n < 0 then 0 else n - 1)
  return 0
def sem_init (p : Ptr) (_shared : Int32) (value : UInt32) : M Int32 := do Node.Cpp.zero 32 p; store p value; return 0
def sem_post (p : Ptr) : M Int32 := do store p ((← load UInt32 p) + 1); return 0
def sem_wait (p : Ptr) : M Int32 := takes (takesOne p) n%"down" p

def pthread_condattr_init (p : Ptr) : M Int32 := do Node.Cpp.zero 4 p; return 0
def pthread_condattr_setclock (p : Ptr) (which : Int32) : M Int32 := do store p which; return 0
/-- `pthread_cond_t`: the clock that its times are of. -/
def pthread_cond_init (p attributes : Ptr) : M Int32 := do
  Node.Cpp.zero 48 p
  if attributes != .null then store p (← load Int32 attributes)
  return 0
def done1 (_p : Ptr) : M Int32 := return 0
/-- Waits for the condition, without the mutex meanwhile. Whether somebody has ended the wait. -/
def waitFor (condition mutex : Ptr) (until_ : Val) : M Bool := do
  let n := (← kernel).waitCount
  modifyKernel fun k => { k with waits := k.waits ++ [(condition, n)], waitCount := n + 1 }
  let _ ← pthread_mutex_unlock mutex
  let v ← askSystem n%"await" [num n, until_]
  let _ ← pthread_mutex_lock mutex
  truth v
def pthread_cond_wait (condition mutex : Ptr) : M Int32 := do let _ ← waitFor condition mutex empty; return 0
def pthread_cond_timedwait (condition mutex at_ : Ptr) : M Int32 := do
  let time := (toInt (← load Int64 at_)).toNat * 1000000000 + (toInt (← load Int64 (at_ +ₚ 8))).toNat
  let booted := (← kernel).booted
  let time := if (← load Int32 condition) == 0 then time else time + booted
  return if ← waitFor condition mutex (num time) then 0 else 110
def pthread_cond_signal (condition : Ptr) : M Int32 := do
  modifyKernel fun k => { k with waits := k.waits.eraseP (·.1 == condition) }
  return 0
def pthread_cond_broadcast (condition : Ptr) : M Int32 := do
  modifyKernel fun k => { k with waits := k.waits.filter (·.1 != condition) }
  return 0

def pthread_create (thread _attributes function data : Ptr) : M Int32 := do
  let all := (← kernel).threads
  modifyKernel fun k => { k with threads := k.threads ++ [{ function, data }] }
  store thread (UInt64.ofNat (all.length + 1))
  return 0
def pthread_join (thread : UInt64) (result : Ptr) : M Int32 := do
  if !((← kernel).threads[thread.toNat - 1]?).all (·.isOver) then let _ ← askSystem n%"join" [num thread.toNat]
  if result != .null then store result Ptr.null
  return 0
def pthread_setname_np (_thread : UInt64) (_name : Ptr) : M Int32 := return 0
def sched_yield : M Int32 := return 0

/-- `pthread_once`: whether it was done stands in the object. -/
def pthread_once (run : Ptr → M Unit) (once function : Ptr) : M Int32 := do
  if (← load Int32 once) == 0 then
    store once (1 : Int32)
    run function
  return 0

/-! ## The rest of Linux -/

/-- Random bytes, 8 from each choice. -/
def randomBytes (to_ : Ptr) (n : Nat) : M Unit := do
  for i in List.range ((n + 7) / 8) do
    if (← kernel).random.isEmpty then let _ ← askSystem n%"random" []
    match (← kernel).random with
    | bits :: rest =>
      modifyKernel fun k => { k with random := rest }
      writeBytes (to_ +ₚ 8 * i) ((Node.Cpp.digits bits.toNat 8).take (n - 8 * i))
    | [] => broken "random bits"

/-- `syscall(2)`: the numbers of x86-64. `close`, `capget`, `getrandom`, `statx`; io_uring isn't there, as in a container that forbids it. -/
def syscall (number : Int64) (rest : Ptr) : M Int64 := do
  if number == 3 then return cast Int64 (← close (← load Int32 rest))
  if number == 125 then
    Node.Cpp.zero 24 (← load Ptr (rest +ₚ 8))
    return 0
  if number == 318 then
    let n ← load UInt64 (rest +ₚ 8)
    randomBytes (← load Ptr rest) n.toNat
    return cast Int64 n
  if number == 425 then return ← failed EPERM (-1)
  if number == 332 then
    let (fd, path, flags, to_) := (toInt (← load Int32 rest), ← pathAt (← load Ptr (rest +ₚ 8)), (← load Int32 (rest +ₚ 16)).toNatClampNeg, ← load Ptr (rest +ₚ 32))
    let all ← onFiles (-1) (do
      if path.isEmpty then if Disk.hasFlag flags 4096 then return ← Disk.statOpen fd else Disk.Action.fail ENOENT
      Disk.statOf (← Disk.numberOf path (!Disk.hasFlag flags 256)))
    match all with
    | .ok [device, ino, mode, links, uid, gid, rdev, size, block, blocks, read, written, changed, made] =>
      Node.Cpp.zero 256 to_
      store to_ (4095 : UInt32)
      store (to_ +ₚ 4) (UInt32.ofNat block)
      store (to_ +ₚ 16) (UInt32.ofNat links)
      store (to_ +ₚ 20) (UInt32.ofNat uid)
      store (to_ +ₚ 24) (UInt32.ofNat gid)
      store (to_ +ₚ 28) (UInt16.ofNat mode)
      store (to_ +ₚ 32) (UInt64.ofNat ino)
      store (to_ +ₚ 40) (UInt64.ofNat size)
      store (to_ +ₚ 48) (UInt64.ofNat blocks)
      for (t, i) in [read, made, changed, written].zipIdx do
        store (to_ +ₚ (64 + 16 * i)) (Int64.ofNat (t / 1000000000))
        store (to_ +ₚ (72 + 16 * i)) (UInt32.ofNat (t % 1000000000))
      store (to_ +ₚ 128) (UInt32.ofNat (rdev / 256))
      store (to_ +ₚ 132) (UInt32.ofNat (rdev % 256))
      store (to_ +ₚ 136) (UInt32.ofNat (device / 256))
      store (to_ +ₚ 140) (UInt32.ofNat (device % 256))
      return 0
    | .ok _ => undefined "what a file has"
    | .error n => return ← failed n (-1)
  failed 38 (-1)
/-- `prctl`: the name of a thread is nothing that a program sees. -/
def prctl (option : Int32) (_rest : Ptr) : M Int32 := if option == 15 then return 0 else failed EINVAL (-1)
def gnu_get_libc_version : M Ptr := newText "2.34"

end NodeHost.C
