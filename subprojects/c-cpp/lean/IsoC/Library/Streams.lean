import IsoC.Library.Multibyte

/-!
# Streams

C23 7.23.1 to 7.23.5 and 7.23.7 to 7.23.10, and the input and output of wide characters in 7.31.3. A file is an array of bytes that several streams can have open; what a stream has written is in it when that was given on. The three standard streams
are connected with the first three files, and what goes to the second or the third one can be seen from outside (C23 5.2.2.4p6).
-/

namespace IsoC.Library

/-! ## Streams and their objects -/

/-- The stream that a pointer to a `FILE` is for. -/
def streamOf (pointer : Pointer) : Lib Nat := do
  if ← isNull pointer then undefined "7.1.4" 1
  let (storage, offset) ← inMemory (Memory.locate pointer 0)
  match (← data).handles[storage]? with
  | some number => if offset = 0 then return number else undefined "7.23.3" 6
  | none =>
    -- One of the three standard streams, whose objects are in an array.
    let some own := (← get).memory.storages[storage]? | undefined "6.2.4" 2
    let number := (← program).objects.findIdx? fun own => own.name = "__iso_streams"
    let objects := (← get).objects
    let isStandard := number.any fun number => objects[number]? = some storage
    -- C23 7.23.3p6
    if !isStandard then undefined "7.23.3" 6
    let size := own.bytes.size / 3
    if size = 0 || offset % size ≠ 0 || own.bytes.size ≤ offset then undefined "7.23.3" 6
    return offset / size

def stream (number : Nat) : Lib Stream := do
  let some own := (← data).streams[number]? | undefined "7.23.3" 6
  -- C23 7.23.3p4/3
  if !own.isOpen then undefined "7.23.3" 4
  return own

def modifyStream (number : Nat) (change : Stream → Stream) : Lib Unit :=
  modifyData fun data => { data with streams := data.streams.modify number change }

def contents (file : Nat) : Lib (Array UInt8) := return ((← data).contents[file]?).getD #[]

/-- Whether nobody can position in a file: in those of the three standard streams. -/
def isDevice (file : Nat) : Bool := file < 3

/-- What a stream has written goes to its file (C23 7.23.5.2p2), and can be seen where that is a device. -/
def flush (number : Nat) : Lib Unit := do
  let own ← stream number
  if own.unwritten.isEmpty then return
  if isDevice own.file then
    onThread (Machine.observe (.output (if own.file = 2 then "stderr" else "stdout") own.unwritten.toList))
    modifyData fun data => { data with contents := data.contents.modify own.file (· ++ own.unwritten) }
  else
    let write (bytes : Array UInt8) : Array UInt8 :=
      -- C23 7.23.5.3p6/1
      let start := if own.isAppending then bytes.size else own.start
      let bytes := if bytes.size < start then bytes ++ Array.replicate (start - bytes.size) 0 else bytes
      bytes.extract 0 start ++ own.unwritten ++ bytes.extract (start + own.unwritten.size) bytes.size
    modifyData fun data => { data with contents := data.contents.modify own.file write }
  let position ← if own.isAppending then pure (← contents own.file).size else pure own.position
  modifyStream number fun own => { own with unwritten := #[], start := position, position }

/-- A stream is used for bytes or for wide characters, and only for these from then on (C23 7.23.2p4, 7.23.2p5). -/
def orient (number : Nat) (orientation : Orientation) : Lib Unit := do
  let own ← stream number
  if own.orientation ≠ .unset && own.orientation ≠ orientation then undefined "7.23.2" 5
  modifyStream number fun own => { own with orientation, isFresh := false }

/-! ## Output -/

/-- Bytes are written to a stream (C23 7.23.7.3p2). Nothing here can make that fail. -/
def put (number : Nat) (bytes : List UInt8) : Lib Unit := do
  let own ← stream number
  -- C23 7.23.7.3p2/1: to an output stream.
  if !own.canWrite then undefined "7.23.7.3" 2
  -- C23 7.23.5.3p7/2
  if own.wrote = some false then undefined "7.23.5.3" 7
  if bytes.isEmpty then return
  modifyStream number fun own =>
    { own with unwritten := own.unwritten ++ bytes, start := if own.unwritten.isEmpty then own.position else own.start, position := own.position + bytes.length, wrote := some true, pushed := [] }
  let own ← stream number
  -- C23 7.23.3p3
  let isFull := (← profile).library.buffer ≤ own.unwritten.size
  let isDue := match own.buffering with
    | .none => true
    | .line => bytes.contains 10 || isFull
    | .full => isFull
  if isDue then flush number

/-- C23 7.23.7.3 -/
def fputc (c : Int) (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .byte
  let byte := UInt8.ofNat (c % 256).toNat
  put number [byte]
  return byte.toNat

/-- C23 7.23.7.4 -/
def fputs (s stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .byte
  put number (← stringAt s)
  -- C23 7.23.7.4p3/1: any number that isn't negative.
  return 1 + (← ask "7.23.7.4" 3 (2 ^ 31 - 1))

/-- C23 7.23.1p4/25 -/
def standard (number : Nat) : Lib Pointer := do
  let some object := (← program).objects.findIdx? fun own => own.name = "__iso_streams" |
    -- A program without the header, which declares a function itself (C23 7.1.4p2), has no object for its streams, but the library has one.
    let name := s!"stream {number}"
    if let some storage := (← data).own[name]? then return ← inMemory (Memory.start storage)
    let own ← ownObject name (.array .char (.known 16)) (.replicate 16 (.value 0))
    if let .storage storage := own.origin then modifyData fun data => { data with handles := data.handles.insert storage number }
    return own
  let some storage := (← get).objects[object]? | unsupported "7.23.1" 4
  let own ← inMemory (Memory.start storage)
  let size := ((← get).memory.storages[storage]?.map fun own => own.bytes.size / 3).getD 0
  return { own with address := own.address + number * size, range := some (own.address + number * size, size) }

/-- C23 7.23.7.8 -/
def putchar (c : Int) : Lib Int := do fputc c (← standard 1)

/-- C23 7.23.7.9 -/
def puts (s : Pointer) : Lib Int := do
  let text ← stringAt s
  orient 1 .byte
  put 1 (text ++ [10])
  return 1 + (← ask "7.23.7.9" 3 (2 ^ 31 - 1))

/-- C23 7.23.8.2 -/
def fwrite (ptr : Pointer) (size nmemb : Nat) (stream : Pointer) : Lib Nat := do
  let number ← streamOf stream
  orient number .byte
  if size = 0 || nmemb = 0 then return 0
  put number (← readCharacters ptr (size * nmemb))
  return nmemb

/-! ## Input -/

/-- A stream is read from: it has to be one for input, and nothing may have been written just before (C23 7.23.5.3p7/2). Streams that are buffered by the line are given on first (C23 7.23.3p3/5). -/
def readable (number : Nat) : Lib Stream := do
  let own ← stream number
  -- C23 7.23.7.1p2/1: from an input stream.
  if !own.canRead then undefined "7.23.7.1" 2
  if own.wrote = some true then undefined "7.23.5.3" 7
  if isDevice own.file then
    for (other, at_) in (← data).streams.zipIdx do
      if other.isOpen && other.buffering = .line && !other.unwritten.isEmpty then flush at_
  return own

/-- The next byte of a stream; none at its end, which the stream remembers then (C23 7.23.7.1p2, 7.23.7.1p3). -/
def getByte (number : Nat) : Lib (Option UInt8) := do
  let own ← readable number
  if own.isAtEnd then return none
  match own.pushed with
  | byte :: rest =>
    modifyStream number fun own => { own with pushed := rest, wrote := some false }
    return some (UInt8.ofNat byte)
  | [] =>
    match (← contents own.file)[own.position]? with
    | some byte =>
      modifyStream number fun own => { own with position := own.position + 1, wrote := some false }
      return some byte
    | none =>
      modifyStream number fun own => { own with isAtEnd := true, wrote := none }
      return none

/-- C23 7.23.7.1 -/
def fgetc (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .byte
  return match ← getByte number with
    | some byte => byte.toNat
    | none => -1

/-- C23 7.23.7.6 -/
def getchar : Lib Int := do fgetc (← standard 0)

/-- C23 7.23.7.2 -/
def fgets (s : Pointer) (n : Int) (stream : Pointer) : Lib (Option Pointer) := do
  let number ← streamOf stream
  orient number .byte
  if n ≤ 0 then undefined "7.23.7.2" 2
  let rec go : Nat → List UInt8 → Lib (List UInt8)
    | 0, found => pure found.reverse
    | fuel + 1, found => do
      match ← getByte number with
      | some 10 => return (10 :: found).reverse
      | some byte => go fuel (byte :: found)
      | none => return found.reverse
  let found ← go (n.toNat - 1) []
  if found.isEmpty && n ≠ 1 then return none
  writeString s found
  return some s

/-- C23 7.23.7.10. One that fails is the one for EOF; there is always room for one more. -/
def ungetc (c : Int) (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .byte
  if c = -1 then return -1
  let _ ← readable number
  let byte := (c % 256).toNat
  modifyStream number fun own => { own with pushed := byte :: own.pushed, isAtEnd := false, wrote := some false }
  return byte

/-- C23 7.23.8.1. What is left of an element that isn't whole nobody knows. -/
def fread (ptr : Pointer) (size nmemb : Nat) (stream : Pointer) : Lib Nat := do
  let number ← streamOf stream
  orient number .byte
  if size = 0 || nmemb = 0 then return 0
  let rec go : Nat → List UInt8 → Lib (List UInt8)
    | 0, found => pure found.reverse
    | fuel + 1, found => do
      match ← getByte number with
      | some byte => go fuel (byte :: found)
      | none => return found.reverse
  let found ← go (size * nmemb) []
  let whole := found.length / size
  writeArray ptr ((found.take (whole * size)).map .value ++ List.replicate (if found.length % size = 0 then 0 else size) .indeterminate)
  return whole

/-! ## Opening and closing -/

/-- What a mode says (C23 7.23.5.3p3): whether one reads, writes, appends, whether the file is made new, has to be there, or must not be there, and whether it is a binary one. -/
structure OpenMode where
  canRead : Bool
  canWrite : Bool
  isAppending : Bool := false
  isBinary : Bool := false
  isNew : Bool := false
  isExclusive : Bool := false
  mustBeThere : Bool := false

def modeOf (text : String) : Option OpenMode :=
  let all (front : String) (own : OpenMode) (isExclusive : Bool) : List (String × OpenMode) :=
    let one (suffix : String) (isBinary isUpdate isExclusive : Bool) : String × OpenMode :=
      (front ++ suffix, { own with isBinary, isExclusive, canRead := own.canRead || isUpdate, canWrite := own.canWrite || isUpdate })
    [one "" false false false, one "b" true false false, one "+" false true false, one "+b" true true false, one "b+" true true false]
      ++ if isExclusive then [one "x" false false true, one "bx" true false true, one "+x" false true true, one "+bx" true true true, one "b+x" true true true] else []
  (all "r" { canRead := true, canWrite := false, mustBeThere := true } false ++ all "w" { canRead := false, canWrite := true, isNew := true } true
    ++ all "a" { canRead := false, canWrite := true, isAppending := true } false).lookup text

/-- The stream for a file that is opened (C23 7.23.5.3p8). Where one that appends begins is up to the implementation (C23 7.23.3p1/3): glibc reads from the beginning. -/
def newStream (file : Nat) (mode : OpenMode) : Stream :=
  { file, canRead := mode.canRead, canWrite := mode.canWrite, isAppending := mode.isAppending, isBinary := mode.isBinary }

/-- The file that a name and a mode give (C23 7.23.5.3p2, 7.23.5.3p4, 7.23.5.3p5). -/
def openFile (name : String) (mode : OpenMode) : Lib (Option Nat) := do
  match (← data).names[name]? with
  | some file =>
    if mode.isExclusive then fail "EEXIST"; return none
    if mode.isNew then modifyData fun data => { data with contents := data.contents.modify file fun _ => #[] }
    return some file
  | none =>
    if mode.mustBeThere || name = "" then fail "ENOENT"; return none
    let file := (← data).contents.size
    modifyData fun data => { data with contents := data.contents.push #[], names := data.names.insert name file }
    return some file

/-- A new `FILE` for a stream. -/
def handleFor (stream : Stream) : Lib (Option Pointer) := do
  let some type := (← types).tags.records.findIdx? fun own => own.tag = some "__iso_file" && own.members.isSome | unsupported "7.23.1" 3
  let size := (← types).size (.record type)
  let storage ← inMemory (Memory.allocate (← types) (.replicate size (.value 0)) 16 { address := 0, bytes := #[], duration := .allocated, declared := some (.record type) })
  let number := (← data).streams.size
  modifyData fun data => { data with streams := data.streams.push stream, handles := data.handles.insert storage number }
  return some (← inMemory (Memory.start storage))

/-- C23 7.23.5.3 -/
def fopen (filename mode : Pointer) : Lib (Option Pointer) := do
  let name := textOf (← stringAt filename)
  -- C23 7.23.5.3p3/3
  let some mode := modeOf (textOf (← stringAt mode)) | undefined "7.23.5.3" 3
  match ← openFile name mode with
  | some file => handleFor (newStream file mode)
  | none => return none

/-- The end of a stream (C23 7.23.5.1p2): its object is over (C23 7.23.3p4/3). -/
def closeStream (number : Nat) : Lib Unit := do
  flush number
  modifyStream number fun own => { own with isOpen := false }

/-- C23 7.23.5.1 -/
def fclose (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  let _ ← Library.stream number
  closeStream number
  if let .storage storage := stream.origin then
    if (← data).handles.contains storage then
      modifyData fun data => { data with handles := data.handles.erase storage }
      inMemory (Memory.release storage)
  return 0

/-- C23 7.23.5.4. Without a name it is the same file, where its mode allows no more than before. -/
def reopen (mode : OpenMode) (filename stream : Pointer) : Lib (Option Pointer) := do
  let number ← streamOf stream
  let own := (← data).streams[number]?.getD default
  if own.isOpen then flush number
  let file ← if ← isNull filename then pure (if (mode.canRead && !own.canRead) || (mode.canWrite && !own.canWrite) then none else some own.file)
    else openFile (textOf (← stringAt filename)) mode
  match file with
  | some file => modifyStream number fun _ => newStream file mode; return some stream
  | none =>
    modifyStream number fun own => { own with isOpen := false }
    return none

def freopen (filename mode stream : Pointer) : Lib (Option Pointer) := do
  let some mode := modeOf (textOf (← stringAt mode)) | undefined "7.23.5.3" 3
  reopen mode filename stream

/-- C23 7.23.4.3 -/
def tmpfile : Lib (Option Pointer) := do
  let file := (← data).contents.size
  modifyData fun data => { data with contents := data.contents.push #[] }
  handleFor { file, canRead := true, canWrite := true, isBinary := true, isTemporary := true }

/-- C23 7.23.5.2. Without a stream it is for all that have written last. -/
def fflush (stream : Pointer) : Lib Int := do
  if ← isNull stream then
    for (own, number) in (← data).streams.zipIdx do
      if own.isOpen && own.canWrite && own.wrote ≠ some false then
        flush number
        modifyStream number fun own => { own with wrote := none }
  else
    let number ← streamOf stream
    let own ← Library.stream number
    if !own.canWrite || own.wrote = some false then undefined "7.23.5.2" 2
    flush number
    modifyStream number fun own => { own with wrote := none }
  return 0

/-- C23 7.23.5.6 -/
def setvbuf (stream _buf : Pointer) (mode : Int) (_size : Nat) : Lib Int := do
  let number ← streamOf stream
  let own ← Library.stream number
  if !own.isFresh then undefined "7.23.5.6" 2
  let some buffering := (match mode with | 0 => some Buffering.full | 1 => some .line | 2 => some .none | _ => none) | return -1
  modifyStream number fun own => { own with buffering }
  return 0

/-- C23 7.23.5.5 -/
def setbuf (stream buf : Pointer) : Lib Unit := do
  let _ ← setvbuf stream buf (if ← isNull buf then 2 else 0) 8192

/-! ## Files by their names -/

/-- C23 7.23.4.1. A stream that has it open goes on with it, as on every Unix. -/
def remove (filename : Pointer) : Lib Int := do
  let name := textOf (← stringAt filename)
  if (← data).names.contains name then
    modifyData fun data => { data with names := data.names.erase name }
    return 0
  fail "ENOENT"
  return -1

/-- C23 7.23.4.2. What had the new name has none any more. -/
def rename (old new : Pointer) : Lib Int := do
  let (old, new) := (textOf (← stringAt old), textOf (← stringAt new))
  match (← data).names[old]? with
  | some file => modifyData fun data => { data with names := (data.names.erase old).insert new file }; return 0
  | none => fail "ENOENT"; return -1

/-- A name that no file has, and that no call before has given (C23 7.23.4.4p2, 7.23.4.4p3). -/
def freshName : Lib (Option String) := do
  let rec go : Nat → Lib (Option String)
    | 0 => pure none
    | fuel + 1 => do
      let count := (← data).made
      modifyData fun data => { data with made := count + 1 }
      let digits := toString count
      let name := "/tmp/file" ++ "".pushn '0' (6 - digits.length) ++ digits
      if (← data).names.contains name then go fuel else return some name
  go 1000

/-- C23 7.23.4.4 -/
def tmpnam (s : Pointer) : Lib (Option Pointer) := do
  if ← isNull s then alone "tmpnam" "7.23.4.4" 4
  match ← freshName with
  | none => return none
  | some name =>
    if ← isNull s then return some (← ownString "tmpnam" (bytesOfText name))
    writeString s (bytesOfText name)
    return some s

/-! ## Positions -/

/-- A stream is somewhere else from here on (C23 7.23.9.2p5). -/
def moveTo (number position : Nat) : Lib Unit := do
  flush number
  modifyStream number fun own => { own with position, start := position, pushed := [], isAtEnd := false, wrote := none, isFresh := false }

/-- C23 7.23.9.2 -/
def fseek (stream : Pointer) (offset whence : Int) : Lib Int := do
  let number ← streamOf stream
  let own ← Library.stream number
  if isDevice own.file then fail "ESPIPE"; return -1
  flush number
  let own ← Library.stream number
  let size := (← contents own.file).size
  let some start := (match whence with | 0 => some 0 | 1 => some (own.position - own.pushed.length) | 2 => some size | _ => none) | fail "EINVAL"; return -1
  -- C23 7.23.9.2p4
  if !own.isBinary && offset ≠ 0 then
    let told := ((← data).told[own.file]?).getD []
    if whence ≠ 0 || !(told.any fun n => (n : Int) = offset) then undefined "7.23.9.2" 4
  let position := (start : Int) + offset
  if position < 0 then fail "EINVAL"; return -1
  moveTo number position.toNat
  return 0

/-- The position of a stream. Behind `ungetc` nobody knows it for a text stream (C23 7.23.7.10p5/3), and for a binary one it is so much less (C23 7.23.7.10p5/4). -/
def positionOf (number : Nat) : Lib (Option Nat) := do
  let own ← stream number
  if isDevice own.file then fail "ESPIPE"; return none
  let size := (← contents own.file).size
  if own.pushed.isEmpty then return some (if own.isAppending && !own.unwritten.isEmpty then size + own.unwritten.size else own.position)
  if own.isBinary && own.orientation ≠ .wide then
    if own.position < own.pushed.length then undefined "7.23.7.10" 5
    return some (own.position - own.pushed.length)
  return some (← ask "7.23.7.10" 5 (own.position + 1))

/-- C23 7.23.9.4 -/
def ftell (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  match ← positionOf number with
  | some position =>
    let file := (← Library.stream number).file
    modifyData fun data => { data with told := data.told.insert file (position :: (data.told[file]?).getD []) }
    return position
  | none => return -1

/-- C23 7.23.9.5 -/
def rewind (stream : Pointer) : Lib Unit := do
  let number ← streamOf stream
  let own ← Library.stream number
  if !isDevice own.file then moveTo number 0
  modifyStream number fun own => { own with hasError := false }

/-- C23 7.23.9.1. No encoding here has a state. -/
def fgetpos (stream pos : Pointer) : Lib Int := do
  match ← positionOf (← streamOf stream) with
  | some position => storeMember pos "__iso_position" "__iso_place" (.integer position); return 0
  | none => return -1

/-- C23 7.23.9.3 -/
def fsetpos (stream pos : Pointer) : Lib Int := do
  let number ← streamOf stream
  let .integer position ← loadMember pos "__iso_position" "__iso_place" | unsupported "7.23.9.3" 2
  if isDevice (← Library.stream number).file then fail "ESPIPE"; return -1
  if position < 0 then undefined "7.23.9.3" 2
  moveTo number position.toNat
  return 0

/-! ## Errors -/

/-- C23 7.23.10.1 -/
def clearerr (stream : Pointer) : Lib Unit := do
  let number ← streamOf stream
  let _ ← Library.stream number
  modifyStream number fun own => { own with isAtEnd := false, hasError := false }

/-- C23 7.23.10.2 -/
def feof (stream : Pointer) : Lib Int := do
  let own ← Library.stream (← streamOf stream)
  if own.isAtEnd then return 1 + (← ask "7.23.10.2" 3 (2 ^ 31 - 1)) else return 0

/-- C23 7.23.10.3 -/
def ferror (stream : Pointer) : Lib Int := do
  let own ← Library.stream (← streamOf stream)
  if own.hasError then return 1 + (← ask "7.23.10.3" 3 (2 ^ 31 - 1)) else return 0

/-- The value of `errno` in this thread. -/
def errno : Lib Int := do
  match ← errnoAt with
  | some pointer =>
    let .integer n ← load pointer .int | unsupported "7.5" 2
    return n
  | none => return ((← data).errors[(← get).current]?).getD 0

/-! ## Wide characters -/

/-- The next wide character of a stream (C23 7.23.3p11, 7.31.3.1p3): none at the end, and none with an error where the bytes are no character. -/
def getWide (number : Nat) : Lib (Option Nat) := do
  let own ← readable number
  if own.isAtEnd then return none
  match own.pushed with
  | c :: rest =>
    modifyStream number fun own => { own with pushed := rest, wrote := some false }
    return some c
  | [] =>
    let locale ← localeOf .ctype
    let bytes ← contents own.file
    match locale.decode (bytes.extract own.position (own.position + locale.longest)).toList with
    | .complete wide length =>
      modifyStream number fun own => { own with position := own.position + length, wrote := some false }
      return some wide
    | .incomplete =>
      if own.position = bytes.size then
        modifyStream number fun own => { own with isAtEnd := true, wrote := none }
      else
        -- C23 7.31.3.1p3/4: too few bytes.
        fail "EILSEQ"
        modifyStream number fun own => { own with hasError := true, position := bytes.size, wrote := some false }
      return none
    | .invalid =>
      fail "EILSEQ"
      modifyStream number fun own => { own with hasError := true, wrote := some false }
      return none

/-- Wide characters are written to a stream as far as they have bytes (C23 7.23.3p12, 7.31.3.3p3): whether all have. -/
def putWide (number : Nat) (units : List Int) : Lib Bool := do
  let locale ← localeOf .ctype
  let rec go : List Int → List UInt8 → List UInt8 × Bool
    | [], found => (found, true)
    | unit :: rest, found =>
      match locale.encode (codeOf unit) with
      | some bytes => go rest (found ++ bytes)
      | none => (found, false)
  let (bytes, isWhole) := go units []
  put number bytes
  if !isWhole then
    fail "EILSEQ"
    modifyStream number fun own => { own with hasError := true }
  return isWhole

/-- WEOF as a `wint_t` (C23 7.31.1p4). -/
def wideEnd : Int := 2 ^ 32 - 1

/-- C23 7.31.3.1 -/
def fgetwc (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .wide
  return match ← getWide number with
    | some c => c
    | none => wideEnd

/-- C23 7.31.3.7 -/
def getwchar : Lib Int := do fgetwc (← standard 0)

/-- C23 7.31.3.2 -/
def fgetws (s : Pointer) (n : Int) (stream : Pointer) : Lib (Option Pointer) := do
  let number ← streamOf stream
  orient number .wide
  if n ≤ 0 then undefined "7.31.3.2" 2
  let rec go : Nat → List Int → Lib (List Int)
    | 0, found => pure found.reverse
    | fuel + 1, found => do
      match ← getWide number with
      | some 10 => return ((10 : Int) :: found).reverse
      | some c => go fuel ((c : Int) :: found)
      | none => return found.reverse
  let before := (← Library.stream number).hasError
  let found ← go (n.toNat - 1) []
  if !before && (← Library.stream number).hasError then return none
  if found.isEmpty && n ≠ 1 then return none
  writeWide s (found ++ [0])
  return some s

/-- C23 7.31.3.3 -/
def fputwc (c : Int) (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .wide
  return if ← putWide number [c] then codeOf c else wideEnd

/-- C23 7.31.3.9 -/
def putwchar (c : Int) : Lib Int := do fputwc c (← standard 1)

/-- C23 7.31.3.4 -/
def fputws (s stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .wide
  if ← putWide number (← wideStringAt s) then return 1 + (← ask "7.31.3.4" 3 (2 ^ 31 - 1)) else return -1

/-- C23 7.31.3.5 -/
def fwide (stream : Pointer) (mode : Int) : Lib Int := do
  let number ← streamOf stream
  let own ← Library.stream number
  if own.orientation = .unset && mode ≠ 0 then modifyStream number fun own => { own with orientation := if 0 < mode then .wide else .byte }
  return match (← Library.stream number).orientation with
    | .wide => 1
    | .byte => -1
    | .unset => 0

/-- C23 7.31.3.10 -/
def ungetwc (c : Int) (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .wide
  if c = wideEnd then return wideEnd
  let _ ← readable number
  modifyStream number fun own => { own with pushed := codeOf c :: own.pushed, isAtEnd := false, wrote := some false }
  return c

def streamEntries : List Entry :=
  [entry "fputc" fputc, entry "putc" fputc, entry "fputs" fputs, entry "putchar" putchar, entry "puts" puts, entry "fwrite" fwrite, entry "fgetc" fgetc, entry "getc" fgetc, entry "getchar" getchar, entry "fgets" fgets,
    entry "ungetc" ungetc, entry "fread" fread, entry "fopen" fopen, entry "fclose" fclose, entry "freopen" freopen, entry "tmpfile" tmpfile, entry "fflush" fflush, entry "setvbuf" setvbuf, entry "setbuf" setbuf,
    entry "remove" remove, entry "rename" rename, entry "tmpnam" tmpnam, entry "fseek" fseek, entry "ftell" ftell, entry "rewind" rewind, entry "fgetpos" fgetpos, entry "fsetpos" fsetpos, entry "clearerr" clearerr,
    entry "feof" feof, entry "ferror" ferror, entry "fgetwc" fgetwc, entry "getwc" fgetwc, entry "getwchar" getwchar, entry "fgetws" fgetws, entry "fputwc" fputwc, entry "putwc" fputwc, entry "putwchar" putwchar,
    entry "fputws" fputws, entry "fwide" fwide, entry "ungetwc" ungetwc]

end IsoC.Library
