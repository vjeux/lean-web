import IsoC.Library.Multibyte

/-!
# Streams

C23 7.23.1 to 7.23.5 and 7.23.7 to 7.23.10, and the input and output of wide characters in 7.31.3. A file is an array of bytes that several streams can have open; what a stream has written is in it when that was given on. The three standard streams
are connected with the first three files, and what goes to the second or the third one can be seen from outside (C23 5.2.2.4p6).
-/

namespace IsoC.Library

/-! ## Streams and their objects -/

/-- The stream that a pointer to a `FILE` is for, for `setvbuf`. -/
def numberOfStream (pointer : Pointer) : Lib Nat := do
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

/-- The same for any other operation, behind which `setvbuf` comes too late (C23 7.23.5.6p2/1). -/
def streamOf (pointer : Pointer) : Lib Nat := do
  let number ← numberOfStream pointer
  modifyData fun data => { data with streams := data.streams.modify number ({ · with isFresh := false }) }
  return number

def stream (number : Nat) : Lib Stream := do
  let some own := (← data).streams[number]? | undefined "7.23.3" 6
  -- C23 7.23.3p4/3
  if !own.isOpen then undefined "7.23.3" 4
  -- Its buffer has to be there as long as it is open (C23 6.2.4p2/2).
  if let some (storage, _) := own.array then
    if !(← get).memory.storages.contains storage then undefined "6.2.4" 2
  return own

/-- A stream becomes something else. -/
def modifyStream (number : Nat) (change : Stream → Stream) : Lib Unit :=
  modifyData fun data => { data with streams := data.streams.modify number change }

/-- What a file has. -/
def contents (file : Nat) : Lib (Array UInt8) := return ((← data).contents[file]?).getD #[]

/-- Whether nobody can position in a file: in those of the three standard streams (C23 7.23.3p1/3). -/
def isDevice (file : Nat) : Bool := file < 3

/-- What a stream has written goes to its file (C23 7.23.5.2p2), and can be seen where that is a device. The result is how many bytes the file didn't take: that is a write error (C23 7.23.5.2p4, 7.23.7.3p3/2, 7.23.3p2/1, 7.23.5.3p6/2,
7.23.5.3p6/3), and nobody says what becomes of these; here they are gone. -/
def flush (number : Nat) : Lib Nat := do
  let own ← stream number
  if own.unwritten.isEmpty then return 0
  let size := (← contents own.file).size
  -- C23 7.23.5.3p6/1
  let start := if isDevice own.file || own.isAppending then size else own.start
  -- C23 7.23.3p2/2
  let isCut := (← profile).library.truncatesText && !own.isBinary
  let written := match (← data).writeFails.lookup own.file with
    | some limit => own.unwritten.extract 0 (limit - start)
    | none => own.unwritten
  if isDevice own.file then
    if !written.isEmpty then
      onThread (Machine.observe (.output (if own.file = 2 then "stderr" else "stdout") written.toList))
      modifyData fun data => { data with contents := data.contents.modify own.file (· ++ written) }
  else
    let write (bytes : Array UInt8) : Array UInt8 :=
      let bytes := if bytes.size < start then bytes ++ Array.replicate (start - bytes.size) 0 else bytes
      bytes.extract 0 start ++ written ++ (if isCut then #[] else bytes.extract (start + written.size) bytes.size)
    modifyData fun data => { data with contents := data.contents.modify own.file write }
  let lost := own.unwritten.size - written.size
  let position ← if own.isAppending then pure (← contents own.file).size else pure own.position
  modifyStream number fun own => { own with unwritten := #[], start := position, position, hasError := own.hasError || lost ≠ 0 }
  return lost

/-- A stream is used for bytes or for wide characters, and only for these from then on (C23 7.23.2p4/3 to 7.23.2p4/5, 7.23.2p5/1, 7.23.1p6/1 to 7.23.1p6/5). -/
def orient (number : Nat) (orientation : Orientation) : Lib Unit := do
  let own ← stream number
  if own.orientation ≠ .unset && own.orientation ≠ orientation then undefined "7.23.2" 5
  let encoding ← if orientation = .wide && own.encoding.isNone then (fun own => some own.name) <$> localeOf .ctype else pure own.encoding
  modifyStream number fun own => { own with orientation, encoding, isFresh := false }

/-- The encoding of a stream for wide characters: the one that held when it became one (C23 7.23.3p10/2, 7.23.3p10/1). -/
def encodingOfStream (number : Nat) : Lib Locale := do
  match (← stream number).encoding with
  | some name => localeCalled name
  | none => localeOf .ctype

/-- Where a stream is nobody knows from here on, by this paragraph (C23 7.23.8.1p2/4, 7.23.8.2p2/4). That of a device isn't anywhere. -/
def lose (number : Nat) (place : Place) : Lib Unit := modifyStream number fun own => { own with lost := if isDevice own.file then none else some place }

/-- Somebody needs the place where it is. -/
def checkPosition (number : Nat) : Lib Unit := do
  if let some place := (← stream number).lost then throw (Stop.undefined place)

/-! ## Output -/

/-- Bytes are written to a stream (C23 7.23.7.3p2). The result is how many of them were lost by a write error (C23 7.23.3p3/1 to 7.23.3p3/4, 7.23.3p12/3). -/
def put (number : Nat) (bytes : List UInt8) : Lib Nat := do
  let own ← stream number
  -- C23 7.23.7.3p2/1: to an output stream.
  if !own.canWrite then undefined "7.23.7.3" 2
  -- C23 7.23.5.3p7/2
  if own.wrote = some false then undefined "7.23.5.3" 7
  if bytes.isEmpty then return 0
  checkPosition number
  modifyStream number fun own =>
    { own with unwritten := own.unwritten ++ bytes, start := if own.unwritten.isEmpty then own.position else own.start, position := own.position + bytes.length, wrote := some true, pushed := [] }
  let own ← stream number
  -- C23 7.23.3p3, 5.2.2.4p6/4
  let usual := (← profile).library.buffer
  let size := (own.array.map fun (_, _, size) => size).getD usual
  let isFull := size ≤ own.unwritten.size
  let isDue := match own.buffering with
    | .none => true
    | .line => bytes.contains 10 || isFull
    | .full => isFull
  if isDue then return min bytes.length (← flush number) else return 0

/-- C23 7.23.7.3, 7.23.7.3p2/2, 7.23.7.3p3/1, 7.23.7.7p3/1, 7.23.7.7p3/2 -/
def fputc (c : Int) (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .byte
  let byte := UInt8.ofNat (c % 256).toNat
  return if (← put number [byte]) = 0 then byte.toNat else -1

/-- C23 7.23.7.4, 7.23.7.4p2/1, 7.23.7.4p2/2 -/
def fputs (s stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .byte
  if (← put number (← stringAt s)) ≠ 0 then return -1
  -- C23 7.23.7.4p3/1: any number that isn't negative.
  notNegative "7.23.7.4" 3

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

/-- C23 7.23.7.8, 7.23.7.8p2, 7.23.7.8p3/1, 7.23.7.8p3/2 -/
def putchar (c : Int) : Lib Int := do fputc c (← standard 1)

/-- C23 7.23.7.9, 7.23.7.9p2/1, 7.23.7.9p2/2, 7.23.7.9p3 -/
def puts (s : Pointer) : Lib Int := do
  let text ← stringAt s
  orient 1 .byte
  if (← put 1 (text ++ [10])) ≠ 0 then return -1
  notNegative "7.23.7.9" 3

/-- Nothing is asked of a stream, which stays as it is, its orientation with it (C23 7.23.8.1p3/2, 7.23.8.2p3/2). But it may not be one for wide characters (C23 7.23.2p5/1). -/
def untouched (number : Nat) : Lib Nat := do
  if (← stream number).orientation = .wide then undefined "7.23.2" 5
  return 0

/-- C23 7.23.8.2, 7.23.8.2p2/1 to 7.23.8.2p2/3 -/
def fwrite (ptr : Pointer) (size nmemb : Nat) (stream : Pointer) : Lib Nat := do
  let number ← streamOf stream
  if size = 0 || nmemb = 0 then return ← untouched number
  orient number .byte
  let lost ← put number (← readCharacters ptr (size * nmemb))
  if lost = 0 then return nmemb
  -- C23 7.23.8.2p2/4, 7.23.8.2p3/1
  lose number ⟨"7.23.8.2", 2⟩
  return (size * nmemb - lost) / size

/-! ## Input -/

/-- A stream is read from: it has to be one for input, and nothing may have been written just before (C23 7.23.5.3p7/2). Streams that are buffered by the line are given on first (C23 7.23.3p3/5). -/
def readable (number : Nat) : Lib Stream := do
  let own ← stream number
  -- C23 7.23.7.1p2/1: from an input stream.
  if !own.canRead then undefined "7.23.7.1" 2
  if own.wrote = some true then undefined "7.23.5.3" 7
  if isDevice own.file then
    for (other, at_) in (← data).streams.zipIdx do
      if other.isOpen && other.buffering = .line && !other.unwritten.isEmpty then let _ ← flush at_
  checkPosition number
  stream number

/-- What of a file can be read, and whether there is more of it that can't be: to come to that is a read error (C23 7.23.7.1p3/3). -/
def toRead (file : Nat) : Lib (Array UInt8 × Bool) := do
  let all ← contents file
  return match (← data).readFails.lookup file with
    | some limit => (all.extract 0 limit, true)
    | none => (all, false)

/-- How many spaces stand at a place in front of the end of a line, all of them up to that (C23 7.23.2p2/9, 7.23.2p2/5 to 7.23.2p2/8). -/
def spacesBeforeEnd (bytes : Array UInt8) (place : Nat) : (fuel : Nat) → Nat
  | 0 => 0
  | fuel + 1 => match bytes[place]? with
    | some 32 => let rest := spacesBeforeEnd bytes (place + 1) fuel; if rest ≠ 0 || bytes[place + 1]? = some 10 then rest + 1 else 0
    | _ => 0

/-- The next byte of a stream; none at its end, which the stream remembers then, and none for a read error, which it remembers, too (C23 7.23.7.1p2, 7.23.7.1p3/1, 7.23.7.1p3/2, 7.23.3p11/3, 7.23.7.10p2/2). -/
def getByte (number : Nat) : Lib (Option UInt8) := do
  let own ← readable number
  if own.isAtEnd then return none
  match own.pushed with
  | byte :: rest =>
    modifyStream number fun own => { own with pushed := rest, wrote := some false }
    return some (UInt8.ofNat byte)
  | [] =>
    let (bytes, isCut) ← toRead own.file
    let skipped := if own.isBinary || (← profile).library.keepsTrailingSpace then 0 else spacesBeforeEnd bytes own.position (bytes.size + 1 - own.position)
    if 0 < skipped then modifyStream number fun own => { own with position := own.position + skipped }
    match bytes[own.position + skipped]? with
    | some byte =>
      modifyStream number fun own => { own with position := own.position + 1, wrote := some false }
      return some byte
    | none =>
      if isCut then modifyStream number fun own => { own with hasError := true, wrote := some false }
      else modifyStream number fun own => { own with isAtEnd := true, wrote := none }
      return none

/-- C23 7.23.7.1, 7.23.7.5p3/1 to 7.23.7.5p3/3 -/
def fgetc (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .byte
  return match ← getByte number with
    | some byte => byte.toNat
    | none => -1

/-- C23 7.23.7.6, 7.23.7.6p2, 7.23.7.6p3/1 to 7.23.7.6p3/3 -/
def getchar : Lib Int := do fgetc (← standard 0)

/-- What is read from a stream, or nothing where that has come to a read or an encoding error. -/
def unbroken {α : Type} (number : Nat) (own : Lib α) : Lib (Option α) := do
  let before := (← stream number).hasError
  modifyStream number fun own => { own with hasError := false }
  let found ← own
  let hasFailed := (← stream number).hasError
  modifyStream number fun own => { own with hasError := before || hasFailed }
  return if hasFailed then none else some found

/-- C23 7.23.7.2. After a read error the elements of the array have unspecified values, so that using them is no mistake (C23 7.23.7.2p3/3, 7.23.7.2p2/1 to 7.23.7.2p2/3, 7.23.7.2p3/1, 7.23.7.2p3/2). -/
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
  let found ← unbroken number (go (n.toNat - 1) [])
  match found with
  | none => writeArray s (List.replicate (min n.toNat (← room s)) .unspecified); return none
  | some found =>
    if found.isEmpty && n ≠ 1 then return none
    writeString s found
    return some s

/-- C23 7.23.7.10. One character can always be pushed back; nobody knows whether there is room for another one before that was read (C23 7.23.7.10p3/1, 7.23.7.10p3/2, 7.23.7.10p2/1, 7.23.7.10p2/4, 7.23.7.10p4, 7.23.7.10p5/1, 7.23.7.10p6).
-/
def ungetc (c : Int) (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .byte
  if c = -1 then return -1
  let own ← readable number
  if !own.pushed.isEmpty then
    if (← ask "7.23.7.10" 3 2) = 1 then return -1
  let byte := (c % 256).toNat
  modifyStream number fun own => { own with pushed := byte :: own.pushed, isAtEnd := false, wrote := some false }
  return byte

/-- C23 7.23.8.1. What is left of an element that isn't whole nobody knows (C23 7.23.8.1p2/1 to 7.23.8.1p2/3, 7.23.8.1p2/5, 7.23.8.1p3/1). -/
def fread (ptr : Pointer) (size nmemb : Nat) (stream : Pointer) : Lib Nat := do
  let number ← streamOf stream
  if size = 0 || nmemb = 0 then return ← untouched number
  orient number .byte
  let rec go : Nat → List UInt8 → Lib (List UInt8)
    | 0, found => pure found.reverse
    | fuel + 1, found => do
      match ← getByte number with
      | some byte => go fuel (byte :: found)
      | none => return found.reverse
  let before := (← Library.stream number).hasError
  modifyStream number fun own => { own with hasError := false }
  let found ← go (size * nmemb) []
  if (← Library.stream number).hasError then lose number ⟨"7.23.8.1", 2⟩
  modifyStream number fun own => { own with hasError := own.hasError || before }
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

/-- C23 7.23.5.3p3/2, 7.23.5.3p3/4, 7.23.5.3p7/1 -/
def modeOf (text : String) : Option OpenMode :=
  let all (front : String) (own : OpenMode) (isExclusive : Bool) : List (String × OpenMode) :=
    let one (suffix : String) (isBinary isUpdate isExclusive : Bool) : String × OpenMode :=
      (front ++ suffix, { own with isBinary, isExclusive, canRead := own.canRead || isUpdate, canWrite := own.canWrite || isUpdate })
    [one "" false false false, one "b" true false false, one "+" false true false, one "+b" true true false, one "b+" true true false]
      ++ if isExclusive then [one "x" false false true, one "bx" true false true, one "+x" false true true, one "+bx" true true true, one "b+x" true true true] else []
  (all "r" { canRead := true, canWrite := false, mustBeThere := true } false ++ all "w" { canRead := false, canWrite := true, isNew := true } true
    ++ all "a" { canRead := false, canWrite := true, isAppending := true } false).lookup text

/-- The stream for a file that is opened (C23 7.23.5.3p8/1, 7.23.5.3p8/2): its indicators are clear, it has no orientation (C23 7.23.2p4/2, 7.23.2p4/6, 7.23.5.3p6/4, 7.23.5.3p7/3), and it is buffered fully where nobody sits at the other
end. -/
def newStream (file : Nat) (mode : OpenMode) : Lib Stream := do
  let library := (← profile).library
  let size := (← contents file).size
  return { file, canRead := mode.canRead, canWrite := mode.canWrite, isAppending := mode.isAppending
           isBinary := mode.isBinary || (library.updatesAsBinary && mode.canRead && mode.canWrite)
           position := if mode.isAppending && library.appendsFromEnd then size else 0
           buffering := if isDevice file && (← data).isInteractive then .line else .full }

/-- What a mode does with a file that is there (C23 7.23.5.3p3/4, 7.23.5.3p5/1, 7.23.3p1/2): whether it can be opened. -/
def openExisting (file : Nat) (mode : OpenMode) : Lib Bool := do
  if mode.isExclusive then fail "EEXIST"; return false
  if mode.isNew && !isDevice file then modifyData fun data => { data with contents := data.contents.modify file fun _ => #[] }
  return true

/-- The file that a name and a mode give (C23 7.23.5.3p2, 7.23.5.3p4, 7.23.5.3p5/2, 7.23.5.3p5/3, 7.23.3p1/1, 7.23.3p5/1, 7.23.3p8/1, K.3.5.3.1p6). -/
def openFile (name : String) (mode : OpenMode) : Lib (Option Nat) := do
  let library := (← profile).library
  -- C23 7.23.3p8/2
  if !library.isFileName name then fail "ENOENT"; return none
  if library.mostOpen ≤ ((← data).streams.filter (·.isOpen)).size then fail "EMFILE"; return none
  match (← data).names[name]? with
  | some file =>
    -- C23 7.23.3p8/3
    if !library.opensTwice && (← data).streams.any (fun own => own.isOpen && own.file = file) then fail "EBUSY"; return none
    return if ← openExisting file mode then some file else none
  | none =>
    if mode.mustBeThere then fail "ENOENT"; return none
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

/-- C23 7.23.5.3, 7.23.5.3p3/1, 7.23.5.3p9/1 -/
def fopen (filename mode : Pointer) : Lib (Option Pointer) := do
  let name := textOf (← stringAt filename)
  -- C23 7.23.5.3p3/3
  let some mode := modeOf (textOf (← stringAt mode)) | undefined "7.23.5.3" 3
  match ← openFile name mode with
  | some file => handleFor (← newStream file mode)
  | none => return none

/-- The array of a stream is its buffer no more. What it has is what was left there (C23 7.23.5.6p2). -/
def releaseArray (number : Nat) : Lib Unit := do
  if let some (storage, place, size) := ((← data).streams[number]?).bind (·.array) then
    modify fun state => { state with memory := { state.memory with storages := state.memory.storages.modify storage fun own => { own with buffers := own.buffers.erase (place, size) } } }
    inMemory (Memory.setBytes storage place (.replicate size .unspecified))
    modifyStream number fun own => { own with array := none }

/-- The end of a stream (C23 7.23.5.1p2/1 to 7.23.5.1p2/3): its object is over (C23 7.23.3p4/3, 7.23.2p2/3, 7.23.2p2/4, 7.23.3p4/1, 7.23.3p4/2). -/
def closeStream (number : Nat) : Lib Nat := do
  let library := (← profile).library
  let own ← stream number
  if own.canWrite && !isDevice own.file then
    -- C23 7.23.2p2/2, 7.23.2p3/3
    if own.isBinary then
      if 0 < library.nullsBehindBinary && !own.unwritten.isEmpty then modifyStream number fun own => { own with unwritten := own.unwritten ++ Array.replicate library.nullsBehindBinary 0 }
    else if library.endsLines && own.unwritten.back?.any (· ≠ 10) then modifyStream number fun own => { own with unwritten := own.unwritten.push 10 }
  let lost ← flush number
  releaseArray number
  modifyStream number fun own => { own with isOpen := false }
  -- C23 7.23.3p4/4
  if own.canWrite && !library.keepsEmptyFiles && !isDevice own.file && (← contents own.file).isEmpty then
    modifyData fun data => { data with names := data.names.filter fun _ file => file ≠ own.file }
  return lost

/-- C23 7.23.5.1, 7.23.5.1p3 -/
def fclose (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  let _ ← Library.stream number
  let lost ← closeStream number
  if let .storage storage := stream.origin then
    if (← data).handles.contains storage then
      modifyData fun data => { data with handles := data.handles.erase storage }
      inMemory (Memory.release storage)
  return if lost = 0 then 0 else -1

/-- C23 7.23.5.4. What was open there is closed first, and whether that works is no matter. Without a name it is the same file, opened as if by its name, where the implementation makes such a change of the mode (C23 7.23.5.4p3/1,
7.23.5.4p2/1, 7.23.5.4p2/2, 7.23.5.4p4/1 to 7.23.5.4p4/3, 7.23.5.4p5/1, 7.23.5.4p5/2, K.3.5.3.2p5/1, K.3.5.3.2p6/1 to K.3.5.3.2p6/3). -/
def reopen (mode : OpenMode) (filename stream : Pointer) : Lib (Option Pointer) := do
  let number ← streamOf stream
  let own := (← data).streams[number]?.getD default
  if own.isOpen then let _ ← closeStream number
  let file ← if ← isNull filename then
      if (← profile).library.changesMode (own.canRead, own.canWrite) (mode.canRead, mode.canWrite) && (← openExisting own.file mode) then pure (some own.file) else pure none
    else openFile (textOf (← stringAt filename)) mode
  match file with
  | some file =>
    let new ← newStream file mode
    modifyStream number fun _ => new
    return some stream
  | none => return none

def freopen (filename mode stream : Pointer) : Lib (Option Pointer) := do
  let some mode := modeOf (textOf (← stringAt mode)) | undefined "7.23.5.3" 3
  reopen mode filename stream

/-- C23 7.23.4.3. The file has no name, so that nobody can find it behind its stream (C23 7.23.4.3p2/1, 7.23.4.3p2/3, 7.23.4.3p4/1). -/
def tmpfile : Lib (Option Pointer) := do
  if (← profile).library.mostOpen ≤ ((← data).streams.filter (·.isOpen)).size then fail "EMFILE"; return none
  let file := (← data).contents.size
  modifyData fun data => { data with contents := data.contents.push #[] }
  handleFor { file, canRead := true, canWrite := true, isBinary := true }

/-- C23 7.23.5.2. Without a stream it is for all that have written last (C23 7.23.5.2p3). -/
def fflush (stream : Pointer) : Lib Int := do
  let mut lost := 0
  if ← isNull stream then
    for (own, number) in (← data).streams.zipIdx do
      if own.isOpen && own.canWrite && own.wrote ≠ some false then
        lost := lost + (← flush number)
        modifyStream number fun own => { own with wrote := none, isFresh := false }
  else
    let number ← streamOf stream
    let own ← Library.stream number
    if !own.canWrite || own.wrote = some false then undefined "7.23.5.2" 2
    lost ← flush number
    modifyStream number fun own => { own with wrote := none }
  return if lost = 0 then 0 else -1

/-- C23 7.23.5.6. An array is used as the buffer, and nobody knows what is in it from then on (C23 7.23.5.6p2/6, 7.23.3p3/6, 7.23.5.6p2/1 to 7.23.5.6p2/4, 7.23.5.6p3). -/
def setvbuf (stream buf : Pointer) (mode : Int) (size : Nat) : Lib Int := do
  let number ← numberOfStream stream
  let own ← Library.stream number
  if !own.isFresh then undefined "7.23.5.6" 2
  let some buffering := (match mode with | 0 => some Buffering.full | 1 => some .line | 2 => some .none | _ => none) | notZero "7.23.5.6" 3
  releaseArray number
  if !(← isNull buf) && 0 < size && buffering ≠ .none then
    let (storage, place) ← inMemory (Memory.locate buf size)
    inMemory (Memory.checkAccess (← types) buf storage place size .unsignedChar true)
    inMemory (Memory.writeBytes storage place (.replicate size .unspecified))
    modify fun state => { state with memory := { state.memory with storages := state.memory.storages.modify storage fun own => { own with buffers := (place, size) :: own.buffers } } }
    modifyStream number fun own => { own with array := some (storage, place, size) }
  modifyStream number fun own => { own with buffering, isFresh := false }
  return 0

/-- C23 7.23.5.5, 7.23.5.5p2, 7.23.5.5p3: with the value of BUFSIZ. -/
def setbuf (stream buf : Pointer) : Lib Unit := do
  let _ ← setvbuf stream buf (if ← isNull buf then 2 else 0) 8192

/-! ## Files by their names -/

/-- Whether a file with this name is there and open, where the implementation doesn't touch such a one (C23 7.23.4.1p2/3). -/
def isHeld (name : String) : Lib Bool := do
  let data ← data
  return !(← profile).library.removesOpen && (data.names[name]?).any fun file => data.streams.any fun own => own.isOpen && own.file = file

/-- C23 7.23.4.1. A stream that has it open goes on with it (C23 7.23.4.1p2/1, 7.23.4.1p2/2, 7.23.4.1p3). -/
def remove (filename : Pointer) : Lib Int := do
  let name := textOf (← stringAt filename)
  if ← isHeld name then fail "EBUSY"; return ← notZero "7.23.4.1" 3
  if (← data).names.contains name then
    modifyData fun data => { data with names := data.names.erase name }
    return 0
  fail "ENOENT"
  return ← notZero "7.23.4.1" 3

/-- C23 7.23.4.2. What had the new name has none any more (C23 7.23.4.2p2/1, 7.23.4.2p2/2, 7.23.4.2p3). -/
def rename (old new : Pointer) : Lib Int := do
  let (old, new) := (textOf (← stringAt old), textOf (← stringAt new))
  -- C23 7.23.4.2p2/3
  if !(← profile).library.replacesExisting && (← data).names.contains new then fail "EEXIST"; return ← notZero "7.23.4.2" 3
  if (← isHeld old) || (← isHeld new) then fail "EBUSY"; return ← notZero "7.23.4.2" 3
  match (← data).names[old]? with
  | some file => modifyData fun data => { data with names := (data.names.erase old).insert new file }; return 0
  | none => fail "ENOENT"; return ← notZero "7.23.4.2" 3

/-- A name that no file has, and that no call before has given (C23 7.23.4.4p2/1, 7.23.4.4p2/2, 7.23.4.4p3, K.3.5.2.2p3/1 to K.3.5.2.2p3/3, K.3.5.2.2p4). -/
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

/-- C23 7.23.4.4, 7.23.4.4p4/1, 7.23.4.4p5/1 to 7.23.4.4p5/3, K.3.5.2.2p6 -/
def tmpnam (s : Pointer) : Lib (Option Pointer) := do
  if ← isNull s then alone "tmpnam" "7.23.4.4" 4
  match ← freshName with
  | none => return none
  | some name =>
    if ← isNull s then
      -- C23 7.23.4.4p4: the same object each time.
      match (← data).own["tmpnam"]? with
      | some storage =>
        let own ← inMemory (Memory.start storage)
        writeString own (bytesOfText name)
        return some own
      | none => return some (← ownString "tmpnam" (bytesOfText name))
    writeString s (bytesOfText name)
    return some s

/-! ## Positions -/

/-- A stream is somewhere else from here on (C23 7.23.9.2p5, 7.23.7.10p2/3, 7.31.3.10p2/3). -/
def moveTo (number position : Nat) : Lib Nat := do
  let lost ← flush number
  modifyStream number fun own => { own with lost := none, position, start := position, pushed := [], isAtEnd := false, wrote := none, isFresh := false }
  return lost

/-- C23 7.23.9.2, 7.23.2p5/2, 7.23.2p5/3, 7.23.9.2p2/1, 7.23.9.2p3/1, 7.23.9.2p3/2, 7.23.9.2p5/1, 7.23.9.2p5/2, 7.23.9.2p6 -/
def fseek (stream : Pointer) (offset whence : Int) : Lib Int := do
  let number ← streamOf stream
  let own ← Library.stream number
  if isDevice own.file then fail "ESPIPE"; return ← notZero "7.23.9.2" 6
  -- C23 7.23.9.2p2/2
  if (← flush number) ≠ 0 then return ← notZero "7.23.9.2" 6
  if whence = 1 then checkPosition number
  let own ← Library.stream number
  let size := (← contents own.file).size
  -- A binary stream for wide characters is as bound as a text stream (C23 7.23.2p5/3).
  let isFree := own.isBinary && own.orientation ≠ .wide
  if own.isBinary && whence = 2 && !(← profile).library.knowsBinaryEnd then fail "EINVAL"; return ← notZero "7.23.9.2" 6
  let some start := (match whence with | 0 => some 0 | 1 => some (own.position - own.pushed.length) | 2 => some size | _ => none) | fail "EINVAL"; return ← notZero "7.23.9.2" 6
  -- C23 7.23.9.2p4: what `ftell` has said stands for a place.
  let position : Int ← if isFree || offset = 0 then pure ((start : Int) + offset)
    else match whence, (((← data).told[own.file]?).getD []).lookup offset with
      | 0, some position => pure (position : Int)
      | _, _ => undefined "7.23.9.2" 4
  if position < 0 then fail "EINVAL"; return ← notZero "7.23.9.2" 6
  let _ ← moveTo number position.toNat
  return 0

/-- The position of a stream, and ESPIPE in `errno` where it has none (C23 7.23.9.1p3/1, 7.23.9.3p4/1, 7.23.9.4p3/2). Behind `ungetc` nobody knows it for a text stream (C23 7.23.7.10p5/3), and for a binary one it is so much less (C23
7.23.7.10p5/4, 7.23.7.10p5/2, 7.31.3.10p5/2, 7.31.3.10p5/3). -/
def positionOf (number : Nat) : Lib (Option Nat) := do
  checkPosition number
  let own ← stream number
  if isDevice own.file then fail "ESPIPE"; return none
  let size := (← contents own.file).size
  if own.pushed.isEmpty then return some (if own.isAppending && !own.unwritten.isEmpty then size + own.unwritten.size else own.position)
  if own.isBinary && own.orientation ≠ .wide then
    if own.position < own.pushed.length then undefined "7.23.7.10" 5
    return some (own.position - own.pushed.length)
  return some (← ask "7.23.7.10" 5 (own.position + 1))

/-- A number that stands for a place in a file, and that says nothing else: nobody knows which one it is (C23 7.23.9.1p2/2, 7.23.9.4p2/3). Each one stands for one place only. -/
def tell (file position : Nat) (place : Place) : Lib Int := do
  let all := ((← data).told[file]?).getD []
  let first := (position + (← ask place.clause place.paragraph (2 ^ 31 - 1))) % (2 ^ 31 - 1)
  let isFree (n : Nat) : Bool := (all.lookup (n : Int)).all (· = position)
  let some number := (List.range (all.length + 1)).findSome? fun i => if isFree (first + i) then some (first + i) else none | unsupported place.clause place.paragraph
  modifyData fun data => { data with told := data.told.insert file ((number, position) :: all) }
  return number

/-- C23 7.23.9.4, 7.23.9.4p2/1, 7.23.9.4p2/2, 7.23.9.4p3/1 -/
def ftell (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  match ← positionOf number with
  | some position =>
    let own ← Library.stream number
    if own.isBinary then
      -- So many characters from the beginning, and a value that `fseek` takes where it takes no other one.
      modifyData fun data => { data with told := data.told.insert own.file (((position : Int), position) :: ((data.told[own.file]?).getD [])) }
      return position
    tell own.file position ⟨"7.23.9.4", 2⟩
  | none => return -1

/-- C23 7.23.9.5, 7.23.9.5p2/1 to 7.23.9.5p2/4, 7.23.9.5p3 -/
def rewind (stream : Pointer) : Lib Unit := do
  let number ← streamOf stream
  let own ← Library.stream number
  if !isDevice own.file then let _ ← moveTo number 0
  modifyStream number fun own => { own with hasError := false }

/-- C23 7.23.9.1. No encoding here has a state (C23 7.23.2p6/2, 7.23.2p6/3, 7.23.9.1p2/1). -/
def fgetpos (stream pos : Pointer) : Lib Int := do
  let number ← streamOf stream
  match ← positionOf number with
  | some position =>
    storeMember pos "__iso_position" "__iso_place" (.integer (← tell (← Library.stream number).file position ⟨"7.23.9.1", 2⟩))
    return 0
  | none => return ← notZero "7.23.9.1" 3

/-- C23 7.23.9.3, 7.23.9.3p3/1, 7.23.9.3p3/2 -/
def fsetpos (stream pos : Pointer) : Lib Int := do
  let number ← streamOf stream
  let .integer told ← loadMember pos "__iso_position" "__iso_place" | unsupported "7.23.9.3" 2
  let own ← Library.stream number
  if isDevice own.file then fail "ESPIPE"; return ← notZero "7.23.9.3" 4
  let some position := (((← data).told[own.file]?).getD []).lookup told | undefined "7.23.9.3" 2
  -- C23 7.23.9.3p2/2
  if (← moveTo number position) = 0 then return 0 else notZero "7.23.9.3" 4

/-! ## Errors -/

/-- C23 7.23.10.1, 7.23.10.1p2, 7.23.10.1p3 -/
def clearerr (stream : Pointer) : Lib Unit := do
  let number ← streamOf stream
  let _ ← Library.stream number
  modifyStream number fun own => { own with isAtEnd := false, hasError := false }

/-- C23 7.23.10.2, 7.23.10.2p2, 7.23.10.2p3 -/
def feof (stream : Pointer) : Lib Int := do
  let own ← Library.stream (← streamOf stream)
  if own.isAtEnd then notZero "7.23.10.2" 3 else return 0

/-- C23 7.23.10.3, 7.23.10.3p2, 7.23.10.3p3 -/
def ferror (stream : Pointer) : Lib Int := do
  let own ← Library.stream (← streamOf stream)
  if own.hasError then notZero "7.23.10.3" 3 else return 0

/-- The value of `errno` in this thread. -/
def errno : Lib Int := do
  match ← errnoAt with
  | some pointer =>
    let .integer n ← load pointer .int | unsupported "7.5" 2
    return n
  | none => return ((← data).errors[(← get).current]?).getD 0

/-! ## Wide characters -/

/-- The next wide character of a stream (C23 7.23.3p11/1, 7.23.3p11/2, 7.31.3.1p3, 7.23.3p9/1 to 7.23.3p9/3, 7.23.3p14/1, 7.23.3p14/2, 7.31.3.1p2, 7.31.3.10p2/2): none at the end, and none with an error where the bytes are no character. -/
def getWide (number : Nat) : Lib (Option Nat) := do
  let own ← readable number
  if own.isAtEnd then return none
  match own.pushed with
  | c :: rest =>
    modifyStream number fun own => { own with pushed := rest, wrote := some false }
    return some c
  | [] =>
    let locale ← encodingOfStream number
    let (bytes, isCut) ← toRead own.file
    match locale.decode (bytes.extract own.position (own.position + locale.longest)).toList with
    | .complete wide length =>
      modifyStream number fun own => { own with position := own.position + length, wrote := some false }
      return some wide
    | .incomplete =>
      -- C23 7.31.3.1p3/3
      if isCut then modifyStream number fun own => { own with hasError := true, position := bytes.size, wrote := some false }
      else if own.position = bytes.size then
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

/-- Wide characters are written to a stream as far as they have bytes (C23 7.23.3p12/1, 7.23.3p12/2, 7.31.3.3p3, 7.23.2p5/4, 7.31.3.3p2/1, 7.31.3.3p2/2): whether all have. -/
def putWide (number : Nat) (units : List Int) : Lib Bool := do
  let locale ← encodingOfStream number
  let rec go : List Int → List UInt8 → List UInt8 × Bool
    | [], found => (found, true)
    | unit :: rest, found =>
      match locale.encode (codeOf unit) with
      | some bytes => go rest (found ++ bytes)
      | none => (found, false)
  let (bytes, isWhole) := go units []
  let lost ← put number bytes
  if !isWhole then
    fail "EILSEQ"
    modifyStream number fun own => { own with hasError := true }
  return isWhole && lost = 0

/-- C23 7.31.3.1, 7.31.3.1p3/1, 7.31.3.1p3/2, 7.31.3.6p3 -/
def fgetwc (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .wide
  match ← getWide number with
  | some c => return c
  | none => wideEnd

/-- C23 7.31.3.7, 7.31.3.7p2, 7.31.3.7p3 -/
def getwchar : Lib Int := do fgetwc (← standard 0)

/-- C23 7.31.3.2, 7.31.3.2p2/1 to 7.31.3.2p2/3, 7.31.3.2p3/1, 7.31.3.2p3/2 -/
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
  match ← unbroken number (go (n.toNat - 1) []) with
  -- C23 7.31.3.2p3/3
  | none => writeArray s (List.replicate (min (n.toNat * (← types).size (← wideType)) (← room s)) .indeterminate); return none
  | some found =>
    if found.isEmpty && n ≠ 1 then return none
    writeWide s (found ++ [0])
    return some s

/-- C23 7.31.3.3, 7.31.3.3p3/1, 7.31.3.3p3/2, 7.31.3.8p3 -/
def fputwc (c : Int) (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .wide
  if ← putWide number [c] then return codeOf c else wideEnd

/-- C23 7.31.3.9, 7.31.3.9p2, 7.31.3.9p3 -/
def putwchar (c : Int) : Lib Int := do fputwc c (← standard 1)

/-- C23 7.31.3.4, 7.31.3.4p2/1, 7.31.3.4p2/2, 7.31.3.4p3 -/
def fputws (s stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .wide
  if ← putWide number (← wideStringAt s) then notNegative "7.31.3.4" 3 else return -1

/-- C23 7.31.3.5, 7.31.3.5p2/1 to 7.31.3.5p2/4, 7.31.3.5p3 -/
def fwide (stream : Pointer) (mode : Int) : Lib Int := do
  let number ← streamOf stream
  let own ← Library.stream number
  if own.orientation = .unset && mode ≠ 0 then orient number (if 0 < mode then .wide else .byte)
  match (← Library.stream number).orientation with
  | .wide => positive "7.31.3.5" 3
  | .byte => negative "7.31.3.5" 3
  | .unset => return 0

/-- C23 7.31.3.10, 7.31.3.10p2/1, 7.31.3.10p2/4, 7.31.3.10p3/1, 7.31.3.10p4, 7.31.3.10p5/1, 7.31.3.10p6 -/
def ungetwc (c : Int) (stream : Pointer) : Lib Int := do
  let number ← streamOf stream
  orient number .wide
  if c = (← wideEnd) then return ← wideEnd
  let own ← readable number
  -- C23 7.31.3.10p3/2
  if !own.pushed.isEmpty then
    if (← ask "7.31.3.10" 3 2) = 1 then return ← wideEnd
  modifyStream number fun own => { own with pushed := codeOf c :: own.pushed, isAtEnd := false, wrote := some false }
  return c

/-- The other functions of <stdio.h>, and those of <wchar.h> for streams, by their names (C23 7.23, 7.31.3). -/
def streamEntries : List Entry :=
  [entry "fputc" fputc, entry "putc" fputc, entry "fputs" fputs, entry "putchar" putchar, entry "puts" puts, entry "fwrite" fwrite, entry "fgetc" fgetc, entry "getc" fgetc, entry "getchar" getchar, entry "fgets" fgets,
    entry "ungetc" ungetc, entry "fread" fread, entry "fopen" fopen, entry "fclose" fclose, entry "freopen" freopen, entry "tmpfile" tmpfile, entry "fflush" fflush, entry "setvbuf" setvbuf, entry "setbuf" setbuf,
    entry "remove" remove, entry "rename" rename, entry "tmpnam" tmpnam, entry "fseek" fseek, entry "ftell" ftell, entry "rewind" rewind, entry "fgetpos" fgetpos, entry "fsetpos" fsetpos, entry "clearerr" clearerr,
    entry "feof" feof, entry "ferror" ferror, entry "fgetwc" fgetwc, entry "getwc" fgetwc, entry "getwchar" getwchar, entry "fgetws" fgetws, entry "fputwc" fputwc, entry "putwc" fputwc, entry "putwchar" putwchar,
    entry "fputws" fputws, entry "fwide" fwide, entry "ungetwc" ungetwc]

end IsoC.Library
