import IsoC.Library.Numbers
import IsoC.Library.Streams
import IsoC.Library.Strings

/-!
# <stdlib.h> and <inttypes.h>

C23 7.24 and 7.8, as far as it isn't about the end of a program (`Library.Control`) or about multibyte characters: numbers from texts, for characters and for wide ones (C23 7.31.4.2), pseudo-random numbers, storage, the environment, sorting and searching,
and arithmetic with integers.
-/

namespace IsoC.Library

open Floating (Number)

/-! ## Numbers from texts -/

/-- A string as the codes of its characters, and the type of these (C23 7.24.2). -/
def codesAt (isWide : Bool) (nptr : Pointer) : Lib (List Nat × Ty) := do
  if isWide then return ((← wideStringAt nptr).map codeOf, ← wideType) else return ((← stringAt nptr).map (·.toNat), .char)

/-- How many white-space characters stand in front of a number, and the rest: those of the locale (C23 7.24.2.8p2/2, 7.24.2.6p2/2, 7.1.1p5/3, 7.1.1p5/4, 7.31.4.2.2p2/2, 7.31.4.2.3p2/2, 7.31.4.2.4p2/2). -/
def behindSpaces (isWide : Bool) (text : List Nat) : Lib (Nat × List Nat) := do
  let locale ← localeOf .ctype
  let count := (text.takeWhile fun c => (isWide || c < 128) && locale.isOf "space" c).length
  return (count, text.drop count)

/-- Where the rest of a string begins is stored, if there is somewhere to (C23 7.24.2.8p5/4, 7.24.2.8p7/1, 7.24.2.6p5/3, 7.24.2.6p8, 7.24.2.7p7/3, 7.24.2.7p9, 7.31.4.2.2p7, 7.31.4.2.2p10, 7.31.4.2.3p7/3, 7.31.4.2.3p9, 7.31.4.2.4p5/4,
7.31.4.2.4p7). -/
def storeEnd (endptr nptr : Pointer) (type : Ty) (length : Nat) : Lib Unit := do
  if !(← isNull endptr) then
    store endptr (.pointer type) (.pointer (← inMemory (Memory.move nptr (length * (← types).size type))))

/-- C23 7.24.2.8, 7.8.3.3, 7.8.3.4 and 7.31.4.2.4, 7.8.3.3p2, 7.8.3.3p3/1 to 7.8.3.3p3/3, 7.8.3.4p2, 7.8.3.4p3/1 to 7.8.3.4p3/3, 7.24.2.8p2/1, 7.24.2.8p2/3, 7.24.2.8p8/1 to 7.24.2.8p8/3, 7.31.4.2.4p2/1, 7.31.4.2.4p2/3, 7.31.4.2.4p5/3,
7.31.4.2.4p8/1 to 7.31.4.2.4p8/3 -/
def strto (isWide : Bool) (type : IntegerType) (nptr endptr : Pointer) (base : Int) : Lib Int := do
  -- C23 7.24.2.8p3, which gives a meaning to no other base.
  if base ≠ 0 && (base < 2 || 36 < base) then undefined (if isWide then "7.31.4.2.4" else "7.24.2.8") 3
  let (text, unit) ← codesAt isWide nptr
  let (spaces, text) ← behindSpaces isWide text
  let integers := (← profile).integers
  -- C23 7.24.2.8p6/1, 7.31.4.2.4p6/1
  let spelled := ((← localeOf .ctype).spelled base.toNat text).map fun (length, n) => (n < 0, n.natAbs, length)
  match spelled <|> integerIn base.toNat text with
  | none => storeEnd endptr nptr unit 0; return 0
  | some (isNegative, n, length) =>
    storeEnd endptr nptr unit (spaces + length)
    if integers.isSigned type then
      let value : Int := if isNegative then -n else n
      if integers.represents type value then return value
      fail "ERANGE"
      return if isNegative then integers.least type else integers.greatestOf type
    else
      -- C23 7.24.2.8p5/3
      if integers.represents type n then return if isNegative then -(n : Int) % 2 ^ integers.width type else n
      fail "ERANGE"
      return integers.greatestOf type

/-- C23 7.24.2.3: a value that the type doesn't have is undefined (C23 7.24.2.1p1/2, 7.24.2.1p1/1, 7.24.2.3p2/1 to 7.24.2.3p2/3, 7.24.2.3p3). -/
def atoi (type : IntegerType) (nptr : Pointer) : Lib Int := do
  let (_, text) ← behindSpaces false (← codesAt false nptr).1
  match integerIn 10 text with
  | none => return 0
  | some (isNegative, n, _) =>
    let value : Int := if isNegative then -n else n
    if !(← profile).integers.represents type value then undefined "7.24.2.1" 1
    return value

/-- The number that a string begins with, in a format (C23 7.24.2.6p10/1, 7.24.2.6p10/2, 7.24.2.6p11/1, 7.24.2.7p10/1, 7.24.2.7p10/3 to 7.24.2.7p10/5, 7.31.4.2.2p12/1, 7.31.4.2.2p12/2, 7.31.4.2.2p13/1, 7.31.4.2.2p13/2, 7.31.4.2.2p14,
7.31.4.2.2p15, 7.31.4.2.3p10/1 to 7.31.4.2.3p10/6, F.5p5/1, F.5p5/2, 7.31.4.2.2p5). -/
def realAt (isWide : Bool) (format : Floating.Format) (nptr endptr : Pointer) : Lib Number := do
  let (text, unit) ← codesAt isWide nptr
  let (spaces, text) ← behindSpaces isWide text
  let profile ← profile
  match floatingIn text (← pointOf isWide) with
  | none =>
    storeEnd endptr nptr unit 0
    -- C23 7.24.2.6p11/2, 7.24.2.7p10/2
    return .zero format
  | some (isNegative, resembled, length) =>
    storeEnd endptr nptr unit (spaces + length)
    let mode ← modeFor (format.base = 10)
    -- Whether a sequence with a minus sign is the negative of what is read without it nobody knows (C23 7.24.2.6p4/2, 7.31.4.2.2p5/2), but with Annex F it is not (C23 F.5p5).
    let place : Place := if isWide then ⟨"7.31.4.2.2", 5⟩ else ⟨"7.24.2.6", 4⟩
    let isMirrored ← if isNegative && !profile.floating.isIec60559 && (mode.direction = .upward || mode.direction = .downward) then ask place.clause place.paragraph 2 else pure 0
    let (x, flags) := if isMirrored = 1 then (let (x, flags) := numberOf format mode false resembled; (x.negate, flags)) else numberOf format mode isNegative resembled
    let (x, flags) ← (near format profile.floating.conversionAccuracy (x, flags) : Open _)
    -- C23 7.24.2.6p12, 7.24.2.6p13, 7.24.2.7p10
    let library := profile.library
    if library.mathSetsErrno && (flags.overflow || (flags.underflow && library.textUnderflowSetsErrno)) then fail "ERANGE"
    if library.mathRaises then raise { flags with underflow := flags.underflow && library.textUnderflowRaises }
    return x

/-- C23 7.24.2.6, 7.24.2.7, 7.31.4.2.2 and 7.31.4.2.3, 7.24.2.6p2/1, 7.24.2.6p2/3, 7.24.2.7p2/1 to 7.24.2.7p2/3, 7.31.4.2.2p2/1, 7.31.4.2.2p2/3, 7.31.4.2.3p2/1, 7.31.4.2.3p2/3, 7.31.4.2.1p1, H.12.3p1, H.12.3p2/1, H.12.3p2/3, H.12.3p2/5,
H.12.3p2/7, H.12.3p3 -/
def strtod (isWide : Bool) (type : FloatingType) (nptr endptr : Pointer) : Lib Number := do realAt isWide ((← profile).format type) nptr endptr

/-- C23 7.24.2.2, 7.24.2.2p2/1 to 7.24.2.2p2/3, 7.24.2.2p3 -/
def atof (nptr : Pointer) : Lib Number := do
  let (_, text) ← behindSpaces false (← codesAt false nptr).1
  let format := (← profile).floating.double
  match floatingIn text (← pointOf false) with
  | none => return .zero format
  | some (isNegative, resembled, _) =>
    let (x, flags) := numberOf format (← modeFor false) isNegative resembled
    if flags.overflow then undefined "7.24.2.1" 1
    -- Equivalent to `strtod` but for errors (C23 7.24.2.2p2/2), so that it says as that does whether the number was rounded.
    if (← profile).library.mathRaises then raise flags
    return x

/-! ## Pseudo-random numbers -/

/-- C23 7.24.3.1: the next number of a sequence that the seed decides. Which sequence that is, is up to the implementation (C23 7.24.3.1p2, 7.24.3.1p3/1, 7.24.3.1p5). -/
def rand : Lib Int := do
  alone "rand" "7.24.3.1" 3
  let next := ((← data).random * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  modifyData fun data => { data with random := next }
  return (next / 2 ^ 33) % ((← profile).library.greatestRandom + 1)

/-- C23 7.24.3.2, 7.24.3.2p2/1, 7.24.3.2p2/2, 7.24.3.2p3/1, 7.24.3.2p4 -/
def srand (seed : Nat) : Lib Unit := do
  alone "rand" "7.24.3.2" 3
  modifyData fun data => { data with random := seed }

/-! ## Storage -/

/-- The greatest fundamental alignment (C23 6.2.8p2). -/
def fundamental : Lib Nat := return (← profile).storage.greatestAlignment

/-- New storage, or none, which sets `errno` here (C23 7.5p3/2, 7.24.4.1p2/1). -/
def newStorage (size alignment : Nat) (bytes : List Byte) : Lib (Option Pointer) := do
  let own ← Strings.allocate size alignment bytes
  if own.isNone && size ≠ 0 then fail "ENOMEM"
  return own

/-- C23 7.24.4.7, 7.24.4.7p2, 7.24.4.7p3 -/
def malloc (size : Nat) : Lib (Option Pointer) := do
  if (← profile).library.mostStorage < size then fail "ENOMEM"; return none
  newStorage size (← fundamental) (List.replicate size .indeterminate)

/-- C23 7.24.4.3, 7.24.4.3p2/1, 7.24.4.3p2/2, 7.24.4.3p3 -/
def calloc (nmemb size : Nat) : Lib (Option Pointer) := do
  if (← profile).library.mostStorage < nmemb * size then fail "ENOMEM"; return none
  newStorage (nmemb * size) (← fundamental) (List.replicate (nmemb * size) (.value 0))

/-- C23 7.24.4.2. An alignment is a power of two (C23 6.2.8p4/2, 7.24.4.2p2/1, 7.24.4.2p2/2, 7.24.4.2p3). -/
def aligned_alloc (alignment size : Nat) : Lib (Option Pointer) := do
  if alignment = 0 || 2 ^ Nat.log2 alignment ≠ alignment || (← profile).storage.greatestExtended < alignment then fail "EINVAL"; return none
  if (← profile).library.mostStorage < size then fail "ENOMEM"; return none
  let own ← newStorage size (max alignment (← fundamental)) (List.replicate size .indeterminate)
  if let some { origin := .storage number, .. } := own then
    modify fun state => { state with memory := { state.memory with storages := state.memory.storages.modify number fun own => { own with asked := some alignment } } }
  return own

/-- The storage instance that a pointer was returned for and that hasn't been given back (C23 7.24.4.4p2/3, L.2p2/12). -/
def allocated (ptr : Pointer) (clause : String) (paragraph : Nat) : Lib (Nat × Storage) := do
  let .storage number := ptr.origin | critical clause paragraph
  let some own := (← get).memory.storages[number]? | critical clause paragraph
  if !own.isFreeable || own.address ≠ ptr.address then critical clause paragraph
  return (number, own)

/-- C23 7.24.4.4, 7.24.4.4p2/1, 7.24.4.4p2/2, 7.24.4.4p3 -/
def free (ptr : Pointer) : Lib Unit := do
  if ← isNull ptr then return
  let (number, _) ← allocated ptr "7.24.4.4" 2
  inMemory (Memory.giveBack number)

/-- C23 7.24.4.5, 7.24.4.5p2/1 to 7.24.4.5p2/3, 7.24.4.5p6 -/
def free_sized (ptr : Pointer) (size : Nat) : Lib Unit := do
  if ← isNull ptr then return
  let (number, own) ← allocated ptr "7.24.4.5" 2
  if own.bytes.size ≠ size || own.asked.isSome then critical "7.24.4.5" 2
  inMemory (Memory.giveBack number)

/-- C23 7.24.4.6, 7.24.4.6p2/2, 7.24.4.6p2/3, 7.24.4.6p6 -/
def free_aligned_sized (ptr : Pointer) (alignment size : Nat) : Lib Unit := do
  if ← isNull ptr then return
  let (number, own) ← allocated ptr "7.24.4.6" 2
  if own.bytes.size ≠ size || own.asked ≠ some alignment then critical "7.24.4.6" 2
  inMemory (Memory.giveBack number)

/-- C23 7.24.4.8, 7.24.4.8p2/1 to 7.24.4.8p2/3, 7.24.4.8p3/1 to 7.24.4.8p3/3, 7.24.4.8p4 -/
def realloc (ptr : Pointer) (size : Nat) : Lib (Option Pointer) := do
  if ← isNull ptr then return ← malloc size
  let (number, own) ← allocated ptr "7.24.4.8" 3
  if size = 0 then critical "7.24.4.8" 3
  if (← profile).library.mostStorage < size then fail "ENOMEM"; return none
  let kept := min size own.bytes.size
  let some new ← newStorage size (← fundamental) ((own.bytes.extract 0 kept).toList ++ List.replicate (size - kept) .unspecified) | return none
  Strings.copyTypes new ptr kept
  inMemory (Memory.giveBack number)
  return some new

/-- C23 7.24.10.1, 7.24.10.1p2/1 to 7.24.10.1p2/4, 7.24.10.1p3/1, 7.24.10.1p3/2 -/
def memalignment (p : Pointer) : Lib Nat := do
  if ← isNull p then return 0
  let rec go : Nat → Nat → Nat
    | 0, power => power
    | fuel + 1, power => if p.address % (2 * power) = 0 then go fuel (2 * power) else power
  return go 64 1

/-! ## The environment -/

/-- C23 7.24.5.6. Nothing of a program may change the string (C23 7.24.5.6p4/2). A call for another name can write its string over the one before, or leave that as it is (C23 7.24.5.6p4/2, 7.24.5.6p2/1, 7.24.5.6p4/1, 7.24.5.6p4/3). -/
def getenv (name : Pointer) : Lib (Option Pointer) := do
  let name := textOf (← stringAt name)
  let data ← data
  match data.environment.lookup name with
  | none => return none
  | some value =>
    let room := data.environment.foldl (fun most (_, value) => max most (bytesOfText value).length) 0 + 1
    let text := bytesOfText value
    let bytes : List Byte := (text ++ List.replicate (room - text.length) 0).map .value
    let isOver ← match data.own["getenv"]? with
      | some storage => if data.own["getenv " ++ name]? = some storage then pure false else (· = 1) <$> ask "7.24.5.6" 4 2
      | none => pure false
    let storage ← match isOver, data.own["getenv"]?, data.own["getenv " ++ name]? with
      | true, some storage, _ | false, _, some storage =>
        inMemory (Memory.writeBytes storage 0 bytes)
        pure storage
      | _, _, _ => inMemory (Memory.allocate (← types) bytes.toArray 1 { address := 0, bytes := #[], duration := .static, declared := some (.array .char (.known room)) })
    let own ← inMemory (Memory.start storage)
    modifyData fun data => { data with own := (data.own.insert "getenv" storage).insert ("getenv " ++ name) storage }
    makeReadOnly own "7.24.5.6" 4
    return some own

/-- C23 7.24.5.8. What a command does is no matter of a program in C: the profile says what comes of it (C23 7.24.5.8p2/2, 7.24.5.8p3/2, 7.24.5.8p2/1). -/
def system (string : Pointer) : Lib Int := do
  let run := (← profile).library.runs
  if ← isNull string then if run.isSome then return ← notZero "7.24.5.8" 3 else return 0
  let text ← stringAt string
  match run with
  | some run =>
    match run (textOf text) with
    | some status => return status
    | none => undefined "7.24.5.8" 2
  | none => return -1

/-! ## Sorting and searching -/

/-- What the array of these elements has, and how often that was written. All bytes of its storage instance are kept here, which copies nothing (C23 7.24.6.1p3). -/
def contentOf (base : Pointer) : Lib (Nat × Array Byte) := do
  match base.origin with
  | .storage number => return (((← get).memory.storages[number]?).map fun own => (own.version, own.bytes)).getD (0, #[])
  | _ => return (0, #[])

/-- C23 7.24.6.1p3/1: the function must not change the array. What stands beside that is its own matter, and so is a store of the same value. -/
def checkContent (base : Pointer) (size : Nat) (before : Nat × Array Byte) (place : Place := ⟨"7.24.6.1", 3⟩) : Lib Unit := do
  let .storage number := base.origin | return
  let some own := (← get).memory.storages[number]? | undefined place.clause place.paragraph
  if own.version = before.1 then return
  let start := base.address - own.address
  if own.bytes.extract start (start + size) ≠ before.2.extract start (start + size) then undefined place.clause place.paragraph

/-- The pointer to the element with a number. -/
def elementAt (base : Pointer) (size number : Nat) : Lib Pointer := do inMemory (Memory.move base (number * size))

/-- A function that compares is called for two elements (C23 7.24.6.1p2/1, 7.24.6.1p5, K.3.6.4.1p2/1, K.3.6.4.1p2/2, K.3.6.4.1p5, K.3.6.4.2p5/1, K.3.6.4.2p5/2, K.3.6.4.2p5/5, K.3.6.4.2p5/6, K.3.6.4.3p5/2, K.3.6.4.3p5/5). -/
def compareElements (compare : Value) (type : Ty) (context : Option Value) (a b : Pointer) (task : Task) : Outcome OfLibrary :=
  .calls compare type ([.pointer a, .pointer b] ++ context.toList) task

/-- The element with the number `next` goes in front of that with the number `place` (C23 K.3.6.4.1p3/2). -/
def insert (own : Sorting) (place : Nat) : Lib Unit := do
  if place < own.next then
    let from_ ← elementAt own.base own.size place
    let bytes ← readArray from_ ((own.next - place + 1) * own.size)
    let front := bytes.take ((own.next - place) * own.size)
    writeArray from_ (bytes.drop front.length ++ front)

/-- The next step of the sorting: each element is looked up among those in front of it (C23 7.24.6.1p1/2, 7.24.6.1p3/2, K.3.6.4.3p5/1). -/
def sortOn (own : Sorting) : (fuel : Nat) → Lib (Outcome OfLibrary)
  | 0 => unsupported "7.24.6.3" 3
  | fuel + 1 => do
    if own.count ≤ own.next then return .returned own.result
    if own.low < own.high then
      let middle := (own.low + own.high) / 2
      let content ← contentOf own.base
      return compareElements own.compare own.type own.context (← elementAt own.base own.size own.next) (← elementAt own.base own.size middle) (.sorting { own with middle, content })
    insert own own.low
    sortOn { own with next := own.next + 1, low := 0, high := own.next + 1, equal := none } fuel

/-- What the function says about the element that is put in and another one (C23 7.24.6.3p3/2). Of two that are equal nobody knows which one comes first (C23 7.24.6.3p4, 7.24.6.1p4/1, 7.24.6.3p3/1, K.3.6.4.1p4/1, K.3.6.4.3p5/3,
K.3.6.4.3p6). -/
def sortWith (own : Sorting) (result : Int) : Lib (Outcome OfLibrary) := do
  checkContent own.base (own.count * own.size) own.content
  -- C23 7.24.6.1p4/2: no order has an element between two that are equal and differ from it.
  if let some equal := own.equal then
    if (own.middle < equal && result < 0) || (equal < own.middle && 0 < result) then undefined "7.24.6.1" 4
  let answer ← if result = 0 then ask "7.24.6.3" 4 2 else pure 1
  let isBehind := 0 < result || answer = 0
  let equal := if result = 0 then some own.middle else own.equal
  sortOn (if isBehind then { own with low := own.middle + 1, equal } else { own with high := own.middle, equal }) (own.count + 2)

/-- The type of a function at a pointer to it (C23 7.24.6.1p2). -/
def functionType (own : Value × Ty) : Ty := (own.2.referenced).getD .void

/-- C23 7.24.6.3, 7.24.6.3p2/1, 7.24.6.3p2/2, 7.24.6.3p5 -/
def qsort (base : Pointer) (nmemb size : Nat) (rest : Rest) : Lib (Outcome OfLibrary) := do
  let (compare, type) :: more := rest.arguments | unsupported "7.24.6.3" 1
  -- C23 7.24.6.1p1/3
  let _ ← readArray base (nmemb * size)
  if size = 0 || nmemb < 2 then return .returned .nothing
  sortOn { base, size, count := nmemb, compare, type := functionType (compare, type), context := (more.head?).map (·.1), next := 1, low := 0, high := 1 } (nmemb + 2)

/-- The next step of the search (C23 7.24.6.1p2/2, 7.24.6.2p2/1, 7.24.6.2p2/2, 7.24.6.2p3/1, 7.24.6.2p4/1). -/
def searchOn (own : Searching) : Lib (Outcome OfLibrary) := do
  if own.low < own.high then
    let middle := (own.low + own.high) / 2
    let (content, keyContent) := (← contentOf own.base, ← contentOf own.key)
    return compareElements own.compare own.type own.context own.key (← elementAt own.base own.size middle) (.searching { own with middle, content, keyContent })
  match own.found with
  | some number => return .returned (.pointer (← elementAt own.base own.size number))
  | none => return .returned (nullPointer (← profile))

/-- C23 7.24.6.2p3/2. Which one of several that match is found, nobody knows (C23 7.24.6.2p4/2, K.3.6.4.1p4/2, K.3.6.4.2p5/3, K.3.6.4.2p5/4, K.3.6.4.2p6/2). -/
def searchWith (own : Searching) (result : Int) : Lib (Outcome OfLibrary) := do
  checkContent own.base (own.count * own.size) own.content
  if own.context.isSome then checkContent own.key own.size own.keyContent ⟨"K.3.6.4.1", 3⟩
  -- C23 7.24.6.2p3/3
  if let some found := own.found then
    if (own.middle < found && result < 0) || (found < own.middle && 0 < result) then undefined "7.24.6.2" 3
  if result = 0 then
    match ← ask "7.24.6.2" 4 3 with
    | 0 => return .returned (.pointer (← elementAt own.base own.size own.middle))
    | 1 => searchOn { own with high := own.middle, found := some own.middle }
    | _ => searchOn { own with low := own.middle + 1, found := some own.middle }
  else if result < 0 then searchOn { own with high := own.middle }
  else searchOn { own with low := own.middle + 1 }

/-- C23 7.24.6.2 -/
def bsearch (key base : Pointer) (nmemb size : Nat) (rest : Rest) : Lib (Outcome OfLibrary) := do
  let (compare, type) :: more := rest.arguments | unsupported "7.24.6.2" 1
  let _ ← readArray base (nmemb * size)
  if ← isNull key then critical "7.1.4" 1
  searchOn { key, base, size, compare, type := functionType (compare, type), context := (more.head?).map (·.1), low := 0, high := nmemb, count := nmemb }

/-! ## Arithmetic -/

/-- C23 7.24.7.1, 7.8.3.1, 7.8.3.1p2, 7.8.3.1p3, 7.24.7.1p2, 7.24.7.1p3 -/
def abs (type : IntegerType) (clause : String) (j : Int) : Lib Int := do
  let n : Int := j.natAbs
  if !(← profile).integers.represents type n then undefined clause 2
  return n

/-- C23 7.24.7.2, 7.8.3.2, 7.8.3.2p2, 7.8.3.2p3/1 to 7.8.3.2p3/3, 7.24.7.2p2, 7.24.7.2p3/1 to 7.24.7.2p3/3: a structure with both parts. -/
def div (type : IntegerType) (tag clause : String) (numer denom : Int) : Lib Value := do
  if denom = 0 then critical clause 3
  let quotient := numer.tdiv denom
  if !(← profile).integers.represents type quotient then undefined clause 3
  structureOf tag [("quot", .integer quotient), ("rem", .integer (numer.tmod denom))]

/-- The functions of <stdlib.h> that aren't somewhere else, by their names (C23 7.24). -/
def utilityEntries : List Entry :=
  let integer (name : String) (isWide : Bool) (type : Profile → IntegerType) : Entry :=
    (name, fun arguments => do Callable.call (strto isWide (type (← profile))) arguments)
  [entry "atoi" (atoi .int), entry "atol" (atoi .long), entry "atoll" (atoi .longLong), entry "atof" atof, integer "strtol" false fun _ => .long, integer "strtoll" false fun _ => .longLong,
    integer "strtoul" false fun _ => .unsignedLong, integer "strtoull" false fun _ => .unsignedLongLong, integer "strtoimax" false (·.integers.greatest), integer "strtoumax" false (·.integers.greatest.toUnsigned),
    integer "wcstol" true fun _ => .long, integer "wcstoll" true fun _ => .longLong, integer "wcstoul" true fun _ => .unsignedLong, integer "wcstoull" true fun _ => .unsignedLongLong,
    integer "wcstoimax" true (·.integers.greatest), integer "wcstoumax" true (·.integers.greatest.toUnsigned), entry "strtod" (strtod false .double), entry "strtof" (strtod false .float),
    entry "strtold" (strtod false .longDouble), entry "wcstod" (strtod true .double),
    entry "wcstof" (strtod true .float), entry "wcstold" (strtod true .longDouble),
    entry "rand" rand, entry "srand" srand, entry "malloc" malloc, entry "calloc" calloc, entry "aligned_alloc" aligned_alloc, entry "free" free, entry "free_sized" free_sized, entry "free_aligned_sized" free_aligned_sized,
    entry "realloc" realloc, entry "memalignment" memalignment, entry "getenv" getenv, entry "system" system, entry "qsort" qsort, entry "bsearch" bsearch, entry "abs" (abs .int "7.24.7.1"), entry "labs" (abs .long "7.24.7.1"),
    entry "llabs" (abs .longLong "7.24.7.1"), entry "div" (div .int "__iso_div" "7.24.7.2"), entry "ldiv" (div .long "__iso_ldiv" "7.24.7.2"), entry "lldiv" (div .longLong "__iso_lldiv" "7.24.7.2"),
    ("imaxabs", fun arguments => do Callable.call (abs (← profile).integers.greatest "7.8.3.1") arguments), ("imaxdiv", fun arguments => do Callable.call (div (← profile).integers.greatest "__iso_imaxdiv" "7.8.3.2") arguments)]

end IsoC.Library
