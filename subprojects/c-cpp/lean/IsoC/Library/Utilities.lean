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

/-- A string as the codes of its characters, and the type of these. -/
def codesAt (isWide : Bool) (nptr : Pointer) : Lib (List Nat × Ty) := do
  if isWide then return ((← wideStringAt nptr).map codeOf, ← wideType) else return ((← stringAt nptr).map (·.toNat), .char)

/-- Where the rest of a string begins is stored, if there is somewhere to (C23 7.24.2.8p5/4, 7.24.2.8p7/1). -/
def storeEnd (endptr nptr : Pointer) (type : Ty) (length : Nat) : Lib Unit := do
  if !(← isNull endptr) then
    store endptr (.pointer type) (.pointer (← inMemory (Memory.move nptr (length * (← types).size type))))

/-- C23 7.24.2.8, 7.8.3.3, 7.8.3.4 and 7.31.4.2.4 -/
def strto (isWide : Bool) (type : IntegerType) (nptr endptr : Pointer) (base : Int) : Lib Int := do
  -- C23 7.24.2.8p3, which gives a meaning to no other base.
  if base ≠ 0 && (base < 2 || 36 < base) then undefined (if isWide then "7.31.4.2.4" else "7.24.2.8") 3
  let (text, unit) ← codesAt isWide nptr
  let integers := (← profile).integers
  match integerIn base.toNat text with
  | none => storeEnd endptr nptr unit 0; return 0
  | some (isNegative, n, length) =>
    storeEnd endptr nptr unit length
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

/-- C23 7.24.2.3: a value that the type doesn't have is undefined (C23 7.24.2.1p1/2). -/
def atoi (type : IntegerType) (nptr : Pointer) : Lib Int := do
  let (text, _) ← codesAt false nptr
  match integerIn 10 text with
  | none => return 0
  | some (isNegative, n, _) =>
    let value : Int := if isNegative then -n else n
    if !(← profile).integers.represents type value then undefined "7.24.2.1" 1
    return value

/-- The number that a string begins with, in a format. -/
def realAt (isWide : Bool) (format : Floating.Format) (nptr endptr : Pointer) : Lib Number := do
  let (text, unit) ← codesAt isWide nptr
  let profile ← profile
  match floatingIn text with
  | none =>
    storeEnd endptr nptr unit 0
    -- C23 7.24.2.6p11/2, 7.24.2.7p10/2
    return .zero format
  | some (isNegative, resembled, length) =>
    storeEnd endptr nptr unit length
    let (x, flags) := numberOf format (← modeFor (format.base = 10)) isNegative resembled
    -- C23 7.24.2.6p12, 7.24.2.6p13, 7.24.2.7p10
    if profile.library.mathSetsErrno && (flags.overflow || flags.underflow) then fail "ERANGE"
    if profile.library.mathRaises then raise flags
    return x

/-- C23 7.24.2.6, 7.24.2.7, 7.31.4.2.2 and 7.31.4.2.3 -/
def strtod (isWide : Bool) (type : FloatingType) (nptr endptr : Pointer) : Lib Number := do realAt isWide ((← profile).format type) nptr endptr

/-- C23 7.24.2.2 -/
def atof (nptr : Pointer) : Lib Number := do
  let (text, _) ← codesAt false nptr
  let format := (← profile).floating.double
  match floatingIn text with
  | none => return .zero format
  | some (isNegative, resembled, _) =>
    let (x, flags) := numberOf format (← modeFor false) isNegative resembled
    if flags.overflow then undefined "7.24.2.1" 1
    return x

/-! ## Pseudo-random numbers -/

/-- C23 7.24.3.1: the next number of a sequence that the seed decides. Which sequence that is, is up to the implementation. -/
def rand : Lib Int := do
  alone "rand" "7.24.3.1" 3
  let next := ((← data).random * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  modifyData fun data => { data with random := next }
  return (next / 2 ^ 33) % ((← profile).library.greatestRandom + 1)

/-- C23 7.24.3.2 -/
def srand (seed : Nat) : Lib Unit := do
  alone "rand" "7.24.3.2" 3
  modifyData fun data => { data with random := seed }

/-! ## Storage -/

def fundamental : Lib Nat := return (← profile).storage.greatestAlignment

/-- New storage, or none, which sets `errno` here (C23 7.5p3/2). -/
def newStorage (size alignment : Nat) (bytes : List Byte) : Lib (Option Pointer) := do
  let own ← Strings.allocate size alignment bytes
  if own.isNone && size ≠ 0 then fail "ENOMEM"
  return own

/-- C23 7.24.4.7 -/
def malloc (size : Nat) : Lib (Option Pointer) := do
  if (← profile).library.mostStorage < size then fail "ENOMEM"; return none
  newStorage size (← fundamental) (List.replicate size .indeterminate)

/-- C23 7.24.4.3 -/
def calloc (nmemb size : Nat) : Lib (Option Pointer) := do
  if (← profile).library.mostStorage < nmemb * size then fail "ENOMEM"; return none
  newStorage (nmemb * size) (← fundamental) (List.replicate (nmemb * size) (.value 0))

/-- C23 7.24.4.2. An alignment is a power of two (C23 6.2.8p4/2). -/
def aligned_alloc (alignment size : Nat) : Lib (Option Pointer) := do
  if alignment = 0 || 2 ^ Nat.log2 alignment ≠ alignment || (← profile).storage.greatestExtended < alignment then fail "EINVAL"; return none
  if (← profile).library.mostStorage < size then fail "ENOMEM"; return none
  let own ← newStorage size (max alignment (← fundamental)) (List.replicate size .indeterminate)
  if let some { origin := .storage number, .. } := own then
    modify fun state => { state with memory := { state.memory with storages := state.memory.storages.modify number fun own => { own with asked := some alignment } } }
  return own

/-- The storage instance that a pointer was returned for and that hasn't been given back (C23 7.24.4.4p2/3). -/
def allocated (ptr : Pointer) (clause : String) (paragraph : Nat) : Lib (Nat × Storage) := do
  let .storage number := ptr.origin | undefined clause paragraph
  let some own := (← get).memory.storages[number]? | undefined clause paragraph
  if !own.isFreeable || own.address ≠ ptr.address then undefined clause paragraph
  return (number, own)

/-- C23 7.24.4.4 -/
def free (ptr : Pointer) : Lib Unit := do
  if ← isNull ptr then return
  let (number, _) ← allocated ptr "7.24.4.4" 2
  inMemory (Memory.giveBack number)

/-- C23 7.24.4.5 -/
def free_sized (ptr : Pointer) (size : Nat) : Lib Unit := do
  if ← isNull ptr then return
  let (number, own) ← allocated ptr "7.24.4.5" 2
  if own.bytes.size ≠ size || own.asked.isSome then undefined "7.24.4.5" 2
  inMemory (Memory.giveBack number)

/-- C23 7.24.4.6 -/
def free_aligned_sized (ptr : Pointer) (alignment size : Nat) : Lib Unit := do
  if ← isNull ptr then return
  let (number, own) ← allocated ptr "7.24.4.6" 2
  if own.bytes.size ≠ size || own.asked ≠ some alignment then undefined "7.24.4.6" 2
  inMemory (Memory.giveBack number)

/-- C23 7.24.4.8 -/
def realloc (ptr : Pointer) (size : Nat) : Lib (Option Pointer) := do
  if ← isNull ptr then return ← malloc size
  let (number, own) ← allocated ptr "7.24.4.8" 3
  if size = 0 then undefined "7.24.4.8" 3
  if (← profile).library.mostStorage < size then fail "ENOMEM"; return none
  let kept := min size own.bytes.size
  let some new ← newStorage size (← fundamental) ((own.bytes.extract 0 kept).toList ++ List.replicate (size - kept) .indeterminate) | return none
  Strings.copyTypes new ptr kept
  inMemory (Memory.giveBack number)
  return some new

/-- C23 7.24.10.1 -/
def memalignment (p : Pointer) : Lib Nat := do
  if ← isNull p then return 0
  let rec go : Nat → Nat → Nat
    | 0, power => power
    | fuel + 1, power => if p.address % (2 * power) = 0 then go fuel (2 * power) else power
  return go 64 1

/-! ## The environment -/

/-- C23 7.24.5.6. Nothing of a program may change the string (C23 7.24.5.6p4/2). -/
def getenv (name : Pointer) : Lib (Option Pointer) := do
  let name := textOf (← stringAt name)
  let data ← data
  match data.environment.lookup name with
  | none => return none
  | some value =>
    match data.own["getenv " ++ name]? with
    | some storage => return some (← inMemory (Memory.start storage))
    | none =>
      let own ← ownString ("getenv " ++ name) (bytesOfText value)
      makeReadOnly own "7.24.5.6" 4
      return some own

/-- C23 7.24.5.8. What a command does is no matter of a program in C. -/
def system (string : Pointer) : Lib Int := do
  let has := (← profile).library.hasCommands
  if ← isNull string then return if has then 1 else 0
  if has then unsupported "7.24.5.8" 2 else return -1

/-! ## Sorting and searching -/

/-- How often an array was written. -/
def versionOf (base : Pointer) : Lib Nat := do
  match base.origin with
  | .storage number => return (((← get).memory.storages[number]?).map (·.version)).getD 0
  | _ => return 0

/-- C23 7.24.6.1p3/1: the function must not change the array. Any write to it counts here, also one that leaves it as it was. -/
def checkVersion (base : Pointer) (before : Nat) : Lib Unit := do
  if (← versionOf base) ≠ before then undefined "7.24.6.1" 3

def elementAt (base : Pointer) (size number : Nat) : Lib Pointer := do inMemory (Memory.move base (number * size))

/-- A function that compares is called for two elements (C23 7.24.6.1p2). -/
def compareElements (compare : Value) (type : Ty) (context : Option Value) (a b : Pointer) (task : Task) : Outcome OfLibrary :=
  .calls compare type ([.pointer a, .pointer b] ++ context.toList) task

/-- The element with the number `next` goes in front of that with the number `place`. -/
def insert (own : Sorting) (place : Nat) : Lib Unit := do
  if place < own.next then
    let from_ ← elementAt own.base own.size place
    let bytes ← readArray from_ ((own.next - place + 1) * own.size)
    let front := bytes.take ((own.next - place) * own.size)
    writeArray from_ (bytes.drop front.length ++ front)

/-- The next step of the sorting: each element is looked up among those in front of it. -/
def sortOn (own : Sorting) : (fuel : Nat) → Lib (Outcome OfLibrary)
  | 0 => unsupported "7.24.6.3" 3
  | fuel + 1 => do
    if own.count ≤ own.next then return .returned own.result
    if own.low < own.high then
      let middle := (own.low + own.high) / 2
      let version ← versionOf own.base
      return compareElements own.compare own.type own.context (← elementAt own.base own.size own.next) (← elementAt own.base own.size middle) (.sorting { own with middle, version })
    insert own own.low
    sortOn { own with next := own.next + 1, low := 0, high := own.next + 1, equal := none } fuel

/-- What the function says about the element that is put in and another one (C23 7.24.6.3p3/2). Of two that are equal nobody knows which one comes first (C23 7.24.6.3p4). -/
def sortWith (own : Sorting) (result : Int) : Lib (Outcome OfLibrary) := do
  checkVersion own.base own.version
  -- C23 7.24.6.1p4/2: no order has an element between two that are equal and differ from it.
  if let some equal := own.equal then
    if (own.middle < equal && result < 0) || (equal < own.middle && 0 < result) then undefined "7.24.6.1" 4
  let answer ← if result = 0 then ask "7.24.6.3" 4 2 else pure 1
  let isBehind := 0 < result || answer = 0
  let equal := if result = 0 then some own.middle else own.equal
  sortOn (if isBehind then { own with low := own.middle + 1, equal } else { own with high := own.middle, equal }) (own.count + 2)

/-- The type of a function at a pointer to it. -/
def functionType (own : Value × Ty) : Ty := (own.2.referenced).getD .void

/-- C23 7.24.6.3 -/
def qsort (base : Pointer) (nmemb size : Nat) (rest : Rest) : Lib (Outcome OfLibrary) := do
  let (compare, type) :: more := rest.arguments | unsupported "7.24.6.3" 1
  -- C23 7.24.6.1p1/3
  let _ ← readArray base (nmemb * size)
  if size = 0 || nmemb < 2 then return .returned .nothing
  sortOn { base, size, count := nmemb, compare, type := functionType (compare, type), context := (more.head?).map (·.1), next := 1, low := 0, high := 1 } (nmemb + 2)

/-- The next step of the search. -/
def searchOn (own : Searching) : Lib (Outcome OfLibrary) := do
  if own.low < own.high then
    let middle := (own.low + own.high) / 2
    let version ← versionOf own.base
    return compareElements own.compare own.type own.context own.key (← elementAt own.base own.size middle) (.searching { own with middle, version })
  match own.found with
  | some number => return .returned (.pointer (← elementAt own.base own.size number))
  | none => return .returned (nullPointer (← profile))

/-- C23 7.24.6.2p3. Which one of several that match is found, nobody knows (C23 7.24.6.2p4/2). -/
def searchWith (own : Searching) (result : Int) : Lib (Outcome OfLibrary) := do
  checkVersion own.base own.version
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
  if ← isNull key then undefined "7.1.4" 1
  searchOn { key, base, size, compare, type := functionType (compare, type), context := (more.head?).map (·.1), low := 0, high := nmemb }

/-! ## Arithmetic -/

/-- C23 7.24.7.1, 7.8.3.1 -/
def abs (type : IntegerType) (clause : String) (j : Int) : Lib Int := do
  let n : Int := j.natAbs
  if !(← profile).integers.represents type n then undefined clause 2
  return n

/-- C23 7.24.7.2, 7.8.3.2: a structure with both parts. -/
def div (type : IntegerType) (tag clause : String) (numer denom : Int) : Lib Value := do
  if denom = 0 then undefined clause 3
  let quotient := numer.tdiv denom
  if !(← profile).integers.represents type quotient then undefined clause 3
  structureOf tag [("quot", .integer quotient), ("rem", .integer (numer.tmod denom))]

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
