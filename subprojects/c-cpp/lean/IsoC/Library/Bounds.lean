import IsoC.Headers.Reserved
import IsoC.Library.Control
import IsoC.Library.Print
import IsoC.Library.Scan
import IsoC.Library.Times
import IsoC.Library.Utilities
import IsoC.Library.WideStrings

/-!
# Functions that know how long an array is

C23 Annex K. Each of them has runtime constraints: where one is broken, the function does what its text says of that, calls the handler that the program has registered, and returns that it has failed (C23 K.3.1.4).
-/

namespace IsoC.Library.Bounds

/-- Something that a broken runtime constraint ends, by what the handler is told of it. -/
abbrev Bounded := ExceptT String Lib

/-- Constraints that are looked at together, each with what the handler is told where it is broken. Of several that are broken nobody knows which one it is told (C23 K.3.1.4p2/4, 3.21p1/2, K.3.1.4p2/1, K.3.1.4p2/3). -/
def requireAll (own : List (Bool × String)) : Bounded Unit := do
  let broken := own.filter (!·.1)
  if broken.isEmpty then return
  let chosen ← (ask "K.3.1.4" 2 broken.length : Lib Nat)
  throw ((broken[chosen]?).map (·.2) |>.getD "")

/-- One runtime constraint (C23 K.3.1.4). -/
def require (holds : Bool) (what : String) : Bounded Unit := requireAll [(holds, what)]

/-- None of some pointers is a null pointer. -/
def arePresent (own : List (String × Pointer)) : Lib (List (Bool × String)) := own.mapM fun (name, pointer) => do return (!(← isNull pointer), s!"{name} is a null pointer")

/-- Pointers that may not be null, and other constraints behind them. -/
def present (own : List (String × Pointer)) (others : List (Bool × String) := []) : Bounded Unit := do requireAll ((← (arePresent own : Lib _)) ++ others)

/-! ## Handlers -/

/-- C23 K.3.6.1p2/8 -/
def handlerType : Ty := .function .void (.cons (.pointer (.qualified { isConst := true } .char)) (.cons (.pointer .void) (.cons .int .nil))) false

/-- C23 K.3.6.2.2, K.3.6.2.2p2, K.3.6.2.2p3/1 to K.3.6.2.2p3/3, K.3.6.2.2p4: the message, and then the end. -/
def abort_handler_s (msg _ptr : Pointer) (_error : Int) : Lib (Outcome OfLibrary) := do
  let message := s!"{(← data).program}: a runtime constraint is broken: {textOf (← stringAt msg)}\n"
  orient 2 .byte
  let _ ← put 2 (bytesOfText message)
  abort

/-- C23 K.3.6.2.3, K.3.6.2.3p2, K.3.6.2.3p3, K.3.6.2.3p4 -/
def ignore_handler_s (_msg _ptr : Pointer) (_error : Int) : Lib Unit := return

/-- The handler of the implementation, which is one of the two of the text (C23 K.3.6.2.1p4/1, K.3.6.2.1p4/2), when the program knows it. -/
def defaultHandler : Lib Pointer := do
  let name := if (← profile).library.abortsOnConstraint then "abort_handler_s" else "ignore_handler_s"
  match (← program).functions.findIdx? fun own => own.name = name && own.linkage = .external with
  | some number => return { origin := .function number, address := (← get).functions[number]?.getD 0 }
  | none => null

/-- C23 K.3.6.2.1. A null pointer sets the handler of the implementation (C23 K.3.6.2.1p5, K.3.6.2.1p2/1, K.3.6.2.1p6), and the one from before is never a null pointer. -/
def set_constraint_handler_s (handler : Pointer) : Lib Value := do
  let old := ((← data).constraint).getD (.pointer (← defaultHandler))
  let new := if ← isNull handler then none else some (Value.pointer handler)
  modifyData fun data => { data with constraint := new }
  return old

/-- The handler is called (C23 K.3.1.4p2/2, K.3.6.2.1p3/1 to K.3.6.2.1p3/3, K.3.1.4p4/1, K.3.6.2.1p2/2, K.3.6.2.1p2/3), and then the function returns. -/
def violated (what : String) (error : Int) (result : Value) : Lib (Outcome OfLibrary) := do
  let message ← ownString "constraint" (bytesOfText what)
  match (← data).constraint with
  | some handler => return .calls handler handlerType [.pointer message, nullPointer (← profile), .integer error] (.constraint result)
  | none => if (← profile).library.abortsOnConstraint then abort_handler_s message (← null) error else return .returned result

/-- Where the text says that a function returns another number than zero, by its name: the paragraph in its own clause. -/
def failsAt : List (String × Nat) :=
  [("tmpfile_s", 6), ("tmpnam_s", 9), ("fopen_s", 8), ("freopen_s", 8), ("getenv_s", 8), ("qsort_s", 7), ("wctomb_s", 10), ("mbstowcs_s", 8), ("wcstombs_s", 8), ("memcpy_s", 5), ("memmove_s", 5), ("strcpy_s", 6), ("strncpy_s", 6),
    ("strcat_s", 7), ("strncat_s", 7), ("memset_s", 5), ("strerror_s", 7), ("asctime_s", 5), ("ctime_s", 5), ("wcscpy_s", 6), ("wcsncpy_s", 6), ("wmemcpy_s", 5), ("wmemmove_s", 5), ("wcscat_s", 7), ("wcsncat_s", 7), ("wcrtomb_s", 7),
    ("mbsrtowcs_s", 9), ("wcsrtombs_s", 9)]

/-- What a function returns that has failed: any number but zero, and nobody knows which one. -/
def failing (name : String) : Lib Int := do
  let some paragraph := failsAt.lookup name | unsupported "K.3.1.4" 4
  notZero (((Headers.functionsOfAnnexK[name]?).map (·.place.clause)).getD "K.3.1.4") paragraph

/-- How a function fails (C23 K.3.1.4p4/2). -/
inductive Failure where
  /-- Its result has the type `errno_t`, and says the error, which the handler gets, too (C23 K.3.6.2.1p3/4). -/
  | error
  | value (own : Lib Value)
  | null

/-- A function with runtime constraints: `action` is what it does first when one is broken (C23 K.3.1.4p3/1, K.3.1.4p3/2). -/
def bounded {α : Type} [Result α] (name : String) (failure : Failure) (body : Bounded α) (action : Lib Unit := pure ()) : Lib (Outcome OfLibrary) := do
  match ← body.run with
  | .ok own => return .returned (← Result.of own)
  | .error what =>
    action
    -- The handler gets what the function returns, and otherwise any positive number (C23 K.3.6.2.1p3/4, K.3.6.2.1p3/5).
    let error ← match failure with
      | .error => failing name
      | _ => positive "K.3.6.2.1" 3
    let result ← match failure with
      | .error => pure (.integer error)
      | .value own => own
      | .null => return ← violated s!"{name}: {what}" error (nullPointer (← profile))
    violated s!"{name}: {what}" error result

/-- RSIZE_MAX (C23 K.3.4p2, K.3.4p4/2). -/
def greatest : Lib Nat := return ((← profile).integers.greatestOf (← profile).integers.sizes).toNat / 2

/-! ## Arrays of characters and of wide characters -/

def unitSize (isWide : Bool) : Lib Nat := if isWide then WideStrings.wideSize else pure 1
/-- The greatest number of elements that an array can have here: RSIZE_MAX divided by the size of one (C23 K.3.4p2/5). -/
def limitOf (isWide : Bool) : Lib Nat := return (← greatest) / (← unitSize isWide)

/-- A string of characters or of wide ones. -/
def unitsAt (isWide : Bool) (s : Pointer) (most : Option Nat) : Lib (List Int) := do
  if isWide then wideStringAt s most else return (← stringAt s most).map fun byte => (byte.toNat : Int)

/-- Characters or wide ones go into an array. -/
def writeUnits (isWide : Bool) (s : Pointer) (units : List Int) : Lib Unit :=
  if isWide then writeWide s units else writeCharacters s (units.map fun unit => UInt8.ofNat (unit % 256).toNat)

/-- The pointer to the character with a number. -/
def unitAt (isWide : Bool) (s : Pointer) (number : Nat) : Lib Pointer := do inMemory (Memory.move s (number * (← unitSize isWide)))

/-- The elements of an array from one on, up to its end, have unspecified values: nobody knows which. -/
def spoilFrom (isWide : Bool) (s : Pointer) (first count : Nat) : Lib Unit := do
  if first < count then writeArray (← unitAt isWide s first) (List.replicate ((count - first) * (← unitSize isWide)) .unspecified)

/-- Where something is copied between objects that overlap, both have unspecified values then (C23 K.3.5.4.1p1/1, K.3.5.4.8p4/3, K.3.6.6.2p7/1, K.3.6.6.3p7/1, K.3.9.1p3/1, K.3.9.4.2.2p8/1, K.3.9.4.2.3p8/1). -/
def spoilOverlap (a b : Pointer) (countA countB : Nat) : Lib Unit := do
  for (pointer, count) in [(a, countA), (b, countB)] do
    if let .storage number := pointer.origin then
      if let some own := (← get).memory.storages[number]? then
        let first := pointer.address - own.address
        inMemory (Memory.setBytes number first (List.replicate (min count (own.bytes.size - first)) .unspecified))

/-- An array begins with a null character, where there is one of that length (C23 K.3.7.2.3p3/1). -/
def clear (isWide : Bool) (s : Pointer) (max : Nat) : Lib Unit := do
  if !(← isNull s) && 0 < max && max ≤ (← limitOf isWide) then writeUnits isWide s [0]

/-- The same for functions that write strings: what stands behind this null character has unspecified values then, too (C23 K.3.7.2.3p5/1, K.3.7.2.4p5/1, K.3.7.3.1p6/1, K.3.7.3.2p6/1, K.3.6.6.2p6/1, K.3.6.6.3p6/1). -/
def emptied (isWide : Bool) (s : Pointer) (max : Nat) : Lib Unit := do
  clear isWide s max
  if !(← isNull s) && 0 < max && max ≤ (← limitOf isWide) then spoilFrom isWide s 1 max

/-- C23 K.3.7.5.4 and K.3.9.3.4.1, K.3.7.5.4p2, K.3.7.5.4p3, K.3.7.5.4p4/1 to K.3.7.5.4p4/3, K.3.9.3.4.1p2, K.3.9.3.4.1p3, K.3.9.3.4.1p4/1 to K.3.9.3.4.1p4/3 -/
def lengthWithin (isWide : Bool) (s : Pointer) (maxsize : Nat) : Lib Nat := do
  if ← isNull s then return 0
  return (← unitsAt isWide s (some maxsize)).length

/-- Two arrays of so many elements share something (C23 K.3.1.4). -/
def shares (isWide : Bool) (a b : Pointer) (countA countB : Nat) : Lib Bool := do
  let size ← unitSize isWide
  return 0 < countA && 0 < countB && overlap a b (countA * size) (countB * size)

/-! ## <string.h> and wide strings -/

/-- C23 K.3.7.2.1, K.3.7.2.2, K.3.9.3.1.3 and K.3.9.3.1.4, K.3.7.2.1p2/1 to K.3.7.2.1p2/3, K.3.7.2.1p3, K.3.7.2.1p4, K.3.7.2.1p5/1, K.3.7.2.1p5/2, K.3.7.2.2p2/1, K.3.7.2.2p2/2, K.3.7.2.2p3, K.3.7.2.2p4/1, K.3.7.2.2p4/2, K.3.7.2.2p5/1,
K.3.7.2.2p5/2, K.3.9.3.1.3p2/1 to K.3.9.3.1.3p2/3, K.3.9.3.1.3p3, K.3.9.3.1.3p4, K.3.9.3.1.3p5/1, K.3.9.3.1.3p5/2, K.3.9.3.1.4p2/1, K.3.9.3.1.4p2/2, K.3.9.3.1.4p3, K.3.9.3.1.4p4/1, K.3.9.3.1.4p4/2, K.3.9.3.1.4p5/1, K.3.9.3.1.4p5/2 -/
def copyArray (name : String) (isWide canOverlap : Bool) (s1 : Pointer) (s1max : Nat) (s2 : Pointer) (n : Nat) : Lib (Outcome OfLibrary) := do
  let limit ← limitOf isWide
  bounded name .error
    (do
      present [("s1", s1), ("s2", s2)] [(s1max ≤ limit, "s1max is greater than RSIZE_MAX"), (n ≤ limit, "n is greater than RSIZE_MAX"), (n ≤ s1max, "n is greater than s1max")]
      if !canOverlap then require (!(← (shares isWide s1 s2 n n : Lib Bool))) "the objects overlap"
      let _ ← (Strings.memmove s1 s2 (n * (← unitSize isWide)) : Lib Pointer)
      return (0 : Int))
    (do if !(← isNull s1) && s1max ≤ limit then writeCharacters s1 (List.replicate (s1max * (← unitSize isWide)) 0))

/-- C23 K.3.7.2.3, K.3.7.2.4, K.3.7.3.1 and K.3.7.3.2, and for wide strings K.3.9.3.1.1, K.3.9.3.1.2, K.3.9.3.2.1 and K.3.9.3.2.2: a string, or at most `n` characters of one, go to an array or behind the string in it (C23 K.3.7.2.3p2/1,
K.3.7.2.3p2/2, K.3.7.2.3p4, K.3.7.2.3p6/1, K.3.7.2.3p6/2, K.3.7.2.4p2/1 to K.3.7.2.4p2/4, K.3.7.2.4p3, K.3.7.2.4p4/1, K.3.7.2.4p4/2, K.3.7.2.4p6/1, K.3.7.2.4p6/2, K.3.7.3.1p2, K.3.7.3.1p3/1, K.3.7.3.1p3/2, K.3.7.3.1p4, K.3.7.3.1p5/1,
K.3.7.3.1p5/2, K.3.7.3.1p7/1, K.3.7.3.1p7/2, K.3.7.3.2p2, K.3.7.3.2p3/1 to K.3.7.3.2p3/4, K.3.7.3.2p4, K.3.7.3.2p5/1 to K.3.7.3.2p5/3, K.3.7.3.2p7/1, K.3.7.3.2p7/2, K.3.9.3.1.1p2/1, K.3.9.3.1.1p2/2, K.3.9.3.1.1p3, K.3.9.3.1.1p4,
K.3.9.3.1.1p5, K.3.9.3.1.1p6/1, K.3.9.3.1.1p6/2, K.3.9.3.1.2p2/1 to K.3.9.3.1.2p2/4, K.3.9.3.1.2p3, K.3.9.3.1.2p4/1, K.3.9.3.1.2p4/2, K.3.9.3.1.2p5, K.3.9.3.1.2p6/1, K.3.9.3.1.2p6/2, K.3.9.3.2.1p2, K.3.9.3.2.1p3/1, K.3.9.3.2.1p3/2,
K.3.9.3.2.1p4, K.3.9.3.2.1p5/1, K.3.9.3.2.1p5/2, K.3.9.3.2.1p6, K.3.9.3.2.1p7/1, K.3.9.3.2.1p7/2, K.3.9.3.2.2p2, K.3.9.3.2.2p3/1 to K.3.9.3.2.2p3/4, K.3.9.3.2.2p4, K.3.9.3.2.2p5/1 to K.3.9.3.2.2p5/3, K.3.9.3.2.2p6, K.3.9.3.2.2p7/1,
K.3.9.3.2.2p7/2). -/
def copyString (name : String) (isWide isBehind : Bool) (s1 : Pointer) (s1max : Nat) (s2 : Pointer) (n : Option Nat) : Lib (Outcome OfLibrary) := do
  let limit ← limitOf isWide
  bounded name .error
    (do
      present [("s1", s1), ("s2", s2)] [(s1max ≤ limit, "s1max is greater than RSIZE_MAX"), (n.all (· ≤ limit), "n is greater than RSIZE_MAX"), (s1max ≠ 0, "s1max is 0")]
      let start ← if isBehind then (lengthWithin isWide s1 s1max : Lib Nat) else pure 0
      let room := s1max - start
      require (room ≠ 0) "s1 has no end within s1max"
      let text ← (unitsAt isWide s2 (some (match n with | some n => min n room | none => room)) : Lib (List Int))
      if n.all (room ≤ ·) then require (text.length < room) "s2 is too long"
      let isWhole := n.all (text.length < ·)
      let to ← (unitAt isWide s1 start : Lib Pointer)
      require (!(← (shares isWide to s2 (text.length + 1) (if isWhole then text.length + 1 else text.length) : Lib Bool))) "the objects overlap"
      (writeUnits isWide to (text ++ [0]) : Lib Unit)
      -- C23 K.3.7.2.4p5: after `strncpy_s` has succeeded the others are as they were.
      if name ≠ "strncpy_s" then (spoilFrom isWide s1 (start + text.length + 1) s1max : Lib Unit)
      return (0 : Int))
    (emptied isWide s1 s1max)

/-- C23 K.3.7.4.1 and K.3.9.3.3.1, K.3.7.4.1p2/1 to K.3.7.4.1p2/4, K.3.7.4.1p3, K.3.7.4.1p4/1, K.3.7.4.1p4/2, K.3.7.4.1p5/1, K.3.7.4.1p5/2, K.3.7.4.1p5/4, K.3.7.4.1p6/1 to K.3.7.4.1p6/3, K.3.7.4.1p7/1 to K.3.7.4.1p7/3, K.3.7.4.1p8,
K.3.7.4.1p9, K.3.9.3.3.1p2/1 to K.3.9.3.3.1p2/4, K.3.9.3.3.1p3, K.3.9.3.3.1p4/1, K.3.9.3.3.1p4/2, K.3.9.3.3.1p5/1, K.3.9.3.3.1p5/2, K.3.9.3.3.1p5/4, K.3.9.3.3.1p6/1 to K.3.9.3.3.1p6/3, K.3.9.3.3.1p7/1 to K.3.9.3.3.1p7/3, K.3.9.3.3.1p8,
K.3.9.3.3.1p9 -/
def splitNext (name : String) (isWide : Bool) (s1 s1max s2 ptr : Pointer) : Lib (Outcome OfLibrary) := do
  let limit ← limitOf isWide
  let type : Ty := .pointer (← if isWide then wideType else pure .char)
  let sizes : Ty := .integer (← profile).integers.sizes
  bounded name .null do
    present [("s1max", s1max), ("s2", s2), ("ptr", ptr)]
    let start ← if ← (isNull s1 : Lib Bool) then do
        let .pointer own ← (load ptr type : Lib Value) | unsupported "K.3.7.4.1" 5
        present [("*ptr", own)]
        (checkSequence ptr (.pointer own) ⟨if isWide then "K.3.9.3.3.1" else "K.3.7.4.1", 5⟩ : Lib Unit)
        (checkSequence s1max (← load s1max sizes) ⟨if isWide then "K.3.9.3.3.1" else "K.3.7.4.1", 5⟩ : Lib Unit)
        pure own
      else pure s1
    let .integer max ← (load s1max sizes : Lib Value) | unsupported "K.3.7.4.1" 5
    let max := max.toNat
    require (max ≤ limit) "*s1max is greater than RSIZE_MAX"
    let separators ← (unitsAt isWide s2 none : Lib (List Int))
    let text ← (unitsAt isWide start (some max) : Lib (List Int))
    let skipped := (text.takeWhile separators.contains).length
    let token := (text.drop skipped).takeWhile fun c => !separators.contains c
    let stop := skipped + token.length
    require (stop < max) "the token has no end within *s1max"
    -- Behind the null character that ends the token, or at that which ends the string.
    let isLast := stop = text.length
    let next := if isLast then stop else stop + 1
    if !isLast then (writeUnits isWide (← unitAt isWide start stop) [0] : Lib Unit)
    let rest ← (unitAt isWide start next : Lib Pointer)
    (store ptr type (.pointer rest) : Lib Unit)
    (store s1max sizes (.integer (max - next)) : Lib Unit)
    (noteSequence ptr (.pointer rest) : Lib Unit)
    (noteSequence s1max (.integer (max - next)) : Lib Unit)
    if token.isEmpty then return (none : Option Pointer)
    return some (← (unitAt isWide start skipped : Lib Pointer))

/-- C23 K.3.7.5.1, K.3.7.5.1p2/1, K.3.7.5.1p2/2, K.3.7.5.1p3, K.3.7.5.1p4/1, K.3.7.5.1p4/2, K.3.7.5.1p5/1, K.3.7.5.1p5/2 -/
def memset_s (s : Pointer) (smax : Nat) (c : Int) (n : Nat) : Lib (Outcome OfLibrary) := do
  let limit ← greatest
  bounded "memset_s" .error
    (do
      present [("s", s)] [(smax ≤ limit, "smax is greater than RSIZE_MAX"), (n ≤ limit, "n is greater than RSIZE_MAX"), (n ≤ smax, "n is greater than smax")]
      let _ ← (Strings.memset s c n : Lib Pointer)
      return (0 : Int))
    (do if !(← isNull s) && smax ≤ limit then let _ ← Strings.memset s c smax)

/-- C23 K.3.7.5.2, K.3.7.5.2p2, K.3.7.5.2p3, K.3.7.5.2p5, K.3.7.5.2p6/1, K.3.7.5.2p6/2, K.3.7.5.2p7/1, K.3.7.5.2p7/2 -/
def strerror_s (s : Pointer) (maxsize : Nat) (errnum : Int) : Lib (Outcome OfLibrary) := do
  let limit ← greatest
  bounded "strerror_s" .error do
    present [("s", s)] [(maxsize ≤ limit, "maxsize is greater than RSIZE_MAX"), (maxsize ≠ 0, "maxsize is 0")]
    let text := bytesOfText (← (Strings.messageOf errnum : Lib String))
    if text.length < maxsize then
      (writeString s text : Lib Unit)
      return (0 : Int)
    -- C23 K.3.7.5.2p6
    let kept := text.take (maxsize - 1)
    (writeString s (if 3 < maxsize then kept.take (maxsize - 4) ++ [46, 46, 46] else kept) : Lib Unit)
    (failing "strerror_s" : Lib Int)

/-- C23 K.3.7.5.3, K.3.7.5.3p2, K.3.7.5.3p3 -/
def strerrorlen_s (errnum : Int) : Lib Nat := return (bytesOfText (← Strings.messageOf errnum)).length

/-! ## <time.h> -/

/-- The checks for the array of 26 characters, and the time as text (C23 K.3.8.3.2p2/2, K.3.8.3.2p2/3, K.3.8.3.2p4). -/
def writeTime (s : Pointer) (maxsize : Nat) (own : Calendar.Broken) : Bounded Int := do
  requireAll [(own.isNormal, "the time isn't normalized"), (0 ≤ own.year + 1900 && own.year + 1900 ≤ 9999, "the year isn't from 0 to 9999")]
  let text := bytesOfText (Times.textOf own)
  (writeString s text : Lib Unit)
  let _ := maxsize
  return 0

/-- C23 K.3.8.3.2p2/1 -/
def checkTimeRoom (s : Pointer) (maxsize : Nat) : Bounded Unit := do
  present [("s", s)] [(26 ≤ maxsize, "maxsize is less than 26"), (maxsize ≤ (← (greatest : Lib Nat)), "maxsize is greater than RSIZE_MAX")]

/-- C23 K.3.8.3.2, K.3.8.3.2p3, K.3.8.3.2p5 -/
def asctime_s (s : Pointer) (maxsize : Nat) (timeptr : Pointer) : Lib (Outcome OfLibrary) :=
  bounded "asctime_s" .error (do checkTimeRoom s maxsize; present [("timeptr", timeptr)]; writeTime s maxsize (← (Times.readBroken timeptr : Lib _))) (clear false s maxsize)

/-- C23 K.3.8.3.3, K.3.8.3.3p2, K.3.8.3.3p3, K.3.8.3.3p4/1 to K.3.8.3.3p4/3, K.3.8.3.3p5 -/
def ctime_s (s : Pointer) (maxsize : Nat) (timer : Pointer) : Lib (Outcome OfLibrary) :=
  bounded "ctime_s" .error
    (do
      checkTimeRoom s maxsize
      present [("timer", timer)]
      let .integer seconds ← (load timer (.integer (← profile).integers.times) : Lib Value) | unsupported "K.3.8.3.3" 4
      writeTime s maxsize ((← profile).library.zone.brokenOf seconds))
    (clear false s maxsize)

/-- C23 K.3.8.3.4 and K.3.8.3.5, K.3.8.3.4p2, K.3.8.3.4p3, K.3.8.3.4p4/2, K.3.8.3.4p5, K.3.8.3.5p2, K.3.8.3.5p3, K.3.8.3.5p4/2, K.3.8.3.5p5 -/
def brokenTime (name : String) (convert : Pointer → Pointer → Lib (Option Pointer)) (timer result : Pointer) : Lib (Outcome OfLibrary) :=
  bounded name .null do
    present [("timer", timer), ("result", result)]
    (convert timer result : Lib (Option Pointer))

/-! ## <stdlib.h> -/

/-- C23 K.3.6.3.1, K.3.6.3.1p2/1, K.3.6.3.1p2/2, K.3.6.3.1p3, K.3.6.3.1p4, K.3.6.3.1p5/1 to K.3.6.3.1p5/3, K.3.6.3.1p6/1 to K.3.6.3.1p6/3, K.3.6.3.1p8/1, K.3.6.3.1p8/2 -/
def getenv_s (len value : Pointer) (maxsize : Nat) (name : Pointer) : Lib (Outcome OfLibrary) := do
  let sizes : Ty := .integer (← profile).integers.sizes
  let setLength (n : Nat) : Lib Unit := do if !(← isNull len) then store len sizes (.integer n)
  let limit ← greatest
  bounded "getenv_s" .error
    (do
      present ([("name", name)] ++ if maxsize ≠ 0 then [("value", value)] else []) [(maxsize ≤ limit, "maxsize is greater than RSIZE_MAX")]
      match (← (data : Lib Data)).environment.lookup (textOf (← (stringAt name : Lib _))) with
      | some text =>
        let text := bytesOfText text
        (setLength text.length : Lib Unit)
        if text.length < maxsize then
          (writeString value text : Lib Unit)
          return (0 : Int)
        (failing "getenv_s" : Lib Int)
      | none =>
        (setLength 0 : Lib Unit)
        if maxsize ≠ 0 then (writeCharacters value [0] : Lib Unit)
        (failing "getenv_s" : Lib Int))
    (setLength 0)

/-- C23 K.3.6.4.3, K.3.6.4.1p1/2, K.3.6.4.3p2/1, K.3.6.4.3p2/2, K.3.6.4.3p3, K.3.6.4.3p4/1, K.3.6.4.3p4/2, K.3.6.4.3p7/1, K.3.6.4.3p7/2: the function that compares gets one argument more, and nobody else looks at that. -/
def qsort_s (base : Pointer) (nmemb size : Nat) (rest : Rest) : Lib (Outcome OfLibrary) := do
  let limit ← greatest
  let [(compar, type), (context, _)] := rest.arguments | unsupported "K.3.6.4.3" 1
  let function : Pointer ← Argument.of compar
  let pointers := if nmemb = 0 then [] else [("base", base), ("compar", function)]
  if let .error what := ← (present pointers [(nmemb ≤ limit, "nmemb is greater than RSIZE_MAX"), (size ≤ limit, "size is greater than RSIZE_MAX")]).run then
    let error ← failing "qsort_s"
    return ← violated s!"qsort_s: {what}" error (.integer error)
  if size = 0 || nmemb < 2 then return .returned (.integer 0)
  let _ ← readArray base (nmemb * size)
  sortOn { base, size, count := nmemb, compare := compar, type := functionType (compar, type), context := some context, next := 1, low := 0, high := 1, result := .integer 0 } (nmemb + 2)

/-- C23 K.3.6.4.2, K.3.6.4.2p2/1, K.3.6.4.2p2/2, K.3.6.4.2p3, K.3.6.4.2p4/1, K.3.6.4.2p4/2, K.3.6.4.2p6/1 -/
def bsearch_s (key base : Pointer) (nmemb size : Nat) (rest : Rest) : Lib (Outcome OfLibrary) := do
  let limit ← greatest
  let [(compar, type), (context, _)] := rest.arguments | unsupported "K.3.6.4.2" 1
  let none_ := nullPointer (← profile)
  let function : Pointer ← Argument.of compar
  let pointers := if nmemb = 0 then [] else [("key", key), ("base", base), ("compar", function)]
  if let .error what := ← (present pointers [(nmemb ≤ limit, "nmemb is greater than RSIZE_MAX"), (size ≤ limit, "size is greater than RSIZE_MAX")]).run then
    return ← violated s!"bsearch_s: {what}" (← positive "K.3.6.2.1" 3) none_
  if nmemb = 0 then return .returned none_
  let _ ← readArray base (nmemb * size)
  searchOn { key, base, size, compare := compar, type := functionType (compar, type), context := some context, low := 0, high := nmemb, count := nmemb }

/-! ## Multibyte characters -/

/-- An object of type `size_t` gets a number, when there is an object. -/
def storeSize (to : Pointer) (n : Nat) : Lib Unit := do if !(← isNull to) then store to (.integer (← profile).integers.sizes) (.integer n)

/-- C23 K.3.6.5.2. No encoding here depends on a state (C23 K.3.6.5.1p1/4, K.3.6.5.1p1/1 to K.3.6.5.1p1/3, K.3.6.5.2p2, K.3.6.5.2p3/1, K.3.6.5.2p3/2, K.3.6.5.2p4, K.3.6.5.2p5/1 to K.3.6.5.2p5/3, K.3.6.5.2p6, K.3.6.5.2p7, K.3.6.5.2p8,
K.3.6.5.2p9, K.3.6.5.2p10). -/
def wctomb_s (status s : Pointer) (smax : Nat) (wc : Int) : Lib (Outcome OfLibrary) := do
  let limit ← greatest
  bounded "wctomb_s" .error do
    (useInternal "wctomb_s" (← (isNull s : Lib Bool)) ⟨"K.3.6.5.1", 1⟩ : Lib Unit)
    if ← (isNull s : Lib Bool) then
      require (smax = 0) "smax isn't 0"
      (store status .int (.integer 0) : Lib Unit)
      return (0 : Int)
    require (smax ≤ limit) "smax is greater than RSIZE_MAX"
    match (← (localeOf .ctype : Lib Locale)).encode (codeOf wc) with
    | some bytes =>
      require (bytes.length ≤ smax) "smax is less than the length of the character"
      (writeCharacters s bytes : Lib Unit)
      (store status .int (.integer bytes.length) : Lib Unit)
      return 0
    | none =>
      (store status .int (.integer (-1)) : Lib Unit)
      (failing "wctomb_s" : Lib Int)

/-- C23 K.3.9.4.1.2, K.3.9.4.1.1p1, K.3.9.4.1.2p2/1 to K.3.9.4.1.2p2/3, K.3.9.4.1.2p3/1 to K.3.9.4.1.2p3/3, K.3.9.4.1.2p4/1 to K.3.9.4.1.2p4/3, K.3.9.4.1.2p5/1, K.3.9.4.1.2p5/2, K.3.9.4.1.2p6/2, K.3.9.4.1.2p7/1, K.3.9.4.1.2p7/2 -/
def wcrtomb_s (retval s : Pointer) (smax : Nat) (wc : Int) (ps : Pointer) : Lib (Outcome OfLibrary) := do
  let limit ← greatest
  bounded "wcrtomb_s" .error
    (do
      present [("retval", retval), ("ps", ps)]
      (useState ps false : Lib Unit)
      if ← (isNull s : Lib Bool) then
        require (smax = 0) "smax isn't 0"
        (setState ps [] : Lib Unit)
        (storeSize retval 1 : Lib Unit)
        return (0 : Int)
      requireAll [(smax ≠ 0, "smax is 0"), (smax ≤ limit, "smax is greater than RSIZE_MAX")]
      match (← (localeOf .ctype : Lib Locale)).encode (codeOf wc) with
      | some bytes =>
        require (bytes.length ≤ smax) "smax is less than the length of the character"
        (writeCharacters s bytes : Lib Unit)
        (setState ps [] : Lib Unit)
        (storeSize retval bytes.length : Lib Unit)
        return 0
      | none =>
        (storeSize retval (← most) : Lib Unit)
        (failing "wcrtomb_s" : Lib Int))
    (do clear false s smax; storeSize retval (← most))

/-- The string that `src` points to, or that the pointer there does, and where that pointer is (C23 K.3.9.4.2.2p2/1). -/
def sourceOf (src : Pointer) (type : Ty) (isIndirect : Bool) : Bounded Pointer := do
  if !isIndirect then return src
  let .pointer own ← (load src (.pointer (.qualified { isConst := true } type)) : Lib Value) | unsupported "K.3.9.4.2.2" 4
  present [("*src", own)]
  return own

/-- C23 K.3.6.6.2 and K.3.9.4.2.2. Without `ps` the string begins in the initial state (C23 K.3.9.4.2.2p5/1, K.3.9.4.2.2p5/2, K.3.6.6.1p1, K.3.6.6.2p2/1 to K.3.6.6.2p2/5, K.3.6.6.2p3/1 to K.3.6.6.2p3/3, K.3.6.6.2p4/1 to K.3.6.6.2p4/4,
K.3.6.6.2p4/6, K.3.6.6.2p5/1, K.3.6.6.2p5/2, K.3.6.6.2p8/1, K.3.6.6.2p8/2, K.3.9.4.2.1p1, K.3.9.4.2.2p2/2 to K.3.9.4.2.2p2/5, K.3.9.4.2.2p3/1 to K.3.9.4.2.2p3/3, K.3.9.4.2.2p4/1 to K.3.9.4.2.2p4/4, K.3.9.4.2.2p4/6, K.3.9.4.2.2p6/1,
K.3.9.4.2.2p6/2, K.3.9.4.2.2p7, K.3.9.4.2.2p9/1, K.3.9.4.2.2p9/2). -/
def toWide (name : String) (retval dst : Pointer) (dstmax : Nat) (src : Pointer) (len : Nat) (ps : Option Pointer) : Lib (Outcome OfLibrary) := do
  let limit ← limitOf true
  let isStoring := !(← isNull dst)
  bounded name .error
    (do
      present ([("retval", retval), ("src", src)] ++ (ps.map fun own => ("ps", own)).toList)
      let s ← sourceOf src .char ps.isSome
      if isStoring then
        requireAll [(len ≤ limit, "len is greater than RSIZE_MAX / sizeof(wchar_t)"), (dstmax ≤ limit, "dstmax is greater than RSIZE_MAX / sizeof(wchar_t)"), (dstmax ≠ 0, "dstmax is 0")]
      else require (dstmax = 0) "dstmax isn't 0"
      if let some ps := ps then (useState ps true : Lib Unit)
      let before ← match ps with | some own => (stateOf own : Lib (List UInt8)) | none => pure []
      let locale ← (localeOf .ctype : Lib Locale)
      let (found, read, ending) ← (wideFrom locale before s (if isStoring then some (min len dstmax) else none) : Lib _)
      if isStoring && dstmax ≤ len && ending ≠ Ending.atNull then throw "there is no null character within dstmax"
      let room := (found.length + 1) * (← (unitSize true : Lib Nat))
      if isStoring then
        if overlap dst s room (read + 1) then (spoilOverlap dst s room (read + 1) : Lib Unit)
        else
          (writeWide dst (found.map Int.ofNat) : Lib Unit)
          -- Where none was converted, the null character stands behind `len` elements, also when the conversion has stopped before (C23 K.3.6.6.2p4/5, K.3.9.4.2.2p4/5).
          let last := if ending = Ending.atNull then found.length else len
          (writeWide (← unitAt true dst last) [0] : Lib Unit)
          (spoilFrom true dst (last + 1) dstmax : Lib Unit)
        if let some ps := ps then
          let next ← if ending = Ending.atNull then pure (nullPointer (← (profile : Lib Profile))) else (Value.pointer <$> inMemory (Memory.move s read) : Lib Value)
          (store src (.pointer (.qualified { isConst := true } .char)) next : Lib Unit)
          if 0 < read || ending = Ending.atNull then (setState ps [] : Lib Unit)
      if ending = Ending.wrong then
        if let some ps := ps then (loseBytes locale ps before ⟨"K.3.9.4.2.2", 6⟩ : Lib Unit)
        (storeSize retval (← most) : Lib Unit)
        (failing name : Lib Int)
      else
        (storeSize retval found.length : Lib Unit)
        return 0)
    (do
      storeSize retval (← most)
      emptied true dst dstmax)

/-- C23 K.3.6.6.3 and K.3.9.4.2.3, K.3.6.6.3p2/1 to K.3.6.6.3p2/4, K.3.6.6.3p3/1 to K.3.6.6.3p3/3, K.3.6.6.3p4/1 to K.3.6.6.3p4/6, K.3.6.6.3p4/8 to K.3.6.6.3p4/10, K.3.6.6.3p5/1, K.3.6.6.3p5/2, K.3.6.6.3p8/1, K.3.6.6.3p8/2, K.3.9.4.2.3p2/1
to K.3.9.4.2.3p2/5, K.3.9.4.2.3p3/1 to K.3.9.4.2.3p3/3, K.3.9.4.2.3p4/1 to K.3.9.4.2.3p4/10, K.3.9.4.2.3p5/1, K.3.9.4.2.3p5/2, K.3.9.4.2.3p6/2, K.3.9.4.2.3p7, K.3.9.4.2.3p9/1, K.3.9.4.2.3p9/2 -/
def toBytesOf (name : String) (retval dst : Pointer) (dstmax : Nat) (src : Pointer) (len : Nat) (ps : Option Pointer) : Lib (Outcome OfLibrary) := do
  let (limit, wideLimit) := (← greatest, ← limitOf true)
  let isStoring := !(← isNull dst)
  let wide ← wideType
  bounded name .error
    (do
      present ([("retval", retval), ("src", src)] ++ (ps.map fun own => ("ps", own)).toList)
      let s ← sourceOf src wide ps.isSome
      if isStoring then
        requireAll [(len ≤ wideLimit, "len is greater than RSIZE_MAX / sizeof(wchar_t)"), (dstmax ≠ 0, "dstmax is 0"), (dstmax ≤ limit, "dstmax is greater than RSIZE_MAX")]
      else require (dstmax = 0) "dstmax isn't 0"
      let (found, read, ending) ← (bytesFrom (← localeOf .ctype) s (if isStoring then some (min len (dstmax - 1)) else none) : Lib _)
      -- The null character has room for one byte more than the others (C23 K.3.6.6.3p4/7).
      let ending ← if isStoring && ending = Ending.full && found.length + 1 ≤ min len dstmax then do
          let .integer next ← (load (← unitAt true s read) wide : Lib Value) | unsupported "K.3.6.6.3" 4
          pure (if next = 0 then Ending.atNull else ending)
        else pure ending
      if isStoring && dstmax ≤ len && ending = Ending.full then throw "the string doesn't end within dstmax"
      let size := (read + 1) * (← (unitSize true : Lib Nat))
      if isStoring then
        if overlap dst s (found.length + 1) size then (spoilOverlap dst s (found.length + 1) size : Lib Unit)
        else
          (writeCharacters dst (found ++ [0]) : Lib Unit)
          (spoilFrom false dst (found.length + 1) dstmax : Lib Unit)
        if ps.isSome then
          let next ← if ending = Ending.atNull then pure (nullPointer (← (profile : Lib Profile))) else (Value.pointer <$> unitAt true s read : Lib Value)
          (store src (.pointer (.qualified { isConst := true } wide)) next : Lib Unit)
      if let some ps := ps then
        (useState ps false : Lib Unit)
        (setState ps [] : Lib Unit)
      if ending = Ending.wrong then
        (storeSize retval (← most) : Lib Unit)
        (failing name : Lib Int)
      else
        (storeSize retval found.length : Lib Unit)
        return 0)
    (do
      storeSize retval (← most)
      emptied false dst dstmax)

/-! ## Files -/

/-- A mode with a `u` in front, by which others may use a new file, too (C23 K.3.5.3.1p5/1, K.3.5.3.2p4/2, K.3.5.3.1p5/2 to K.3.5.3.1p5/12). -/
def modeAt (mode : Pointer) : Lib OpenMode := do
  let text := textOf (← stringAt mode)
  let own := if text.startsWith "uw" || text.startsWith "ua" then (text.drop 1).toString else text
  match modeOf own with
  | some own => return own
  | none => undefined "7.23.5.3" 3

def storeStream (to : Pointer) (stream : Option Pointer) : Lib Unit := do
  let some number := (← types).tags.records.findIdx? fun own => own.tag = some "__iso_file" && own.members.isSome | unsupported "7.23.1" 3
  let none_ := nullPointer (← profile)
  store to (.pointer (.record number)) ((stream.map Value.pointer).getD none_)

/-- C23 K.3.5.3.1, K.3.5.3.1p2, K.3.5.3.1p3/1, K.3.5.3.1p3/2, K.3.5.3.1p4, K.3.5.3.1p7/1, K.3.5.3.1p7/2, K.3.5.3.1p8/1, K.3.5.3.1p8/2 -/
def fopen_s (streamptr filename mode : Pointer) : Lib (Outcome OfLibrary) :=
  bounded "fopen_s" .error
    (do
      present [("streamptr", streamptr), ("filename", filename), ("mode", mode)]
      let mode ← (modeAt mode : Lib OpenMode)
      match ← (openFile (textOf (← stringAt filename)) mode : Lib (Option Nat)) with
      | some file => (do storeStream streamptr (← handleFor (← newStream file mode)) : Lib Unit); return (0 : Int)
      | none => (storeStream streamptr none : Lib Unit); (failing "fopen_s" : Lib Int))
    (do if !(← isNull streamptr) then storeStream streamptr none)

/-- C23 K.3.5.3.2, K.3.5.3.2p2, K.3.5.3.2p3/1, K.3.5.3.2p3/2, K.3.5.3.2p4/1, K.3.5.3.2p7/1, K.3.5.3.2p7/2, K.3.5.3.2p8/1, K.3.5.3.2p8/2 -/
def freopen_s (newstreamptr filename mode stream : Pointer) : Lib (Outcome OfLibrary) :=
  bounded "freopen_s" .error
    (do
      present [("newstreamptr", newstreamptr), ("mode", mode), ("stream", stream)]
      let own ← (reopen (← modeAt mode) filename stream : Lib (Option Pointer))
      (storeStream newstreamptr own : Lib Unit)
      if own.isSome then return (0 : Int) else (failing "freopen_s" : Lib Int))
    (do if !(← isNull newstreamptr) then storeStream newstreamptr none)

/-- C23 K.3.5.2.1, K.3.5.2.1p2, K.3.5.2.1p3, K.3.5.2.1p4/1, K.3.5.2.1p4/3, K.3.5.2.1p5/1, K.3.5.2.1p5/2, K.3.5.2.1p6/1 -/
def tmpfile_s (streamptr : Pointer) : Lib (Outcome OfLibrary) :=
  bounded "tmpfile_s" .error do
    present [("streamptr", streamptr)]
    let own ← (tmpfile : Lib (Option Pointer))
    (storeStream streamptr own : Lib Unit)
    -- C23 K.3.5.2.1p6/2
    if own.isSome then return (0 : Int) else (failing "tmpfile_s" : Lib Int)

/-- C23 K.3.5.2.2, K.3.5.2.2p2, K.3.5.2.2p5/1, K.3.5.2.2p5/2, K.3.5.2.2p9/1 to K.3.5.2.2p9/3, K.3.5.2.2p10 -/
def tmpnam_s (s : Pointer) (maxsize : Nat) : Lib (Outcome OfLibrary) :=
  bounded "tmpnam_s" .error
    (do
      present [("s", s)]
      require (maxsize ≤ (← (greatest : Lib Nat))) "maxsize is greater than RSIZE_MAX"
      match ← (freshName : Lib (Option String)) with
      | some name =>
        let name := bytesOfText name
        require (name.length < maxsize) "maxsize isn't greater than the length of the name"
        (writeString s name : Lib Unit)
        return (0 : Int)
      | none =>
        (clear false s maxsize : Lib Unit)
        (failing "tmpnam_s" : Lib Int))
    (clear false s maxsize)

/-- C23 K.3.5.5.1. A line that is too long breaks a constraint, and is read to its end all the same (C23 K.3.5.5.1p3, K.3.5.5.1p2/1, K.3.5.5.1p2/2, K.3.5.5.1p4/1 to K.3.5.5.1p4/3, K.3.5.5.1p7/1, K.3.5.5.1p7/2). -/
def gets_s (s : Pointer) (n : Nat) : Lib (Outcome OfLibrary) := do
  let limit ← greatest
  /- The bytes of a line without its end, all that there are. -/
  let rec line : Nat → List UInt8 → Lib (List UInt8 × Bool)
    | 0, found => pure (found.reverse, false)
    | fuel + 1, found => do
      match ← getByte 0 with
      | none => return (found.reverse, true)
      | some 10 => return (found.reverse, false)
      | some byte => line fuel (byte :: found)
  let before := (← stream 0).hasError
  modifyStream 0 fun own => { own with hasError := false }
  let (text, isAtEnd) ← line (2 ^ 40) []
  let hasFailed := (← stream 0).hasError
  modifyStream 0 fun own => { own with hasError := own.hasError || before }
  bounded "gets_s" .null
    (do
      present [("s", s)] [(n ≠ 0, "n is 0"), (n ≤ limit, "n is greater than RSIZE_MAX"), (text.length < n, "the line is too long")]
      -- C23 K.3.5.5.1p5/1: nobody knows what else the array has then.
      if hasFailed || (text.isEmpty && isAtEnd) then
        (writeString s [] : Lib Unit)
        (spoilFrom false s 1 (min n (← room s)) : Lib Unit)
        return (none : Option Pointer)
      (writeString s text : Lib Unit)
      return some s)
    (do if !(← isNull s) then writeCharacters s [0])

/-! ## Formatted output and input -/

/-- To a stream (C23 K.3.5.4.2, K.3.9.2.1, K.3.5.4.2p2/1, K.3.5.4.2p4, K.3.5.4.4p2/1, K.3.5.4.4p4, K.3.5.4.4p5, K.3.5.4.9p2/1, K.3.5.4.9p5, K.3.5.4.11p2/1, K.3.5.4.11p4, K.3.5.4.11p5, K.3.9.2.1p2/1, K.3.9.2.1p5, K.3.9.2.6p2/1, K.3.9.2.6p4,
K.3.9.2.6p5, K.3.9.2.11p2/1, K.3.9.2.11p4, K.3.9.2.11p5, K.3.9.2.13p2/1, K.3.9.2.13p4, K.3.9.2.13p5, K.3.5.4.2p5). -/
def printStream (name : String) (isWide : Bool) (stream format : Pointer) (arguments : List (Value × Ty)) : Lib (Outcome OfLibrary) :=
  bounded name (.value (do return .integer (← negative "K.3.5.4.2" 5))) do
    present [("stream", stream), ("format", format)]
    let number ← (streamOf stream : Lib Nat)
    (orient number (if isWide then .wide else .byte) : Lib Unit)
    let own ← (printed isWide format arguments true : Lib Printed)
    let write (codes : List Nat) : Lib Bool := do if isWide then putWide number (codes.map Int.ofNat) else return (← put number (codes.map UInt8.ofNat)) = 0
    if let some what := own.broken then
      -- How much has come out before that nobody knows (C23 K.3.5.4.2p3, K.3.5.4.4p3, K.3.5.4.9p3, K.3.5.4.11p3, K.3.9.2.1p3, K.3.9.2.6p3, K.3.9.2.11p3, K.3.9.2.13p3).
      let _ ← ((do write (own.codes.toList.take (← ask "K.3.5.4.2" 3 (own.codes.size + 1)))) : Lib Bool)
      throw what
    let isWritten ← (write own.codes.toList : Lib Bool)
    -- As `fwprintf` does it (C23 K.3.9.2.1p4).
    if isWide && own.isEncodingError then (modifyStream number fun own => { own with hasError := true } : Lib Unit)
    if own.hasFailed || !isWritten then (negative "K.3.5.4.2" 5 : Lib Int) else return own.codes.size

/-- To an array (C23 K.3.5.4.6, K.3.5.4.7, K.3.9.2.3, K.3.9.2.4). `cuts` where a result that is too long is shortened, and no constraint is broken (C23 K.3.5.4.6p2/1, K.3.5.4.6p2/4, K.3.5.4.6p3, K.3.5.4.6p4, K.3.5.4.6p5, K.3.5.4.6p6/2,
K.3.5.4.7p2/1, K.3.5.4.7p2/4, K.3.5.4.7p3, K.3.5.4.7p4, K.3.5.4.7p5, K.3.5.4.7p6/1, K.3.5.4.13p2/1, K.3.5.4.13p2/4, K.3.5.4.13p3, K.3.5.4.13p4, K.3.5.4.13p5, K.3.5.4.13p6/1, K.3.5.4.13p6/2, K.3.5.4.14p2/1, K.3.5.4.14p2/4, K.3.5.4.14p3,
K.3.5.4.14p4, K.3.5.4.14p5, K.3.5.4.14p6/1 to K.3.5.4.14p6/3, K.3.9.2.3p2/1, K.3.9.2.3p2/4, K.3.9.2.3p3, K.3.9.2.3p4, K.3.9.2.3p5, K.3.9.2.3p6/1, K.3.9.2.3p6/2, K.3.9.2.4p2/1, K.3.9.2.4p2/4, K.3.9.2.4p3, K.3.9.2.4p4, K.3.9.2.4p5,
K.3.9.2.4p6/1, K.3.9.2.4p6/3, K.3.9.2.8p2/1, K.3.9.2.8p2/4, K.3.9.2.8p3, K.3.9.2.8p4, K.3.9.2.8p5, K.3.9.2.8p6/1, K.3.9.2.8p6/2, K.3.9.2.9p2/1, K.3.9.2.9p2/4, K.3.9.2.9p3, K.3.9.2.9p4, K.3.9.2.9p5, K.3.9.2.9p6/1 to K.3.9.2.9p6/3). -/
def printArray (name : String) (isWide cuts : Bool) (s : Pointer) (n : Nat) (format : Pointer) (arguments : List (Value × Ty)) : Lib (Outcome OfLibrary) := do
  let limit ← limitOf isWide
  let isThere := !(← isNull s) && !(← isNull format) && 0 < n && n ≤ limit
  let own ← if isThere then printed isWide format arguments true else pure { arguments := [] }
  let isEncodingError := own.hasFailed && own.broken.isNone
  -- What the two kinds return when a constraint is broken (C23 K.3.5.4.6p6/1, K.3.5.4.7p6/2, K.3.5.4.7p6/3, K.3.9.2.4p6/2).
  let isNegative : Bool := cuts || isEncodingError || (isWide && isThere && own.broken.isNone && n ≤ own.codes.size)
  bounded name (.value (do return .integer (← if isNegative then negative (if cuts then "K.3.5.4.6" else "K.3.5.4.7") 6 else pure 0)))
    (do
      present [("s", s), ("format", format)] [(n ≠ 0, "n is 0"), (n ≤ limit, "n is greater than RSIZE_MAX")]
      if let some what := own.broken then throw what
      require (!isEncodingError) "a character has no representation"
      if !cuts then require (own.codes.size < n) "the result is too long"
      let units := (own.codes.toList.take (n - 1)).map Int.ofNat ++ [0]
      let size ← (unitSize isWide : Lib Nat)
      -- C23 K.3.5.4.1p1/1, K.3.9.1p3/1
      if let some (start, length) := own.reads.find? fun (start, length) => start < s.address + units.length * size && s.address < start + length then
        (spoilOverlap { s with address := start, range := none } s length (units.length * size) : Lib Unit)
        return (own.codes.size : Int)
      (writeUnits isWide s units : Lib Unit)
      return (own.codes.size : Int))
    (clear isWide s n)

/-- Where input comes from: a stream, or a string (C23 K.3.5.4.3p2/1, K.3.5.4.3p4/1, K.3.5.4.3p6/2, K.3.9.2.2p2/1, K.3.9.2.2p4/1, K.3.9.2.2p6/2, K.3.5.4.5p2/1, K.3.5.4.5p4, K.3.5.4.5p5/1, K.3.5.4.5p5/2, K.3.5.4.8p2/1, K.3.5.4.8p4/1,
K.3.5.4.8p4/2, K.3.5.4.8p5/1, K.3.5.4.8p5/2, K.3.9.2.5p2/1, K.3.9.2.5p4/1, K.3.9.2.5p4/2, K.3.9.2.5p5/1, K.3.9.2.5p5/2, K.3.9.2.14p2/1, K.3.9.2.14p4, K.3.9.2.14p5/1, K.3.9.2.14p5/2, K.3.5.4.10p2/1, K.3.5.4.10p5/1, K.3.5.4.10p5/2,
K.3.5.4.12p2/1, K.3.5.4.12p5/1, K.3.5.4.12p5/2, K.3.5.4.15p2/1, K.3.5.4.15p5/1, K.3.5.4.15p5/2, K.3.9.2.7p2/1, K.3.9.2.7p5/1, K.3.9.2.7p5/2, K.3.9.2.10p2/1, K.3.9.2.10p5/1, K.3.9.2.10p5/2, K.3.9.2.12p2/1, K.3.9.2.12p5/1, K.3.9.2.12p5/2). -/
def scanBounded (name : String) (isWide isString : Bool) (from_ format : Pointer) (arguments : List (Value × Ty)) : Lib (Outcome OfLibrary) :=
  -- EOF (C23 K.3.5.4.3p6/1, K.3.9.2.2p6/1)
  bounded name (.value (pure (.integer (-1)))) do
    present [(if isString then "s" else "stream", from_), ("format", format)]
    let (n, broken) ← (match isWide, isString with
      | false, false => scanStream true from_ format arguments
      | false, true => scanText true from_ format arguments
      | true, false => scanWideStream true from_ format arguments
      | true, true => scanWideText true from_ format arguments : Lib (Int × Option String))
    if let some what := broken then throw what
    return n

/-- The same with a `va_list`, which nobody can count on afterwards (C23 K.3.5.4.9p4, K.3.5.4.10p4/1, K.3.5.4.10p4/2, K.3.5.4.12p4/1, K.3.5.4.12p4/2, K.3.5.4.15p4/1, K.3.5.4.15p4/2, K.3.9.2.7p4/1, K.3.9.2.7p4/2, K.3.9.2.10p4/1,
K.3.9.2.10p4/2, K.3.9.2.12p4/1, K.3.9.2.12p4/2). -/
def withArguments (ap : Pointer) (own : List (Value × Ty) → Lib (Outcome OfLibrary)) : Lib (Outcome OfLibrary) := do
  let arguments ← argumentsOf ap
  forgetList ap
  own arguments

/-- The functions of one kind: with arguments of their own, and with a list of them. -/
def formatted (name : String) (own : Pointer → List (Value × Ty) → Lib (Outcome OfLibrary)) : List Entry :=
  [entry name fun (format : Pointer) (rest : Rest) => own format rest.arguments, entry ("v" ++ name) fun (format ap : Pointer) => withArguments ap (own format)]

/-- A function with arguments of its own, and the one with a `v` in front, which has them in a `va_list`. -/
def formattedWith {α : Type} [Argument α] (name : String) (own : α → Pointer → List (Value × Ty) → Lib (Outcome OfLibrary)) : List Entry :=
  [entry name fun (first : α) (format : Pointer) (rest : Rest) => own first format rest.arguments, entry ("v" ++ name) fun (first : α) (format ap : Pointer) => withArguments ap (own first format)]

/-- The same for those that write into an array. -/
def formattedInto (name : String) (own : Pointer → Nat → Pointer → List (Value × Ty) → Lib (Outcome OfLibrary)) : List Entry :=
  [entry name fun (s : Pointer) (n : Nat) (format : Pointer) (rest : Rest) => own s n format rest.arguments, entry ("v" ++ name) fun (s : Pointer) (n : Nat) (format ap : Pointer) => withArguments ap (own s n format)]

/-- The functions of Annex K by their names (C23 K.3). -/
def entries : List Entry :=
  [entry "set_constraint_handler_s" set_constraint_handler_s, entry "abort_handler_s" abort_handler_s, entry "ignore_handler_s" ignore_handler_s, entry "memcpy_s" (copyArray "memcpy_s" false false),
    entry "memmove_s" (copyArray "memmove_s" false true), entry "wmemcpy_s" (copyArray "wmemcpy_s" true false), entry "wmemmove_s" (copyArray "wmemmove_s" true true),
    entry "strcpy_s" fun (s1 : Pointer) (s1max : Nat) (s2 : Pointer) => copyString "strcpy_s" false false s1 s1max s2 none,
    entry "strncpy_s" fun (s1 : Pointer) (s1max : Nat) (s2 : Pointer) (n : Nat) => copyString "strncpy_s" false false s1 s1max s2 (some n),
    entry "strcat_s" fun (s1 : Pointer) (s1max : Nat) (s2 : Pointer) => copyString "strcat_s" false true s1 s1max s2 none,
    entry "strncat_s" fun (s1 : Pointer) (s1max : Nat) (s2 : Pointer) (n : Nat) => copyString "strncat_s" false true s1 s1max s2 (some n),
    entry "wcscpy_s" fun (s1 : Pointer) (s1max : Nat) (s2 : Pointer) => copyString "wcscpy_s" true false s1 s1max s2 none,
    entry "wcsncpy_s" fun (s1 : Pointer) (s1max : Nat) (s2 : Pointer) (n : Nat) => copyString "wcsncpy_s" true false s1 s1max s2 (some n),
    entry "wcscat_s" fun (s1 : Pointer) (s1max : Nat) (s2 : Pointer) => copyString "wcscat_s" true true s1 s1max s2 none,
    entry "wcsncat_s" fun (s1 : Pointer) (s1max : Nat) (s2 : Pointer) (n : Nat) => copyString "wcsncat_s" true true s1 s1max s2 (some n), entry "strtok_s" (splitNext "strtok_s" false), entry "wcstok_s" (splitNext "wcstok_s" true),
    entry "strnlen_s" (lengthWithin false), entry "wcsnlen_s" (lengthWithin true), entry "memset_s" memset_s, entry "strerror_s" strerror_s, entry "strerrorlen_s" strerrorlen_s, entry "asctime_s" asctime_s, entry "ctime_s" ctime_s,
    entry "gmtime_s" (brokenTime "gmtime_s" Times.gmtime_r), entry "localtime_s" (brokenTime "localtime_s" Times.localtime_r), entry "getenv_s" getenv_s, entry "qsort_s" qsort_s, entry "bsearch_s" bsearch_s, entry "wctomb_s" wctomb_s, entry "wcrtomb_s" wcrtomb_s,
    entry "mbstowcs_s" fun (retval dst : Pointer) (dstmax : Nat) (src : Pointer) (len : Nat) => toWide "mbstowcs_s" retval dst dstmax src len none,
    entry "mbsrtowcs_s" fun (retval dst : Pointer) (dstmax : Nat) (src : Pointer) (len : Nat) (ps : Pointer) => toWide "mbsrtowcs_s" retval dst dstmax src len (some ps),
    entry "wcstombs_s" fun (retval dst : Pointer) (dstmax : Nat) (src : Pointer) (len : Nat) => toBytesOf "wcstombs_s" retval dst dstmax src len none,
    entry "wcsrtombs_s" fun (retval dst : Pointer) (dstmax : Nat) (src : Pointer) (len : Nat) (ps : Pointer) => toBytesOf "wcsrtombs_s" retval dst dstmax src len (some ps), entry "fopen_s" fopen_s, entry "freopen_s" freopen_s,
    entry "tmpfile_s" tmpfile_s, entry "tmpnam_s" tmpnam_s, entry "gets_s" gets_s]
    ++ formattedWith "fprintf_s" (printStream "fprintf_s" false) ++ formattedWith "fwprintf_s" (printStream "fwprintf_s" true)
    ++ formatted "printf_s" (fun format arguments => do printStream "printf_s" false (← standard 1) format arguments) ++ formatted "wprintf_s" (fun format arguments => do printStream "wprintf_s" true (← standard 1) format arguments)
    ++ formattedInto "snprintf_s" (printArray "snprintf_s" false true) ++ formattedInto "sprintf_s" (printArray "sprintf_s" false false) ++ formattedInto "snwprintf_s" (printArray "snwprintf_s" true true)
    ++ formattedInto "swprintf_s" (printArray "swprintf_s" true false) ++ formattedWith "fscanf_s" (scanBounded "fscanf_s" false false) ++ formattedWith "sscanf_s" (scanBounded "sscanf_s" false true)
    ++ formattedWith "fwscanf_s" (scanBounded "fwscanf_s" true false) ++ formattedWith "swscanf_s" (scanBounded "swscanf_s" true true)
    ++ formatted "scanf_s" (fun format arguments => do scanBounded "scanf_s" false false (← standard 0) format arguments) ++ formatted "wscanf_s" (fun format arguments => do scanBounded "wscanf_s" true false (← standard 0) format arguments)

end IsoC.Library.Bounds
