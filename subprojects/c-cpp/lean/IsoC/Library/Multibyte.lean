import IsoC.Library.Basic

/-!
# Multibyte and wide characters

C23 7.24.8, 7.24.9, 7.30.2 and 7.31.6: the two ways to write a character, and how one comes from the one to the other, by the encoding of the current locale. The state of a conversion is what has been read of a character that isn't whole yet; no
encoding here has shift states (C23 5.3.2p2).
-/

namespace IsoC.Library

/-- `wchar_t` (C23 7.21.1p3). -/
def wideType : Lib Ty := return .integer (← profile).integers.wideCharacters

/-- A wide character as a number of the encoding; a negative value is none. -/
def codeOf (n : Int) : Nat := if n < 0 then 2 ^ 32 + n.toNat else n.toNat

/-- All characters of some bytes, or none where they aren't valid ones. -/
def decodeAll (locale : Locale) (bytes : List UInt8) : Option (List Nat) :=
  let rec go : Nat → List UInt8 → List Nat → Option (List Nat)
    | 0, _, found => some found.reverse
    | _, [], found => some found.reverse
    | fuel + 1, bytes, found =>
      match locale.decode bytes with
      | .complete wide length => go fuel (bytes.drop length) (wide :: found)
      | _ => none
  go (bytes.length + 1) bytes []

/-! ## The states that a program has -/

/-- Where a conversion state is. -/
def placeOfState (pointer : Pointer) : Lib (Nat × Nat) := inMemory (Memory.locate pointer 1)

/-- A state is used for a conversion into the one or the other direction. One that was used for the other one, or in another locale, has no meaning here unless all of it is zero (C23 7.31.6.1p3/3, 7.31.6.1p3/4). -/
def useState (pointer : Pointer) (isToWide : Bool) : Lib Unit := do
  let place ← placeOfState pointer
  let name := (← localeOf .ctype).name
  if let some (direction, locale) := (← data).shifts[place]? then
    let .integer count ← loadMember pointer "__iso_shift" "__iso_count" | unsupported "7.31.6.1" 3
    let .integer value ← loadMember pointer "__iso_shift" "__iso_value" | unsupported "7.31.6.1" 3
    if (count ≠ 0 || value ≠ 0) && (direction ≠ isToWide || locale ≠ name) then undefined "7.31.6.1" 3
  modifyData fun data => { data with shifts := data.shifts.insert place (isToWide, name) }

/-- The bytes that an `mbstate_t` has (C23 7.31.1p3/3, 7.31.6.1p3/1, 7.31.6.1p3/2, 7.31.6.1p4/1, 7.31.6.1p4/2): how many, and these. -/
def stateOf (pointer : Pointer) : Lib (List UInt8) := do
  let .integer count ← loadMember pointer "__iso_shift" "__iso_count" | unsupported "7.31.6.1" 1
  let .integer value ← loadMember pointer "__iso_shift" "__iso_value" | unsupported "7.31.6.1" 1
  -- C23 7.31.6.1p3/4: one that another function has made has no meaning here.
  if count < 0 || 4 < count then undefined "7.31.6.1" 3
  return (List.range count.toNat).map fun i => UInt8.ofNat (value.toNat / 256 ^ i % 256)

/-- A conversion state has read these bytes of a character. -/
def setState (pointer : Pointer) (bytes : List UInt8) : Lib Unit := do
  storeMember pointer "__iso_shift" "__iso_count" (.integer bytes.length)
  storeMember pointer "__iso_shift" "__iso_value" (.integer (bytes.foldr (fun byte n => byte.toNat + 256 * n) 0 : Nat))

/-- Behind an encoding error a state is any one that there is, and nobody knows which (C23 7.31.6.4.3p4/5, 7.31.6.5.2p4/1, 7.30.2.2p4/6, 7.30.2.3p4/2, 7.30.2.4p4/6, 7.30.2.5p4/2, 7.30.2.6p4/6, 7.30.2.7p4/2): the initial one, one of at most so many units
of a character, or that from before. Where wide characters are converted to multibyte ones no encoding here has another one than the initial state (C23 7.31.6.4.4p4/2, 7.31.6.5.3p4/1, K.3.9.4.1.2p6/1, K.3.9.4.2.3p6/1). -/
def loseState (most size : Nat) (isState : List Nat → Bool) (setTo : List Nat → Lib Unit) (before : List Nat) (place : Place) : Lib Unit := do
  let count := size ^ most
  let chosen ← if most = 0 && before.isEmpty then pure 0 else ask place.clause place.paragraph (most * count + 2)
  let units := (List.range ((chosen - 1) / count + 1)).map fun i => (chosen - 1) % count / size ^ i % size
  setTo (if chosen = 0 then [] else if chosen = most * count + 1 then before else if isState units then units else [])

/-- The same for the bytes of a character that isn't whole. -/
def loseBytes (locale : Locale) (state : Pointer) (before : List UInt8) (place : Place) : Lib Unit := do
  let isState (units : List Nat) : Bool := match locale.decode (units.map UInt8.ofNat) with | .incomplete => true | _ => false
  loseState (min 3 (locale.longest - 1)) 256 isState (fun units => setState state (units.map UInt8.ofNat)) (before.map (·.toNat)) place

/-- The state that a function works with: that of the program, or its own one (C23 7.31.6.4.1p1/1). An own one is an object that begins in the initial state (C23 7.30.2.1p1/1, 7.30.2.1p1/2, 7.31.6.1p2, 7.31.6.5.1p1/1, 7.31.6.5.1p1/2,
7.31.6.4.1p2). -/
def stateFor (name : String) (pointer : Pointer) (clause : String := "7.31.6.4.1") : Lib Pointer := do
  if !(← isNull pointer) then return pointer
  let isOfThread := (← profile).library.statesPerThread
  let thread := (← get).current
  let name := if isOfThread then s!"{name} {thread}" else name
  -- C23 7.31.6.4.1p1/2
  if !isOfThread then alone name clause 1
  match (← data).own[name]? with
  | some number => inMemory (Memory.start number)
  | none =>
    let some number := (← types).tags.records.findIdx? fun own => own.tag = some "__iso_shift" && own.members.isSome | unsupported "7.31.6.4.1" 1
    let type : Ty := .record number
    ownObject name type (List.replicate ((← types).size type) (.value 0))

/-! ## Conversions -/

/-- What one call of a conversion finds (C23 7.31.6.4.3p4). -/
inductive Conversion where
  /-- A whole character: its value, and how many bytes of these it takes. -/
  | whole (wide length : Nat)
  /-- All bytes are only the beginning of one. -/
  | part
  | wrong
deriving Repr, Inhabited

/-- The next character of some bytes behind those of a state (C23 7.24.8.1p1/1). -/
def nextOf (locale : Locale) (before bytes : List UInt8) : Conversion :=
  match locale.decode (before ++ bytes) with
  | .complete wide length => .whole wide (length - before.length)
  | .incomplete => .part
  | .invalid => .wrong

/-- At most so many bytes from a pointer on, and none behind a null character or behind what is there. Reading more than there is has no meaning, unless a character is whole before. -/
def bytesFor (locale : Locale) (before : List UInt8) (pointer : Pointer) (most : Nat) : Lib (List UInt8) := do
  let rec go : Nat → Nat → List UInt8 → Lib (List UInt8)
    | 0, _, found => pure found
    | fuel + 1, at_, found => do
      if most ≤ at_ then return found
      match locale.decode (before ++ found) with
      | .incomplete =>
        let more ← readCharacters (← inMemory (Memory.move pointer at_)) 1
        go fuel (at_ + 1) (found ++ more)
      | _ => return found
  go (min most (locale.longest + 1)) 0 []

/-- The state of a function that has one inside: a null pointer makes it the initial one, and behind a change of the locale nobody can count on it (C23 7.24.8.1p1/2, 7.24.8.1p2, K.3.6.5.1p1/5, 7.24.8.1p1/3, 7.24.8.1p1/4, 7.24.8.1p1/6). -/
def useInternal (name : String) (isReset : Bool) (place : Place) : Lib Unit := do
  let library := (← profile).library
  let thread := (← get).current
  let name := if library.statesPerThread then s!"{name} {thread}" else name
  -- C23 7.24.8.1p1/6
  if !library.statesPerThread && !library.statesAreAlone then alone name place.clause 1
  if isReset then modifyData fun data => { data with isStale := fun own => own ≠ name && data.isStale own }
  else if (← data).isStale name then throw (Stop.undefined place)

/-- C23 7.24.8.3. No encoding here depends on a state (C23 7.24.8.1p1/5, 7.24.8.3p2/1 to 7.24.8.3p2/3, 7.24.8.3p4/1, 7.24.8.3p4/2, 7.24.8.3p5). -/
def mbtowc (pwc s : Pointer) (n : Nat) : Lib Int := do
  useInternal "mbtowc" (← isNull s) ⟨"7.24.8.1", 2⟩
  if ← isNull s then return 0
  let locale ← localeOf .ctype
  match nextOf locale [] (← bytesFor locale [] s n) with
  | .whole wide length =>
    if !(← isNull pwc) then store pwc (← wideType) (.integer wide)
    return if wide = 0 then 0 else length
  | .part => return -1
  | .wrong => fail "EILSEQ"; return -1

/-- C23 7.24.8.2, 7.24.8.2p2/1, 7.24.8.2p2/2, 7.24.8.2p3/1, 7.24.8.2p3/2: as `mbtowc` behind a call with a null pointer, and that has its state as before. -/
def mblen (s : Pointer) (n : Nat) : Lib Int := do
  let before := (← data).isStale
  let _ ← mbtowc (← null) (← null) 0
  let result ← mbtowc (← null) s n
  modifyData fun data => { data with isStale := before }
  return result

/-- C23 7.24.8.4, 7.24.8.4p2/1 to 7.24.8.4p2/3, 7.24.8.4p4/1, 7.24.8.4p4/2, 7.24.8.4p5 -/
def wctomb (s : Pointer) (wc : Int) : Lib Int := do
  useInternal "wctomb" (← isNull s) ⟨"7.24.8.1", 2⟩
  if ← isNull s then return 0
  match (← localeOf .ctype).encode (codeOf wc) with
  | some bytes => writeCharacters s bytes; return bytes.length
  | none => fail "EILSEQ"; return -1

/-- C23 7.31.6.4.3: −1 and −2 are as `size_t`. -/
def most : Lib Nat := return ((← profile).integers.greatestOf (← profile).integers.sizes).toNat

/-- C23 7.31.6.4.3p2/1 to 7.31.6.4.3p2/3, 7.31.6.4.3p3/1 to 7.31.6.4.3p3/3, 7.31.6.4.3p4/1 to 7.31.6.4.3p4/4 -/
def mbrtowcOf (own : String) (pwc s : Pointer) (n : Nat) (ps : Pointer) : Lib Nat := do
  let state ← stateFor own ps
  useState state true
  let locale ← localeOf .ctype
  let before ← stateOf state
  -- C23 7.31.6.4.3p2
  let hasString := !(← isNull s)
  let pwc ← if hasString then pure pwc else null
  let bytes ← if hasString then bytesFor locale before s n else pure [0]
  match nextOf locale before bytes with
  | .whole wide length =>
    if !(← isNull pwc) then store pwc (← wideType) (.integer wide)
    setState state []
    return if wide = 0 then 0 else length
  | .part =>
    setState state (before ++ bytes)
    return (← most) - 1
  | .wrong =>
    fail "EILSEQ"
    loseBytes locale state before ⟨"7.31.6.4.3", 4⟩
    return (← most)

/-- C23 7.31.6.4.3 -/
def mbrtowc := mbrtowcOf "mbrtowc"

/-- C23 7.31.6.4.2, 7.31.6.4.2p2/1 to 7.31.6.4.2p2/3, 7.31.6.4.2p3/1, 7.31.6.4.2p3/2 -/
def mbrlen (s : Pointer) (n : Nat) (ps : Pointer) : Lib Nat := do mbrtowcOf "mbrlen" (← null) s n ps

/-- C23 7.31.6.4.4, 7.31.6.4.4p2/1 to 7.31.6.4.4p2/3, 7.31.6.4.4p3/1, 7.31.6.4.4p3/2, 7.31.6.4.4p4/1 -/
def wcrtomb (s : Pointer) (wc : Int) (ps : Pointer) : Lib Nat := do
  let state ← stateFor "wcrtomb" ps
  useState state false
  let _ ← stateOf state
  -- C23 7.31.6.4.4p2
  if ← isNull s then setState state []; return 1
  match (← localeOf .ctype).encode (codeOf wc) with
  | some bytes => writeCharacters s bytes; setState state []; return bytes.length
  | none => fail "EILSEQ"; return (← most)

/-- C23 7.31.6.3.1, 7.31.6.3.1p2, 7.31.6.3.1p3 -/
def mbsinit (ps : Pointer) : Lib Int := do
  if (← isNull ps) || (← stateOf ps).isEmpty then notZero "7.31.6.3.1" 3 else return 0

/-- C23 7.31.6.2.1, 7.31.6.2.1p2, 7.31.6.2.1p3/1, 7.31.6.2.1p3/2 -/
def btowc (c : Int) : Lib Int := do
  if c = -1 then wideEnd else
  match (← localeOf .ctype).decode [UInt8.ofNat (c % 256).toNat] with
  | .complete wide _ => return wide
  | _ => wideEnd

/-- C23 7.31.6.2.2, 7.31.6.2.2p2, 7.31.6.2.2p3/1, 7.31.6.2.2p3/2 -/
def wctob (c : Int) : Lib Int := do
  match (← localeOf .ctype).encode (codeOf c) with
  | some [byte] => return byte.toNat
  | _ => return -1

/-! ## Strings -/

/-- How a conversion of a string ends. -/
inductive Ending where
  /-- At a null character, which was converted too. -/
  | atNull
  /-- As many were stored as there is room for. -/
  | full
  /-- At something that is no character. -/
  | wrong
deriving DecidableEq, Repr, Inhabited

/-- A string of bytes as wide characters, at most so many of them where they are stored (C23 7.24.9.2p2/2, 7.24.9.2p2/3, 7.31.6.5.2p2/5, 7.24.9.1p1): those, how many bytes they took, and how it ended. -/
def wideFrom (locale : Locale) (before : List UInt8) (s : Pointer) (limit : Option Nat) : Lib (List Nat × Nat × Ending) := do
  let rec go : Nat → Nat → List UInt8 → List Nat → Lib (List Nat × Nat × Ending)
    | 0, at_, _, found => pure (found.reverse, at_, .full)
    | fuel + 1, at_, before, found => do
      if limit.any (· ≤ found.length) then return (found.reverse, at_, .full)
      let bytes ← bytesFor locale before (← inMemory (Memory.move s at_)) (locale.longest + 1)
      match nextOf locale before bytes with
      | .whole 0 _ => return (found.reverse, at_, .atNull)
      | .whole wide length => go fuel (at_ + length) [] (wide :: found)
      | _ => return (found.reverse, at_, .wrong)
  go (2 ^ 40) 0 before []

/-- The other way round: the bytes of wide characters, never more than there is room for (C23 7.24.9.3p2/2, 7.31.6.5.3p2/5), how many wide characters they are, and how it ended. -/
def bytesFrom (locale : Locale) (s : Pointer) (limit : Option Nat) : Lib (List UInt8 × Nat × Ending) := do
  let type ← wideType
  let size := (← types).size type
  let rec go : Nat → Nat → List UInt8 → Lib (List UInt8 × Nat × Ending)
    | 0, at_, found => pure (found, at_, .full)
    | fuel + 1, at_, found => do
      if limit.any (· ≤ found.length) then return (found, at_, .full)
      let .integer wc ← load (← inMemory (Memory.move s (at_ * size))) type | unsupported "7.24.9.3" 2
      if wc = 0 then return (found, at_, .atNull)
      match locale.encode (codeOf wc) with
      | some bytes => if limit.any (· < found.length + bytes.length) then return (found, at_, .full) else go fuel (at_ + 1) (found ++ bytes)
      | none => return (found, at_, .wrong)
  go (2 ^ 40) 0 []

/-- C23 7.24.9.2, 7.24.9.2p2/1, 7.24.9.2p3/1, 7.24.9.2p3/2, 7.24.9.2p4/2 -/
def mbstowcs (pwcs s : Pointer) (n : Nat) : Lib Nat := do
  let (found, read, ending) ← wideFrom (← localeOf .ctype) [] s (some n)
  let units := found ++ (if ending = Ending.atNull then [0] else [])
  if overlap pwcs s (units.length * (← types).size (← wideType)) (read + 1) then undefined "7.24.9.2" 3
  writeWide pwcs (units.map Int.ofNat)
  -- What stands in front of something that is no character is there already (C23 7.24.9.2p4/1).
  if ending = Ending.wrong then fail "EILSEQ"; return (← most)
  return found.length

/-- C23 7.24.9.3, 7.24.9.3p2/1, 7.24.9.3p4/2, 7.24.9.3p3 -/
def wcstombs (s pwcs : Pointer) (n : Nat) : Lib Nat := do
  let (found, read, ending) ← bytesFrom (← localeOf .ctype) pwcs (some n)
  let bytes := found ++ (if ending = Ending.atNull then [0] else [])
  if overlap s pwcs bytes.length ((read + 1) * (← types).size (← wideType)) then undefined "7.24.9.3" 3
  writeCharacters s bytes
  -- C23 7.24.9.3p4/1
  if ending = Ending.wrong then fail "EILSEQ"; return (← most)
  return found.length

/-- C23 7.31.6.5.2: `src` is where the string is, and then where it goes on, or a null pointer behind its end (C23 7.31.6.5.1p2/1, 7.31.6.5.1p2/2, 7.31.6.5.2p2/1 to 7.31.6.5.2p2/4, 7.31.6.5.2p3/1, 7.31.6.5.2p3/2, 7.31.6.5.2p4/2). -/
def mbsrtowcs (dst src : Pointer) (len : Nat) (ps : Pointer) : Lib Nat := do
  let state ← stateFor "mbsrtowcs" ps
  useState state true
  let before ← stateOf state
  let type : Ty := .pointer (.qualified { isConst := true } .char)
  let .pointer s ← load src type | unsupported "7.31.6.5.2" 2
  let isStoring := !(← isNull dst)
  let locale ← localeOf .ctype
  let (found, read, ending) ← wideFrom locale before s (if isStoring then some len else none)
  -- C23 7.31.1p7
  if isStoring && overlap dst s ((found.length + 1) * (← types).size (← wideType)) (read + 1) then undefined "7.31.1" 7
  if isStoring then
    writeWide dst ((found ++ (if ending = Ending.atNull then [0] else [])).map Int.ofNat)
    let next ← if ending = Ending.atNull then pure (nullPointer (← profile)) else .pointer <$> inMemory (Memory.move s read)
    store src type next
    -- Where there was no room for anything, nothing was converted, and the state is as it was.
    if 0 < read || ending = Ending.atNull then setState state []
  if ending = Ending.wrong then
    fail "EILSEQ"
    loseBytes locale state before ⟨"7.31.6.5.2", 4⟩
    return (← most)
  return found.length

/-- C23 7.31.6.5.3, 7.31.6.5.3p2/1 to 7.31.6.5.3p2/4, 7.31.6.5.3p3/1, 7.31.6.5.3p3/2, 7.31.6.5.3p4/2 -/
def wcsrtombs (dst src : Pointer) (len : Nat) (ps : Pointer) : Lib Nat := do
  let state ← stateFor "wcsrtombs" ps
  useState state false
  let _ ← stateOf state
  let wide ← wideType
  let type : Ty := .pointer (.qualified { isConst := true } wide)
  let .pointer s ← load src type | unsupported "7.31.6.5.3" 2
  let isStoring := !(← isNull dst)
  let (found, read, ending) ← bytesFrom (← localeOf .ctype) s (if isStoring then some len else none)
  -- C23 7.31.1p7
  if isStoring && overlap dst s (found.length + 1) ((read + 1) * (← types).size wide) then undefined "7.31.1" 7
  if isStoring then
    writeCharacters dst (found ++ (if ending = Ending.atNull then [0] else []))
    let next ← if ending = Ending.atNull then pure (nullPointer (← profile)) else .pointer <$> inMemory (Memory.move s (read * (← types).size wide))
    store src type next
  if ending = Ending.wrong then fail "EILSEQ"; return (← most)
  return found.length

/-- C23 7.24.1p4/9 -/
def mbCurMax : Lib Nat := return (← localeOf .ctype).longest

/-! ## <uchar.h> -/

/-- C23 7.30.2.2, 7.30.2.4 and 7.30.2.6: a character as units of UTF-8, UTF-16 or UTF-32, of which each call gives one. What is left of them is in the state, beside the bytes: as a count from 8 on, and the character (C23 7.30.2.1p2/2,
7.30.2.2p2/1 to 7.30.2.2p2/3, 7.30.2.2p3/1, 7.30.2.2p3/2, 7.30.2.2p3/4, 7.30.2.2p4/1 to 7.30.2.2p4/5, 7.30.2.4p2/1 to 7.30.2.4p2/3, 7.30.2.4p3/1, 7.30.2.4p3/2, 7.30.2.4p3/4, 7.30.2.4p4/1 to 7.30.2.4p4/5, 7.30.2.6p2/1 to 7.30.2.6p2/3,
7.30.2.6p3/1 to 7.30.2.6p3/4, 7.30.2.6p4/1 to 7.30.2.6p4/5). -/
def toUnits (unitType : Ty) (units : Nat → List Nat) (name : String) (place : Place) (pc s : Pointer) (n : Nat) (ps : Pointer) : Lib Nat := do
  let state ← stateFor name ps "7.30.2.1"
  useState state true
  -- Without a string it is a call for a null character, and where that goes is no matter (C23 7.30.2.2p2, 7.30.2.4p2, 7.30.2.6p2).
  let hasString := !(← isNull s)
  let pc ← if hasString then pure pc else null
  let .integer count ← loadMember state "__iso_shift" "__iso_count" | unsupported "7.30.2.1" 1
  if 8 ≤ count then
    -- The next one of a character that is read already (C23 7.30.2.2p3/3, 7.30.2.4p3/3).
    let .integer value ← loadMember state "__iso_shift" "__iso_value" | unsupported "7.30.2.1" 1
    let all := units value.toNat
    let at_ := count.toNat - 8
    if !(← isNull pc) then store pc unitType (.integer (all.getD at_ 0))
    if at_ + 1 < all.length then storeMember state "__iso_shift" "__iso_count" (.integer (at_ + 9))
    else setState state []
    return (← most) - 2
  let locale ← localeOf .ctype
  let before ← stateOf state
  let bytes ← if hasString then bytesFor locale before s n else pure [0]
  -- None of these encodings has a character behind the last one of Unicode (C23 7.30.2.1p2/1).
  let next := nextOf locale before bytes
  let isBeyond : Bool := match next with | .whole wide _ => decide (0x110000 ≤ wide) | _ => false
  match if isBeyond then Conversion.wrong else next with
  | .whole wide length =>
    let all := units wide
    if !(← isNull pc) then store pc unitType (.integer (all.headD 0))
    setState state []
    if 1 < all.length then
      storeMember state "__iso_shift" "__iso_count" (.integer 9)
      storeMember state "__iso_shift" "__iso_value" (.integer wide)
    return if wide = 0 then 0 else length
  | .part => setState state (before ++ bytes); return (← most) - 1
  | .wrong => fail "EILSEQ"; loseBytes locale state before place; return (← most)

/-- A character from units that come one by one (C23 7.30.2.3, 7.30.2.5 and 7.30.2.7): `none` where they are no character, and `some none` where more of them are needed. What has come is in the state, with a count from 16 on (C23
7.30.2.3p2/1, 7.30.2.3p2/3, 7.30.2.3p3/1, 7.30.2.3p3/2, 7.30.2.3p4/1, 7.30.2.5p2/1, 7.30.2.5p2/3, 7.30.2.5p3/1, 7.30.2.5p3/2, 7.30.2.5p4/1, 7.30.2.7p2/1, 7.30.2.7p2/3, 7.30.2.7p3/1, 7.30.2.7p4/1). -/
def fromUnits (whole : List Nat → Option (Option Nat)) (size longest : Nat) (name : String) (place : Place) (s : Pointer) (unit : Int) (ps : Pointer) : Lib Nat := do
  let state ← stateFor name ps "7.30.2.1"
  useState state false
  let keep (units : List Nat) : Lib Unit := do
    storeMember state "__iso_shift" "__iso_count" (.integer (if units.isEmpty then 0 else 16 + units.length : Nat))
    storeMember state "__iso_shift" "__iso_value" (.integer (units.foldr (fun unit n => unit + size * n) 0 : Nat))
  -- A null character ends whatever has come before it (C23 7.30.2.3p2/2, 7.30.2.3p3/3, 7.30.2.5p2/2, 7.30.2.5p3/3, 7.30.2.7p2/2, 7.30.2.7p3/2).
  if (← isNull s) || unit = 0 then
    if !(← isNull s) then writeCharacters s [0]
    setState state []
    return 1
  let .integer count ← loadMember state "__iso_shift" "__iso_count" | unsupported "7.30.2.1" 1
  let .integer value ← loadMember state "__iso_shift" "__iso_value" | unsupported "7.30.2.1" 1
  let before := if 16 ≤ count then (List.range (count.toNat - 16)).map fun i => value.toNat / size ^ i % size else []
  let all := before ++ [unit.toNat]
  let wrong : Lib Nat := do
    fail "EILSEQ"
    loseState longest size (fun units => whole units = some none) keep before place
    most
  match whole all with
  | some none => keep all; return 0
  | some (some c) =>
    match (← localeOf .ctype).encode c with
    | some bytes => writeCharacters s bytes; setState state []; return bytes.length
    | none => wrong
  | none => wrong

/-- The units of a character in UTF-8, and in UTF-16 (C23 7.30.1p3). -/
def utf8Units (c : Nat) : List Nat := ((Locale.encodeUtf8 c).getD []).map (·.toNat)
def utf16Units (c : Nat) : List Nat := if c < 0x10000 then [c] else [0xd800 + (c - 0x10000) / 1024, 0xdc00 + (c - 0x10000) % 1024]

def mbrtoc8 : Pointer → Pointer → Nat → Pointer → Lib Nat := toUnits .unsignedChar utf8Units "mbrtoc8" ⟨"7.30.2.2", 4⟩
def mbrtoc16 (pc s : Pointer) (n : Nat) (ps : Pointer) : Lib Nat := do toUnits (.integer (← profile).integers.characters16) utf16Units "mbrtoc16" ⟨"7.30.2.4", 4⟩ pc s n ps
def mbrtoc32 (pc s : Pointer) (n : Nat) (ps : Pointer) : Lib Nat := do toUnits (.integer (← profile).integers.characters32) (fun c => [c]) "mbrtoc32" ⟨"7.30.2.6", 4⟩ pc s n ps

/-- UTF-8 as ISO/IEC 10646 has it, whose last character is U+10FFFF: nothing that begins with more than that can become one (C23 7.30.2.1p2/1). -/
def utf8Of (bytes : List Nat) : Option (Option Nat) :=
  let isBeyond := match bytes with | [] => false | [a] => 0xf5 ≤ a | a :: b :: _ => 0xf5 ≤ a || (a = 0xf4 && 0x90 ≤ b)
  match Locale.decodeUtf8 (bytes.map UInt8.ofNat) with
  | .complete c _ => if isBeyond then none else some (some c)
  | .incomplete => if isBeyond then none else some none
  | .invalid => none

def c8rtomb : Pointer → Int → Pointer → Lib Nat := fromUnits utf8Of 256 3 "c8rtomb" ⟨"7.30.2.3", 4⟩

def c16rtomb : Pointer → Int → Pointer → Lib Nat :=
  fromUnits (fun all => match all with
    | [a] => if 0xd800 ≤ a && a < 0xdc00 then some none else if 0xdc00 ≤ a && a < 0xe000 then none else some (some a)
    | [a, b] => if 0xdc00 ≤ b && b < 0xe000 then some (some (0x10000 + (a - 0xd800) * 1024 + (b - 0xdc00))) else none
    | _ => none) 65536 1 "c16rtomb" ⟨"7.30.2.5", 4⟩

def c32rtomb : Pointer → Int → Pointer → Lib Nat := fromUnits (fun all => (all.head?.filter (· < 0x110000)).map some) (2 ^ 32) 0 "c32rtomb" ⟨"7.30.2.7", 4⟩

/-- The functions for multibyte characters by their names (C23 7.24.8, 7.24.9, 7.30, 7.31.6). -/
def multibyteEntries : List Entry :=
  [entry "mblen" mblen, entry "mbtowc" mbtowc, entry "wctomb" wctomb, entry "mbstowcs" mbstowcs, entry "wcstombs" wcstombs, entry "__iso_mb_cur_max" mbCurMax, entry "btowc" btowc, entry "wctob" wctob, entry "mbsinit" mbsinit,
    entry "mbrlen" mbrlen, entry "mbrtowc" mbrtowc, entry "wcrtomb" wcrtomb, entry "mbsrtowcs" mbsrtowcs, entry "wcsrtombs" wcsrtombs, entry "mbrtoc8" mbrtoc8, entry "c8rtomb" c8rtomb, entry "mbrtoc16" mbrtoc16,
    entry "c16rtomb" c16rtomb, entry "mbrtoc32" mbrtoc32, entry "c32rtomb" c32rtomb]

end IsoC.Library
