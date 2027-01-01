import IsoC.Library.Print

/-!
# Formatted input

C23 7.23.6.3 and the functions that are equivalent to it, for bytes and for wide characters (C23 7.31.2.3). The input is a function from a place to the character there, since all that a stream will give is known, and a directive takes some of it.
-/

namespace IsoC.Library

open Floating (Number)

/-- What is read: the character at each place, and whether it is an encoding error that ends it (C23 7.23.6.3p4/3). -/
structure Source where
  get : Nat → Option Nat
  hasError : Bool := false

/-- Where the directives are. -/
structure Scanned where
  place : Nat := 0
  arguments : List (Value × Ty)
  /-- How many items have been assigned, and whether a conversion has come to its end (C23 7.23.6.3p16). -/
  assigned : Nat := 0
  hasConverted : Bool := false
  isOver : Bool := false
  /-- Whether the last failure was one of the input. -/
  isInputFailure : Bool := false
  /-- Places of the program that were written, by address and length (C23 7.23.6.8p2/3). -/
  writes : List (Nat × Nat) := []
  /-- Whether it is for a function of Annex K, and which of its runtime constraints is broken (C23 K.3.5.4.3p2). -/
  isBounded : Bool := false
  broken : Option String := none
deriving Inhabited

abbrev Scan := StateT Scanned Lib

/-- What was read of a number so far, and whether it is one already. -/
structure NumberItem where
  length : Nat
  isWhole : Bool

/-- How many characters are the longest beginning of an integer constant in a base, and whether they are one (C23 7.23.6.3p9/2, 7.24.2.8p3). -/
def integerItem (base : Nat) (next : Nat → Option Nat) : NumberItem :=
  let signs := match next 0 with | some 43 | some 45 => 1 | _ => 0
  let rec digits (base : Nat) (fuel at_ : Nat) : Nat :=
    match fuel with
    | 0 => at_
    | fuel + 1 => if (next at_).any (isDigitOf base) then digits base fuel (at_ + 1) else at_
  let plain (base : Nat) : NumberItem := let stop := digits base (2 ^ 40) signs; ⟨stop, signs < stop⟩
  if next signs = some 48 then
    match (next (signs + 1)).map lowered with
    | some 120 => if base = 0 || base = 16 then let stop := digits 16 (2 ^ 40) (signs + 2); ⟨stop, signs + 2 < stop⟩ else plain (if base = 0 then 8 else base)
    | some 98 => if base = 0 || base = 2 then let stop := digits 2 (2 ^ 40) (signs + 2); ⟨stop, signs + 2 < stop⟩ else if base = 16 then plain 16 else plain (if base = 0 then 8 else base)
    | _ => plain (if base = 0 then 8 else base)
  else plain (if base = 0 then 10 else base)

/-- The same for a floating constant, an infinity or a NaN (C23 7.24.2.6p3). -/
def floatingItem (next : Nat → Option Nat) : NumberItem :=
  let signs := match next 0 with | some 43 | some 45 => 1 | _ => 0
  let rec run (holds : Nat → Bool) (fuel at_ : Nat) : Nat :=
    match fuel with
    | 0 => at_
    | fuel + 1 => if (next at_).any holds then run holds fuel (at_ + 1) else at_
  let all (holds : Nat → Bool) (at_ : Nat) : Nat := run holds (2 ^ 40) at_
  -- How many letters of a word are there.
  let word (text : String) (at_ : Nat) : Nat := ((codes text).zipIdx.takeWhile fun (c, i) => (next (at_ + i)).map lowered = some c).length
  match (next signs).map lowered with
  | some 105 =>
    let count := word "infinity" signs
    ⟨signs + count, count = 3 || count = 8⟩
  | some 110 =>
    let count := word "nan" signs
    if count < 3 then ⟨signs + count, false⟩
    else if next (signs + 3) = some 40 then
      let stop := all (fun c => Locale.isAlnum c || c = 95) (signs + 4)
      if next stop = some 41 then ⟨stop + 1, true⟩ else ⟨stop, false⟩
    else ⟨signs + 3, true⟩
  | _ =>
    let isHexadecimal := next signs = some 48 && (next (signs + 1)).map lowered = some 120
    let start := if isHexadecimal then signs + 2 else signs
    let isDigit := isDigitOf (if isHexadecimal then 16 else 10)
    let whole := all isDigit start
    let (stop, count) := if next whole = some 46 then let stop := all isDigit (whole + 1); (stop, whole - start + (stop - whole - 1)) else (whole, whole - start)
    if count = 0 then ⟨stop, false⟩
    else if (next stop).map lowered = some (if isHexadecimal then 112 else 101) then
      let digits := match next (stop + 1) with | some 43 | some 45 => stop + 2 | _ => stop + 1
      let last := all Locale.isDigit digits
      ⟨last, digits < last⟩
    else ⟨stop, true⟩

/-- A directive of a conversion (C23 7.23.6.3p3, 7.31.2.3p3). -/
structure Directive where
  isSuppressed : Bool := false
  width : Option Nat := none
  modifier : String := ""
  letter : Nat := 0
  /-- For `[`: the characters between the brackets, and whether it is for all others (C23 7.23.6.3p12/36). -/
  set : List Nat := []
  isOther : Bool := false
deriving Repr, Inhabited

/-- Whether a character is in a list between brackets. A `-` between two others is for all from the one to the other one, as with glibc (C23 7.23.6.3p12/38). -/
def isInSet (c : Nat) : List Nat → Bool
  | a :: 45 :: b :: rest => (a ≤ c && c ≤ b) || isInSet c rest
  | a :: rest => a = c || isInSet c rest
  | [] => false

/-- The set behind `[`, and what stands behind it (C23 7.23.6.3p12/35 to 7.23.6.3p12/37). -/
def setAt (codes : List Nat) : Option (Bool × List Nat × List Nat) :=
  let (isOther, rest) := match codes with | 94 :: rest => (true, rest) | rest => (false, rest)
  let (front, rest) := match rest with | 93 :: rest => ([93], rest) | rest => ([], rest)
  let own := rest.takeWhile (· ≠ 93)
  match rest.drop own.length with
  | 93 :: rest => some (isOther, front ++ own, rest)
  | _ => none

/-- A directive ends everything (C23 7.23.6.3p4/2). -/
def stopScan (isInput : Bool) : Scan Unit :=
  modify fun own => { own with isOver := true, isInputFailure := isInput }

/-- The next argument, a pointer to an object of a type (C23 7.23.6.3p12/1). -/
def target (holds : Tags → Ty → Bool) : Scan (Pointer × Ty) := do
  match (← get).arguments with
  | [] => undefined "7.23.6.3" 2
  | (value, .pointer to) :: rest =>
    -- C23 7.23.6.3p10/4
    if !holds (← (types : Lib Types)).tags to.unqualified then undefined "7.23.6.3" 10
    modify fun own => { own with arguments := rest }
    let own ← (Argument.of value : Lib Pointer)
    if (← get).isBounded && (← (isNull own : Lib Bool)) then
      -- C23 K.3.5.4.3p2/2
      modify fun own => { own with isOver := true, broken := some "an argument for input is a null pointer" }
    return (own, to)
  | _ => undefined "7.23.6.3" 10

def wrote (pointer : Pointer) (length : Nat) : Scan Unit :=
  modify fun own => { own with writes := (pointer.address, length) :: own.writes }

/-- The array for characters has room for so many elements, as the argument behind it says; without that it is a matching failure (C23 K.3.5.4.3p4, K.3.5.4.3p5). -/
def checkRoom (count : Nat) : Scan Unit := do
  if (← get).isBounded then
    match (← get).arguments with
    | (.integer n, _) :: rest =>
      modify fun own => { own with arguments := rest }
      if n < count && !(← get).isOver then stopScan false
    | _ => undefined "K.3.5.4.3" 4

/-- A number goes to its object, which has the type of the modifier or the other one with the same size. -/
def assignInteger (isSigned : Bool) (modifier here : String) (n : Int) (isCount : Bool := false) : Scan Unit := do
  let types ← (types : Lib Types)
  let integers := types.profile.integers
  match integerOf types.profile modifier isSigned with
  | none => undefined here 11
  -- C23 7.23.6.3p16/2
  | some none => stopScan false
  | some (some type) =>
    let (to, own) ← target fun tags to => match tags.integer to with
      | some own => own.toUnsigned = type.toUnsigned && own ≠ .char
      | none => false
    if (← get).isOver then return
    -- C23 7.23.6.3p10/4
    if !integers.represents type n then undefined here 10
    let value ← (convertInteger integers ((types.tags.integer own.unqualified).getD type) n : Except Stop Int)
    (store to own (.integer value) : Lib Unit)
    wrote to (types.size own)
    if !isCount then modify fun own => { own with assigned := own.assigned + 1 }

/-- One conversion (C23 7.23.6.3p8 to 7.23.6.3p12, 7.31.2.3p8 to 7.31.2.3p12). -/
def scanOne (isWide : Bool) (source : Source) (own : Directive) : Scan Unit := do
  let here := if isWide then "7.31.2.3" else "7.23.6.3"
  let types ← (types : Lib Types)
  let profile := types.profile
  let locale ← (localeOf .ctype : Lib Locale)
  let isSpace (c : Nat) : Bool := if isWide then locale.isOf "space" c else Locale.isSpace c
  let letter := Char.ofNat (if (65 ≤ own.letter && own.letter ≤ 90) then lowered own.letter else own.letter)
  if letter = 'n' then
    -- C23 7.23.6.3p12/47, 7.31.2.3p12/43
    if own.isSuppressed || own.width.isSome then undefined here 12
    assignInteger true own.modifier here (← get).place true
    return
  -- C23 7.23.6.3p8, 7.31.2.3p8
  if letter ≠ '[' && letter ≠ 'c' then
    let rec skip : Nat → Nat → Nat
      | 0, at_ => at_
      | fuel + 1, at_ => if (source.get at_).any isSpace then skip fuel (at_ + 1) else at_
    modify fun own => { own with place := skip (2 ^ 40) own.place }
  let place := (← get).place
  let limit := own.width.getD (2 ^ 40)
  let next (at_ : Nat) : Option Nat := if at_ < limit then source.get (place + at_) else none
  let isAtEnd := (source.get place).isNone
  let take (length : Nat) : List Nat := (List.range length).filterMap next
  let count (holds : Nat → Bool) : Nat :=
    let rec go : Nat → Nat → Nat
      | 0, at_ => at_
      | fuel + 1, at_ => if (next at_).any holds then go fuel (at_ + 1) else at_
    go limit 0
  let over (length : Nat) : Scan Unit := modify fun own => { own with place := place + length, hasConverted := true }
  /- A number: what is left of it is read, also when it is none (C23 7.23.6.3p9, 7.23.6.3p10/2). -/
  let number (item : NumberItem) (assign : List Nat → Scan Unit) : Scan Unit := do
    modify fun own => { own with place := place + item.length }
    if item.length = 0 then stopScan isAtEnd
    else if !item.isWhole then stopScan false
    else
      over item.length
      assign (take item.length)
  let integer (base : Nat) (isSigned : Bool) : Scan Unit := do
    if (integerOf profile own.modifier isSigned).isNone then undefined here 11
    number (integerItem base next) fun text => do
      let some (isNegative, n, _) := integerIn base text | unsupported here 12
      if own.isSuppressed then return
      let some (some type) := integerOf profile own.modifier isSigned | assignInteger isSigned own.modifier here 0
      -- As `strtol` and `strtoul` say: a value that is too great is undefined here (C23 7.23.6.3p10/4), and a minus sign is for the unsigned type (C23 7.24.2.8p5/3).
      let value : Int := if isNegative then -(n : Int) else n
      let value := if !isSigned && isNegative && profile.integers.represents type n then value % 2 ^ profile.integers.width type else value
      assignInteger isSigned own.modifier here value
  /- Characters for an array: `isString` where a null character is added. -/
  let characters (length : Nat) (isString : Bool) : Scan Unit := do
    if length = 0 then stopScan isAtEnd
    else
      over length
      if own.isSuppressed then return
      let text := take length
      let more := if isString then [0] else []
      if own.modifier = "l" then
        let units ← if isWide then pure text
          else match decodeAll locale (text.map UInt8.ofNat) with
            | some units => pure units
            | none => fail "EILSEQ"; stopScan true; pure []
        if (← get).isOver then return
        let (to, _) ← target fun tags to => tags.compatibleUnqualified to (.integer profile.integers.wideCharacters)
        checkRoom (units.length + more.length)
        if (← get).isOver then return
        (writeWide to ((units ++ more).map Int.ofNat) : Lib Unit)
        wrote to ((units.length + more.length) * types.size (.integer profile.integers.wideCharacters))
      else if own.modifier = "" then
        let bytes ← if !isWide then pure (text.map UInt8.ofNat)
          else match text.mapM locale.encode with
            | some bytes => pure bytes.flatten
            | none => fail "EILSEQ"; stopScan true; pure []
        if (← get).isOver then return
        let (to, _) ← target fun _ to => to.isCharacter || to.isVoid
        checkRoom (bytes.length + more.length)
        if (← get).isOver then return
        (writeCharacters to (bytes ++ more.map UInt8.ofNat) : Lib Unit)
        wrote to (bytes.length + more.length)
      else undefined here 11
      modify fun own => { own with assigned := own.assigned + 1 }
  match letter with
  | '%' =>
    -- C23 7.23.6.3p12/49, 7.31.2.3p12/45
    if own.isSuppressed || own.width.isSome || own.modifier ≠ "" then undefined here 12
    if next 0 = some 37 then modify fun own => { own with place := place + 1 } else stopScan isAtEnd
  | 'd' => integer 10 true
  | 'i' => integer 0 true
  | 'b' => integer 2 false
  | 'o' => integer 8 false
  | 'u' => integer 10 false
  | 'x' => integer 16 false
  | 'a' | 'e' | 'f' | 'g' =>
    let some type := (if own.modifier = "" then some FloatingType.float else floatingTypeOf own.modifier) | undefined here 11
    number (floatingItem next) fun text => do
      let some (isNegative, resembled, _) := floatingIn text | unsupported here 12
      if own.isSuppressed then return
      let (x, flags) := numberOf (profile.format type) (← (modeFor type.isDecimal : Lib _)) isNegative resembled
      (raise flags : Lib Unit)
      let (to, own) ← target fun _ to => to = .floating type
      if (← get).isOver then return
      (store to own (.floating x) : Lib Unit)
      wrote to (types.size own)
      modify fun own => { own with assigned := own.assigned + 1 }
  | 'c' =>
    -- C23 7.23.6.3p12/17: exactly so many.
    let wanted := own.width.getD 1
    let length := count fun _ => true
    if length = 0 then stopScan true
    else if !isWide && own.modifier = "l" then
      -- The width counts characters of the input.
      characters length false
    else if length < wanted then modify fun own => { own with place := place + length }; stopScan false
    else characters length false
  | 's' => characters (count fun c => !isSpace c) true
  | '[' => characters (count fun c => isInSet c own.set != own.isOther) true
  | 'p' =>
    if own.modifier ≠ "" then undefined here 11
    -- What `%p` writes: `(nil)`, or a number in hexadecimal.
    let isNull := ((codes "(nil)").zipIdx.all fun (c, i) => next i = some c)
    let item : NumberItem := if isNull then ⟨5, true⟩ else integerItem 16 next
    number item fun text => do
      if own.isSuppressed then return
      let address := if isNull then profile.storage.null else ((integerIn 16 text).map (·.2.1)).getD 0
      let (to, own) ← target fun _ to => match to with | .pointer to => to.unqualified.isVoid | _ => false
      if (← get).isOver then return
      let origin ← (inMemory (Memory.ownerOf address) : Lib Origin)
      -- C23 7.23.6.3p12/42, 7.31.2.3p12/37
      if address ≠ profile.storage.null && origin = .none then undefined here 12
      (store to own (if address = profile.storage.null then nullPointer profile else .pointer { address, origin }) : Lib Unit)
      wrote to (types.size own)
      modify fun own => { own with assigned := own.assigned + 1 }
  -- C23 7.23.6.3p13, 7.31.2.3p13
  | _ => undefined here 13

/-- The directive behind a `%`, and what stands behind it. -/
def directiveAt (codes : List Nat) : Option (Directive × List Nat) := do
  let (isSuppressed, rest) := match codes with | 42 :: rest => (true, rest) | rest => (false, rest)
  let (width, rest) := numberAt rest
  if width = some 0 then none
  let (modifier, rest) := modifierAt rest
  match rest with
  | 91 :: rest =>
    let (isOther, set, rest) ← setAt rest
    return ({ isSuppressed, width, modifier, letter := 91, set, isOther }, rest)
  | letter :: rest => return ({ isSuppressed, width, modifier, letter }, rest)
  | [] => none

/-- A whole format (C23 7.23.6.3p4, 7.31.2.3p4). -/
def scanAll (isWide : Bool) (source : Source) : (fuel : Nat) → List Nat → Scan Unit
  | 0, _ => pure ()
  | _, [] => pure ()
  | fuel + 1, c :: rest => do
    if (← get).isOver then return
    let locale ← (localeOf .ctype : Lib Locale)
    let isSpace (c : Nat) : Bool := if isWide then locale.isOf "space" c else Locale.isSpace c
    if c = 37 then
      let some (own, rest) := directiveAt rest | undefined (if isWide then "7.31.2.3" else "7.23.6.3") 13
      scanOne isWide source own
      scanAll isWide source fuel rest
    else if isSpace c then
      -- C23 7.23.6.3p5, 7.31.2.3p5
      let rec skip : Nat → Nat → Nat
        | 0, at_ => at_
        | fuel + 1, at_ => if (source.get at_).any isSpace then skip fuel (at_ + 1) else at_
      modify fun own => { own with place := skip (2 ^ 40) own.place }
      scanAll isWide source fuel rest
    else
      -- C23 7.23.6.3p6, 7.31.2.3p6
      match source.get (← get).place with
      | some other => if other = c then modify (fun own => { own with place := own.place + 1 }); scanAll isWide source fuel rest else stopScan false
      | none => stopScan true

/-- What a format does with an input: how many characters it has taken, the result, and whether it came to the end. -/
def scanned (isWide : Bool) (source : Source) (format : Pointer) (arguments : List (Value × Ty)) (isBounded : Bool := false) : Lib (Scanned × Int) := do
  let text ← if isWide then do pure ((← wideStringAt format).map codeOf) else do pure ((← stringAt format).map (·.toNat))
  let ((), own) ← (scanAll isWide source (text.length + 1) text).run { arguments, isBounded }
  -- C23 7.23.6.3p16/1, 7.31.2.3p16/1
  return (own, if own.isOver && own.isInputFailure && !own.hasConverted then -1 else own.assigned)

/-! ## The functions -/

/-- From a stream (C23 7.23.6.3). What was read is gone, and its end is known where something was looked for there. The second result is a runtime constraint that is broken. -/
def scanStream (isBounded : Bool) (stream format : Pointer) (arguments : List (Value × Ty)) : Lib (Int × Option String) := do
  let number ← streamOf stream
  orient number .byte
  let own ← readable number
  let bytes ← contents own.file
  let pushed := own.pushed
  let source : Source := { get := fun at_ => if own.isAtEnd then none else if at_ < pushed.length then pushed[at_]? else (bytes[own.position + (at_ - pushed.length)]?).map (·.toNat) }
  let (result, n) ← scanned false source format arguments isBounded
  let isEnd := (source.get result.place).isNone && (result.isInputFailure || own.isAtEnd || 0 < result.place)
  modifyStream number fun own =>
    { own with pushed := pushed.drop result.place, position := own.position + (result.place - pushed.length), isAtEnd := own.isAtEnd || isEnd, wrote := if isEnd then none else some false }
  return (n, result.broken)

def scanFrom (stream format : Pointer) (arguments : List (Value × Ty)) : Lib Int := return (← scanStream false stream format arguments).1

/-- The wide characters that a stream gives from where it is, with the number of bytes that each takes. -/
def wideSource (bytes : Array UInt8) (locale : Locale) (start : Nat) : Array (Nat × Nat) × Bool :=
  let rec go : Nat → Nat → Array (Nat × Nat) → Array (Nat × Nat) × Bool
    | 0, _, found => (found, false)
    | fuel + 1, at_, found =>
      if bytes.size ≤ at_ then (found, false)
      else match locale.decode (bytes.extract at_ (at_ + locale.longest)).toList with
        | .complete wide length => go fuel (at_ + length) (found.push (wide, length))
        | _ => (found, true)
  go (bytes.size + 1) start #[]

/-- C23 7.31.2.3 -/
def scanWideStream (isBounded : Bool) (stream format : Pointer) (arguments : List (Value × Ty)) : Lib (Int × Option String) := do
  let number ← streamOf stream
  orient number .wide
  let own ← readable number
  let (units, hasError) := wideSource (← contents own.file) (← localeOf .ctype) own.position
  let pushed := own.pushed
  let source : Source := { get := fun at_ => if own.isAtEnd then none else if at_ < pushed.length then pushed[at_]? else (units[at_ - pushed.length]?).map (·.1), hasError }
  let (result, n) ← scanned true source format arguments isBounded
  let taken := result.place - pushed.length
  let length := (units.extract 0 taken).foldl (fun n (_, length) => n + length) 0
  let isEnd := (source.get result.place).isNone && (result.isInputFailure || own.isAtEnd || 0 < result.place)
  if isEnd && hasError && result.isInputFailure then fail "EILSEQ"
  modifyStream number fun own =>
    { own with pushed := pushed.drop result.place, position := own.position + length, isAtEnd := own.isAtEnd || (isEnd && !hasError), hasError := own.hasError || (isEnd && hasError)
               wrote := if isEnd then none else some false }
  return (n, result.broken)

def scanWideFrom (stream format : Pointer) (arguments : List (Value × Ty)) : Lib Int := return (← scanWideStream false stream format arguments).1

/-- C23 7.23.6.8 -/
def scanText (isBounded : Bool) (s format : Pointer) (arguments : List (Value × Ty)) : Lib (Int × Option String) := do
  let text := (← stringAt s).toArray
  let (result, n) ← scanned false { get := fun at_ => (text[at_]?).map (·.toNat) } format arguments isBounded
  -- C23 7.23.6.8p2/3
  if result.writes.any fun (start, length) => start < s.address + text.size + 1 && s.address < start + length then undefined "7.23.6.8" 2
  return (n, result.broken)

def scanString (s format : Pointer) (arguments : List (Value × Ty)) : Lib Int := return (← scanText false s format arguments).1

/-- C23 7.31.2.5 -/
def scanWideText (isBounded : Bool) (s format : Pointer) (arguments : List (Value × Ty)) : Lib (Int × Option String) := do
  let text := (← wideStringAt s).toArray
  let (result, n) ← scanned true { get := fun at_ => (text[at_]?).map codeOf } format arguments isBounded
  return (n, result.broken)

def scanWideString (s format : Pointer) (arguments : List (Value × Ty)) : Lib Int := return (← scanWideText false s format arguments).1

/-- C23 7.23.6.3 -/
def fscanf (stream format : Pointer) (rest : Rest) : Lib Int := scanFrom stream format rest.arguments
/-- C23 7.23.6.5 -/
def scanf (format : Pointer) (rest : Rest) : Lib Int := do scanFrom (← standard 0) format rest.arguments
/-- C23 7.23.6.8 -/
def sscanf (s format : Pointer) (rest : Rest) : Lib Int := scanString s format rest.arguments
/-- C23 7.23.6.10 -/
def vfscanf (stream format ap : Pointer) : Lib Int := withList ap (scanFrom stream format)
/-- C23 7.23.6.12 -/
def vscanf (format ap : Pointer) : Lib Int := do withList ap (scanFrom (← standard 0) format)
/-- C23 7.23.6.15 -/
def vsscanf (s format ap : Pointer) : Lib Int := withList ap (scanString s format)
/-- C23 7.31.2.3 -/
def fwscanf (stream format : Pointer) (rest : Rest) : Lib Int := scanWideFrom stream format rest.arguments
/-- C23 7.31.2.13 -/
def wscanf (format : Pointer) (rest : Rest) : Lib Int := do scanWideFrom (← standard 0) format rest.arguments
/-- C23 7.31.2.5 -/
def swscanf (s format : Pointer) (rest : Rest) : Lib Int := scanWideString s format rest.arguments
/-- C23 7.31.2.7 -/
def vfwscanf (stream format ap : Pointer) : Lib Int := withList ap (scanWideFrom stream format)
/-- C23 7.31.2.11 -/
def vwscanf (format ap : Pointer) : Lib Int := do withList ap (scanWideFrom (← standard 0) format)
/-- C23 7.31.2.9 -/
def vswscanf (s format ap : Pointer) : Lib Int := withList ap (scanWideString s format)

def scanEntries : List Entry :=
  [entry "fscanf" fscanf, entry "scanf" scanf, entry "sscanf" sscanf, entry "vfscanf" vfscanf, entry "vscanf" vscanf, entry "vsscanf" vsscanf, entry "fwscanf" fwscanf, entry "wscanf" wscanf, entry "swscanf" swscanf,
    entry "vfwscanf" vfwscanf, entry "vwscanf" vwscanf, entry "vswscanf" vswscanf]

end IsoC.Library
