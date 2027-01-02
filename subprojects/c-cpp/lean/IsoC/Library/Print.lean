import IsoC.Headers.Own
import IsoC.Library.Arguments
import IsoC.Library.Numbers
import IsoC.Library.Streams
import IsoC.Library.Strings

/-!
# Formatted output

C23 7.23.6.2 and the functions that are equivalent to it, for bytes and for wide characters (C23 7.31.2.2), which differ in what an ordinary character is, and in the conversions `c` and `s`. A format is a list of codes, and so is what comes out.
-/

namespace IsoC.Library

open Floating (Number)

/-- A conversion specification (C23 7.23.6.2p4, 7.31.2.2p4). -/
structure Specification where
  isLeft : Bool := false
  hasPlus : Bool := false
  hasSpace : Bool := false
  isAlternative : Bool := false
  hasZero : Bool := false
  width : Option Nat := none
  precision : Option Nat := none
  /-- Its length modifier as it is written: `hh`, `h`, `l`, `ll`, `j`, `z`, `t`, `L`, `H`, `D`, `DD`, or `w` and `wf` with a number. -/
  modifier : String := ""
  letter : Nat := 0
deriving Repr, Inhabited

/-- What has come out of a format so far. -/
structure Printed where
  codes : Array Nat := #[]
  arguments : List (Value × Ty)
  /-- What was read from the program's arrays: from where, and how many bytes. -/
  reads : List (Nat × Nat) := []
  /-- Whether something had no bytes, or a width is none of those that there are (C23 7.23.6.2p15). -/
  hasFailed : Bool := false
  isEncodingError : Bool := false
  /-- Whether it is for a function of Annex K, and which of its runtime constraints is broken (C23 K.3.5.4.2p2). -/
  isBounded : Bool := false
  broken : Option String := none
deriving Inhabited

/-- What writes one piece after the other. -/
abbrev Print := StateT Printed Lib

/-- A runtime constraint is broken: nothing more comes out (C23 K.3.5.4.2p3). -/
def breaks (what : String) : Print Unit := modify fun own => { own with hasFailed := true, broken := some what }

/-- Whether a string is none where a function of Annex K asks for one (C23 K.3.5.4.2p2/3, K.3.5.4.4p2/3, K.3.5.4.9p2/3, K.3.5.4.11p2/3, K.3.9.2.1p2/3, K.3.9.2.6p2/3, K.3.9.2.11p2/3, K.3.9.2.13p2/3, K.3.5.4.6p2/3, K.3.5.4.7p2/3,
K.3.5.4.13p2/3, K.3.5.4.14p2/3, K.3.9.2.3p2/3, K.3.9.2.4p2/3, K.3.9.2.8p2/3, K.3.9.2.9p2/3). -/
def isMissing (s : Pointer) : Print Bool := do
  if !(← get).isBounded || !(← (isNull s : Lib Bool)) then return false
  breaks "the argument for %s is a null pointer"
  return true

/-- The next argument as one of a type after the default argument promotions (C23 7.23.6.2p9). -/
def argument (wanted : Ty) (paragraph : Nat := 2) : Print Value := do
  match (← get).arguments with
  -- C23 7.23.6.2p2/2, 7.31.2.2p2/2, 7.23.6.2p5, 7.31.2.2p5
  | [] => undefined "7.23.6.2" paragraph
  | (value, type) :: rest =>
    modify fun own => { own with arguments := rest }
    takenAs wanted type value (isOfLibrary := true)

/-- The same for a pointer to characters of any kind (C23 7.23.6.2p8/47, 7.23.6.2p8/57). -/
def characterPointer : Print Pointer := do
  match (← get).arguments with
  | (value, .pointer to) :: rest =>
    if to.isCharacter || to.unqualified.isVoid then
      modify fun own => { own with arguments := rest }
      let own ← (Argument.of value : Lib Pointer)
      return own
    undefined "7.23.6.2" 8
  | (_, .nullptr) :: rest =>
    modify fun own => { own with arguments := rest }
    let own ← (null : Lib Pointer)
    return own
  | [] => undefined "7.23.6.2" 2
  | _ => undefined "7.23.6.2" 8

/-- The digits that a list begins with, as a number, and the rest. -/
def numberAt (codes : List Nat) : Option Nat × List Nat :=
  let digits := codes.takeWhile Locale.isDigit
  (if digits.isEmpty then none else some (valueOfDigits 10 digits), codes.drop digits.length)

/-- A length modifier at the beginning of a list, and the rest (C23 7.23.6.2p7/1, 7.23.6.3p11/1, 7.31.2.2p7/1, 7.31.2.3p11/1). -/
def modifierAt (codes : List Nat) : String × List Nat :=
  let fast := codes.take 2 = [119, 102]
  let widthAt (front : String) (rest : List Nat) : Option (String × List Nat) :=
    match rest, numberAt rest with
    | 48 :: _, _ => none
    | _, (some n, rest) => some (front ++ toString n, rest)
    | _, _ => none
  match codes with
  | 104 :: 104 :: rest => ("hh", rest)
  | 104 :: rest => ("h", rest)
  | 108 :: 108 :: rest => ("ll", rest)
  | 108 :: rest => ("l", rest)
  | 106 :: rest => ("j", rest)
  | 122 :: rest => ("z", rest)
  | 116 :: rest => ("t", rest)
  | 76 :: rest => ("L", rest)
  | 72 :: rest => ("H", rest)
  | 68 :: 68 :: rest => ("DD", rest)
  | 68 :: rest => ("D", rest)
  | 119 :: rest => ((if fast then widthAt "wf" (rest.drop 1) else widthAt "w" rest)).getD ("", codes)
  | _ => ("", codes)

/-- The integer type of a modifier (C23 7.23.6.2p7/2, 7.23.6.2p7/3, 7.23.6.2p7/5 to 7.23.6.2p7/7): `none` for one that there isn't for integers, and `some none` for a width that no type has (C23 7.23.6.3p11/2 to 7.23.6.3p11/13,
7.31.2.3p11/2 to 7.31.2.3p11/14, 7.31.2.2p7/2 to 7.31.2.2p7/7, 7.31.2.2p7/9 to 7.31.2.2p7/13). -/
def integerOf (profile : Profile) (modifier : String) (isSigned : Bool) : Option (Option IntegerType) :=
  let own := profile.integers
  let as (type : IntegerType) : Option (Option IntegerType) := some (some (if isSigned then type.toSigned else type.toUnsigned))
  match modifier with
  | "" => as .int
  | "hh" => as .signedChar
  | "h" => as .short
  | "l" => as .long
  | "ll" => as .longLong
  | "j" => as own.greatest
  | "z" => as own.sizes
  | "t" => as own.differences
  | _ =>
    -- C23 7.23.6.2p7/8 to 7.23.6.2p7/13: the widths of which <stdint.h> has names, and no other ones.
    let isFast := modifier.startsWith "wf"
    let width := ((modifier.drop (if isFast then 2 else 1)).toString.toNat?).getD 0
    if !modifier.startsWith "w" then none
    else if !(Headers.widthsWithNames profile).contains width then some none
    else some (if isFast then Headers.fastOfWidth profile isSigned width else Headers.leastOfWidth profile isSigned width)

/-- The floating type of a modifier (C23 7.23.6.2p7/4, 7.23.6.2p7/14 to 7.23.6.2p7/17, 7.23.6.3p11/14 to 7.23.6.3p11/17, 7.31.2.2p7/14 to 7.31.2.2p7/17, 7.31.2.3p11/15 to 7.31.2.3p11/18). -/
def floatingTypeOf : String → Option FloatingType
  | "" | "l" => some .double
  | "L" => some .longDouble
  | "H" => some .decimal32
  | "D" => some .decimal64
  | "DD" => some .decimal128
  | _ => none

/-- A converted value in its field (C23 7.23.6.2p4/5, 7.23.6.2p10): `front` is its sign and what says its base, behind which the zeros go (C23 7.23.6.2p6/18, 7.31.2.2p6/18, 7.31.2.2p10). -/
def emit (own : Specification) (front digits : List Nat) (hasZeros : Bool) : Print Unit := do
  let length := front.length + digits.length
  let pad := own.width.getD 0 - length
  let codes :=
    if pad = 0 then front ++ digits
    else if own.isLeft then front ++ digits ++ List.replicate pad 32
    else if hasZeros then front ++ List.replicate pad 48 ++ digits
    else List.replicate pad 32 ++ front ++ digits
  modify fun printed => { printed with codes := printed.codes ++ codes }

/-- What stands in front of the result of a signed conversion (C23 7.23.6.2p6/4 to 7.23.6.2p6/7, 7.31.2.2p6/4 to 7.31.2.2p6/7). -/
def signOf (own : Specification) (isNegative : Bool) : List Nat :=
  if isNegative then [45] else if own.hasPlus then [43] else if own.hasSpace then [32] else []

/-- For the style `a`: by how much a number is shifted that isn't normalized, since nobody knows its first digit (C23 7.23.6.2p8/32, 7.31.2.2p8/32). -/
def shiftOf (format : Floating.Format) (letter : Nat) (x : Number) (place : Place) : Lib Nat := do
  match x with
  | .finite _ c q =>
    if lowered letter = 97 && format.base = 2 && c ≠ 0 && q = format.leastQuantum && Floating.digits 2 c < format.precision then ask place.clause place.paragraph (shiftsOfSubnormal format c) else return 0
  | _ => return 0

/-- The last digit of a number that is written with fewer digits than it has, where an implementation can miss it by some units (C23 5.3.5.3.3p20/1, 7.23.6.2p13/1 to 7.23.6.2p13/3, 7.31.2.2p13/1 to 7.31.2.2p13/3). -/
def nearDigits (profile : Profile) (isDecimal : Bool) (digits : List Nat) : Lib (List Nat) := do
  let units := profile.floating.conversionAccuracy
  let last := (digits.zipIdx.filter fun (c, _) => 48 ≤ c && c ≤ 57).getLast?
  match last with
  | some (c, at_) =>
    if units = 0 || !isDecimal || digits.any fun c => lowered c = 101 || lowered c = 110 || lowered c = 105 then return digits
    let moved := c + (← ask "5.3.5.3.3" 20 (2 * units + 1))
    return digits.set at_ (max 48 (min 57 (moved - units)))
  | none => return digits

/-- Something has no representation in the other kind of characters (C23 7.23.3p14/2). -/
def failed : Print Unit := do
  fail "EILSEQ"
  modify fun own => { own with hasFailed := true, isEncodingError := true }

/-- The type for an integer conversion: with `wN` also another type than that of <stdint.h>, when the argument has one with this width (C23 7.23.6.2p7/8, 7.31.2.2p7/8). -/
def typeForArgument (profile : Profile) (modifier : String) (type : IntegerType) : Print IntegerType := do
  let isSame (own : IntegerType) : Bool := profile.integers.width own = profile.integers.width type && (Headers.typesWithNames profile true).contains own.toSigned
  match (← get).arguments with
  | (_, .integer own) :: _ => return if modifier.startsWith "w" && !modifier.startsWith "wf" && isSame own then (if profile.integers.isSigned type then own.toSigned else own.toUnsigned) else type
  | _ => return type

/-- One conversion (C23 7.23.6.2p8/1 to 7.23.6.2p8/9, 7.23.6.2p8/45, 7.23.6.2p8/51, 7.23.6.2p8/59 to 7.23.6.2p8/61, 7.23.6.2p8/63, 7.23.6.2p8/64, 7.31.2.2p8/1 to 7.31.2.2p8/9, 7.31.2.2p8/45, 7.31.2.2p8/51 to 7.31.2.2p8/59, 7.31.2.2p8/61,
7.31.2.2p8/62, 7.23.6.2p6/19, 7.23.6.2p7/18, 7.31.2.2p6/19, 7.31.2.2p7/18, K.3.5.4.2p2/2, K.3.5.4.4p2/2, K.3.5.4.9p2/2, K.3.5.4.11p2/2, K.3.9.2.1p2/2, K.3.9.2.6p2/2, K.3.9.2.11p2/2, K.3.9.2.13p2/2, K.3.5.4.6p2/2, K.3.5.4.7p2/2,
K.3.5.4.13p2/2, K.3.5.4.14p2/2, K.3.9.2.3p2/2, K.3.9.2.4p2/2, K.3.9.2.8p2/2, K.3.9.2.9p2/2). -/
def convertOne (isWide : Bool) (own : Specification) : Print Unit := do
  let profile ← (profile : Lib Profile)
  let here := if isWide then "7.31.2.2" else "7.23.6.2"
  let letter := Char.ofNat own.letter
  -- C23 7.23.6.2p6/16, 7.23.6.2p6/20, 7.23.6.2p4/9, 7.31.2.2p6/16, 7.31.2.2p6/20, 7.31.2.2p4/9
  let isNumeric := "bBdiouxXaAeEfFgG".contains letter
  if own.isAlternative && !"bBoxXaAeEfFgG".contains letter then undefined here 6
  if own.hasZero && !isNumeric then undefined here 6
  if own.precision.isSome && !isNumeric && letter ≠ 's' then undefined here 4
  match letter with
  | '%' =>
    -- C23 7.23.6.2p8/65, 7.31.2.2p8/63
    if own.isLeft || own.hasPlus || own.hasSpace || own.width.isSome || own.modifier ≠ "" then undefined here 8
    modify fun printed => { printed with codes := printed.codes.push 37 }
  | 'd' | 'i' =>
    match integerOf profile own.modifier true with
    | none => undefined here 7
    | some none => modify fun printed => { printed with hasFailed := true }
    | some (some type) =>
      let type ← typeForArgument profile own.modifier type
      let .integer n ← argument (.integer (type.promoted profile.integers)) | unsupported here 8
      let n ← (convertInteger profile.integers type n : Except Stop Int)
      let digits := if n = 0 && own.precision = some 0 then [] else padded (digitsIn 10 false n.natAbs) (own.precision.getD 1)
      emit own (signOf own (n < 0)) digits (own.hasZero && own.precision.isNone)
  | 'b' | 'B' | 'o' | 'u' | 'x' | 'X' =>
    -- C23 7.23.6.2p8/10
    if letter = 'B' && !profile.library.convertsB then undefined here 9
    match integerOf profile own.modifier false with
    | none => undefined here 7
    | some none => modify fun printed => { printed with hasFailed := true }
    | some (some type) =>
      let type ← typeForArgument profile own.modifier type
      let .integer n ← argument (.integer (type.promoted profile.integers)) | unsupported here 8
      let n := (← (convertInteger profile.integers type n : Except Stop Int)).toNat
      let base := match letter with | 'b' | 'B' => 2 | 'o' => 8 | 'u' => 10 | _ => 16
      let digits := if n = 0 && own.precision = some 0 then [] else padded (digitsIn base (letter = 'X') n) (own.precision.getD 1)
      -- C23 7.23.6.2p6/9 to 7.23.6.2p6/12, 7.31.2.2p6/9 to 7.31.2.2p6/12
      let digits := if own.isAlternative && letter = 'o' && digits.head? ≠ some 48 then 48 :: digits else digits
      let front := if own.isAlternative && n ≠ 0 && (base = 2 || base = 16) then [48, own.letter] else []
      emit own front digits (own.hasZero && own.precision.isNone)
  | 'a' | 'A' | 'e' | 'E' | 'f' | 'F' | 'g' | 'G' =>
    let some type := floatingTypeOf own.modifier | undefined here 7
    let .floating x ← argument (.floating type) | unsupported here 8
    let format := profile.format type
    let point ← (pointOf isWide : Lib (List Nat))
    let digits := floatingCodes profile.library format (← (directionFor type.isDecimal : Lib _)) own.letter own.precision own.isAlternative x (← (shiftOf format own.letter x ⟨here, 8⟩ : Lib Nat))
    (raise { inexact := !saysExactly format x (lowered own.letter = 97 && format.base = 2) digits } : Lib Unit)
    let digits ← (nearDigits profile (lowered own.letter ≠ 97 || format.base = 10) digits : Lib (List Nat))
    let digits := if x.isFinite then digits.flatMap fun c => if c = 46 then point else [c] else digits
    -- C23 7.23.6.2p6/17, 7.31.2.2p6/17
    let front := if lowered own.letter = 97 && x.isFinite && format.base = 2 then [48, if letter = 'A' then 88 else 120] else []
    emit own (signOf own x.isNegative ++ front) digits (own.hasZero && x.isFinite)
  | 'c' =>
    if own.modifier = "l" then
      -- C23 7.23.6.2p8/46, 7.31.2.2p8/46
      let .integer n ← argument (.integer profile.integers.wideOrEnd) | unsupported here 8
      if isWide then emit own [] [codeOf n] false
      else match (← (localeOf .ctype : Lib Locale)).encode (codeOf n) with
        | some bytes => emit own [] (bytes.map (·.toNat)) false
        | none => failed
    else if own.modifier = "" then
      let .integer n ← argument .int | unsupported here 8
      let byte := (n % 256).toNat
      if !isWide then emit own [] [byte] false
      else match (← (localeOf .ctype : Lib Locale)).decode [UInt8.ofNat byte] with
        | .complete wide _ => emit own [] [wide] false
        | _ => failed
    else undefined here 7
  | 's' =>
    if own.modifier = "l" then
      let type ← (wideType : Lib Ty)
      let .pointer s ← argument (.pointer type) | unsupported here 8
      if ← isMissing s then return
      let size := (← (types : Lib Types)).size type
      if isWide then
        let units ← (wideStringAt s own.precision : Lib (List Int))
        modify fun printed => { printed with reads := (s.address, (units.length + 1) * size) :: printed.reads }
        emit own [] (units.map codeOf) false
      else
        -- C23 7.23.6.2p8/52 to 7.23.6.2p8/56
        let (bytes, read, ending) ← (bytesFrom (← localeOf .ctype) s own.precision : Lib _)
        modify fun printed => { printed with reads := (s.address, (read + 1) * size) :: printed.reads }
        if ending = Ending.wrong then failed else emit own [] (bytes.map (·.toNat)) false
    else if own.modifier = "" then
      let s ← characterPointer
      if ← isMissing s then return
      if !isWide then
        let text ← (stringAt s own.precision : Lib (List UInt8))
        modify fun printed => { printed with reads := (s.address, text.length + 1) :: printed.reads }
        emit own [] (text.map (·.toNat)) false
      else
        -- C23 7.31.2.2p8/48 to 7.31.2.2p8/50
        let (units, read, ending) ← (wideFrom (← localeOf .ctype) [] s own.precision : Lib _)
        modify fun printed => { printed with reads := (s.address, read + 1) :: printed.reads }
        -- C23 7.31.2.2p8/47: it has multibyte characters in it.
        if ending = Ending.wrong then undefined here 8
        emit own [] units false
    else undefined here 7
  | 'p' =>
    if own.modifier ≠ "" then undefined here 7
    let pointer ← characterPointer
    -- C23 7.23.6.2p8/58. It can be read again by this program (C23 7.23.6.3p12/42), so that it is known where the address is from.
    if isTrue profile (.pointer pointer) then
      inMemory (Memory.checkUsable pointer) |> (liftM : Lib Unit → Print Unit)
      if let .storage number := pointer.origin then (liftM : Lib Unit → Print Unit) (inMemory (Memory.expose number))
    (modifyData (fun data => { data with shown := pointer :: data.shown }) : Lib Unit)
    emit own [] (codes (profile.library.writesPointer (if isTrue profile (.pointer pointer) then some pointer.address else none))) false
  | 'n' =>
    -- C23 K.3.5.4.2p2/2
    if (← get).isBounded then return ← breaks "the format has %n"
    -- C23 7.23.6.2p8/62, 7.31.2.2p8/60
    if own.isLeft || own.hasPlus || own.hasSpace || own.width.isSome then undefined here 8
    match integerOf profile own.modifier true with
    | none => undefined here 7
    | some none => modify fun printed => { printed with hasFailed := true }
    | some (some type) =>
      let .pointer to ← argument (.pointer (.integer type)) | unsupported here 8
      (store to (.integer type) (.integer (← (convertInteger profile.integers type (← get).codes.size : Except Stop Int))) : Lib Unit)
  -- C23 7.23.6.2p9/1, 7.31.2.2p9/1
  | _ => undefined here 9

/-- The flags at the beginning of a specification (C23 7.23.6.2p6/1 to 7.23.6.2p6/3, 7.23.6.2p6/8, 7.31.2.2p6/1 to 7.31.2.2p6/3, 7.31.2.2p6/8). -/
def flagsAt (own : Specification) : List Nat → Specification × List Nat
  | 45 :: rest => flagsAt { own with isLeft := true } rest
  | 43 :: rest => flagsAt { own with hasPlus := true } rest
  | 32 :: rest => flagsAt { own with hasSpace := true } rest
  | 35 :: rest => flagsAt { own with isAlternative := true } rest
  | 48 :: rest => flagsAt { own with hasZero := true } rest
  | rest => (own, rest)

/-- The specification behind a `%`, and what stands behind it. What an asterisk stands for comes from the arguments (C23 7.23.6.2p5/1 to 7.23.6.2p5/5, 7.31.2.2p5/1 to 7.31.2.2p5/5, 7.23.6.2p4/3, 7.23.6.2p4/4, 7.23.6.2p4/6 to 7.23.6.2p4/8,
7.23.6.2p4/10, 7.23.6.2p4/11, 7.31.2.2p4/3 to 7.31.2.2p4/8, 7.31.2.2p4/10, 7.31.2.2p4/11). -/
def specificationAt (codes : List Nat) : Print (Specification × List Nat) := do
  let (own, rest) := flagsAt {} codes
  let (own, rest) ← match rest with
    | 42 :: rest =>
      let .integer n ← argument .int 5 | unsupported "7.23.6.2" 5
      pure (if n < 0 then { own with isLeft := true, width := some n.natAbs } else { own with width := some n.toNat }, rest)
    | _ => let (width, rest) := numberAt rest; pure ({ own with width }, rest)
  let (own, rest) ← match rest with
    | 46 :: 42 :: rest =>
      let .integer n ← argument .int 5 | unsupported "7.23.6.2" 5
      pure ({ own with precision := if n < 0 then none else some n.toNat }, rest)
    | 46 :: rest => let (precision, rest) := numberAt rest; pure ({ own with precision := some (precision.getD 0) }, rest)
    | _ => pure (own, rest)
  let (modifier, rest) := modifierAt rest
  match rest with
  | letter :: rest => return ({ own with modifier, letter }, rest)
  -- C23 7.23.6.2p9/1
  | [] => undefined "7.23.6.2" 9

/-- Whether a value of `wchar_t` is a member of the extended character set, by the locale (C23 7.31.1p6/1). -/
def isCharacter (c : Nat) : Lib Bool := return (c < 128 || ((← localeOf .ctype).encode c).isSome)

/-- A whole format (C23 7.23.6.2p3/2, 7.31.2.2p3). After something that has no representation there is nothing more (C23 7.23.6.2p2/3, 7.23.6.2p2/4, 7.23.6.2p4/1, 7.23.6.2p4/2, 7.31.2.2p4/1, 7.31.2.2p4/2, 7.31.2.2p2/3, 7.31.2.2p2/4). -/
def printAll (isWide : Bool) : (fuel : Nat) → List Nat → Print Unit
  | 0, _ => pure ()
  | _, [] => pure ()
  | fuel + 1, 37 :: rest => do
    let (own, rest) ← specificationAt rest
    convertOne isWide own
    if !(← get).hasFailed then printAll isWide fuel rest
  | fuel + 1, c :: rest => do
    -- Whether that is an error nobody knows, where nothing makes bytes of it (C23 7.31.1p6/2).
    if isWide && !(← (isCharacter c : Lib Bool)) then
      if (← ask "7.31.1" 6 2) = 1 then return ← failed
    modify fun own => { own with codes := own.codes.push c }
    printAll isWide fuel rest

/-- The bytes of a format, which have to be multibyte characters (C23 7.23.6.2p3/1, 7.23.6.3p3/1). -/
def formatAt (format : Pointer) (clause : String) : Lib (List Nat) := do
  let bytes ← stringAt format
  if (decodeAll (← localeOf .ctype) bytes).isNone then undefined clause 3
  return bytes.map (·.toNat)

/-- What comes out of a format with some arguments. -/
def printed (isWide : Bool) (format : Pointer) (arguments : List (Value × Ty)) (isBounded : Bool := false) : Lib Printed := do
  let (text, size) ← if isWide then do pure ((← wideStringAt format).map codeOf, (← types).size (← wideType)) else do pure (← formatAt format "7.23.6.2", 1)
  let ((), own) ← (printAll isWide (text.length + 1) text).run { arguments, isBounded }
  -- C23 J.2p1: more characters than `int` can say.
  if 2 ^ 31 ≤ own.codes.size then undefined (if isWide then "7.31.2.2" else "7.23.6.2") 15
  return { own with reads := (format.address, (text.length + 1) * size) :: own.reads }

/-! ## The functions -/

/-- To a stream (C23 7.23.6.2, 7.31.2.2, 7.23.6.2p2/1, 7.31.2.2p2/1, 7.31.2.2p15). -/
def printTo (isWide : Bool) (stream format : Pointer) (arguments : List (Value × Ty)) : Lib Int := do
  let number ← streamOf stream
  orient number (if isWide then .wide else .byte)
  let own ← printed isWide format arguments
  let isWritten ← if isWide then putWide number (own.codes.toList.map Int.ofNat) else pure ((← put number (own.codes.toList.map UInt8.ofNat)) = 0)
  -- C23 7.31.3.3p3/3: as `fputwc` says it. The functions for bytes only store the number of the error (C23 7.23.3p14/2).
  if isWide && own.isEncodingError then modifyStream number fun own => { own with hasError := true }
  if own.hasFailed || !isWritten then (if isWide then negative "7.31.2.2" 15 else negative "7.23.6.2" 15) else return own.codes.size

/-- To an array of characters with room for so many, or for all (C23 7.23.6.6p2/1 to 7.23.6.6p2/4, 7.23.6.7p2/1 to 7.23.6.7p2/3, 7.23.6.6p3/1, 7.23.6.6p3/2, 7.23.6.7p3). -/
def printInto (s : Pointer) (n : Option Nat) (format : Pointer) (arguments : List (Value × Ty)) (clause : String) : Lib Int := do
  let own ← printed false format arguments
  let text := own.codes.toList.map UInt8.ofNat
  let text := match n with
    | some n => text.take (n - 1)
    | none => text
  if n ≠ some 0 then
    if own.reads.any fun (start, length) => start < s.address + text.length + 1 && s.address < start + length then undefined clause 2
    writeString s text
  if own.hasFailed then negative clause 3 else return own.codes.size

/-- To an array of wide characters with room for so many (C23 7.31.2.4p2/1, 7.31.2.4p2/2, 7.31.2.4p3). -/
def printWide (s : Pointer) (n : Nat) (format : Pointer) (arguments : List (Value × Ty)) : Lib Int := do
  let own ← printed true format arguments
  -- C23 7.31.1p7
  let size := (← types).size (← wideType)
  if n ≠ 0 && own.reads.any fun (start, length) => start < s.address + (min own.codes.size (n - 1) + 1) * size && s.address < start + length then undefined "7.31.1" 7
  if n ≠ 0 then writeWide s ((own.codes.toList.take (n - 1)).map Int.ofNat ++ [0])
  if own.hasFailed || n ≤ own.codes.size then negative "7.31.2.4" 3 else return own.codes.size

/-- The same with a `va_list` (C23 7.23.6.9p2). -/
def withList (ap : Pointer) (own : List (Value × Ty) → Lib Int) : Lib Int := do
  let result ← own (← argumentsOf ap)
  forgetList ap
  return result

/-- C23 7.23.6.2 -/
def fprintf (stream format : Pointer) (rest : Rest) : Lib Int := printTo false stream format rest.arguments
/-- C23 7.23.6.4, 7.23.6.4p2, 7.23.6.4p3 -/
def printf (format : Pointer) (rest : Rest) : Lib Int := do printTo false (← standard 1) format rest.arguments
/-- C23 7.23.6.6 -/
def snprintf (s : Pointer) (n : Nat) (format : Pointer) (rest : Rest) : Lib Int := printInto s (some n) format rest.arguments "7.23.6.6"
/-- C23 7.23.6.7 -/
def sprintf (s format : Pointer) (rest : Rest) : Lib Int := printInto s none format rest.arguments "7.23.6.7"
/-- C23 7.23.6.9, 7.23.6.9p2/1, 7.23.6.9p2/2, 7.23.6.9p3 -/
def vfprintf (stream format ap : Pointer) : Lib Int := withList ap (printTo false stream format)
/-- C23 7.23.6.11, 7.23.6.11p2/1, 7.23.6.11p2/2, 7.23.6.11p3 -/
def vprintf (format ap : Pointer) : Lib Int := do withList ap (printTo false (← standard 1) format)
/-- C23 7.23.6.13, 7.23.6.13p2/1, 7.23.6.13p2/2, 7.23.6.13p3/1, 7.23.6.13p3/2 -/
def vsnprintf (s : Pointer) (n : Nat) (format ap : Pointer) : Lib Int := withList ap fun arguments => printInto s (some n) format arguments "7.23.6.13"
/-- C23 7.23.6.14, 7.23.6.14p2/1, 7.23.6.14p2/2, 7.23.6.14p3 -/
def vsprintf (s format ap : Pointer) : Lib Int := withList ap fun arguments => printInto s none format arguments "7.23.6.14"
/-- C23 7.31.2.2 -/
def fwprintf (stream format : Pointer) (rest : Rest) : Lib Int := printTo true stream format rest.arguments
/-- C23 7.31.2.12, 7.31.2.12p2, 7.31.2.12p3 -/
def wprintf (format : Pointer) (rest : Rest) : Lib Int := do printTo true (← standard 1) format rest.arguments
/-- C23 7.31.2.4 -/
def swprintf (s : Pointer) (n : Nat) (format : Pointer) (rest : Rest) : Lib Int := printWide s n format rest.arguments
/-- C23 7.31.2.6, 7.31.2.6p2/1, 7.31.2.6p2/2, 7.31.2.6p3 -/
def vfwprintf (stream format ap : Pointer) : Lib Int := withList ap (printTo true stream format)
/-- C23 7.31.2.10, 7.31.2.10p2/1, 7.31.2.10p2/2, 7.31.2.10p3 -/
def vwprintf (format ap : Pointer) : Lib Int := do withList ap (printTo true (← standard 1) format)
/-- C23 7.31.2.8, 7.31.2.8p2/1, 7.31.2.8p2/2, 7.31.2.8p3 -/
def vswprintf (s : Pointer) (n : Nat) (format ap : Pointer) : Lib Int := withList ap (printWide s n format)

/-- C23 7.24.2.4 and 7.24.2.5, 7.24.2.4p2/1, 7.24.2.4p2/2, 7.24.2.4p3/1, 7.24.2.4p3/2, 7.24.2.5p2/1, 7.24.2.5p2/2, 7.24.2.5p3/1, 7.24.2.5p3/2, H.12.2p1/1, H.12.2p1/2, H.12.2p1/4, H.12.2p2: a format with one conversion and no more, for a
number of this type. -/
def strfrom (type : FloatingType) (clause : String) (s : Pointer) (n : Nat) (format : Pointer) (x : Number) : Lib Int := do
  let text := (← stringAt format).map (·.toNat)
  let (precision, rest) := match text with
    | 37 :: 46 :: rest => let (precision, rest) := numberAt rest; (some (precision.getD 0), rest)
    | 37 :: rest => (none, rest)
    | _ => (none, [])
  let [letter] := rest | undefined clause 2
  if !"aAeEfFgG".contains (Char.ofNat letter) then undefined clause 2
  let profile ← profile
  -- A narrow one is written as the same number of type `double`, which decides where the point stands in the style `a`.
  let own := profile.format type
  let format := if own.base = 2 && own.precision < profile.floating.double.precision then profile.floating.double else own
  let digits := floatingCodes profile.library format (← directionFor type.isDecimal) letter precision false x (← shiftOf format letter x ⟨"7.23.6.2", 8⟩)
  raise { inexact := !saysExactly format x (lowered letter = 97 && own.base = 2) digits }
  let front := (if x.isNegative then [45] else []) ++ if lowered letter = 97 && x.isFinite && (profile.format type).base = 2 then [48, if letter = 65 then 88 else 120] else []
  let all := (front ++ digits).map UInt8.ofNat
  if n ≠ 0 then writeString s (all.take (n - 1))
  return all.length

/-- C23 7.23.10.4, 7.23.10.4p2/1 to 7.23.10.4p2/3, 7.23.10.4p3 -/
def perror (s : Pointer) : Lib Unit := do
  let message := bytesOfText (← Strings.messageOf (← errno))
  let front ← if ← isNull s then pure [] else stringAt s
  -- It is no byte output function, so that the orientation is no matter (C23 7.23.1p6/5, 7.23.2p5/2).
  let _ ← put 2 ((if front.isEmpty then [] else front ++ [58, 32]) ++ message ++ [10])

/-- The functions that write by a format, by their names (C23 7.23.6, 7.31.2). -/
def printEntries : List Entry :=
  [entry "fprintf" fprintf, entry "printf" printf, entry "snprintf" snprintf, entry "sprintf" sprintf, entry "vfprintf" vfprintf, entry "vprintf" vprintf, entry "vsnprintf" vsnprintf, entry "vsprintf" vsprintf,
    entry "fwprintf" fwprintf, entry "wprintf" wprintf, entry "swprintf" swprintf, entry "vfwprintf" vfwprintf, entry "vwprintf" vwprintf, entry "vswprintf" vswprintf, entry "strfromd" (strfrom .double "7.24.2.4"),
    entry "strfromf" (strfrom .float "7.24.2.4"), entry "strfroml" (strfrom .longDouble "7.24.2.4"), entry "perror" perror]

end IsoC.Library
