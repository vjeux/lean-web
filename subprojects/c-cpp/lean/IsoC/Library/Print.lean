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
  /-- Whether it is for a function of Annex K, and which of its runtime constraints is broken (C23 K.3.5.4.2p2). -/
  isBounded : Bool := false
  broken : Option String := none
deriving Inhabited

abbrev Print := StateT Printed Lib

/-- A runtime constraint is broken: nothing more comes out (C23 K.3.5.4.2p3). -/
def breaks (what : String) : Print Unit := modify fun own => { own with hasFailed := true, broken := some what }

/-- Whether a string is none where a function of Annex K asks for one (C23 K.3.5.4.2p2/3). -/
def isMissing (s : Pointer) : Print Bool := do
  if !(← get).isBounded || !(← (isNull s : Lib Bool)) then return false
  breaks "the argument for %s is a null pointer"
  return true

/-- The next argument as one of a type after the default argument promotions (C23 7.23.6.2p9). -/
def argument (wanted : Ty) : Print Value := do
  match (← get).arguments with
  -- C23 7.23.6.2p2/2, 7.31.2.2p2/2
  | [] => undefined "7.23.6.2" 2
  | (value, type) :: rest =>
    modify fun own => { own with arguments := rest }
    takenAs wanted type value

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

/-- A length modifier at the beginning of a list, and the rest (C23 7.23.6.2p7). -/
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

/-- The integer type of a modifier (C23 7.23.6.2p7): `none` for one that there isn't for integers, and `some none` for a width that no type has. -/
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
    if modifier.startsWith "wf" then
      let width := ((modifier.drop 2).toString.toNat?).getD 0
      some <| (Headers.ofWidth profile isSigned width).map fun type =>
        let fast := if width = 8 then type else (profile.library.fast.map fun own => if isSigned then own else own.toUnsigned).getD type
        if own.width fast < width then type else fast
    else if modifier.startsWith "w" then some (Headers.ofWidth profile isSigned (((modifier.drop 1).toString.toNat?).getD 0))
    else none

/-- The floating type of a modifier (C23 7.23.6.2p7/4, 7.23.6.2p7/14 to 7.23.6.2p7/17). -/
def floatingTypeOf : String → Option FloatingType
  | "" | "l" => some .double
  | "L" => some .longDouble
  | "H" => some .decimal32
  | "D" => some .decimal64
  | "DD" => some .decimal128
  | _ => none

/-- A converted value in its field (C23 7.23.6.2p4/5, 7.23.6.2p10): `front` is its sign and what says its base, behind which the zeros go. -/
def emit (own : Specification) (front digits : List Nat) (hasZeros : Bool) : Print Unit := do
  let length := front.length + digits.length
  let pad := own.width.getD 0 - length
  let codes :=
    if pad = 0 then front ++ digits
    else if own.isLeft then front ++ digits ++ List.replicate pad 32
    else if hasZeros then front ++ List.replicate pad 48 ++ digits
    else List.replicate pad 32 ++ front ++ digits
  modify fun printed => { printed with codes := printed.codes ++ codes }

/-- What stands in front of the result of a signed conversion (C23 7.23.6.2p6/4 to 7.23.6.2p6/7). -/
def signOf (own : Specification) (isNegative : Bool) : List Nat :=
  if isNegative then [45] else if own.hasPlus then [43] else if own.hasSpace then [32] else []

/-- Something has no representation in the other kind of characters. -/
def failed : Print Unit := do
  fail "EILSEQ"
  modify fun own => { own with hasFailed := true }

/-- One conversion (C23 7.23.6.2p8, 7.31.2.2p8). -/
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
      let .integer n ← argument (.integer (type.promoted profile.integers)) | unsupported here 8
      let n ← (convertInteger profile.integers type n : Except Stop Int)
      let digits := if n = 0 && own.precision = some 0 then [] else padded (digitsIn 10 false n.natAbs) (own.precision.getD 1)
      emit own (signOf own (n < 0)) digits (own.hasZero && own.precision.isNone)
  | 'b' | 'B' | 'o' | 'u' | 'x' | 'X' =>
    match integerOf profile own.modifier false with
    | none => undefined here 7
    | some none => modify fun printed => { printed with hasFailed := true }
    | some (some type) =>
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
    let point := (((← (localeOf .numeric : Lib Locale)).texts.lookup "decimal_point").getD ".").toList.map Char.toNat
    let digits := floatingCodes format (← (directionFor type.isDecimal : Lib _)) own.letter own.precision own.isAlternative x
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
        if ending = Ending.wrong then failed else emit own [] units false
    else undefined here 7
  | 'p' =>
    if own.modifier ≠ "" then undefined here 7
    let pointer ← characterPointer
    -- As glibc writes it (C23 J.3.13p1).
    if !isTrue profile (.pointer pointer) then emit own [] (codes "(nil)") false
    else
      inMemory (Memory.checkUsable pointer) |> (liftM : Lib Unit → Print Unit)
      if let .storage number := pointer.origin then (liftM : Lib Unit → Print Unit) (inMemory (Memory.expose number))
      emit own [] (48 :: 120 :: digitsIn 16 false pointer.address) false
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

/-- The flags at the beginning of a specification (C23 7.23.6.2p6). -/
def flagsAt (own : Specification) : List Nat → Specification × List Nat
  | 45 :: rest => flagsAt { own with isLeft := true } rest
  | 43 :: rest => flagsAt { own with hasPlus := true } rest
  | 32 :: rest => flagsAt { own with hasSpace := true } rest
  | 35 :: rest => flagsAt { own with isAlternative := true } rest
  | 48 :: rest => flagsAt { own with hasZero := true } rest
  | rest => (own, rest)

/-- The specification behind a `%`, and what stands behind it. What an asterisk stands for comes from the arguments (C23 7.23.6.2p5, 7.31.2.2p5). -/
def specificationAt (codes : List Nat) : Print (Specification × List Nat) := do
  let (own, rest) := flagsAt {} codes
  let (own, rest) ← match rest with
    | 42 :: rest =>
      let .integer n ← argument .int | unsupported "7.23.6.2" 5
      pure (if n < 0 then { own with isLeft := true, width := some n.natAbs } else { own with width := some n.toNat }, rest)
    | _ => let (width, rest) := numberAt rest; pure ({ own with width }, rest)
  let (own, rest) ← match rest with
    | 46 :: 42 :: rest =>
      let .integer n ← argument .int | unsupported "7.23.6.2" 5
      pure ({ own with precision := if n < 0 then none else some n.toNat }, rest)
    | 46 :: rest => let (precision, rest) := numberAt rest; pure ({ own with precision := some (precision.getD 0) }, rest)
    | _ => pure (own, rest)
  let (modifier, rest) := modifierAt rest
  match rest with
  | letter :: rest => return ({ own with modifier, letter }, rest)
  -- C23 7.23.6.2p9/1
  | [] => undefined "7.23.6.2" 9

/-- A whole format (C23 7.23.6.2p3, 7.31.2.2p3). After something that has no representation there is nothing more. -/
def printAll (isWide : Bool) : (fuel : Nat) → List Nat → Print Unit
  | 0, _ => pure ()
  | _, [] => pure ()
  | fuel + 1, 37 :: rest => do
    let (own, rest) ← specificationAt rest
    convertOne isWide own
    if !(← get).hasFailed then printAll isWide fuel rest
  | fuel + 1, c :: rest => do
    modify fun own => { own with codes := own.codes.push c }
    printAll isWide fuel rest

/-- What comes out of a format with some arguments. -/
def printed (isWide : Bool) (format : Pointer) (arguments : List (Value × Ty)) (isBounded : Bool := false) : Lib Printed := do
  let (text, size) ← if isWide then do pure ((← wideStringAt format).map codeOf, (← types).size (← wideType)) else do pure ((← stringAt format).map (·.toNat), 1)
  let ((), own) ← (printAll isWide (text.length + 1) text).run { arguments, isBounded }
  -- C23 J.2p1: more characters than `int` can say.
  if 2 ^ 31 ≤ own.codes.size then undefined (if isWide then "7.31.2.2" else "7.23.6.2") 15
  return { own with reads := (format.address, (text.length + 1) * size) :: own.reads }

/-! ## The functions -/

/-- To a stream (C23 7.23.6.2, 7.31.2.2). -/
def printTo (isWide : Bool) (stream format : Pointer) (arguments : List (Value × Ty)) : Lib Int := do
  let number ← streamOf stream
  orient number (if isWide then .wide else .byte)
  let own ← printed isWide format arguments
  let isWritten ← if isWide then putWide number (own.codes.toList.map Int.ofNat) else do put number (own.codes.toList.map UInt8.ofNat); pure true
  if own.hasFailed then modifyStream number fun own => { own with hasError := true }
  return if own.hasFailed || !isWritten then -1 else own.codes.size

/-- To an array of characters with room for so many, or for all (C23 7.23.6.6p2, 7.23.6.7p2). -/
def printInto (s : Pointer) (n : Option Nat) (format : Pointer) (arguments : List (Value × Ty)) (clause : String) : Lib Int := do
  let own ← printed false format arguments
  let text := own.codes.toList.map UInt8.ofNat
  let text := match n with
    | some n => text.take (n - 1)
    | none => text
  if n ≠ some 0 then
    if own.reads.any fun (start, length) => start < s.address + text.length + 1 && s.address < start + length then undefined clause 2
    writeString s text
  return if own.hasFailed then -1 else own.codes.size

/-- To an array of wide characters with room for so many (C23 7.31.2.4p2, 7.31.2.4p3). -/
def printWide (s : Pointer) (n : Nat) (format : Pointer) (arguments : List (Value × Ty)) : Lib Int := do
  let own ← printed true format arguments
  if n ≠ 0 then writeWide s ((own.codes.toList.take (n - 1)).map Int.ofNat ++ [0])
  return if own.hasFailed || n ≤ own.codes.size then -1 else own.codes.size

/-- The same with a `va_list` (C23 7.23.6.9p2). -/
def withList (ap : Pointer) (own : List (Value × Ty) → Lib Int) : Lib Int := do
  let result ← own (← argumentsOf ap)
  forgetList ap
  return result

/-- C23 7.23.6.2 -/
def fprintf (stream format : Pointer) (rest : Rest) : Lib Int := printTo false stream format rest.arguments
/-- C23 7.23.6.4 -/
def printf (format : Pointer) (rest : Rest) : Lib Int := do printTo false (← standard 1) format rest.arguments
/-- C23 7.23.6.6 -/
def snprintf (s : Pointer) (n : Nat) (format : Pointer) (rest : Rest) : Lib Int := printInto s (some n) format rest.arguments "7.23.6.6"
/-- C23 7.23.6.7 -/
def sprintf (s format : Pointer) (rest : Rest) : Lib Int := printInto s none format rest.arguments "7.23.6.7"
/-- C23 7.23.6.9 -/
def vfprintf (stream format ap : Pointer) : Lib Int := withList ap (printTo false stream format)
/-- C23 7.23.6.11 -/
def vprintf (format ap : Pointer) : Lib Int := do withList ap (printTo false (← standard 1) format)
/-- C23 7.23.6.13 -/
def vsnprintf (s : Pointer) (n : Nat) (format ap : Pointer) : Lib Int := withList ap fun arguments => printInto s (some n) format arguments "7.23.6.13"
/-- C23 7.23.6.14 -/
def vsprintf (s format ap : Pointer) : Lib Int := withList ap fun arguments => printInto s none format arguments "7.23.6.14"
/-- C23 7.31.2.2 -/
def fwprintf (stream format : Pointer) (rest : Rest) : Lib Int := printTo true stream format rest.arguments
/-- C23 7.31.2.12 -/
def wprintf (format : Pointer) (rest : Rest) : Lib Int := do printTo true (← standard 1) format rest.arguments
/-- C23 7.31.2.4 -/
def swprintf (s : Pointer) (n : Nat) (format : Pointer) (rest : Rest) : Lib Int := printWide s n format rest.arguments
/-- C23 7.31.2.6 -/
def vfwprintf (stream format ap : Pointer) : Lib Int := withList ap (printTo true stream format)
/-- C23 7.31.2.10 -/
def vwprintf (format ap : Pointer) : Lib Int := do withList ap (printTo true (← standard 1) format)
/-- C23 7.31.2.8 -/
def vswprintf (s : Pointer) (n : Nat) (format ap : Pointer) : Lib Int := withList ap (printWide s n format)

/-- C23 7.24.2.4 and 7.24.2.5: a format with one conversion and no more, for a number of this type. -/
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
  let digits := floatingCodes format (← directionFor type.isDecimal) letter precision false x
  let front := (if x.isNegative then [45] else []) ++ if lowered letter = 97 && x.isFinite && (profile.format type).base = 2 then [48, if letter = 65 then 88 else 120] else []
  let all := (front ++ digits).map UInt8.ofNat
  if n ≠ 0 then writeString s (all.take (n - 1))
  return all.length

/-- C23 7.23.10.4 -/
def perror (s : Pointer) : Lib Unit := do
  let message := bytesOfText (← Strings.messageOf (← errno))
  let front ← if ← isNull s then pure [] else stringAt s
  orient 2 .byte
  put 2 ((if front.isEmpty then [] else front ++ [58, 32]) ++ message ++ [10])

def printEntries : List Entry :=
  [entry "fprintf" fprintf, entry "printf" printf, entry "snprintf" snprintf, entry "sprintf" sprintf, entry "vfprintf" vfprintf, entry "vprintf" vprintf, entry "vsnprintf" vsnprintf, entry "vsprintf" vsprintf,
    entry "fwprintf" fwprintf, entry "wprintf" wprintf, entry "swprintf" swprintf, entry "vfwprintf" vfwprintf, entry "vwprintf" vwprintf, entry "vswprintf" vswprintf, entry "strfromd" (strfrom .double "7.24.2.4"),
    entry "strfromf" (strfrom .float "7.24.2.4"), entry "strfroml" (strfrom .longDouble "7.24.2.4"), entry "perror" perror]

end IsoC.Library
