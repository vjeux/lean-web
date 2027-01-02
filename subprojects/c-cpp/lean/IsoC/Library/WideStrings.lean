import IsoC.Library.Multibyte
import IsoC.Library.Strings

/-!
# Wide strings and wide characters

C23 7.31.4, as far as it isn't about numbers, and 7.32. The functions are those of <string.h> and <ctype.h> for elements of the type `wchar_t`, which are ordered as the numbers that they are (C23 7.31.4.5.1p1).
-/

namespace IsoC.Library.WideStrings

/-- The size of a wide character. -/
def wideSize : Lib Nat := return (← types).size (← wideType)

/-- So many elements of an array (C23 7.31.4.1p1/3, 7.31.4.1p2/2, 7.31.4.1p1/2, 7.31.4.1p2/1, 7.31.4.1p2/3). -/
def readWide (s : Pointer) (n : Nat) : Lib (List Int) := do
  let type ← wideType
  let size ← wideSize
  if n = 0 then
    let _ ← readArray s 0
    return []
  checkLength s (n * size)
  (List.range n).mapM fun (i : Nat) => do
    let .integer value ← load (← inMemory (Memory.move s ((i * size : Nat) : Int))) type | unsupported "7.31.4.1" 1
    return value

/-- A pointer to the element with a number. -/
def at_ (s : Pointer) (number : Nat) : Lib Pointer := do inMemory (Memory.move s (number * (← wideSize)))

/-- Whether two arrays of so many elements share something (C23 7.31.1p7). -/
def checkApart (a b : Pointer) (countA countB : Nat) : Lib Unit := do
  let size ← wideSize
  if 0 < countA && 0 < countB && overlap a b (countA * size) (countB * size) then undefined "7.31.1" 7

/-- C23 7.31.4.3.1, 7.31.4.3.1p2, 7.31.4.3.1p3 -/
def wcscpy (s1 s2 : Pointer) : Lib Pointer := do
  let text ← wideStringAt s2
  checkApart s1 s2 (text.length + 1) (text.length + 1)
  writeWide s1 (text ++ [0])
  return s1

/-- C23 7.31.4.3.2, 7.31.4.3.2p2, 7.31.4.3.2p3, 7.31.4.3.2p4 -/
def wcsncpy (s1 s2 : Pointer) (n : Nat) : Lib Pointer := do
  let text ← wideStringAt s2 (some n)
  checkApart s1 s2 n (min n (text.length + 1))
  writeWide s1 (text ++ List.replicate (n - text.length) 0)
  return s1

/-- C23 7.31.4.3.3, 7.31.4.3.3p2, 7.31.4.3.3p3 -/
def wmemcpy (s1 s2 : Pointer) (n : Nat) : Lib Pointer := do
  let _ ← readArray s2 (n * (← wideSize))
  checkApart s1 s2 n n
  Strings.memmove s1 s2 (n * (← wideSize))

/-- C23 7.31.4.3.4, 7.31.4.3.4p2/1, 7.31.4.3.4p2/2, 7.31.4.3.4p3 -/
def wmemmove (s1 s2 : Pointer) (n : Nat) : Lib Pointer := do Strings.memmove s1 s2 (n * (← wideSize))

/-- C23 7.31.4.4.1, 7.31.4.4.1p2/1, 7.31.4.4.1p2/2, 7.31.4.4.1p3 -/
def wcscat (s1 s2 : Pointer) : Lib Pointer := do
  let (front, back) := (← wideStringAt s1, ← wideStringAt s2)
  checkApart s1 s2 (front.length + back.length + 1) (back.length + 1)
  writeWide (← at_ s1 front.length) (back ++ [0])
  return s1

/-- C23 7.31.4.4.2, 7.31.4.4.2p2/1 to 7.31.4.4.2p2/3, 7.31.4.4.2p3 -/
def wcsncat (s1 s2 : Pointer) (n : Nat) : Lib Pointer := do
  let (front, back) := (← wideStringAt s1, ← wideStringAt s2 (some n))
  checkApart s1 s2 (front.length + back.length + 1) (min n (back.length + 1))
  writeWide (← at_ s1 front.length) (back ++ [0])
  return s1

/-- Any number with the sign of a comparison (C23 7.31.4.5.2p3, 7.31.4.5.1p1). -/
def signOf (a b : List Int) : Lib Int := do
  let rec go : List Int → List Int → Int
    | [], [] => 0
    | [], _ => -1
    | _, [] => 1
    | x :: a, y :: b => if x = y then go a b else if x < y then -1 else 1
  -- A string that is the beginning of another one is as if it had its null character there.
  let sign := go (a ++ [0]) (b ++ [0])
  if sign = 0 then return 0
  return sign * (1 + (← ask "7.31.4.5.2" 3 (2 ^ 31 - 1)))

/-- C23 7.31.4.5.2, 7.31.4.5.2p2 -/
def wcscmp (s1 s2 : Pointer) : Lib Int := do signOf (← wideStringAt s1) (← wideStringAt s2)
/-- C23 7.31.4.5.3, 7.31.4.5.3p3: in the order of the locale. -/
def wcscoll (s1 s2 : Pointer) : Lib Int := do
  let locale ← localeOf .collate
  let keyOf (s : Pointer) : Lib (List Int) := return (locale.key ((← wideStringAt s).map codeOf)).map Int.ofNat
  signOf (← keyOf s1) (← keyOf s2)
/-- C23 7.31.4.5.4, 7.31.4.5.4p2, 7.31.4.5.4p3 -/
def wcsncmp (s1 s2 : Pointer) (n : Nat) : Lib Int := do signOf (← wideStringAt s1 (some n)) (← wideStringAt s2 (some n))
/-- C23 7.31.4.5.6, 7.31.4.5.6p2, 7.31.4.5.6p3 -/
def wmemcmp (s1 s2 : Pointer) (n : Nat) : Lib Int := do signOf (← readWide s1 n) (← readWide s2 n)

/-- C23 7.31.4.5.5, 7.31.4.5.5p2/1 to 7.31.4.5.5p2/4, 7.31.4.5.5p3/1, 7.31.4.5.5p3/2 -/
def wcsxfrm (s1 s2 : Pointer) (n : Nat) : Lib Nat := do
  let locale ← localeOf .collate
  let whole ← wideStringAt s2
  let text := (locale.key (whole.map codeOf)).map Int.ofNat
  if n = 0 then return text.length
  checkApart s1 s2 (min n (text.length + 1)) (whole.length + 1)
  if text.length < n then writeWide s1 (text ++ [0]) else writeArray s1 (List.replicate (n * (← wideSize)) .indeterminate)
  return text.length

/-- The pointer to what was found, or a null pointer. -/
def found? (s : Pointer) (found : Option Nat) : Lib (Option Pointer) := do
  match found with
  | some number => return some (← at_ s number)
  | none => return none

/-- C23 7.31.4.6.2, 7.31.4.6.2p2, 7.31.4.6.2p3 -/
def wcschr (s : Pointer) (c : Int) : Lib (Option Pointer) := do found? s (((← wideStringAt s) ++ [0]).findIdx? (· = c))

/-- C23 7.31.4.6.3, 7.31.4.6.3p2, 7.31.4.6.3p3 -/
def wcscspn (s1 s2 : Pointer) : Lib Nat := do
  let others ← wideStringAt s2
  return ((← wideStringAt s1).takeWhile fun c => !others.contains c).length

/-- C23 7.31.4.6.4, 7.31.4.6.4p2, 7.31.4.6.4p3 -/
def wcspbrk (s1 s2 : Pointer) : Lib (Option Pointer) := do
  let others ← wideStringAt s2
  found? s1 ((← wideStringAt s1).findIdx? others.contains)

/-- C23 7.31.4.6.5, 7.31.4.6.5p2, 7.31.4.6.5p3 -/
def wcsrchr (s : Pointer) (c : Int) : Lib (Option Pointer) := do
  let text := (← wideStringAt s) ++ [0]
  found? s ((text.reverse.findIdx? (· = c)).map fun place => text.length - 1 - place)

/-- C23 7.31.4.6.6, 7.31.4.6.6p2, 7.31.4.6.6p3 -/
def wcsspn (s1 s2 : Pointer) : Lib Nat := do
  let others ← wideStringAt s2
  return ((← wideStringAt s1).takeWhile others.contains).length

/-- C23 7.31.4.6.7, 7.31.4.6.7p2, 7.31.4.6.7p3/1, 7.31.4.6.7p3/2 -/
def wcsstr (s1 s2 : Pointer) : Lib (Option Pointer) := do found? s1 (Strings.firstIn (← wideStringAt s2) (← wideStringAt s1) 0)

/-- C23 7.31.4.6.8: where it goes on is in an object of the program, and a null pointer there says that nothing is left (C23 7.31.4.6.8p2/1, 7.31.4.6.8p2/2, 7.31.4.6.8p3/1, 7.31.4.6.8p3/3, 7.31.4.6.8p4/1 to 7.31.4.6.8p4/3, 7.31.4.6.8p5/1 to
7.31.4.6.8p5/3, 7.31.4.6.8p6, 7.31.4.6.8p7). -/
def wcstok (s1 s2 ptr : Pointer) : Lib (Option Pointer) := do
  let separators ← wideStringAt s2
  let type : Ty := .pointer (← wideType)
  let start ← if ← isNull s1 then do
      let .pointer own ← load ptr type | unsupported "7.31.4.6.8" 3
      checkSequence ptr (.pointer own) ⟨"7.31.4.6.8", 3⟩
      pure own
    else pure s1
  let finish (own : Pointer) : Lib Unit := do
    store ptr type (.pointer own)
    noteSequence ptr (.pointer own)
  if ← isNull start then return none
  let text ← wideStringAt start
  let skipped := (text.takeWhile separators.contains).length
  let rest := text.drop skipped
  if rest.isEmpty then finish (← null); return none
  let token := rest.takeWhile fun c => !separators.contains c
  let first ← at_ start skipped
  if token.length = rest.length then finish (← null)
  else
    writeWide (← at_ first token.length) [0]
    finish (← at_ first (token.length + 1))
  return some first

/-- C23 7.31.4.6.9, 7.31.4.6.9p2, 7.31.4.6.9p3 -/
def wmemchr (s : Pointer) (c : Int) (n : Nat) : Lib (Option Pointer) := do
  let type ← wideType
  let rec go : Nat → Nat → Lib (Option Nat)
    | 0, _ => pure none
    | fuel + 1, place => do
      let .integer value ← load (← at_ s place) type | unsupported "7.31.4.6.9" 2
      if value = c then return some place else go fuel (place + 1)
  if n = 0 then let _ ← readArray s 0
  found? s (← go n 0)

/-- C23 7.31.4.7.1, 7.31.4.7.1p2, 7.31.4.7.1p3 -/
def wcslen (s : Pointer) : Lib Nat := return (← wideStringAt s).length

/-- C23 7.31.4.7.2, 7.31.4.7.2p2, 7.31.4.7.2p3 -/
def wmemset (s : Pointer) (c : Int) (n : Nat) : Lib Pointer := do
  if n = 0 then let _ ← readArray s 0
  writeWide s (List.replicate n c)
  return s

/-! ## <wctype.h> -/

/-- The argument of these functions is a wide character or WEOF (C23 7.32.1p5/1, 7.32.1p5/2). -/
def wideOf (wc : Int) : Lib (Option Nat) := do
  if wc = (← wideEnd) then return none
  if !(← profile).integers.represents (← profile).integers.wideCharacters wc then critical "7.32.1" 5
  return some (codeOf wc)

/-- Any number but 0 for a character of a class (C23 7.32.2.2.1p1). Where a byte stands for a character, the function of <ctype.h> says the same (C23 7.32.2.2.1p2, 7.32.1p6). -/
def tests (kind : String) (wc : Int) : Lib Int := do
  match ← wideOf wc with
  | some c => if (← localeOf .ctype).isOf kind c then notZero "7.32.2.2.1" 1 else return 0
  | none => return 0

/-- C23 7.32.2.2.2, 7.32.2.2.2p2 -/
def iswalnum := tests "alnum"
/-- C23 7.32.2.2.3, 7.32.2.2.3p2 -/
def iswalpha := tests "alpha"
/-- C23 7.32.2.2.4, 7.32.2.2.4p2/1 -/
def iswblank := tests "blank"
/-- C23 7.32.2.2.5, 7.32.2.2.5p2 -/
def iswcntrl := tests "cntrl"
/-- C23 7.32.2.2.6, 7.32.2.2.6p2 -/
def iswdigit := tests "digit"
/-- C23 7.32.2.2.7, 7.32.2.2.7p2 -/
def iswgraph := tests "graph"
/-- C23 7.32.2.2.8, 7.32.2.2.8p2 -/
def iswlower := tests "lower"
/-- C23 7.32.2.2.9, 7.32.2.2.9p2 -/
def iswprint := tests "print"
/-- C23 7.32.2.2.10 -/
def iswpunct := tests "punct"
/-- C23 7.32.2.2.11, 7.32.2.2.11p2 -/
def iswspace := tests "space"
/-- C23 7.32.2.2.12, 7.32.2.2.12p2 -/
def iswupper := tests "upper"
/-- C23 7.32.2.2.13, 7.32.2.2.13p2 -/
def iswxdigit := tests "xdigit"

/-- The classes by the numbers that `wctype` gives them: 1 for the first one (C23 7.32.2.3.2p3/1, 7.32.2.3.2p3/2, 7.32.2.3.1p1). -/
def kinds : List String := ["lower", "upper", "alpha", "digit", "xdigit", "alnum", "space", "blank", "print", "graph", "punct", "cntrl"]

/-- A value that `wctype` or `wctrans` gives is for the locale that holds then (C23 7.32.2.3.2p2/2, 7.32.3.2.2p2/2). -/
def describe (isMapping : Bool) (number : Nat) : Lib Unit := do
  let name := (← localeOf .ctype).name
  modifyData fun data => { data with described := data.described.insert (isMapping, number) (name :: (data.described[(isMapping, number)]?).getD []) }

/-- A description is only for the locale that it was asked in (C23 7.32.2.3.2p2, 7.32.3.2.2p2). -/
def checkDescribed (isMapping : Bool) (number : Nat) (clause : String) : Lib Unit := do
  let name := (← localeOf .ctype).name
  if !((← data).described[(isMapping, number)]?).any (·.contains name) then undefined clause 2

/-- C23 7.32.2.3.3. Every locale here has the classes of the text, and some have more (C23 7.32.1p2/5, 7.32.2.3.3p2, 7.32.2.3.3p3, 7.32.2.3.3p4). -/
def wctype (property : Pointer) : Lib Nat := do
  let name := textOf (← stringAt property)
  let number := (((kinds ++ (← localeOf .ctype).classes).findIdx? (· = name)).map (· + 1)).getD 0
  if number ≠ 0 then describe false number
  return number

/-- C23 7.32.2.3.2, 7.32.2.3.2p2/1, 7.32.2.3.2p4/1, 7.32.2.3.2p4/2 -/
def iswctype (wc : Int) (desc : Nat) : Lib Int := do
  if desc = 0 then return 0
  let some kind := (kinds ++ (← localeOf .ctype).classes)[desc - 1]? | critical "7.32.2.3.2" 2
  checkDescribed false desc "7.32.2.3.2"
  tests kind wc

/-- A character of the one class as its partner of the other one, where it has one (C23 7.32.3.1.1p3, 7.32.3.1.2p3, 7.32.3.1.1p2, 7.32.3.1.2p2). -/
def toOther (from_ to : String) (map : Locale → Nat → Nat) (wc : Int) : Lib Int := do
  let some c ← wideOf wc | return wc
  let locale ← localeOf .ctype
  return if locale.isOf from_ c && locale.isOf to (map locale c) then map locale c else wc

/-- C23 7.32.3.1.1 -/
def towlower := toOther "upper" "lower" (·.toLower)
/-- C23 7.32.3.1.2 -/
def towupper := toOther "lower" "upper" (·.toUpper)

/-- C23 7.32.3.2.3: a pointer into an array of ours, as the type is one of a pointer here. Some locales have more mappings than the two of the text (C23 7.32.1p2/3, 7.32.3.2.1p1, 7.32.3.2.3p2, 7.32.3.2.3p3, 7.32.3.2.3p4). -/
def wctrans (property : Pointer) : Lib (Option Pointer) := do
  let name := textOf (← stringAt property)
  match (["tolower", "toupper"] ++ (← localeOf .ctype).mappings.map (·.1)).findIdx? (· = name) with
  | none => return none
  | some number =>
    describe true number
    let own ← match (← data).own["wctrans"]? with
      | some storage => inMemory (Memory.start storage)
      | none =>
        let count := (← profile).library.locales.foldl (fun most own => max most (own.mappings.length + 2)) 2
        ownObject "wctrans" (.array .int (.known count)) (List.replicate (4 * count) (.value 0))
    return some (← inMemory (Memory.move own (4 * number)))

/-- C23 7.32.3.2.2, 7.32.3.2.2p2/1, 7.32.3.2.2p3/1, 7.32.3.2.2p3/2, 7.32.3.2.2p4/1, 7.32.3.2.2p4/2 -/
def towctrans (wc : Int) (desc : Pointer) : Lib Int := do
  if ← isNull desc then return wc
  let some storage := (← data).own["wctrans"]? | critical "7.32.3.2.2" 2
  let own ← inMemory (Memory.start storage)
  if desc.address < own.address || (desc.address - own.address) % 4 ≠ 0 then critical "7.32.3.2.2" 2
  let number := (desc.address - own.address) / 4
  checkDescribed true number "7.32.3.2.2"
  match number with
  | 0 => towlower wc
  | 1 => towupper wc
  | number + 2 =>
    let some (_, map) := (← localeOf .ctype).mappings[number]? | undefined "7.32.3.2.2" 2
    match ← wideOf wc with
    | some c => return map c
    | none => return wc

/-- The functions of <wchar.h> and <wctype.h> that aren't somewhere else, by their names (C23 7.31, 7.32). -/
def entries : List Entry :=
  [entry "wcscpy" wcscpy, entry "wcsncpy" wcsncpy, entry "wmemcpy" wmemcpy, entry "wmemmove" wmemmove, entry "wcscat" wcscat, entry "wcsncat" wcsncat, entry "wcscmp" wcscmp, entry "wcscoll" wcscoll,
    entry "wcsncmp" wcsncmp, entry "wmemcmp" wmemcmp, entry "wcsxfrm" wcsxfrm, entry "wcschr" wcschr, entry "wcscspn" wcscspn, entry "wcspbrk" wcspbrk, entry "wcsrchr" wcsrchr, entry "wcsspn" wcsspn, entry "wcsstr" wcsstr,
    entry "wcstok" wcstok, entry "wmemchr" wmemchr, entry "wcslen" wcslen, entry "wmemset" wmemset, entry "iswalnum" iswalnum, entry "iswalpha" iswalpha, entry "iswblank" iswblank, entry "iswcntrl" iswcntrl,
    entry "iswdigit" iswdigit, entry "iswgraph" iswgraph, entry "iswlower" iswlower, entry "iswprint" iswprint, entry "iswpunct" iswpunct, entry "iswspace" iswspace, entry "iswupper" iswupper, entry "iswxdigit" iswxdigit,
    entry "wctype" wctype, entry "iswctype" iswctype, entry "towlower" towlower, entry "towupper" towupper, entry "wctrans" wctrans, entry "towctrans" towctrans]

end IsoC.Library.WideStrings
