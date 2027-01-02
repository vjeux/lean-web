import IsoC.Library.Streams

/-!
# <locale.h>

C23 7.11. Which locales there are is the profile's matter (C23 7.11.2p3).
-/

namespace IsoC.Library

/-- The categories by the numbers that our header gives them; `LC_ALL` is 6 (C23 7.11.1p3). -/
def categories : List (Int × String × LocaleCategory) :=
  [(0, "LC_CTYPE", .ctype), (1, "LC_NUMERIC", .numeric), (2, "LC_TIME", .time), (3, "LC_COLLATE", .collate), (4, "LC_MONETARY", .monetary)]

/-- The locale with a name, by which an empty one is that of the host (C23 7.11.2p3/1, 7.11.2p3/2). -/
def localeNamed (name : String) : Lib (Option String) := do
  let library := (← profile).library
  let name := if name = "" then library.native else name
  return (library.locales.find? fun own => own.name = name || own.others.contains name).map fun own => if own.name = "C" then "C" else name

/-- The string for the whole locale: one name, or one for each category where they differ. `setlocale` takes it again (C23 7.11.2p8/1). -/
def wholeName (locale : LocaleCategory → String) : String :=
  let names := categories.map fun (_, name, category) => (name, locale category)
  match names with
  | (_, first) :: rest => if rest.all (·.2 = first) then first else ";".intercalate (names.map fun (name, own) => name ++ "=" ++ own)
  | [] => "C"

/-- C23 7.11.2. The string that the call before has returned is over (C23 7.11.2p8/3, 7.11.2p2/1, 7.11.2p2/2, 7.11.2p6/1, 7.11.2p6/2, 7.11.2p8/2). -/
def setlocale (category : Int) (locale : Pointer) : Lib (Option Pointer) := do
  alone "locale" "7.11.2" 5
  let answer (name : String) : Lib (Option Pointer) := do
    let own ← ownString "setlocale" (bytesOfText name) ⟨"7.11.2", 8⟩
    makeReadOnly own "7.11.2" 8
    untilEnd own "7.11.2" 8
    return some own
  let own := categories.find? fun (number, _, _) => number = category
  if own.isNone && category ≠ 6 then return none
  let current := (← data).locale
  -- C23 7.11.2p7
  if ← isNull locale then return ← answer (match own with | some (_, _, category) => current category | none => wholeName current)
  let name := textOf (← stringAt locale)
  match own with
  | some (_, _, category) =>
    match ← localeNamed name with
    | none => return none
    | some name =>
      modifyData fun data => { data with isStale := fun own => data.isStale own || (category = .ctype && data.locale .ctype ≠ name), locale := fun other => if other = category then name else data.locale other }
      answer name
  | none =>
    let parts := if name.contains '=' then name.splitOn ";" |>.map fun part => (((part.splitOn "=").headD ""), ((part.splitOn "=").getD 1 "")) else categories.map fun (_, own, _) => (own, name)
    let mut new := current
    for (own, name) in parts do
      let some (_, _, category) := categories.find? fun (_, other, _) => other = own | return none
      let some name ← localeNamed name | return none
      let before := new
      new := fun other => if other = category then name else before other
    modifyData fun data => { data with isStale := fun own => data.isStale own || data.locale .ctype ≠ new .ctype, locale := new }
    answer (wholeName new)

/-- The members of `struct lconv` that are strings and that are numbers, each with its category (C23 7.11.3.1p3/5 to 7.11.3.1p3/22, 7.11.3.1p3/37 to 7.11.3.1p3/40). -/
def conventionTexts : List (String × LocaleCategory) :=
  [("decimal_point", .numeric), ("thousands_sep", .numeric), ("grouping", .numeric), ("int_curr_symbol", .monetary), ("currency_symbol", .monetary), ("mon_decimal_point", .monetary), ("mon_thousands_sep", .monetary),
    ("mon_grouping", .monetary), ("positive_sign", .monetary), ("negative_sign", .monetary)]

/-- C23 7.11.3.1p3/23 to 7.11.3.1p3/36, 7.11.3.1p3/41 to 7.11.3.1p3/54 -/
def conventionNumbers : List String :=
  ["int_frac_digits", "frac_digits", "p_cs_precedes", "p_sep_by_space", "n_cs_precedes", "n_sep_by_space", "p_sign_posn", "n_sign_posn", "int_p_cs_precedes", "int_p_sep_by_space", "int_n_cs_precedes", "int_n_sep_by_space",
    "int_p_sign_posn", "int_n_sign_posn"]

/-- What the structure has for the current locale (C23 7.11.3.1p2). Each string is there once, and stays (C23 7.11.1p2/6, 7.11.3.1p3/1 to 7.11.3.1p3/4). -/
def conventions : Lib (List Byte) := do
  let mut members : List (String × Value) := []
  for (name, category) in conventionTexts do
    let text := ((← localeOf category).texts.lookup name).getD ""
    let key := "localeconv " ++ name ++ " " ++ text
    let own ← match (← data).own[key]? with
      | some storage => inMemory (Memory.start storage)
      | none => ownString key (bytesOfText text)
    makeReadOnly own "7.11.3.1" 8
    members := members ++ [(name, .pointer own)]
  let locale ← localeOf .monetary
  let greatest := (← profile).integers.greatestOf .char
  for name in conventionNumbers do
    members := members ++ [(name, .integer (((locale.numbers.lookup name).map Int.ofNat).getD greatest))]
  let .bytes bytes ← structureOf "lconv" members | unsupported "7.11.3.1" 2
  return bytes

/-- C23 7.11.3.1. The object is the same one each time (C23 7.11.3.1p8/2, 7.11.3.1p8/1). -/
def localeconv : Lib Pointer := do
  let bytes ← conventions
  match (← data).own["localeconv"]? with
  | some storage =>
    inMemory (Memory.writeBytes storage 0 bytes)
    inMemory (Memory.start storage)
  | none =>
    let some number := (← types).tags.records.findIdx? fun own => own.tag = some "lconv" && own.members.isSome | unsupported "7.11.3.1" 2
    let own ← ownObject "localeconv" (.record number) bytes
    makeReadOnly own "7.11.3.1" 8
    return own

/-- `setlocale` can change what such an object has, where the category is one that it is for (C23 7.11.3.1p8/3). -/
def changeConventions (category : Int) : Lib Unit := do
  if [6, 4, 1].contains category then
    if let some storage := (← data).own["localeconv"]? then
      if (← ask "7.11.3.1" 8 2) = 1 then inMemory (Memory.writeBytes storage 0 (← conventions))

/-- C23 7.11.2, and what comes of it for the structure of `localeconv`. -/
def setlocaleWhole (category : Int) (locale : Pointer) : Lib (Option Pointer) := do
  let result ← setlocale category locale
  if result.isSome && !(← isNull locale) then changeConventions category
  return result

/-- The functions of <locale.h> by their names (C23 7.11). -/
def localeEntries : List Entry := [entry "setlocale" setlocaleWhole, entry "localeconv" localeconv]

end IsoC.Library
