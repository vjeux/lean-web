import IsoC.Library.Streams

/-!
# <locale.h>

C23 7.11. Which locales there are is the profile's matter (C23 7.11.2p3).
-/

namespace IsoC.Library

/-- The categories by the numbers that our header gives them; `LC_ALL` is 6. -/
def categories : List (Int × String × LocaleCategory) :=
  [(0, "LC_CTYPE", .ctype), (1, "LC_NUMERIC", .numeric), (2, "LC_TIME", .time), (3, "LC_COLLATE", .collate), (4, "LC_MONETARY", .monetary)]

/-- The locale with a name, by which an empty one is that of the host (C23 7.11.2p3/1). -/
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

/-- C23 7.11.2. The string that the call before has returned is over (C23 7.11.2p8/3). -/
def setlocale (category : Int) (locale : Pointer) : Lib (Option Pointer) := do
  alone "locale" "7.11.2" 5
  let answer (name : String) : Lib (Option Pointer) := do
    let own ← ownString "setlocale" (bytesOfText name)
    makeReadOnly own "7.11.2" 8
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
      modifyData fun data => { data with locale := fun other => if other = category then name else data.locale other }
      answer name
  | none =>
    let parts := if name.contains '=' then name.splitOn ";" |>.map fun part => (((part.splitOn "=").headD ""), ((part.splitOn "=").getD 1 "")) else categories.map fun (_, own, _) => (own, name)
    let mut new := current
    for (own, name) in parts do
      let some (_, _, category) := categories.find? fun (_, other, _) => other = own | return none
      let some name ← localeNamed name | return none
      let before := new
      new := fun other => if other = category then name else before other
    modifyData fun data => { data with locale := new }
    answer (wholeName new)

/-- The members of `struct lconv` that are strings and that are numbers, each with its category (C23 7.11.3.1p3). -/
def conventionTexts : List (String × LocaleCategory) :=
  [("decimal_point", .numeric), ("thousands_sep", .numeric), ("grouping", .numeric), ("int_curr_symbol", .monetary), ("currency_symbol", .monetary), ("mon_decimal_point", .monetary), ("mon_thousands_sep", .monetary),
    ("mon_grouping", .monetary), ("positive_sign", .monetary), ("negative_sign", .monetary)]

def conventionNumbers : List String :=
  ["int_frac_digits", "frac_digits", "p_cs_precedes", "p_sep_by_space", "n_cs_precedes", "n_sep_by_space", "p_sign_posn", "n_sign_posn", "int_p_cs_precedes", "int_p_sep_by_space", "int_n_cs_precedes", "int_n_sep_by_space",
    "int_p_sign_posn", "int_n_sign_posn"]

/-- C23 7.11.3.1 -/
def localeconv : Lib Pointer := do
  let mut members : List (String × Value) := []
  for (name, category) in conventionTexts do
    let text := ((← localeOf category).texts.lookup name).getD ""
    let own ← ownString ("localeconv " ++ name) (bytesOfText text)
    makeReadOnly own "7.11.3.1" 8
    members := members ++ [(name, .pointer own)]
  let locale ← localeOf .monetary
  let greatest := (← profile).integers.greatestOf .char
  for name in conventionNumbers do
    members := members ++ [(name, .integer (((locale.numbers.lookup name).map Int.ofNat).getD greatest))]
  let .bytes bytes ← structureOf "lconv" members | unsupported "7.11.3.1" 2
  let some number := (← types).tags.records.findIdx? fun own => own.tag = some "lconv" && own.members.isSome | unsupported "7.11.3.1" 2
  let own ← ownObject "localeconv" (.record number) bytes
  makeReadOnly own "7.11.3.1" 8
  return own

def localeEntries : List Entry := [entry "setlocale" setlocale, entry "localeconv" localeconv]

end IsoC.Library
