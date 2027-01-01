import Intl.Answers.Values
import Intl.Implementation

/-!
# Answers about the comparison of strings

What ECMA-402 leaves to an implementation for `Intl.Collator`: the data of its locales (§10.2.3) and the order of two strings (§10.3.3.2), by the collations of the locale data (UTS #35 Part 5, UTS #10).
-/

namespace Intl.Answers

open Ecma
open EcmaEngine (LocaleChoices)
open Unicode.Collation (TailoredCollator Options Strength)

variable {O : Ops}

/-- The [[SortLocaleData]] or [[SearchLocaleData]] of a locale (§10.2.3). The first value of a key holds when nobody asks: *null* for the collation, which stands for the default one, and for the order of cases what the rules of that one say. They
also say whether punctuation is ignored, as in Thai. For searching no type can be asked for (`docs/disagreements.md`, `collations-for-searching`), and the settings are those of the root. -/
def collatorField (I : Implementation) (isSearch : Bool) (own : Collation.OfLocale) : Answer O := match own.collator? own.defaultType with
  | none => .missing n%"Intl.Collation.OfLocale.collator?"
  | some default_ =>
    let types := if isSearch then [] else own.types
    let caseFirst := if isSearch || I.choices.asksForNoCaseFirst then "false" else match default_.options.caseFirst with
      | .upper => "upper"
      | .lower => "lower"
      | .off => "false"
    .record n%"Record" [
      (n%"co", .listOf (.pure .null :: types.map .text)), (n%"kn", .texts ["false", "true"]),
      (n%"kf", .texts (caseFirst :: ["upper", "lower", "false"].filter (· != caseFirst))),
      (n%"sensitivity", .text "variant"), (n%"ignorePunctuation", .bool (!isSearch && default_.options.isShifted))]

/-- What a program asks of a collator: the slots of an Intl.Collator (§10.4). -/
structure CollatorSlots where
  locale : String
  usage : String := "sort"
  collation : String := "default"
  sensitivity : String := "variant"
  caseFirst : String := "false"
  isNumeric : Bool := false
  ignoresPunctuation : Bool := false

/-- The settings of a collator for these: the sensitivity as levels (§10.3.3.2, Table 4), and punctuation that is ignored as the weights that are shifted away (UTS #35 Part 5, `#Common_Settings`). What nobody can ask for stays as the rules have it. -/
def settingsFor (own : Options) (asked : CollatorSlots) : Options :=
  let (strength, hasCaseLevel) : Strength × Bool := match asked.sensitivity with
    | "base" => (.primary, false)
    | "accent" => (.secondary, false)
    | "case" => (.primary, true)
    | _ => (.tertiary, false)
  { own with
    strength, hasCaseLevel, isNumeric := asked.isNumeric, isShifted := asked.ignoresPunctuation
    caseFirst := match asked.caseFirst with
      | "upper" => .upper
      | "lower" => .lower
      | _ => .off }

/-- The collator for what a program asks: of its locale, for searching or for a type, with these settings. -/
def collatorFor (I : Implementation) (asked : CollatorSlots) : Option TailoredCollator := do
  let all ← I.collators
  let own ← all.find? (← all.nameOf (withoutKeys asked.locale))
  let c ← own.collator? (if asked.usage == "search" then "search" else if asked.collation == "default" then own.defaultType else asked.collation)
  some { table := { c.table with mostDigits := if I.choices.longNumbers == .whole then none else some 254 }, options := settingsFor c.options asked }

/-- Two texts from where SpiderMonkey begins to compare them when numbers count by their value (`LongNumbers.cutBehindEqualDigits`). Of the digits that both have in front of the first difference, only the last one that is not 0 stays, with the zeros
behind it, and that one only if a 0 or the end of a number is next. For numbers of up to 254 digits that changes nothing. `front` and `digits` are what was read and stays, the last first. -/
def behindEqualDigits (digit? : Nat → Option Nat) (front digits : List Nat) : List Nat → List Nat → List Nat × List Nat
  | a :: as, b :: bs =>
    if a == b then match digit? a with
      | some 0 => behindEqualDigits digit? front (a :: digits) as bs
      | some _ => behindEqualDigits digit? front [a] as bs
      | none => behindEqualDigits digit? (a :: (digits ++ front)) [] as bs
    else
      let front := match digit? a, digit? b with
        | some (_ + 1), some (_ + 1) => front
        | _, _ => digits ++ front
      (front.reverse ++ a :: as, front.reverse ++ b :: bs)
  | as, bs => ((digits ++ front).reverse ++ as, (digits ++ front).reverse ++ bs)

/-- The code points of a String. Half a surrogate pair has the weights of a code point that is not assigned, or those of U+FFFD. -/
def pointsToCompare (choices : LocaleChoices) (units : List Nat) : List Nat :=
  let points := Machine.Prim.codePointsOf units
  if choices.sortsSurrogatesAsUnknown then points.map fun c => if 0xD800 ≤ c && c ≤ 0xDFFF then 0xFFFD else c else points

/-- The order of two Strings, as their code units. -/
def compareUnits (choices : LocaleChoices) (c : TailoredCollator) (x y : List Nat) : Ordering :=
  let (x, y) := (pointsToCompare choices x, pointsToCompare choices y)
  if c.options.isNumeric && choices.longNumbers == .cutBehindEqualDigits then
    let (x, y) := behindEqualDigits c.table.digit? [] [] x y
    c.compare x y
  else c.compare x y

/-- The number that says an order. -/
def signOf : Ordering → Int
  | .lt => -1
  | .eq => 0
  | .gt => 1

/-- `CompareStrings ( _collator_, _x_, _y_ )`: -1, 0 or 1. -/
def compareStrings (I : Implementation) : Operation O
  | [collator, .str x, .str y] => fun σ => orMissing n%"CompareStrings" (do
    let is (slot : Name) : Option Bool := match fieldOf σ collator slot with
      | some (.bool b) => some b
      | _ => none
    let c ← collatorFor I {
      locale := ← textField σ collator n%"Locale", usage := ← textField σ collator n%"Usage", collation := ← textField σ collator n%"Collation", sensitivity := ← textField σ collator n%"Sensitivity"
      caseFirst := ← textField σ collator n%"CaseFirst", isNumeric := ← is n%"Numeric", ignoresPunctuation := ← is n%"IgnorePunctuation" }
    some (.pure (.num (O.numOf (.int (signOf (compareUnits I.choices c (O.strUnits x) (O.strUnits y)))))))) σ
  | _ => .missing n%"CompareStrings"

def ofCollators (I : Implementation) : List (Name × Operation O) := [(n%"CompareStrings", compareStrings I)]

end Intl.Answers
