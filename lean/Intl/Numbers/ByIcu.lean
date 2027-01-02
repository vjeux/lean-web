import Intl.Numbers.Layout

/-!
# Numbers as ICU writes them

V8, SpiderMonkey and JavaScriptCore have what stands around a number from ICU, whose `NumberFormatter` finds some of it by other rules than UTS #35 (`docs/spec-issues/uts35-as-icu-finds-it.md`). Nothing here is from a sentence of the text, and no mark names it. The line
numbers are those of ICU 78.3, in `icu4c/source/`:

* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/number_formatimpl.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/number_compact.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/number_longnames.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/number_patternstring.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/numrange_impl.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/pluralranges.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/common/ucurr.cpp
-/

namespace Intl.Numbers

open Data (Path Step)

/-! ## Signs (`number_patternstring.cpp`, `patternInfoToStringBuilder`, lines 1055 to 1142) -/

/-- The negative pattern with other signs in the place of its minus sign, where it has one, and else the positive pattern behind these signs (lines 1068 to 1094). -/
def Pattern.insteadByIcu (p : Pattern) (others : List Piece) : Subpattern :=
  let n := p.negative
  if n.before.contains .minus || n.after.contains .minus then n.instead others else { p.positive with before := others ++ p.positive.before }

def Pattern.bySignByIcu (p : Pattern) (isNear : Bool) : BySign :=
  if isNear then { positive := p.insteadByIcu [.approximately, .plus], zero := p.insteadByIcu [.approximately], negative := p.negative.instead [.approximately, .minus] }
  else { positive := p.insteadByIcu [.plus], zero := p.positive, negative := p.negative }

/-! ## Currencies and compact forms -/

/-- The pattern for amounts of money; there is no variant for a letter next to the number (`number_formatimpl.cpp`, lines 196 to 226). -/
def View.currencyPatternByIcu? (v : View) (sign : String) : Option Pattern := (v.currencyText? sign []).map Pattern.read

/-- The symbol for a currency. The parents of a locale are asked for a narrow one before the locale's own ordinary one is taken (`ucurr.cpp`, `ucurr_getName`, lines 698 to 735). -/
def View.currencySymbolByIcu (v : View) (code : String) (isNarrow : Bool) : String :=
  let narrow := if isNarrow then v.I.source.exactText? v.name (currencyPath code ++ ([.of "symbol" [("alt", "narrow")]] : Path)) else none
  narrow.getD (v.currencySymbol code isNarrow)

def View.currencyTextByIcu (v : View) (code display : String) : String := if display == "code" then code else v.currencySymbolByIcu code (display == "narrowSymbol")

/-- The pattern for a number and the name of a currency: that of the locale's own numbering system for all of them, for the category and then for `other`, and that of `root` where the locale has none (`number_longnames.cpp`,
`getCurrencyLongNameData`, lines 525 to 557). -/
def View.currencyNamePatternByIcu? (v : View) (category : String) : Option String :=
  let of (system count : String) : Path := ["numbers", .of "currencyFormats" [("numberSystem", system)], .of "unitPattern" [("count", count)]]
  let exact (count : String) : Option String := v.I.source.exactText? v.name (of (v.I.defaultSystem v.name) count)
  exact category <|> exact "other" <|> v.I.text? "root" (of "latn" "other")

/-- The name of a currency beside a number: `root` is a parent as any other one (`ucurr.cpp`, `fallback` and `ucurr_getPluralName`). -/
def View.currencyNameByIcu (v : View) (code category : String) : String :=
  let named (count : Option String) : Option String :=
    v.I.source.exactText? v.name (currencyPath code ++ ([.of "displayName" (count.toList.map ("count", ·))] : Path))
  (named (some category) <|> named (some "other") <|> named none).getD code

/-- The compact patterns of a style (`number_compact.cpp`, `CompactData::populate`, lines 61 to 95): amounts have the short ones in every length, and those for Latin digits where a numbering system has none, without a variant for a letter. Everything else has the ones for
numbers, a percentage too. -/
def View.compactOfByIcu (v : View) (style : Style) (length : String) : Compact :=
  let money (magnitude : Nat) (explicit : Option String) (category : String) : Option String :=
    let of (system count : String) : Path :=
      ["numbers", .of "currencyFormats" [("numberSystem", system)], .of "currencyFormatLength" [("type", "short")], .of "currencyFormat" [("type", "standard")],
        .of "pattern" [("count", count), ("type", toString (tenTo magnitude))]]
    v.byCount? explicit category (of v.system) <|> v.byCount? explicit category (of "latn")
  { place := powerName length
    text? := match style with
      | .currency _ display _ => if display == "name" then v.compactNumber? length else money
      | _ => v.compactNumber? length }

/-! ## What stands around a number (`number_formatimpl.cpp`, `macrosToMicroGenerator`) -/

/-- What a formatted number is. The category of a unit beside a compact form is that of the number before it was rounded, `exact` (`number_longnames.cpp`, `LongNameHandler::processQuantity`, lines 1606 to 1614; `number_utils.h`, `getPluralSafe`). -/
def View.shownByIcu (v : View) (digits : String) (exponent : Int) (isNegative : Bool) (exact : Option Written) : Shown :=
  let s := v.shown digits exponent isNegative
  { s with category := (exact.map v.categoryOf).getD s.category }

/-- Per cent is a unit in a compact form and by its whole name, and else it is written by the pattern for percentages (lines 155 to 167); a unit or the name of a currency is around all (lines 377 to 409). -/
def View.layoutByIcu? (v : View) (types : Std.HashMap String String) (style : Style) (compact : Option String) (isNear : Bool) (s : Shown) : Option Layout := do
  let form := (if s.exponent == 0 then none else compact).map (v.compactOfByIcu style)
  let text := form.bind (v.compactTextFor? · s)
  let own := text.map Pattern.read
  let number : Option Layout := (own <|> v.pattern? "decimal").map fun p => { signs := v.signs (p.bySignByIcu isNear) (power := form.map (·.place)), compact := text }
  match style with
  | .decimal => number
  | .percent => if compact.isSome then some ((← number).within (← v.unitPattern? types "percent" "short" none s.category) "unit") else some { signs := v.signs ((← v.pattern? "percent").bySignByIcu isNear) }
  | .currency code display sign =>
    if display == "name" then some ((← number).within (replaceAll (← v.currencyNamePatternByIcu? s.category) "{1}" (v.currencyNameByIcu code s.category)) "currency")
    else
      let p ← own <|> v.ownCurrencyPattern? code <|> v.currencyPatternByIcu? sign
      some (v.money (p.bySignByIcu isNear) form text display (v.currencyTextByIcu code display) s)
  | .unit unit length =>
    if unit == "percent" && length != "long" && compact.isNone then
      let asUnit (p : Subpattern) : Subpattern := let all := List.map fun | .percent => .currency 1 | q => q; { p with before := all p.before, after := all p.after }
      let p := (← v.pattern? "percent").bySignByIcu isNear
      let sign (isBefore : Bool) : String × String := (v.percentSign, if isBefore then "unitPrefix" else "unitSuffix")
      some { signs := v.signs { positive := asUnit p.positive, zero := asUnit p.zero, negative := asUnit p.negative } sign, kind := "unit", inner := v.percentSign }
    else some ((← number).within (← v.unitPattern? types unit length none s.category) "unit")

/-! ## Ranges (`numrange_impl.cpp`, `formatRange`, lines 271 to 430) -/

/-- The category of a range is `other` where the data have none for a pair (`pluralranges.cpp`, `StandardPluralRanges::resolve`, lines 130 to 139). -/
def rangeCategoryByIcu (I : Locales) (name first last : String) : String := (categoryOfPair? I name first last).getD "other"

/-- What stands between two numbers that are left with something of their own has an ordinary space on each side where it has no white space there (lines 346 to 357). The thin spaces of the Macedonian pattern are white space here, as in the text, and none for ICU, which writes ordinary ones beside them. -/
def spacedByIcu (between : String) (first : List Part) : String :=
  let isSpace (c : Option Char) : Bool := c.any fun c => Unicode.reference.isWhiteSpace c.toNat
  if first.all fun p => p.kind == .number then between
  else (if isSpace between.toList.head? then "" else " ") ++ between ++ if isSpace between.toList.getLast? then "" else " "

/-- A unit, or a currency by its name, is there once (`modOuter`, lines 285 to 286). All that stands around the digits otherwise, a sign with a symbol and a compact form, is one thing (`modMiddle`): it is there once when it is the same for both, without the spaces that
depend on digits, and has more than one character (lines 295 to 309). The power of a scientific form (`modInner`) belongs to its number. -/
def View.rangeByIcu? (v : View) (types : Std.HashMap String String) (style : Style) (compact : Option String) (first last : Formatted) : Option Range := do
  let number (n : Formatted) (s : Shown) (digits : List Part) : Option (List Part) := do
    let l ← v.layoutByIcu? types style compact false s
    some (partsBy (v.textAt { l with around := none }) digits (l.signs.of n.signum))
  let mark : List Part := [{ type := "integer", text := "" }]
  let around (n : Formatted) : Option (List Part) := number n { n.shown with first := none, last := none } mark
  let (a, b) := (← around first, ← around last)
  let pattern := v.rangePattern
  let r : Range ←
    if a == b && (textOf a).length > 1 then do
      let shared := Parts.of (· == .number) (← number first { first.shown with last := last.shown.last } mark)
      some { before := shared.before, first := first.digits, sign := "", last := last.digits, after := shared.after }
    else do some { before := [], first := ← number first first.shown first.digits, sign := "", last := ← number last last.shown last.digits, after := [] }
  let whole ← v.layoutByIcu? types style compact false { category := rangeCategoryByIcu v.I v.name first.shown.category last.shown.category }
  let (unitBefore, unitAfter) := v.unitParts whole
  let text (s : String) : List Part := if s == "" then [] else [{ type := "literal", text := s }]
  -- A unit in front stands behind what else both have in front: `elfu asilimia 1.2–1.4` in Swahili.
  some { r with before := joinLiterals (text pattern.1 ++ r.before ++ unitBefore), sign := spacedByIcu pattern.2.1 r.first, after := joinLiterals (r.after ++ unitAfter ++ text pattern.2.2) }

/-! ## The way of the implementation -/

/-- What a formatted number is to its locale; `exact` is the number before it was rounded. -/
def View.shownOf (v : View) (digits : String) (exponent : Int) (isNegative : Bool) (exact : Option Written) : Shown :=
  if v.I.asIcu then v.shownByIcu digits exponent isNegative exact else v.shown digits exponent isNegative

/-- What a locale writes a number of a format with. `compact` is the length of its compact form, if it has one. -/
def View.layout? (v : View) (types : Std.HashMap String String) (style : Style) (compact : Option String) (isNear : Bool) (s : Shown) : Option Layout :=
  if v.I.asIcu then v.layoutByIcu? types style compact isNear s else v.layoutByText? types style compact isNear s

/-- The compact patterns that a style has in a length. -/
def View.compactFor (v : View) (style : Style) (length : String) : Compact := if v.I.asIcu then v.compactOfByIcu style length else v.compactOf style length

/-- The pattern whose digits a style has: how they are grouped, and how many there are. -/
def View.digitsPattern? (v : View) (style : Style) (compact : Option String) : Option Pattern :=
  match style with
  | .currency code display sign =>
    if display == "name" then v.pattern? "decimal" else v.ownCurrencyPattern? code <|> if v.I.asIcu then v.currencyPatternByIcu? sign else v.currencyPattern? sign (v.currencyText code display)
  | .percent => v.pattern? (if v.I.asIcu && compact.isSome then "decimal" else "percent")
  | .unit "percent" length => v.pattern? (if v.I.asIcu && length != "long" && compact.isNone then "percent" else "decimal")
  | _ => v.pattern? "decimal"

/-- The parts of a number that is only near. -/
def View.approximate? (v : View) (types : Std.HashMap String String) (style : Style) (compact : Option String) (n : Formatted) : Option (List Part) := do
  let l ← v.layout? types style compact true n.shown
  some (partsBy (v.textAt l) n.digits (l.strings.of n.signum))

/-- Two numbers as a range. -/
def View.range? (v : View) (types : Std.HashMap String String) (style : Style) (compact : Option String) (first last : Formatted) : Option Range :=
  if v.I.asIcu then v.rangeByIcu? types style compact first last else v.rangeByText? types style compact first last

/-- The category of a range between numbers of two categories. -/
def rangeCategoryOf (I : Locales) (name first last : String) : String := if I.asIcu then rangeCategoryByIcu I name first last else rangeCategory I name first last

end Intl.Numbers
