import Intl.Answers.Values
import Intl.Data.Gen.Currencies
import Intl.Implementation
import Intl.Numbers.Layout
import Intl.Numbers.Samples

/-!
# Answers about numbers

What ECMA-402 leaves to an implementation where it formats numbers and selects plural forms (clauses 16 and 17), from the locale data by the
rules of UTS #35 Part 3.
-/

namespace Intl.Answers

open Ecma Numbers

variable {O : Ops}

/-- The locale and the numbering system of an object: those of its slots, and the numbering system of the locale where it has no slot for one. -/
def viewOf (I : Implementation) (σ : O.Store) (format : Val O.toSorts) : Option View := do
  let name ← nameOfTag I (← textField σ format n%"Locale")
  some (I.numbers name (textField σ format n%"NumberingSystem"))

/-! ## The locale data of NumberFormat (§16.2.3) -/

def signsRecord (s : Signs) : Answer O :=
  .record n%"Record" [(n%"positivePattern", .text s.positive), (n%"zeroPattern", .text s.zero), (n%"negativePattern", .text s.negative)]

/-- A text without the spacing around it. -/
def middleOf (s : String) : String := (splitSpacing s).2.1

/-- What the format of an Intl.NumberFormat writes beside a number. An amount that never shows a sign has no brackets for a negative one either, and in every engine the pattern without them. -/
def styleOf (I : Implementation) (σ : O.Store) (format : Val O.toSorts) : Style :=
  let field (f : Name) : String := (textField σ format f).getD ""
  match textField σ format n%"Style" with
  | some "percent" => .percent
  | some "currency" => .currency (field n%"Currency") (field n%"CurrencyDisplay") (if I.asIcu && field n%"SignDisplay" == "never" then "standard" else field n%"CurrencySign")
  | some "unit" => .unit (field n%"Unit") (field n%"UnitDisplay")
  | _ => .decimal

/-- The length of the compact form of a format, if it has one. -/
def compactLength? (σ : O.Store) (format : Val O.toSorts) : Option String :=
  if textField σ format n%"Notation" == some "compact" then textField σ format n%"CompactDisplay" else none

/-- What a locale writes a number of a format with. -/
def layoutOf? (I : Implementation) (v : View) (σ : O.Store) (format : Val O.toSorts) (isNear : Bool) (s : Shown) : Option Layout :=
  v.layout? (unitTypes I.data) (styleOf I σ format) (compactLength? σ format) isNear s

/-- The pattern strings of a style in the locale data: those for numbers of which nothing is known. The pattern of a number is asked for by `PatternInLocale`. -/
def signsOfStyle (I : Implementation) (v : View) (style : Style) : Option Signs := (v.layout? (unitTypes I.data) style none false {}).map (·.strings)

/-- Every numbering system, the one of the locale first (§9.1). -/
def systemsOf (I : Implementation) (name : String) : List String :=
  let own := I.defaultSystem name
  own :: ((digitSystems I.data).map (·.1)).filter (· != own)

/-- The fields of [[LocaleData]] for NumberFormat, below the field of a locale. -/
def numberFormatField (I : Implementation) (locale name : String) (path : List String) : Answer O :=
  let v := I.numbers name
  let here := token "%Intl.NumberFormat%" ("LocaleData" :: locale :: path)
  let below (field : String) : Answer O := .asked "%Intl.NumberFormat%" ("LocaleData" :: locale :: path ++ [field])
  let signs (style : Style) : Answer O := orMissing here ((signsOfStyle I v style).map signsRecord)
  match path with
  | [] => .record n%"Record" [
      (n%"nu", .texts (systemsOf I name)),
      (n%"patterns", .record n%"Record" [(n%"decimal", signs .decimal), (n%"percent", signs .percent), (n%"currency", below "currency"), (n%"unit", below "unit")]),
      (n%"notationSubPatterns", .record n%"Record" [
        (n%"scientific", .text "{number}{scientificSeparator}{scientificExponent}"),
        (n%"compact", .record n%"Record" [(n%"short", below "short"), (n%"long", below "long")])])]
  | ["currency", code] =>
    let isKnown := (v.text? (currencyPath code ++ (["displayName"] : Data.Path))).isSome
    if code != "fallback" && !isKnown then .absent
    else
      let code := if code == "fallback" then "XXX" else code
      let display (which : String) : Answer O := .record n%"Record" [(n%"standard", signs (.currency code which "standard")), (n%"accounting", signs (.currency code which "accounting"))]
      .record n%"Record" [(n%"code", display "code"), (n%"symbol", display "symbol"), (n%"narrowSymbol", display "narrowSymbol"),
        (n%"name", display "name")]
  | ["unit", unit] =>
    if (signsOfStyle I v (.unit unit "short")).isNone then
      if unit == "fallback" then orMissing here ((signsOfStyle I v .decimal).map fun number =>
        let all := signsRecord (O := O) (number.map (· ++ " {unitSuffix}"))
        .record n%"Record" [(n%"short", all), (n%"narrow", all), (n%"long", all)])
      else .absent
    else .record n%"Record" [(n%"short", signs (.unit unit "short")), (n%"narrow", signs (.unit unit "narrow")), (n%"long", signs (.unit unit "long"))]
  | [length, exponent] => match readNumber exponent with
    | some e =>
      match v.compactSubPattern? { length } e (if length == "short" then "compactSymbol" else "compactName") with
      | some pattern => .text pattern
      -- An amount of money can have a power of ten that numbers don't have.
      | none => if ((List.range (greatestMagnitude + 1)).any fun m => v.compactTextOf? { length := "short", currency := some "" } m "other" |>.any fun p => compactExponent m p == e) then .text (if length == "short" then "{number}{compactSymbol}" else "{number} {compactName}") else .absent
    | none => .absent
  | _ => .absent

/-! ## Formatting (§16.5) -/

/-- How many digits an amount has in a currency (`FractionDigitsOf`): by the locale data, or by ISO 4217's list. -/
def digitsOfMoney (I : Implementation) (code : String) : Nat := match I.choices.moneyDigits with
  | .ofLocaleData => fractionDigits I.data code
  | .ofList also => (also.lookup code <|> Data.Gen.Currencies.digits.lookup code).getD 2

/-- `FractionDigitsOf ( _currency_ )` -/
def fractionDigitsOf (I : Implementation) : Operation O
  | [code] => orMissing n%"FractionDigitsOf" ((textOf code).map fun code => .pure (.math (.int (digitsOfMoney I (code.map Char.toUpper)))))
  | _ => .missing n%"FractionDigitsOf"

/-- The symbol of the data that a mark of §16.5.5 is. -/
def symbolNames : List (Name × String) :=
  [(n%"not-a-number", "nan"), (n%"positive-infinity", "infinity"), (n%"negative-infinity", "infinity"), (n%"plus sign", "plusSign"),
    (n%"minus sign", "minusSign"), (n%"percent sign", "percentSign"), (n%"grouping separator", "group"), (n%"decimal separator", "decimal"),
    (n%"exponent separator", "exponential"), (n%"approximately sign", "approximatelySign")]

/-- `NumberSymbol ( _format_, _which_ )`. Amounts of money can have separators of their own. The spaces and the marks of direction around a sign are in the pattern strings, as literals; for the sign of an exponent, which
is in no pattern, `mark before the minus sign` and `mark behind the minus sign` are these. -/
def numberSymbol (I : Implementation) : Operation O
  | [format, .enum which] => fun σ => orMissing n%"NumberSymbol" (do
    let v ← viewOf I σ format
    if which == n%"range separator" then some (.text v.rangeSign)
    else if which == n%"mark before the minus sign" then some (.text (splitSpacing (← v.symbol? "minusSign")).1)
    else if which == n%"mark behind the minus sign" then some (.text (splitSpacing (← v.symbol? "minusSign")).2.2)
    else
      let symbol ← symbolNames.lookup which
      let currency := if textField σ format n%"Style" == some "currency" && ["decimal", "group"].contains symbol then textField σ format n%"Currency" else none
      let text ← match currency with
        | some code => v.currencySymbolOf code symbol
        | none => v.symbol? symbol
      some (.text (if ["plusSign", "minusSign", "percentSign", "approximatelySign"].contains symbol then middleOf text else text))) σ
  | _ => .missing n%"NumberSymbol"

/-- What a formatted number is to its locale (`WithoutNotation`): `whole` has a sign for a negative one, and behind it the number as it is written without its compact form. -/
def shownOf (v : View) (whole digits : String) (exponent : Int) : Shown :=
  let isNegative := whole.startsWith "-"
  v.shown digits exponent isNegative (Written.read (if isNegative then (whole.drop 1).toString else whole))

/-- Which of the three pattern strings that the locale data have for the style of a format one is (§16.5.11): those are for the numbering system that the locale has by itself. -/
def signumOf? (I : Implementation) (v : View) (σ : O.Store) (format : Val O.toSorts) (pattern : String) : Option Signum := do
  let sign : String := (textField σ format n%"CurrencySign").getD ""
  let style : Style := match styleOf I σ format with
    | .currency code display _ => .currency code display sign
    | style => style
  let known ← signsOfStyle I { v with system := I.defaultSystem v.name } style
  some (if pattern == known.zero then .zero else if pattern == known.positive then .positive else .negative)

/-- The parts of a number as an engine names them: some call every sign in the pattern a plus sign where the number is not negative, also a hyphen that is in a name. -/
def namedParts (I : Implementation) (isNegative : Bool) (parts : List Part) : List Part :=
  if I.choices.signsByNumber && !isNegative then parts.map fun p => if p.type == "minusSign" then { p with type := "plusSign" } else p else parts

/-- `PatternPartsInLocale ( _numberFormat_, _pattern_, _whole_, _digits_, _exponent_ )`: the parts of the pattern string of the locale for this number, of the same sign as the one that the text has found (`intl-pattern-of-a-number`). What the
text has steps for, the digits and the signs, has no value; a sign that an engine calls by another name has one. -/
def patternPartsInLocale (I : Implementation) : Operation O
  | [format, pattern, whole, digits, exponent] => fun σ => orMissing n%"PatternPartsInLocale" (do
    let v ← viewOf I σ format
    let s := shownOf v (← textOf whole) (← textOf digits) (← intOf exponent)
    let l ← layoutOf? I v σ format false s
    -- One part stands for all digits.
    let parts := partsBy (v.textAt (styleOf I σ format) (compactLength? σ format) l s) [{ type := "integer", text := "" }] (l.strings.of (← signumOf? I v σ format (← textOf pattern)))
    some (.listOf ((parts.zip (namedParts I s.isNegative parts)).map fun (p, q) => .record n%"Record" [(n%"Type", .text (if q.type == "integer" then "number" else q.type)),
      (n%"Value", if ["literal", "unit", "currency", "compact"].contains p.type || p.type != q.type then .text p.text else .pure .undefined)]))) σ
  | _ => .missing n%"PatternPartsInLocale"

/-- `CompactExponent ( _numberFormat_, _magnitude_ )` -/
def compactExponentOf (I : Implementation) : Operation O
  | [format, magnitude] => fun σ => orMissing n%"CompactExponent" (do
    let v ← viewOf I σ format
    some (.pure (.math (.int (v.exponentOf (v.compactOf (styleOf I σ format) (← compactLength? σ format)) (← intOf magnitude).toNat))))) σ
  | _ => .missing n%"CompactExponent"

/-- The pattern that says how the digits of a format are grouped: that of its style, where the number stands in one of its own. -/
def groupingPattern? (I : Implementation) (v : View) (σ : O.Store) (format : Val O.toSorts) : Option Pattern :=
  match styleOf I σ format with
  | .currency code display sign => if display == "name" then v.pattern? "decimal" else v.ownCurrencyPattern? code <|> v.currencyPattern? sign (v.currencyText code display)
  | .percent => v.pattern? (if I.asIcu && (compactLength? σ format).isSome then "decimal" else "percent")
  | .unit "percent" length => v.pattern? (if I.asIcu && length != "long" && (compactLength? σ format).isNone then "percent" else "decimal")
  | _ => v.pattern? "decimal"

/-- `GroupsOf ( _numberFormat_, _integer_ )`: by the pattern of the locale and [[UseGrouping]]. `minimumGroupingDigits` is the locale's own
preference, which `"always"` does without; `"min2"` asks for two digits at least. -/
def groupsOf (I : Implementation) : Operation O
  | [format, integer] => fun σ => orMissing n%"GroupsOf" (do
    let v ← viewOf I σ format
    let use ← textField σ format n%"UseGrouping"
    let digits := (← textOf integer).toList.map (·.toNat)
    let least := ((v.text? ["numbers", "minimumGroupingDigits"]).bind (·.toNat?)).getD 1
    let grouping := (← groupingPattern? I v σ format).positive.grouping
    let split (g : Grouping) (least : Nat) : Answer O := .texts ((g.split least digits).map fun ds => String.ofList (ds.map Char.ofNat))
    match use, grouping with
    | "always", g => some (split (g.getD { primary := 3, secondary := 3 }) 1)
    | "min2", some g => some (split g (max 2 least))
    | _, some g => some (split g least)
    | _, none => some (.listOf [.text (String.ofList (digits.map Char.ofNat))])) σ
  | _ => .missing n%"GroupsOf"

/-- `InNumberingSystem ( _numberFormat_, _digits_ )`: with the digits that the data has. -/
def inNumberingSystem (I : Implementation) : Operation O
  | [format, digits] => fun σ => orMissing n%"InNumberingSystem" (do
    let v ← viewOf I σ format
    let own := (← (digitSystems I.data).lookup v.system).toList
    some (.text (String.join ((← textOf digits).toList.map fun c => match digitValue [] c with
      | some d => (own[d]?.getD c).toString
      | none => c.toString)))) σ
  | _ => .missing n%"InNumberingSystem"

/-! ## Ranges and approximate numbers -/

/-- A number of a range, from what the text knows of it (`WrittenNumber`). -/
def formattedOf? (I : Implementation) (v : View) (σ : O.Store) (format number : Val O.toSorts) : Option Formatted := do
  let digits ← (← (fieldOf σ number n%"Parts").bind (elementsOf σ)).mapM fun p => do some { type := ← textField σ p n%"Type", text := ← textField σ p n%"Value" : Part }
  some { shown := shownOf v (← textField σ number n%"Whole") (← textField σ number n%"Digits") (← (fieldOf σ number n%"Exponent").bind intOf)
         signum := ← signumOf? I v σ format (← textField σ number n%"Pattern"), digits }

def recordOf (source : Option String) (p : Part) : Answer O :=
  .record n%"Record" ([(n%"Type", .text p.type), (n%"Value", .text p.text)] ++ (source.map fun s => (n%"Source", Answer.text s)).toList)

/-- `ApproximationInLocale ( _numberFormat_, _parts_, _number_ )` -/
def approximationInLocale (I : Implementation) : Operation O
  | [format, _, number] => fun σ => orMissing n%"ApproximationInLocale" (do
    let v ← viewOf I σ format
    let number ← formattedOf? I v σ format number
    some (.listOf ((namedParts I number.shown.isNegative (← v.approximate? (unitTypes I.data) (styleOf I σ format) (compactLength? σ format) number)).map (recordOf none)))) σ
  | _ => .missing n%"ApproximationInLocale"

/-- `CollapseNumberRange ( _numberFormat_, _result_ )`: the text leaves open what is there once. Here it is all that both have, by `RangeInLocale` (`intl-pattern-of-a-number`). -/
def collapseNumberRange : Operation O
  | [_, result] => .pure result
  | _ => .missing n%"CollapseNumberRange"

/-- `RangeInLocale ( _numberFormat_, _parts_, _first_, _last_ )` -/
def rangeInLocale (I : Implementation) : Operation O
  | [format, _, first, last] => fun σ => orMissing n%"RangeInLocale" (do
    let v ← viewOf I σ format
    let (first, last) := (← formattedOf? I v σ format first, ← formattedOf? I v σ format last)
    let r ← v.range? (unitTypes I.data) (styleOf I σ format) (compactLength? σ format) first last
    -- What stands there once has the sign of the last number: the two can differ where no sign is shown.
    let r := { r with before := namedParts I last.shown.isNegative r.before, first := namedParts I first.shown.isNegative r.first, last := namedParts I last.shown.isNegative r.last, after := namedParts I last.shown.isNegative r.after }
    let of (source : String) (ps : List Part) : List (Answer O) := ps.map (recordOf (some source))
    -- A mark of direction that the second number begins with is one literal with the sign between them, as V8 and JavaScriptCore have it.
    let (mark, last) := match r.last with
      | p :: ps => if p.kind == .literal then (p.text, ps) else ("", r.last)
      | [] => ("", [])
    some (.listOf (of "shared" r.before ++ of "startRange" r.first ++ of "shared" [{ type := "literal", text := r.sign v.rangeSign ++ mark }] ++ of "endRange" last ++ of "shared" r.after))) σ
  | _ => .missing n%"RangeInLocale"

/-! ## Plural rules (clause 17) -/

/-- The power of ten that a notation takes out of a number that is not 0 (§16.5.14). -/
def notationExponent (v : View) (notation_ display : String) (w : Written) : Int :=
  if w.digits == 0 then 0
  else match notation_ with
    | "compact" => v.exponentOf { length := display } w.magnitude.toNat
    | "scientific" => w.magnitude
    | "engineering" => w.magnitude.fdiv 3 * 3
    | _ => 0

/-- The plural category of a number as it is written, for a locale and `cardinal` or `ordinal`. The operands are those of the number itself, with the power of ten that the notation takes out as `c` (`#Operands`). -/
def categoryOf? (I : Implementation) (locale type notation_ display number : String) : Option String := do
  let name ← nameOfTag I locale
  let w ← Written.read number
  some (I.categoryOf (type == "ordinal") name (w.takeOut (notationExponent (I.numbers name) notation_ display w)))

/-- `PluralRuleSelect ( _locale_, _type_, _notation_, _compactDisplay_, _s_ )` -/
def pluralRuleSelect (I : Implementation) : Operation O
  | [locale, type, notation_, display, s] => orMissing n%"PluralRuleSelect" (do
    some (.text (← categoryOf? I (← textOf locale) (← textOf type) (← textOf notation_) ((textOf display).getD "short") (← textOf s))))
  | _ => .missing n%"PluralRuleSelect"

/-- The category of a range between numbers of two categories. -/
def categoryOfRange? (I : Implementation) (locale first last : String) : Option String := (nameOfTag I locale).map fun name => rangeCategory I name first last

/-- `PluralRuleSelectRange ( _locale_, _type_, _notation_, _compactDisplay_, _xp_, _yp_ )` -/
def pluralRuleSelectRange (I : Implementation) : Operation O
  | [locale, _, _, _, first, last] => orMissing n%"PluralRuleSelectRange" (do
    some (.text (← categoryOfRange? I (← textOf locale) (← textOf first) (← textOf last))))
  | _ => .missing n%"PluralRuleSelectRange"

/-- The categories of a locale, for `cardinal` or `ordinal`. -/
def categoriesOf? (I : Implementation) (locale type : String) : Option (List String) := (nameOfTag I locale).map fun name => (I.pluralRules (type == "ordinal") name).categories

/-- `PluralCategoriesOf ( _locale_, _type_ )` -/
def pluralCategoriesOf (I : Implementation) : Operation O
  | [locale, type] => orMissing n%"PluralCategoriesOf" (do
    some (.texts (← categoriesOf? I (← textOf locale) (← textOf type))))
  | _ => .missing n%"PluralCategoriesOf"

/-- `HasCategoryOfPair ( _locale_ )`: whether the ends of a range that are one number have the category of the pair of their categories, as any others: so it is in every engine (`intl-range-of-one-number`). -/
def hasCategoryOfPair (I : Implementation) : Operation O := fun _ => .pure (.bool I.asIcu)

/-- `NativeNumberingSystem ( _locale_ )`: the system with the native digits of a locale, which test262 wants beside the one that the locale has by default (`intl-native-numbering-systems`). -/
def nativeNumberingSystem (I : Implementation) : Operation O
  | [locale] => orMissing n%"NativeNumberingSystem" (((textOf locale).bind (nameOfTag I)).map fun name => .text (systemFor I.toLocales name (some "native")))
  | _ => .missing n%"NativeNumberingSystem"

def ofNumbers (I : Implementation) : List (Name × Operation O) :=
  [(n%"NativeNumberingSystem", nativeNumberingSystem I), (n%"HasCategoryOfPair", hasCategoryOfPair I), (n%"FractionDigitsOf", fractionDigitsOf I), (n%"NumberSymbol", numberSymbol I), (n%"PatternPartsInLocale", patternPartsInLocale I),
    (n%"CompactExponent", compactExponentOf I),
    (n%"GroupsOf", groupsOf I), (n%"InNumberingSystem", inNumberingSystem I), (n%"IndexOfApproximatelySign", fun _ => .pure (.math (.int 0))),
    (n%"ApproximationInLocale", approximationInLocale I), (n%"CollapseNumberRange", collapseNumberRange), (n%"RangeInLocale", rangeInLocale I), (n%"PluralRuleSelect", pluralRuleSelect I),
    (n%"PluralRuleSelectRange", pluralRuleSelectRange I), (n%"PluralCategoriesOf", pluralCategoriesOf I)]

end Intl.Answers
