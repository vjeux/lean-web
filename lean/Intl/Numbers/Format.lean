import Intl.Locales
import Intl.Numbers.Pattern
import Intl.Syntax.CharSets
import Unicode.Gen.Editions

/-!
# What numbers look like in a locale

The symbols, the patterns, the compact forms, the currencies and the units that the locale data has for numbers (UTS #35 Part 3), and
the pattern strings of ECMA-402 (§16.2.3) that they make.
-/

namespace Intl.Numbers

open Data (Path Step)

/-- A locale by its name in the data, and the numbering system in which its numbers are written. -/
structure View where
  I : Locales
  name : String
  system : String

def View.text? (v : View) (path : Path) : Option String := v.I.text? v.name path

/-- The numbering system that a locale uses when nothing else is said (`#Default_Numbering_System`). [defaultNumberingSystem/requirement-1/1] -/
def _root_.Intl.Locales.defaultSystem (I : Locales) (name : String) : String :=
  (I.text? name ["numbers", "defaultNumberingSystem"]).getD "latn"

def _root_.Intl.Locales.numbers (I : Locales) (name : String) (system : Option String := none) : View :=
  { I, name, system := system.getD (I.defaultSystem name) }

/-! ## Numbering systems -/

/-- The numbering systems that are only another set of digits, and these (`numberingSystems.xml`). [Numbering_Systems/prose-3/1; Numbering_Systems/prose-4/1; Numbering_Systems/prose-5/1] -/
def digitSystems (r : Data.Release) : List (String × String) :=
  ((r.root "supplemental/numberingSystems").path ["numberingSystems", "numberingSystem"]).filterMap fun e =>
    if e.attribute? "type" == some "numeric" then do some (← e.attribute? "id", ← e.attribute? "digits") else none

/-- The value of a character that is a digit: an ASCII digit, or one of these. -/
def digitValue (digits : List Char) (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48) else digits.findIdx? (· == c)

/-- The plural category of a number as it is written, for a unit or a word beside it. -/
def View.categoryOf (v : View) (w : Written) : String := v.I.categoryOf false v.name w

/-- The same of a text. What is no number, such as the sign for infinity, has `other`. -/
def View.category (v : View) (text : String) : String := ((Written.read text).map v.categoryOf).getD "other"

/-! ## Symbols -/

/-- `#Number_Symbols` [timeSeparator/requirement-3/1 to 7; heading-283/prose-1/1; heading-284/requirement-1/1; percentSign/prose-1/1; minusSign/prose-1/1; heading-292/prose-1/1; perMille/prose-1/1; heading-295/prose-1/1, 2; nan---not-a-number/prose-1/1, 2] -/
def View.symbol? (v : View) (symbol : String) : Option String :=
  v.text? ["numbers", .of "symbols" [("numberSystem", v.system)], symbol]

/-- A whole number with the digits and the minus sign of the numbering system, and without groups. -/
def View.wholeNumber (v : View) (n : Int) : String :=
  let own := (((digitSystems v.I.data).lookup v.system).getD "").toList
  let digit (c : Char) : Char := ((digitValue [] c).bind (own[·]?)).getD c
  (if n < 0 then (v.symbol? "minusSign").getD "-" else "") ++ (toString n.natAbs).map digit

/-! ## Pattern strings of ECMA-402 -/

/-- The pattern strings for positive numbers with a plus sign, for numbers without a sign, and for negative numbers. -/
structure Signs where
  positive : String
  zero : String
  negative : String
deriving DecidableEq, Repr, Inhabited

def Signs.map (f : String → String) (s : Signs) : Signs := { positive := f s.positive, zero := f s.zero, negative := f s.negative }

/-- The name in braces: a place in a pattern string (§6.10). -/
def place (name : String) : String := "{" ++ name ++ "}"

/-- White space and the marks of bidirectional text. They stay literals where a text gets a name of its own. -/
def isSpacing (c : Char) : Bool := Unicode.reference.isWhiteSpace c.toNat || Unicode.reference.isBidiControl c.toNat

/-- The spacing at the beginning of a text, what is in the middle, and the spacing at the end. -/
def splitSpacing (s : String) : String × String × String :=
  let cs := s.toList
  let before := cs.takeWhile isSpacing
  let rest := (cs.drop before.length).reverse
  let after := (rest.takeWhile isSpacing).reverse
  (String.ofList before, String.ofList (rest.drop after.length).reverse, String.ofList after)

/-- A text of which the middle has a place of its own, if there is one. -/
def withPlace (s : String) (name : String) : String :=
  let (before, middle, after) := splitSpacing s
  if middle == "" then s else before ++ place name ++ after

/-! ## What stands beside a number -/

/-- What is written beside a number: nothing, a percent sign, a currency by its code, as `code`, `symbol`, `narrowSymbol` or `name` and in the `standard` or the `accounting` form, or a unit in a length. -/
inductive Style where
  | decimal
  | percent
  | currency (code display sign : String)
  | unit (unit length : String)
deriving DecidableEq, Repr, Inhabited

/-- The text that the data have for a number: that for exactly 0 or 1, if there is one, which no other one stands for, and then that of its category.
[Explicit_0_1_rules/prose-4/1; Explicit_0_1_rules/prose-6/1, 2; Language_Plural_Rules/prose-19/1] -/
def View.byCount? (v : View) (explicit : Option String) (category : String) (path : (count : String) → Path) : Option String :=
  (explicit.bind fun count => v.I.source.exactText? v.name (path count)) <|> v.text? (path category)

/-! ## Patterns of a locale (`#Number_Formats`) -/

/-- The pattern of numbers of a kind, `decimal`, `percent` or `scientific`. [decimalFormats/prose-1/1; percentFormats/prose-1/1; scientificFormats/prose-1/1; scientificFormats/requirement-1/1 to 4] -/
def View.pattern? (v : View) (kind : String) : Option Pattern :=
  (v.text? ["numbers", .of (kind ++ "Formats") [("numberSystem", v.system)], (kind ++ "FormatLength" : String), .of (kind ++ "Format") [("type", "standard")],
    .of "pattern" [("type", "standard")]]).map Pattern.read

/-- The formats for amounts of money. -/
def View.currencyFormats (v : View) : Path := ["numbers", .of "currencyFormats" [("numberSystem", v.system)]]

def View.currencyText? (v : View) (sign : String) (alt : List (String × String)) : Option String :=
  v.text? (v.currencyFormats ++ (["currencyFormatLength", .of "currencyFormat" [("type", sign)],
    .of "pattern" (alt ++ [("type", "standard")])] : Path))

def isLetter (c : Char) : Bool := [.Lu, .Ll, .Lt, .Lm, .Lo].contains (Unicode.reference.generalCategory c.toNat)

/-- Does a pattern have the currency before the number? -/
def Subpattern.currencyIsBefore (p : Subpattern) : Bool := p.before.any fun
  | .currency _ => true
  | _ => false

/-- What stands between a currency and the character beside it when the pattern has nothing there (`#heading-331`): `insertBetween`, where the character `next` of the currency is one of `currencyMatch`, and the one of the
number one of `surroundingMatch`, which are the digits. `isBefore` is for a currency before the number. [heading-331/prose-1/1 to 6; heading-331/prose-2/1 to 6] -/
def View.currencySpacing (v : View) (isBefore : Bool) (next beside : Option Char) : List Piece :=
  let text (which : String) : Option String :=
    v.text? (v.currencyFormats ++ (["currencySpacing", if isBefore then "afterCurrency" else "beforeCurrency", which] : Path))
  let has (which : String) (c : Char) : Bool := match (text which).bind fun s => Syntax.readSet v.I.grammars.sets { database := Unicode.reference } (s.toList.map (·.toNat)) with
    | some set => set.has c.toNat
    | none => false
  if next.any (has "currencyMatch") && beside.any (has "surroundingMatch") then ((text "insertBetween").map Piece.literal).toList else []

/-- A pattern with that, for a currency that is written as `symbol` and a number from `first` to `last`. -/
def View.withSpacing (v : View) (symbol : String) (first last : Option Char) (p : Subpattern) : Subpattern :=
  let isCurrency : Option Piece → Bool
    | some (.currency _) => true
    | _ => false
  { p with
    before := if isCurrency p.before.getLast? then p.before ++ v.currencySpacing true symbol.toList.getLast? first else p.before
    after := if isCurrency p.after.head? then v.currencySpacing false symbol.toList.head? last ++ p.after else p.after }

/-- The pattern for amounts of money, `standard` or `accounting`, with this text for the currency: the variant for a letter next to the number, if there is one and the character of the currency that is the closest one to the number is a letter.
[Standard_and_Accounting_Currency_Format_Types/requirement-1/1, 2; the-altalphanexttonumber-pattern-variant/requirement-1/1, 2] -/
def View.currencyPattern? (v : View) (sign symbol : String) : Option Pattern := do
  let p := Pattern.read (← v.currencyText? sign [])
  let next := if p.positive.currencyIsBefore then symbol.toList.getLast? else symbol.toList.head?
  if next.any isLetter then (v.currencyText? sign [("alt", "alphaNextToNumber")]).map Pattern.read else some p

/-! ## Currencies (`#Currencies`) -/

def currencyPath (code : String) : Path := ["numbers", "currencies", .of "currency" [("type", code)]]

/-- The symbol for a currency, or the narrow one; the code where there is none. A locale that has the ordinary symbol alone has that for the narrow one, too (`#Lateral_Inheritance`). [Currencies/prose-2/1 to 3] -/
def View.currencySymbol (v : View) (code : String) (isNarrow : Bool := false) : String :=
  (v.text? (currencyPath code ++ ([if isNarrow then .of "symbol" [("alt", "narrow")] else "symbol"] : Path))).getD code

/-- What is written for a currency beside digits: the code, or a symbol. -/
def View.currencyText (v : View) (code display : String) : String := if display == "code" then code else v.currencySymbol code (display == "narrowSymbol")

/-- The name of a currency beside a number: that for exactly 0 or 1, if there is one, then that of the category, which any parent but `root` can have, then such a one for `other`, and then the one that no count is said of, for which
`root` is asked, too. Without any it is the code. Part 1 looks at each parent for all three (`docs/spec-issues/uts35-slips.md`), which no engine does.
[heading-330/1/item-1/1, 2; heading-330/1/item-2/1; heading-330/1/item-7/1; heading-330/1/item-8/1; heading-330/1/item-9/1; heading-330/1/item-10/1; heading-330/1/item-11/1; heading-330/prose-3/1, 2; Using_cardinals/requirement-1/1 to 3] -/
def View.currencyName (v : View) (code : String) (explicit : Option String) (category : String) : String :=
  let named (withRoot : Bool) (count : Option String) : Option String :=
    v.I.source.exactText? v.name (currencyPath code ++ ([.of "displayName" (count.toList.map ("count", ·))] : Path)) withRoot
  (explicit.bind (named true ∘ some) <|> named false (some category) <|> named false (some "other") <|> named true none).getD code

/-- The pattern for a number, `{0}`, and the name of a currency, `{1}`: that for exactly 0 or 1, if there is one, then that of the category, which any parent but `root` can have, and then that for `other`, which `root` has for all.
[heading-330/1/item-1/1, 2; heading-330/1/item-3/1; heading-330/1/item-4/1; heading-330/1/item-5/1; heading-330/1/item-6/1] -/
def View.currencyNamePattern? (v : View) (explicit : Option String) (category : String) : Option String :=
  let of (count : String) : Path := v.currencyFormats ++ ([.of "unitPattern" [("count", count)]] : Path)
  (explicit.bind fun count => v.I.source.exactText? v.name (of count)) <|> v.I.source.exactText? v.name (of category) (withRoot := false) <|> v.text? (of "other")

/-! ## Compact numbers (`#Compact_Number_Formats`) -/

/-- Does the currency have a letter on the side of the number? The marks on a letter are one character with it for whoever reads it. [Compact_Number_Formats/1/intro/1, 2; Compact_Number_Formats/1/item-4/1; Compact_Number_Formats/prose-4/1, 2] -/
def Subpattern.hasLetterBeside (p : Subpattern) (symbol : String) : Bool :=
  let isMark (c : Char) : Bool := [.Mn, .Mc, .Me].contains (Unicode.reference.generalCategory c.toNat)
  (if p.currencyIsBefore then (symbol.toList.reverse.dropWhile isMark).head? else symbol.toList.head?).any isLetter

/-- The compact pattern for amounts of money of a magnitude, with this text for the currency: the variant for a letter next to the number where the currency has one there, if there is such a variant.
[Compact_Number_Formats/1/item-4/2, 3; Compact_Number_Formats/prose-8/1] -/
def View.compactMoney? (v : View) (length symbol : String) (magnitude : Nat) (explicit : Option String) (category : String) : Option String :=
  let of (alt : List (String × String)) : Option String := v.byCount? explicit category fun count =>
    v.currencyFormats ++ ([.of "currencyFormatLength" [("type", length)], .of "currencyFormat" [("type", "standard")],
      .of "pattern" (alt ++ [("count", count), ("type", toString (tenTo magnitude))])] : Path)
  (of []).bind fun text => if (Pattern.read text).positive.hasLetterBeside symbol then of [("alt", "alphaNextToNumber")] <|> some text else some text

/-- The compact pattern for numbers of a magnitude, in a length. [Compact_Number_Formats/1/item-2/1, 2; decimalFormats/prose-1/2] -/
def View.compactNumber? (v : View) (length : String) (magnitude : Nat) (explicit : Option String) (category : String) : Option String :=
  v.byCount? explicit category fun count => ["numbers", .of "decimalFormats" [("numberSystem", v.system)], .of "decimalFormatLength" [("type", length)],
    .of "decimalFormat" [("type", "standard")], .of "pattern" [("count", count), ("type", toString (tenTo magnitude))]]

/-- The compact patterns of a style: the one for a magnitude and exactly 0 or 1, or a category; and the place that what stands for the power of ten has in a pattern string. -/
structure Compact where
  place : String
  text? : (magnitude : Nat) → (explicit : Option String) → (category : String) → Option String

/-- The place for what stands for a power of ten in a pattern string, by the length of the compact form. -/
def powerName (length : String) : String := if length == "short" then "compactSymbol" else "compactName"

/-- The compact patterns that a style has in a length: amounts of money have their own, but where the currency is there by its name, and a percentage has none. What the data do not have stands for `0`, which is no compact form.
[Compact_Number_Formats/requirement-2/1, 2] -/
def View.compactOf (v : View) (style : Style) (length : String) : Compact :=
  { place := powerName length
    text? := match style with
      | .currency code display _ => if display == "name" then v.compactNumber? length else v.compactMoney? length (v.currencyText code display)
      | .percent => fun _ _ _ => none
      | _ => v.compactNumber? length }

/-- The greatest magnitude, up to a given one, that has a pattern. [Compact_Number_Formats/1/item-1/1, 2] -/
def Compact.magnitude? (c : Compact) : (magnitude : Nat) → Option Nat
  | 0 => none
  | magnitude + 1 => match c.text? (magnitude + 1) none "other" with
    | some _ => some (magnitude + 1)
    | none => c.magnitude? magnitude

/-- No pattern goes beyond this magnitude. -/
def greatestMagnitude : Nat := 24

/-- The power of ten that a compact pattern stands for: its magnitude without the zeros after the first. `0` alone stands for none.
[Compact_Number_Formats/1/item-3/1, 2; Compact_Number_Formats/1/item-5/1, 2; Compact_Number_Formats/1/item-6/1, 2; Compact_Number_Formats/prose-6/1] -/
def compactExponent (magnitude : Nat) (pattern : String) : Nat :=
  if pattern == "0" then 0
  else magnitude + 1 - ((Pattern.read pattern).positive.number.filter (· == '0')).length

/-- By which power of ten a number of a magnitude is divided. [Compact_Number_Formats/1/item-7/1; Compact_Number_Formats/prose-5/1; Compact_Number_Formats/prose-7/1 to 4; Compact_Number_Formats/requirement-3/1 to 4; Compact_Number_Formats/requirement-1/1; Compact_Number_Formats/1/intro/3, 4] -/
def Compact.exponentOf (c : Compact) (magnitude : Nat) : Nat :=
  match c.magnitude? (min magnitude greatestMagnitude) with
  | some m => match c.text? m none "other" with
    | some pattern => compactExponent m pattern
    | none => 0
  | none => 0

/-- The magnitudes that are written with an exponent. -/
def Compact.magnitudesWith (c : Compact) (exponent : Nat) : List Nat :=
  (List.range (greatestMagnitude + 1)).filter fun m => m ≥ exponent && match c.text? m none "other" with
    | some pattern => compactExponent m pattern == exponent
    | none => false

/-- The sub-pattern for numbers with an exponent (§16.2.3, [[notationSubPatterns]]): the number, and the place for what stands for the power of ten. -/
def Compact.subPattern? (c : Compact) (exponent : Nat) : Option String := do
  let p := (Pattern.read (← c.text? (← (c.magnitudesWith exponent).head?) none "other")).positive
  let literal : Piece → String := fun
    | .literal t => t
    | _ => ""
  some (withPlace (String.join (p.before.map literal)) c.place ++ "{number}" ++ withPlace (String.join (p.after.map literal)) c.place)

/-! ## Amounts of money -/

/-- A symbol for amounts in a currency, `decimal` or `group`: that of the currency itself, then the one that the locale has for amounts of money, and then that of numbers
(`#Currency-Specific_Decimal_and_Grouping_Overrides`). [currencyDecimal/requirement-1/1, 2; currencyGroup/requirement-1/1, 2; Currency-Specific_Decimal_and_Grouping_Overrides/requirement-1/1 to 3; heading-330/1/item-12/3] -/
def View.currencySymbolOf (v : View) (code symbol : String) : Option String :=
  v.text? (currencyPath code ++ ([symbol] : Path)) <|> v.symbol? (if symbol == "decimal" then "currencyDecimal" else "currencyGroup") <|> v.symbol? symbol

/-- The pattern for amounts in a currency that has one of its own, such as one with another place for its symbol. -/
def View.ownCurrencyPattern? (v : View) (code : String) : Option Pattern :=
  (v.text? (currencyPath code ++ ([.of "pattern" [("type", "standard")]] : Path))).map Pattern.read

/-- How many digits stand behind the point of an amount in a currency (`#Supplemental_Currency_Data`): 2 where nothing is said. [Special_Pattern_Characters/prose-9/1; Number_Patterns/requirement-2/3, 4; Currency_Codes_and_Currency_Amounts/prose-1/1 to 3; heading-335/prose-2/1, 2; heading-335/requirement-1/1 to 4] -/
def fractionDigits (r : Data.Release) (code : String) : Nat :=
  let infos := (r.root "supplemental/supplementalData").path ["currencyData", "fractions", "info"]
  let digits (code : String) : Option Nat := (infos.find? fun e => e.attribute? "iso4217" == some code).bind fun e => (e.attribute? "digits").bind (·.toNat?)
  (digits code <|> digits "DEFAULT").getD 2

end Intl.Numbers
