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

/-- The numbering system that a locale uses when nothing else is said (`#Default_Numbering_System`). -/
def _root_.Intl.Locales.defaultSystem (I : Locales) (name : String) : String :=
  (I.text? name ["numbers", "defaultNumberingSystem"]).getD "latn"

def _root_.Intl.Locales.numbers (I : Locales) (name : String) (system : Option String := none) : View :=
  { I, name, system := system.getD (I.defaultSystem name) }

/-! ## Numbering systems -/

/-- The numbering systems that are only another set of digits, and these (`numberingSystems.xml`). -/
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

/-- `#Number_Symbols` -/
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

/-! ## Patterns of a locale (`#Number_Formats`) -/

/-- The pattern of numbers of a kind, `decimal`, `percent` or `scientific`. -/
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
number one of `surroundingMatch`, which are the digits. `isBefore` is for a currency before the number. -/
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

/-- The pattern for amounts of money, `standard` or `accounting`, with this text for the currency: another one where the character of it that is next to the number is a letter (`alphaNextToNumber`), which ICU does not
have. -/
def View.currencyPattern? (v : View) (sign symbol : String) : Option Pattern := do
  let p := Pattern.read (← v.currencyText? sign [])
  let next := if p.positive.currencyIsBefore then symbol.toList.getLast? else symbol.toList.head?
  if next.any isLetter && !v.I.asIcu then (v.currencyText? sign [("alt", "alphaNextToNumber")]).map Pattern.read else some p

/-! ## Compact numbers (`#Compact_Number_Formats`) -/

/-- The pattern for amounts of money of a magnitude (`currencyFormatLength type="short"`), with this text for the currency: another one where the character of it that is next to the number is a letter. ICU does not have
that one, and has the patterns for Latin digits where a numbering system has none. -/
def View.compactCurrencyText? (v : View) (symbol : String) (magnitude : Nat) (category : String) : Option String :=
  let of (system : String) (alt : List (String × String)) : Option String :=
    v.text? ["numbers", .of "currencyFormats" [("numberSystem", system)], .of "currencyFormatLength" [("type", "short")], .of "currencyFormat" [("type", "standard")],
      .of "pattern" (alt ++ [("count", category), ("type", toString (tenTo magnitude))])]
  if v.I.asIcu then of v.system [] <|> of "latn" []
  else (of v.system []).bind fun text =>
    let p := (Pattern.read text).positive
    let next := if p.currencyIsBefore then symbol.toList.getLast? else symbol.toList.head?
    if next.any isLetter then of v.system [("alt", "alphaNextToNumber")] <|> some text else some text

/-- Where the pattern for numbers of a magnitude is, `short` or `long`, by a plural category or a number. -/
def compactPath (v : View) (length : String) (magnitude : Nat) (count : String) : Path :=
  ["numbers", .of "decimalFormats" [("numberSystem", v.system)], .of "decimalFormatLength" [("type", length)], .of "decimalFormat" [("type", "standard")],
    .of "pattern" [("count", count), ("type", toString (tenTo magnitude))]]

/-- The pattern for numbers of a magnitude, `short` or `long`. -/
def View.compactText? (v : View) (length : String) (magnitude : Nat) (category : String) : Option String := v.text? (compactPath v length magnitude category)

/-- Which compact patterns are asked for: the short or the long ones for numbers, or those for amounts in a currency that is written as `currency`. These are short alone. -/
structure Compact where
  length : String
  currency : Option String := none

/-- The pattern that this is, for a magnitude. -/
def View.compactTextOf? (v : View) (c : Compact) (magnitude : Nat) (category : String) : Option String :=
  match c.currency with
  | some symbol => v.compactCurrencyText? symbol magnitude category
  | none => v.compactText? c.length magnitude category

/-- The greatest magnitude, up to a given one, that has a pattern. -/
def View.compactMagnitude? (v : View) (c : Compact) : (magnitude : Nat) → Option Nat
  | 0 => none
  | magnitude + 1 => match v.compactTextOf? c (magnitude + 1) "other" with
    | some _ => some (magnitude + 1)
    | none => v.compactMagnitude? c magnitude

/-- No pattern goes beyond this magnitude. -/
def greatestMagnitude : Nat := 24

/-- The power of ten that a compact pattern stands for: its magnitude without the zeros after the first. `0` alone stands for none. -/
def compactExponent (magnitude : Nat) (pattern : String) : Nat :=
  if pattern == "0" then 0
  else magnitude + 1 - ((Pattern.read pattern).positive.number.filter (· == '0')).length

/-- By which power of ten a number of a magnitude is divided. -/
def View.exponentOf (v : View) (c : Compact) (magnitude : Nat) : Nat :=
  match v.compactMagnitude? c (min magnitude greatestMagnitude) with
  | some m => match v.compactTextOf? c m "other" with
    | some pattern => compactExponent m pattern
    | none => 0
  | none => 0

/-- The magnitudes that are written with an exponent. -/
def View.magnitudesWith (v : View) (c : Compact) (exponent : Nat) : List Nat :=
  (List.range (greatestMagnitude + 1)).filter fun m => m ≥ exponent && match v.compactTextOf? c m "other" with
    | some pattern => compactExponent m pattern == exponent
    | none => false

/-- The sub-pattern for numbers with an exponent (§16.2.3, [[notationSubPatterns]]): the number, and the place `name` for what stands for the power of ten. -/
def View.compactSubPattern? (v : View) (c : Compact) (exponent : Nat) (name : String) : Option String := do
  let p := (Pattern.read (← v.compactTextOf? c (← (v.magnitudesWith c exponent).head?) "other")).positive
  let literal : Piece → String := fun
    | .literal t => t
    | _ => ""
  some (withPlace (String.join (p.before.map literal)) name ++ place "number" ++ withPlace (String.join (p.after.map literal)) name)

/-! ## Currencies (`#Currencies`) -/

def currencyPath (code : String) : Path := ["numbers", "currencies", .of "currency" [("type", code)]]

/-- The symbol for a currency, or the narrow one; the code where there is none. A locale that has the ordinary symbol alone has that for the narrow one, too (`#Lateral_Inheritance`); ICU looks for a narrow one in the
parents first. -/
def View.currencySymbol (v : View) (code : String) (isNarrow : Bool := false) : String :=
  let path := currencyPath code ++ ([if isNarrow then .of "symbol" [("alt", "narrow")] else "symbol"] : Path)
  ((if isNarrow && v.I.asIcu then v.I.source.exactText? v.name path else none) <|> v.text? path).getD code

/-- The name of a currency beside a number (`#heading-330`): that for exactly 0 or 1, if there is one, then that of the category, which any parent can have, and only then one for `other`, and then the one that no count is
said of. Part 1 looks at each parent for all three (`docs/spec-issues/uts35-slips.md`), which no engine does. -/
def View.currencyName (v : View) (code : String) (explicit : Option String) (category : String) : String :=
  let named (count : Option String) : Option String :=
    v.I.source.exactText? v.name (currencyPath code ++ ([.of "displayName" (count.toList.map ("count", ·))] : Path))
  (explicit.bind (named ∘ some) <|> named (some category) <|> named (some "other") <|> named none).getD code

/-- The pattern for a number, `{0}`, and the name of a currency, `{1}`: that for exactly 0 or 1, if there is one, then that of the category, and then that for `other`, each by all parents. ICU has the one of the locale's own
numbering system for all of them, and that of `root` where the locale has none. -/
def View.currencyNamePattern? (v : View) (explicit : Option String) (category : String) : Option String :=
  let of (system count : String) : Path := ["numbers", .of "currencyFormats" [("numberSystem", system)], .of "unitPattern" [("count", count)]]
  let exact (count : String) : Option String := v.I.source.exactText? v.name (of (if v.I.asIcu then v.I.defaultSystem v.name else v.system) count)
  if v.I.asIcu then exact category <|> exact "other" <|> v.I.text? "root" (of "latn" "other")
  else explicit.bind exact <|> exact category <|> v.text? (of v.system "other")

/-- A symbol for amounts in a currency, `decimal` or `group`: that of the currency itself, then the one that the locale has for amounts of money, and then that of numbers
(`#Currency-Specific_Decimal_and_Grouping_Overrides`). -/
def View.currencySymbolOf (v : View) (code symbol : String) : Option String :=
  v.text? (currencyPath code ++ ([symbol] : Path)) <|> v.symbol? (if symbol == "decimal" then "currencyDecimal" else "currencyGroup") <|> v.symbol? symbol

/-- The pattern for amounts in a currency that has one of its own, such as one with another place for its symbol. -/
def View.ownCurrencyPattern? (v : View) (code : String) : Option Pattern :=
  (v.text? (currencyPath code ++ ([.of "pattern" [("type", "standard")]] : Path))).map Pattern.read

/-- An amount with the code of its currency behind it, where the symbol alone could be of several (`currencyPatternAppendISO`). -/
def View.withCode (v : View) (amount code : String) : String :=
  match v.text? (v.currencyFormats ++ (["currencyPatternAppendISO"] : Path)) with
  | some pattern => (pattern.replace "¤¤" code).replace "{0}" amount
  | none => amount ++ " " ++ code

/-- How many digits stand behind the point of an amount in a currency (`#Supplemental_Currency_Data`): 2 where nothing is said. -/
def fractionDigits (r : Data.Release) (code : String) : Nat :=
  let infos := (r.root "supplemental/supplementalData").path ["currencyData", "fractions", "info"]
  let digits (code : String) : Option Nat := (infos.find? fun e => e.attribute? "iso4217" == some code).bind fun e => (e.attribute? "digits").bind (·.toNat?)
  (digits code <|> digits "DEFAULT").getD 2

end Intl.Numbers
