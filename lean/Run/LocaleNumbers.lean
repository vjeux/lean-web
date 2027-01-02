import Intl.Answers.Numbers
import Intl.Numbers.ByIcu
import Intl.Numbers.Digits
import Intl.Numbers.Samples
import Protocol.Json

/-!
# What the sentences about numbers ask

Questions for the examples of UTS #35 Part 3 (`spec-data/uts35/<version>/examples.txt`), which the program for the locale data takes (`Run.LocaleData`). A number comes as a text of its digits, for zeros at its end count: `1.50`. Each question calls the definitions that the
product has, `View.layout?`, `View.range?`, `Digits.write`, and puts their parts one behind the other.

* `amount`, with a `"locale"` and `"numbers"`: `{"texts": […]}`, each number in a style: that of a `"currency"`, shown as its `"symbol"`, or as `"code"`, `"narrowSymbol"` or `"name"` by `"display"`, in a `"sign"`, `standard` or `accounting`; of a `"unit"` of a `"length"`; of
  `"percent"`; or without one a decimal. `"compact"` says a length, `"shows"` what sign, `always` or `negative`, and `"least"` and `"most"` how many digits stand behind the point; without these a pattern says it, or the currency;
* `by pattern`, with a `"pattern"` and `"numbers"`, and a `"currency"` if the pattern has one: `{"texts": […]}`;
* `near` and `range`, with what an amount has: the numbers as approximate ones, or the first and the second as the two ends of a range, `{"text": …}`;
* `category`, with a `"locale"` and `"numbers"` as plural rules take them, `1.2c6`, and an `"ordinal"` flag: `{"categories": […]}`; with an `"end"` for each number instead, those of the ranges;
* `system`, with a `"locale"` and, if one is asked for, a `"name"`: `{"system": …}`;
* `operands`, with `"numbers"` as plural rules take them and the letters of `"operands"`: `{"values": [[…], …]}`, each as a fraction in lowest terms;
* `samples of`, with a `"rule"` that has some: `{"integers": {"numbers", "infinite"}, "decimals"}`, and null for the kind that the rule has none of.
-/

namespace Run.LocaleNumbers

open Protocol (Json)
open Intl Intl.Numbers

def text? (name : String) (request : Json) : Option String := (request.field? name).bind (·.str?)
def nat? (name : String) (request : Json) : Option Nat := (request.field? name).bind (·.nat?)
def flag (name : String) (request : Json) : Bool := (request.field? name).bind (·.bool?) == some true

/-- A number as a text has it: whether it is negative, its digits, and how many of them stand behind the point; or infinity, or what is no number. -/
structure Given where
  isNegative : Bool
  digits : Nat
  scale : Nat
  isInfinite : Bool := false
  isNaN : Bool := false

def Given.read (s : String) : Option Given :=
  let (isNegative, s) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
  if s == "Infinity" then some { isNegative, digits := 0, scale := 0, isInfinite := true }
  else if s == "NaN" then some { isNegative := false, digits := 0, scale := 0, isNaN := true }
  else (Written.read s).map fun w => { isNegative, digits := w.digits, scale := w.scale }

/-- The style that a request names. -/
def styleOf (request : Json) : Style :=
  match text? "currency" request, text? "unit" request with
  | some code, _ => .currency code ((text? "display" request).getD "symbol") ((text? "sign" request).getD "standard")
  | none, some unit => .unit unit ((text? "length" request).getD "short")
  | none, none => if flag "percent" request then .percent else .decimal

/-- The digits and the separators that a style has: those for amounts of money are others in some locales. -/
def signsOf (v : View) (style : Style) : DigitSigns :=
  let own := (((digitSystems v.I.data).lookup v.system).getD "0123456789").toList
  let symbol (name : String) : Option String := match style with
    | .currency code _ _ => v.currencySymbolOf code name
    | _ => v.symbol? name
  { digit := fun d => ((own[d]?).map Char.toString).getD "", decimal := (symbol "decimal").getD ".", group := (symbol "group").getD "," }

/-- A number of an amount with what the locale needs to know of it, and its digits as they are written. -/
def formatted (v : View) (style : Style) (request : Json) (g : Given) : Option Formatted := do
  let pattern ← v.digitsPattern? style (text? "compact" request)
  let g := match style with
    | .percent => { g with digits := g.digits * 100 }
    | _ => g
  let compact := text? "compact" request
  let own := pattern.positive.digits
  let money : Option Nat := match style with
    | .currency code _ _ => some (fractionDigits v.I.data code)
    | _ => none
  let least := ((nat? "least" request <|> money).getD own.leastFraction)
  let most := ((nat? "most" request <|> money).getD own.mostFraction)
  let exponent := match compact with
    | none => 0
    | some length => (v.compactFor style length).exponentOf (if g.digits == 0 then 0 else (Nat.toDigits 10 g.digits).length - 1 - g.scale)
  let (least, most) := if exponent == 0 then (least, max least most) else ((nat? "least" request).getD 0, (nat? "most" request).getD 0)
  let (digits, scale) := roundTo most g.digits (g.scale + exponent)
  -- The number as it is seen, with the zeros that it has at the least.
  let more := least - scale
  let (digits, scale) := (digits * tenTo more, scale + more)
  let zeros := min (zerosAtEnd scale digits) (scale - least)
  let (digits, scale) := (digits / tenTo zeros, scale - zeros)
  let written : Written := { digits, scale }
  let form : Digits := { own with leastFraction := scale, mostFraction := scale }
  let groups := ((v.text? ["numbers", "minimumGroupingDigits"]).bind (·.toNat?)).getD 1
  let text := form.write (signsOf v style) groups digits scale
  let category := v.categoryOf { written with exponent }
  let signum : Signum := if g.isNegative then .negative else if text? "shows" request == some "always" then .positive else .zero
  if g.isInfinite || g.isNaN then
    let (type, symbol) := if g.isNaN then ("nan", "nan") else ("infinity", "infinity")
    return { shown := { isNegative := g.isNegative }, signum, digits := [{ type, text := (v.symbol? symbol).getD "" }] }
  some { shown := { written := some written, first := text.toList.head?, last := text.toList.getLast?, exponent, isNegative := g.isNegative, category }, signum, digits := [{ type := "integer", text }] }

/-- An amount, as one text. -/
def amount (I : Implementation) (v : View) (request : Json) (isNear : Bool) (g : Given) : Option String := do
  let style := styleOf request
  let n ← formatted v style request g
  let compact := text? "compact" request
  let types := unitTypes I.data
  some (textOf (← v.formatByText? types style compact isNear n))

/-- Two amounts as a range. -/
def range (I : Implementation) (v : View) (request : Json) (first last : Given) : Option String := do
  let style := styleOf request
  let (first, last) := (← formatted v style request first, ← formatted v style request last)
  let r ← v.range? (unitTypes I.data) style (text? "compact" request) first last
  some (textOf r.before ++ textOf r.first ++ r.sign ++ textOf r.last ++ textOf r.after)

/-- A number by a pattern that the request has itself. -/
def byPattern (v : View) (request : Json) (pattern : String) (g : Given) : Option String := do
  let p := Pattern.read pattern
  let side := if g.isNegative then p.negative else if text? "shows" request == some "always" then p.withPlus else p.positive
  let code := (text? "currency" request).getD ""
  let pieces (ps : List Piece) : String := String.join (ps.map fun
    | .literal t => t
    | .minus => (v.symbol? "minusSign").getD "-"
    | .plus => (v.symbol? "plusSign").getD "+"
    | .percent => v.percentSign
    | .perMille => (v.symbol? "perMille").getD "‰"
    | .currency signs => if signs == 2 then code else v.currencySymbol code (signs == 5)
    | .approximately => (v.symbol? "approximatelySign").getD "~")
  let times := if (side.before ++ side.after).contains .percent then 100 else if (side.before ++ side.after).contains .perMille then 1000 else 1
  let d := p.positive.digits
  let d := if code == "" then d else { d with leastFraction := fractionDigits v.I.data code, mostFraction := fractionDigits v.I.data code }
  let groups := ((v.text? ["numbers", "minimumGroupingDigits"]).bind (·.toNat?)).getD 1
  let signs := (signsOf v (if code == "" then .decimal else .currency code "symbol" "standard")).by p.positive (v.currencySymbol code)
  some (pieces side.before ++ d.write signs groups (g.digits * times) g.scale ++ pieces side.after)

/-- A number as it is written, with its zeros and the exponent of a compact form. -/
def decimalOf (w : Written) : String :=
  let digits := toString w.digits
  let digits := String.ofList (List.replicate (w.scale + 1 - digits.length) '0') ++ digits
  let integer := (digits.dropEnd w.scale).toString
  integer ++ (if w.scale == 0 then "" else "." ++ (digits.drop integer.length).toString) ++ if w.exponent == 0 then "" else s!"c{w.exponent}"

def texts (all : List (Option String)) : Json := .arr (all.map fun t => (t.map Json.str).getD .null)

def textsAt (name : String) (request : Json) : Except String (List String) := do
  (← request.get name Json.arr?).mapM fun s => s.str?.elim (.error s!"something in {name} is no text") .ok

/-- The answer to a request about numbers; `none` for one of another kind. -/
def answer? (I : Implementation) (grammars : Option Syntax.Texts) (locale : String) (request : Json) : Except String (Option Json) := do
  let v := I.numbers locale ((text? "system" request))
  let all (f : Given → Option String) : Except String (Option Json) := do
    return some (.obj [("texts", texts ((← textsAt "numbers" request).map fun s => (Given.read s).bind f))])
  match ← request.get "ask" Json.str? with
  | "amount" => all (amount I v request false)
  | "near" => all (amount I v request true)
  | "by pattern" => let pattern ← request.get "pattern" Json.str?; all (byPattern v request pattern)
  | "range" =>
    let [first, last] := (← textsAt "numbers" request).map Given.read | .error "a range has two ends"
    return some (.obj [("text", ((do range I v request (← first) (← last)).map Json.str).getD .null)])
  | "category" =>
    let category (s : String) : String := ((Written.read s).map fun w => I.categoryOf (flag "ordinal" request) locale w).getD "no number"
    let numbers ← textsAt "numbers" request
    let ends ← if (request.field? "ends").isSome then textsAt "ends" request else .ok []
    let own := if ends.isEmpty then numbers.map category else (numbers.zip ends).map fun (a, b) => rangeCategoryOf I.toLocales locale (category a) (category b)
    return some (.obj [("categories", .arr (own.map .str))])
  | "system" => return some (.obj [("system", .str (systemFor I locale (text? "name" request)))])
  | "operands" =>
    let operands ← request.get "operands" Json.str?
    let number (n : Int × Nat) : String := (toString (Rat.divInt n.1 (tenTo n.2 : Nat)).num) ++ let d := (Rat.divInt n.1 (tenTo n.2 : Nat)).den; if d == 1 then "" else s!"/{d}"
    let of (s : String) : Json := match Written.read s with
      | some w => .arr (operands.toList.map fun c => ((w.operand c.toNat).map fun n => Json.str (number n)).getD .null)
      | none => .null
    return some (.obj [("values", .arr ((← textsAt "numbers" request).map of))])
  | "samples of" =>
    let list (s : Option Samples) : Json := match s with
      | none => .null
      | some s => .obj [("numbers", .arr (s.numbers.map fun w => .str (decimalOf w))), ("infinite", .bool s.isInfinite)]
    let some texts := grammars | .error s!"nothing says how the locale data {I.data.version} are read"
    return some (match samplesOf texts (← request.get "rule" Json.str?) with
      | some (integers, decimals) => .obj [("integers", list integers), ("decimals", list decimals)]
      | none => .null)
  | _ => return none

end Run.LocaleNumbers
