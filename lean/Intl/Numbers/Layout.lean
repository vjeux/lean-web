import Intl.Numbers.Range
import Intl.Numbers.Unit

/-!
# A number with all that a locale writes around it

Which pattern a locale has for one number of a format: by its sign, by its plural category, by the power of ten that stands beside it, and by whether it has digits at all (UTS #35 Part 3, `#Number_Format_Patterns`,
`#Compact_Number_Formats`, `#heading-330`, `#heading-331`; Part 2, `#Unit_Elements`). The patterns are pattern strings of ECMA-402 (§16.2.3), which has one for all numbers of a format.
-/

namespace Intl.Numbers

open Data (Path Step)

/-- What is written beside a number: nothing, a percent sign, a currency by its code, as `code`, `symbol`, `narrowSymbol` or `name` and in the `standard` or the `accounting` form, or a unit in a length. -/
inductive Style where
  | decimal
  | percent
  | currency (code display sign : String)
  | unit (unit length : String)
deriving DecidableEq, Repr, Inhabited

/-! ## The number -/

/-- What the pattern for a number depends on beside the format. -/
structure Shown where
  /-- The digits as they are written, without the power of ten that the notation has taken out; infinity has none, and neither has what is no number. -/
  written : Option Written := none
  /-- The characters at the two ends of the number, which are next to what stands around it. -/
  first : Option Char := none
  last : Option Char := none
  /-- That power of ten. -/
  exponent : Int := 0
  isNegative : Bool := false
  /-- The plural category for a unit beside the number. -/
  category : String := "other"
deriving DecidableEq, Repr, Inhabited

/-- `0` or `1` for a number that is exactly that, also with zeros behind its point (`#Explicit_0_1_rules`). -/
def Shown.explicit? (s : Shown) : Option String :=
  if s.isNegative then none
  else s.written.bind fun w => if w.digits % tenTo w.scale == 0 && w.digits / tenTo w.scale ≤ 1 then some (toString (w.digits / tenTo w.scale)) else none

/-- The category for what stands for the power of ten, which is counted by the digits in front of it: `1,5 million` and `2 millions`. -/
def View.powerCategory (v : View) (s : Shown) : String := (s.written.map v.categoryOf).getD "other"

/-- What a formatted number is to its locale. The category of a unit is that of the number as it is written; `exact` is the number before it was rounded, which ICU goes by beside a compact form. -/
def View.shown (v : View) (digits : String) (exponent : Int := 0) (isNegative : Bool := false) (exact : Option Written := none) : Shown :=
  let written := Written.read digits
  let whole := (if v.I.asIcu then exact else none) <|> written.map ({ · with exponent })
  let own := (((digitSystems v.I.data).lookup v.system).getD "").toList
  let inSystem (c : Char) : Char := ((digitValue [] c).bind (own[·]?)).getD c
  { written, first := digits.toList.head?.map inSystem, last := digits.toList.getLast?.map inSystem, exponent, isNegative, category := (whole.map v.categoryOf).getD "other" }

/-- The text that the data has for a number: that for exactly 0 or 1, if there is one, which no other one stands for, and then that of its category. -/
def View.byCount? (v : View) (explicit : Option String) (category : String) (path : (count : String) → Path) : Option String :=
  (explicit.bind fun count => v.I.source.exactText? v.name (path count)) <|> v.text? (path category)

/-- The compact pattern for a number (`#Compact_Number_Formats`): of its magnitude, or the greatest below with the same power of ten. -/
def View.compactTextFor? (v : View) (c : Compact) (s : Shown) : Option String := do
  let magnitudes := v.magnitudesWith c s.exponent.toNat
  let own := (((s.written.map Written.magnitude).getD 0) + s.exponent).toNat
  let magnitude := (magnitudes.reverse.find? (· ≤ own)).getD (← magnitudes.head?)
  match c.currency with
  | some symbol => v.compactCurrencyText? symbol magnitude (v.powerCategory s)
  | none => v.byCount? s.explicit? (v.powerCategory s) (compactPath v c.length magnitude)

/-- The pieces of one side of a pattern, each with how many texts stand in front of it there. A compact pattern can have several on one side: in Tupi a hyphen, which is a sign, parts the name in `0 miliãu-ita`. -/
def withTexts (ps : List Piece) : List (Nat × Piece) :=
  let isText : Piece → Bool
    | .literal _ => true
    | _ => false
  (List.range ps.length).filterMap fun i => (ps[i]?).map (((ps.take i).filter isText).length, ·)

/-- What stands for the power of ten in a compact pattern, on one side of the number: each text of it for itself. -/
def powersIn (pattern : String) (isBefore : Bool) : List String :=
  let p := (Pattern.read pattern).positive
  (if isBefore then p.before else p.after).filterMap fun
    | .literal t => some (splitSpacing t).2.1
    | _ => none

/-- The place for one of them, by how many stand in front of it. -/
def powerPlace (name : String) (isBefore : Bool) (texts : Nat) : String := name ++ (if isBefore then "Prefix" else "Suffix") ++ if texts == 0 then "" else toString texts

/-- What stands for the power of ten beside a number at such a place. -/
def View.power? (v : View) (c : Compact) (s : Shown) (place : String) : Option String := do
  let powers := powersIn (← v.compactTextFor? c s)
  let own (isBefore : Bool) : Option String := (List.range (powers isBefore).length).findSome? fun i => if place.endsWith (powerPlace "" isBefore i) then (powers isBefore)[i]? else none
  own true <|> own false

/-! ## Pattern strings -/

/-- One sign of a pattern as a pattern string. `write` says what stands there for a piece, by whether it is before the number and by how many texts stand in front of it on that side. A pattern without digits is for exactly one number, and
has no place for it. -/
def Subpattern.string (p : Subpattern) (write : Bool → Nat → Piece → String) : String :=
  let side (isBefore : Bool) (ps : List Piece) : String := String.join ((withTexts ps).map fun (texts, q) => write isBefore texts q)
  side true p.before ++ (if p.number.isEmpty then "" else place "number") ++ side false p.after

/-- What stands in a pattern string for a piece of a pattern: for a symbol its place, with the spaces and the marks of direction at the edges of the symbol around it as literals, since the minus sign of Arabic has such a mark in front.
`currency` is the text for the currency and its place, by whether it is before the number, and `power` the place for what stands for a power of ten, in a compact pattern: one can be on each side, as in Burmese. -/
def View.write (v : View) (currency : Bool → String × String) (power : Option String) (isBefore : Bool) (texts : Nat) : Piece → String
  | .literal t => match power with
    | some name => withPlace t (powerPlace name isBefore texts)
    | none => t
  | .perMille => "‰"
  | .minus => symbol "minusSign"
  | .plus => symbol "plusSign"
  | .percent => symbol "percentSign"
  | .approximately => symbol "approximatelySign"
  | .currency _ => withPlace (currency isBefore).1 (currency isBefore).2
where
  symbol (name : String) : String := withPlace ((v.symbol? name).getD name) name

/-- The pattern strings of a pattern, for exact numbers or for those that are only near (`#Approximate_Number_Formatting`). -/
def View.signs (v : View) (isNear : Bool) (p : Pattern) (currency : Bool → String × String := fun _ => ("", "")) (power : Option String := none) : Signs :=
  let string (p : Subpattern) : String := p.string (v.write currency power)
  if isNear then { positive := string (p.approximately false true), zero := string (p.approximately false false), negative := string (p.approximately true false) }
  else { positive := string p.withPlus, zero := string p.positive, negative := string p.negative }

/-- What a number is written with: its pattern strings, and what stands before and behind these where that is a unit or a currency by its name. -/
structure Layout where
  signs : Signs
  around : Option (String × String) := none
  /-- `unit` or `currency` -/
  kind : String := ""
  /-- A unit can say all without the number, as for two days in Hebrew. -/
  hasNumber : Bool := true
deriving DecidableEq, Repr, Inhabited

/-- Both together. -/
def Layout.strings (l : Layout) : Signs :=
  match l.around with
  | some (before, after) => l.signs.map fun s => withPlace before (l.kind ++ "Prefix") ++ (if l.hasNumber then s else "") ++ withPlace after (l.kind ++ "Suffix")
  | none => l.signs

/-- A number inside of the pattern of a unit. -/
def Layout.within (signs : Signs) (pattern kind : String) : Layout :=
  match pattern.splitOn "{0}" with
  | [before, after] => { signs, around := some (before, after), kind }
  | _ => { signs, around := some ("", pattern), kind, hasNumber := false }

/-- What is written for a currency beside digits: the code, or a symbol. -/
def View.currencyText (v : View) (code display : String) : String := if display == "code" then code else v.currencySymbol code (display == "narrowSymbol")

def View.percentSign (v : View) : String := (v.symbol? "percentSign").getD "%"

/-- Which compact patterns a format has: amounts of money have their own, but where the currency is there by its name. -/
def View.compactOf (v : View) (style : Style) (length : String) : Compact :=
  match style with
  | .currency code display _ => if display == "name" then { length } else { length := "short", currency := some (v.currencyText code display) }
  | _ => { length }

/-- What a locale writes a number of a format with. `compact` is the length of its compact form, if it has one. -/
def View.layout? (v : View) (types : Std.HashMap String String) (style : Style) (compact : Option String) (isNear : Bool) (s : Shown) : Option Layout := do
  let form := (if s.exponent == 0 then none else compact).map (v.compactOf style)
  let power := form.map fun c => if c.length == "short" then "compactSymbol" else "compactName"
  let own : Option Pattern := (form.bind (v.compactTextFor? · s)).map .read
  let number : Option Signs := (own <|> v.pattern? "decimal").map (v.signs isNear · (power := power))
  -- A number that a power of ten stands beside is not exactly 0 or 1.
  let explicit := if s.exponent == 0 then s.explicit? else none
  match style with
  | .decimal => some { signs := ← number }
  -- Per cent beside a compact form is a unit in all engines.
  | .percent =>
    if compact.isSome && v.I.asIcu then some (.within (← number) (← v.unitPattern? types "percent" "short" s.category) "unit")
    else some { signs := v.signs isNear (← v.pattern? "percent") (power := power) }
  | .currency code display sign =>
    if display == "name" then some (.within (← number) (replaceAll (← v.currencyNamePattern? explicit s.category) "{1}" (v.currencyName code explicit s.category)) "currency")
    else
      let text := v.currencyText code display
      let p ← own <|> v.ownCurrencyPattern? code <|> v.currencyPattern? sign text
      let spaced := v.withSpacing text s.first s.last
      let currency (isBefore : Bool) : String × String := (text, if display == "code" then "currencyCode" else if isBefore then "currencyPrefix" else "currencySuffix")
      some { signs := v.signs isNear { positive := spaced p.positive, explicitNegative := p.explicitNegative.map spaced } currency power }
  | .unit unit length =>
    -- A unit of per cent is written as a percentage in all engines, but by its name and beside a compact form.
    if v.I.asIcu && unit == "percent" && length != "long" && compact.isNone then
      let asUnit (p : Subpattern) : Subpattern := let all := List.map fun | .percent => .currency 1 | q => q; { p with before := all p.before, after := all p.after }
      let p ← v.pattern? "percent"
      let sign (isBefore : Bool) : String × String := (v.percentSign, if isBefore then "unitPrefix" else "unitSuffix")
      some { signs := v.signs isNear { positive := asUnit p.positive, explicitNegative := p.explicitNegative.map asUnit } sign, kind := "unit" }
    else some (.within (← number) (← v.unitPattern? types unit length s.category) "unit")

/-! ## Parts -/

/-- What a pattern string consists of (§9.2.15). -/
inductive Token where
  | place (name : String)
  | text (t : String)
deriving DecidableEq, Repr, Inhabited

def tokensOf (pattern : String) : List Token :=
  (pattern.splitOn "{").flatMap fun s => match s.splitOn "}" with
    | [name, t] => .place name :: if t == "" then [] else [.text t]
    | _ => if s == "" then [] else [.text s]

/-- The type of the part that a place becomes (§16.5.4, §16.5.5). -/
def typeOfPlace (name : String) : String :=
  if name.startsWith "currency" then "currency" else if name.startsWith "unit" then "unit" else if name.startsWith "compact" then "compact" else name

/-- What a place of a pattern string stands for beside a number (§16.5.4, §16.5.5). The spacing around it is in the pattern string. -/
def View.textAt (v : View) (style : Style) (compact : Option String) (l : Layout) (s : Shown) (name : String) : String :=
  let middle (t : String) : String := (splitSpacing t).2.1
  match typeOfPlace name with
  | "compact" => (v.power? (v.compactOf style (compact.getD "short")) s name).getD ""
  | "currency" | "unit" => match l.around, style with
    | some (before, after), _ => middle (if name.endsWith "Prefix" then before else after)
    | none, .currency code display _ => middle (v.currencyText code display)
    | none, .unit "percent" _ => middle v.percentSign
    | none, _ => ""
  | symbol => middle ((v.symbol? symbol).getD symbol)

/-- Literals next to each other are one. -/
def joinLiterals : List Part → List Part
  | p :: ps => match joinLiterals ps with
    | q :: qs => if p.kind == .literal && q.kind == .literal then { p with text := p.text ++ q.text } :: qs else p :: q :: qs
    | [] => [p]
  | [] => []

/-- The parts of a number by its pattern string: `text` is what stands for a place, and `digits` is what stands for the number. -/
def partsBy (text : (place : String) → String) (digits : List Part) (pattern : String) : List Part :=
  joinLiterals ((tokensOf pattern).flatMap fun
    | .text t => [{ type := "literal", text := t }]
    | .place name => if name == "number" then digits else [{ type := typeOfPlace name, text := text name }])

/-- Which of its three pattern strings a number has. -/
inductive Signum where
  | positive
  | zero
  | negative
deriving DecidableEq, Repr, Inhabited

def Signs.of (s : Signs) : Signum → String
  | .positive => s.positive
  | .zero => s.zero
  | .negative => s.negative

/-- A number that is formatted, as far as other forms of it depend on it. -/
structure Formatted where
  shown : Shown
  signum : Signum
  /-- Its digits, with the power of ten of a scientific form. -/
  digits : List Part
deriving DecidableEq, Repr, Inhabited

/-- The parts of a number that is only near (`#Approximate_Number_Formatting`): the sign for it is where a minus or a plus sign is or would be. A negative amount in brackets has none, as in every engine. -/
def View.approximate? (v : View) (types : Std.HashMap String String) (style : Style) (compact : Option String) (n : Formatted) : Option (List Part) := do
  let l ← v.layout? types style compact true n.shown
  some (partsBy (v.textAt style compact l n.shown) n.digits (l.strings.of n.signum))

/-- Two numbers as a range (`#Collapsing_Number_Ranges`). A unit, or a currency by its name, is around all else, and is there once in the plural form of the range. What is left around the digits is one thing, a sign with a symbol and a
compact form: it is there once if it is the same for both, without the spaces that depend on digits, and has more than one character. The power of a scientific form belongs to its number. -/
def View.range? (v : View) (types : Std.HashMap String String) (style : Style) (compact : Option String) (first last : Formatted) : Option Range := do
  let number (n : Formatted) (s : Shown) (digits : List Part) : Option (List Part) := do
    let l ← v.layout? types style compact false s
    some (partsBy (v.textAt style compact { l with around := none } s) digits (l.signs.of n.signum))
  let mark : List Part := [{ type := "integer", text := "" }]
  let around (n : Formatted) : Option (List Part) := number n { n.shown with first := none, last := none } mark
  let (a, b) := (← around first, ← around last)
  let r : Range ←
    if a == b && (textOf a).length > 1 then do
      let shared := Parts.of (· == .number) (← number first { first.shown with last := last.shown.last } mark)
      some { before := shared.before, first := first.digits, last := last.digits, after := shared.after }
    else do some { before := [], first := ← number first first.shown first.digits, last := ← number last last.shown last.digits, after := [] }
  let whole ← v.layout? types style compact false { category := rangeCategory v.I v.name first.shown.category last.shown.category }
  let (before, after) := whole.around.getD ("", "")
  let side (text name : String) : List Part := partsBy (v.textAt style compact whole {}) [] (withPlace text (whole.kind ++ name))
  -- ICU has a unit in front behind what else both have in front: `elfu asilimia 1.2–1.4` in Swahili.
  let (unit, own) := (side before "Prefix", r.before)
  some { r with before := joinLiterals (if v.I.asIcu then own ++ unit else unit ++ own), after := joinLiterals (r.after ++ side after "Suffix") }

/-! ## Laws -/

theorem joinLiterals_keeps {isDigit : PartKind → Bool} (h : isDigit .literal = false) : ∀ parts : List Part,
    (joinLiterals parts).filter (fun p => isDigit p.kind) = parts.filter fun p => isDigit p.kind
  | [] => rfl
  | p :: ps => by
    have ih := joinLiterals_keeps h ps
    unfold joinLiterals
    split
    · next q qs e =>
      rw [e] at ih
      split
      · next both =>
        have ⟨hp, hq⟩ := Bool.and_eq_true_iff.1 both
        have hp' : Part.kind { type := p.type, text := p.text ++ q.text } = .literal := eq_of_beq hp
        rw [List.filter_cons, List.filter_cons, ← ih, List.filter_cons]
        simp only [hp', eq_of_beq hp, eq_of_beq hq, h, Bool.false_eq_true, ↓reduceIte]
      · rw [List.filter_cons, ih]
        simp only [List.filter_cons]
    · next e =>
      rw [e] at ih
      rw [List.filter_cons, List.filter_cons, ← ih]

/-- spec 017 FR17: a number keeps all its digits, with the power of ten of a scientific form, whatever is around them: they are there once for each place that its pattern string has for the number. -/
theorem partsBy_keeps_digits (text : String → String) (digits : List Part) (pattern : String)
    (h : ∀ name, .place name ∈ tokensOf pattern → name ≠ "number" → (Part.kind { type := typeOfPlace name, text := text name }) ≠ .number ∧ (Part.kind { type := typeOfPlace name, text := text name }) ≠ .scientific) :
    let isDigit (p : Part) := p.kind == .number || p.kind == .scientific
    (partsBy text digits pattern).filter isDigit = (tokensOf pattern).flatMap fun t => if t == .place "number" then digits.filter isDigit else [] := by
  intro isDigit
  unfold partsBy
  rw [joinLiterals_keeps (isDigit := fun k => k == .number || k == .scientific) (by decide), List.filter_flatMap]
  revert h
  generalize tokensOf pattern = tokens
  intro h
  induction tokens with
  | nil => rfl
  | cons t tokens ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ih fun name hn => h name (List.mem_cons_of_mem _ hn)]
    congr 1
    match t with
    | .text t => rfl
    | .place name =>
      by_cases hn : name = "number"
      · subst hn; rfl
      · have ⟨h₁, h₂⟩ := h name List.mem_cons_self hn
        have hne : (Token.place name == Token.place "number") = false := by simp [hn]
        simp only [beq_iff_eq, hn, ↓reduceIte, hne, Bool.false_eq_true]
        simp [h₁, h₂]

end Intl.Numbers
