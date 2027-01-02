import Intl.Numbers.Range
import Intl.Numbers.Unit

/-!
# A number with all that a locale writes around it

Which pattern a locale has for one number of a format: by its sign, by its plural category, by the power of ten that stands beside it, and by whether it has digits at all (UTS #35 Part 3, `#Number_Format_Patterns`,
`#Compact_Number_Formats`, `#heading-330`, `#heading-331`; Part 2, `#Unit_Elements`). The patterns are pattern strings of ECMA-402 (§16.2.3), which has one for all numbers of a format.
-/

namespace Intl.Numbers

open Data (Path Step)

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

/-- `0` or `1` for a number that is exactly that, also with zeros behind its point. [Explicit_0_1_rules/prose-5/1, 2; heading-330/1/item-1/1, 2] -/
def Shown.explicit? (s : Shown) : Option String :=
  if s.isNegative then none
  else s.written.bind fun w => if w.digits % tenTo w.scale == 0 && w.digits / tenTo w.scale ≤ 1 then some (toString (w.digits / tenTo w.scale)) else none

/-- The category for what stands for the power of ten, which is counted by the digits in front of it: `1,5 million` and `2 millions`. [Compact_Number_Formats/1/item-8/1 to 3] -/
def View.powerCategory (v : View) (s : Shown) : String := (s.written.map v.categoryOf).getD "other"

/-- What a formatted number is to its locale. The category of a unit is that of the number as it is written, whose digits are those of the numbering system. [heading-330/1/item-2/1] -/
def View.shown (v : View) (digits : String) (exponent : Int := 0) (isNegative : Bool := false) : Shown :=
  let written := Written.read digits
  let own := (((digitSystems v.I.data).lookup v.system).getD "").toList
  let inSystem (c : Char) : Char := ((digitValue [] c).bind (own[·]?)).getD c
  { written, first := digits.toList.head?.map inSystem, last := digits.toList.getLast?.map inSystem, exponent, isNegative
    category := (written.map fun w => v.categoryOf { w with exponent }).getD "other" }

/-- The compact pattern for a number: of its magnitude, or the greatest below with the same power of ten. [Compact_Number_Formats/1/item-1/1, 2] -/
def View.compactTextFor? (v : View) (c : Compact) (s : Shown) : Option String := do
  let magnitudes := c.magnitudesWith s.exponent.toNat
  let own := (((s.written.map Written.magnitude).getD 0) + s.exponent).toNat
  c.text? ((magnitudes.reverse.find? (· ≤ own)).getD (← magnitudes.head?)) s.explicit? (v.powerCategory s)

/-- The pieces of one side of a pattern, each with how many texts stand in front of it there. A compact pattern can have several on one side: in Tupi a hyphen, which is a sign, parts the name in `0 miliãu-ita`. -/
def withTexts (ps : List Piece) : List (Nat × Piece) :=
  let isText : Piece → Bool
    | .literal _ => true
    | _ => false
  (List.range ps.length).filterMap fun i => (ps[i]?).map (((ps.take i).filter isText).length, ·)

/-- What stands for the power of ten in a compact pattern, on one side of the number: each text of it for itself. [Compact_Number_Formats/1/item-9/1, 2] -/
def powersIn (pattern : String) (isBefore : Bool) : List String :=
  let p := (Pattern.read pattern).positive
  (if isBefore then p.before else p.after).filterMap fun
    | .literal t => some (splitSpacing t).2.1
    | _ => none

/-- The place for one of them, by how many stand in front of it. -/
def powerPlace (name : String) (isBefore : Bool) (texts : Nat) : String := name ++ (if isBefore then "Prefix" else "Suffix") ++ if texts == 0 then "" else toString texts

/-- What stands for the power of ten beside a number at such a place, by its compact pattern. -/
def powerAt (pattern place : String) : Option String := do
  let powers := powersIn pattern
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

/-- The patterns for a number whose plus sign is shown, for one without a sign, and for a negative one. -/
structure BySign where
  positive : Subpattern
  zero : Subpattern
  negative : Subpattern

/-- Those of a pattern, for exact numbers or for those that are only near. [Approximate_Number_Formatting/prose-2/1; Special_Pattern_Characters/table-3] -/
def Pattern.bySign (p : Pattern) (isNear : Bool) : BySign :=
  if isNear then { positive := p.approximately false true, zero := p.approximately false false, negative := p.approximately true false }
  else { positive := p.withPlus, zero := p.positive, negative := p.negative }

/-- The pattern strings of three patterns. -/
def View.signs (v : View) (by_ : BySign) (currency : Bool → String × String := fun _ => ("", "")) (power : Option String := none) : Signs :=
  let string (p : Subpattern) : String := p.string (v.write currency power)
  { positive := string by_.positive, zero := string by_.zero, negative := string by_.negative }

/-- What a number is written with: its pattern strings, and what stands before and behind these where that is a unit or a currency by its name. -/
structure Layout where
  signs : Signs
  around : Option (String × String) := none
  /-- `unit` or `currency` -/
  kind : String := ""
  /-- A unit can say all without the number, as for two days in Hebrew. -/
  hasNumber : Bool := true
  /-- What stands for a currency or a unit that is in the pattern strings themselves. -/
  inner : String := ""
  /-- The compact pattern, whose texts stand for the power of ten. -/
  compact : Option String := none
deriving DecidableEq, Repr, Inhabited

/-- Both together. -/
def Layout.strings (l : Layout) : Signs :=
  match l.around with
  | some (before, after) => l.signs.map fun s => withPlace before (l.kind ++ "Prefix") ++ (if l.hasNumber then s else "") ++ withPlace after (l.kind ++ "Suffix")
  | none => l.signs

/-- A number inside of the pattern of a unit, or of the name of a currency. [heading-330/1/item-6/1; heading-330/1/item-14/1; heading-330/prose-3/3] -/
def Layout.within (l : Layout) (pattern kind : String) : Layout :=
  match pattern.splitOn "{0}" with
  | [before, after] => { l with around := some (before, after), kind }
  | _ => { l with around := some ("", pattern), kind, hasNumber := false }

def View.percentSign (v : View) : String := (v.symbol? "percentSign").getD "%"

/-- An amount of money by its pattern, with a currency that is a code or a symbol, and the spaces that stand between it and the digits. -/
def View.money (v : View) (by_ : BySign) (form : Option Compact) (text : Option String) (display symbol : String) (s : Shown) : Layout :=
  let spaced := v.withSpacing symbol s.first s.last
  let currency (isBefore : Bool) : String × String := (symbol, if display == "code" then "currencyCode" else if isBefore then "currencyPrefix" else "currencySuffix")
  { signs := v.signs { positive := spaced by_.positive, zero := spaced by_.zero, negative := spaced by_.negative } currency (form.map (·.place)), inner := symbol, compact := text }

/-- What a locale writes a number of a format with, by the text. `compact` is the length of its compact form, if it has one. [heading-330/1/item-12/1, 2; Compact_Number_Formats/1/item-3/1; Compact_Number_Formats/1/item-10/1] -/
def View.layoutByText? (v : View) (types : Std.HashMap String String) (style : Style) (compact : Option String) (isNear : Bool) (s : Shown) : Option Layout := do
  let form := (if s.exponent == 0 then none else compact).map (v.compactOf style)
  let text := form.bind (v.compactTextFor? · s)
  let own := text.map Pattern.read
  let number : Option Layout := (own <|> v.pattern? "decimal").map fun p => { signs := v.signs (p.bySign isNear) (power := form.map (·.place)), compact := text }
  -- A number that a power of ten stands beside is not exactly 0 or 1.
  let explicit := if s.exponent == 0 then s.explicit? else none
  match style with
  | .decimal => number
  | .percent => some { signs := v.signs ((← v.pattern? "percent").bySign isNear) }
  | .currency code display sign =>
    if display == "name" then some ((← number).within (replaceAll (← v.currencyNamePattern? explicit s.category) "{1}" (v.currencyName code explicit s.category)) "currency")
    else
      let symbol := v.currencyText code display
      let p ← own <|> v.ownCurrencyPattern? code <|> v.currencyPattern? sign symbol
      some (v.money (p.bySign isNear) form text display symbol s)
  | .unit unit length => some ((← number).within (← v.unitPattern? types unit length explicit s.category) "unit")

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

/-- What a place of a pattern string stands for beside a number (§16.5.4, §16.5.5). The spacing around it is in the pattern string. [percentSign/prose-1/1; minusSign/prose-1/1; plusSign/prose-1/1] -/
def View.textAt (v : View) (l : Layout) (name : String) : String :=
  let middle (t : String) : String := (splitSpacing t).2.1
  match typeOfPlace name with
  | "compact" => (l.compact.bind (powerAt · name)).getD ""
  | "currency" | "unit" => match l.around with
    | some (before, after) => middle (if name.endsWith "Prefix" then before else after)
    | none => middle l.inner
  | symbol => middle ((v.symbol? symbol).getD symbol)

/-- Literals next to each other are one. -/
def joinLiterals : List Part → List Part
  | p :: ps => match joinLiterals ps with
    | q :: qs => if p.kind == .literal && q.kind == .literal then { p with text := p.text ++ q.text } :: qs else p :: q :: qs
    | [] => [p]
  | [] => []

/-- The parts of a number by its pattern string: `text` is what stands for a place, and `digits` is what stands for the number. [Compact_Number_Formats/1/item-10/1, 2] -/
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

/-- What a unit, or the name of a currency, writes before and behind a number, in its parts. -/
def View.unitParts (v : View) (l : Layout) : List Part × List Part :=
  match l.around with
  | none => ([], [])
  | some (before, after) =>
    let side (text name : String) : List Part := partsBy (v.textAt l) [] (withPlace text (l.kind ++ name))
    (side before "Prefix", side after "Suffix")

/-- A number with all that stands around it, by the text. What is no number, and has no digits for that, has nothing around it. [Special_Values/prose-1/1 to 3; Special_Values/prose-2/1, 2] -/
def View.formatByText? (v : View) (types : Std.HashMap String String) (style : Style) (compact : Option String) (isNear : Bool) (n : Formatted) : Option (List Part) := do
  if n.digits.any (·.type == "nan") then return n.digits
  let l ← v.layoutByText? types style compact isNear n.shown
  some (partsBy (v.textAt l) n.digits (l.strings.of n.signum))

/-- Two numbers as a range by the text: both are formatted by themselves, then what they have in common is there once, and the unit has the form for the category of the range. Two that are the same then are one approximate number.
[Number_Range_Formatting/1/item-1/1; Number_Range_Formatting/1/item-2/1; Number_Range_Formatting/1/item-4/1; Collapsing_Number_Ranges/2/item-4/1, 2] -/
def View.rangeByText? (v : View) (types : Std.HashMap String String) (style : Style) (compact : Option String) (first last : Formatted) : Option Range := do
  if first == last then return { before := [], first := [], sign := "", last := ← v.formatByText? types style compact true last, after := [] }
  let taken (n : Formatted) : Option Taken := do
    let l ← v.layoutByText? types style compact false n.shown
    let (unitBefore, unitAfter) := v.unitParts l
    let parts := if l.hasNumber then partsBy (v.textAt { l with around := none }) n.digits (l.signs.of n.signum) else []
    some { unitBefore, unitAfter, parts := Parts.of (fun k => k == .number || k == .scientific) parts, hasNumber := l.hasNumber }
  let whole ← v.layoutByText? types style compact false { category := rangeCategory v.I v.name first.shown.category last.shown.category }
  let own := (((digitSystems v.I.data).lookup v.system).getD "").toList
  let isDigit (c : Char) : Bool := own.contains c || Unicode.reference.generalCategory c.toNat == .Nd
  let r := Range.of v.rangePattern isDigit (← taken first) (← taken last) (if whole.hasNumber && whole.around.isSome then some (v.unitParts whole) else none)
  some { r with before := joinLiterals r.before, first := joinLiterals r.first, last := joinLiterals r.last, after := joinLiterals r.after }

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
