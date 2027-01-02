import Intl.Numbers.Format
import Unicode.Casing.Mappings

/-!
# Ranges and approximate numbers

How a locale writes a range such as `3–5 km` by UTS #35 Part 3, `#Number_Range_Formatting`: both numbers, what they have in common once, and between them what the range pattern of the locale has there. How much is there once the text leaves
open; here it is what it recommends. The engines have another way, which is ICU's (`Intl.Numbers.ByIcu`, `docs/spec-issues/uts35-as-icu-finds-it.md`).
-/

namespace Intl.Numbers

/-- What a part of a formatted number is, as far as a range looks at it.
[Collapsing_Number_Ranges/1/intro/1 to 3; Collapsing_Number_Ranges/prose-2/1; Collapsing_Number_Ranges/prose-3/1; Collapsing_Number_Ranges/prose-4/1; Collapsing_Number_Ranges/prose-5/1] -/
inductive PartKind where
  /-- Digits with their separators. [Collapsing_Number_Ranges/1/item-1/1] -/
  | number
  /-- [Collapsing_Number_Ranges/1/item-2/1] -/
  | sign
  /-- What stands for a power of ten: `E3`, or `K`. [Collapsing_Number_Ranges/1/item-3/1] -/
  | scientific
  | compact
  /-- A unit or a currency. [Collapsing_Number_Ranges/1/item-4/1] -/
  | unit
  | literal
deriving DecidableEq, Repr, Inhabited

/-- A part of a formatted number: its type, as ECMA-402 has it (§16.5.4, §16.5.5), and its text. -/
structure Part where
  type : String
  text : String
deriving DecidableEq, Repr, Inhabited

def Part.kind (p : Part) : PartKind :=
  match p.type with
  | "integer" | "group" | "decimal" | "fraction" | "nan" | "infinity" => .number
  | "minusSign" | "plusSign" | "percentSign" | "approximatelySign" => .sign
  | "exponentSeparator" | "exponentMinusSign" | "exponentInteger" => .scientific
  | "compact" => .compact
  | "unit" | "currency" => .unit
  | _ => .literal

/-- White space and marks of direction, which say nothing by themselves. -/
def Part.isBlank (p : Part) : Bool := p.kind == .literal && p.text.toList.all isSpacing

/-- What stands in front of something, that itself, and what stands behind it. -/
structure Parts where
  before : List Part
  inner : List Part
  after : List Part
deriving DecidableEq, Repr, Inhabited

/-- The parts from the first one of some kinds to the last one, and what is around them. -/
def Parts.of (isInner : PartKind → Bool) (parts : List Part) : Parts :=
  let isOuter (p : Part) : Bool := !isInner p.kind
  let rest := (parts.dropWhile isOuter).reverse
  { before := parts.takeWhile isOuter, inner := (rest.dropWhile isOuter).reverse, after := (rest.takeWhile isOuter).reverse }

def textOf (parts : List Part) : String := String.join (parts.map (·.text))

/-- Two numbers that are written as a range: what stands in front of both, what each has of its own, what stands between them, and what stands behind both. -/
structure Range where
  before : List Part
  first : List Part
  sign : String
  last : List Part
  after : List Part
deriving DecidableEq, Repr, Inhabited

/-- The category that the data have for a range between numbers of two categories. -/
def categoryOfPair? (I : Locales) (name first last : String) : Option String := do
  let all := ((I.data.root "supplemental/pluralRanges").all "plurals").flatMap (·.all "pluralRanges")
  let own (name : String) : Option Data.Element := all.find? fun (e : Data.Element) => (Locale.words ((e.attribute? "locales").getD "")).contains name
  let e ← firstOfChain (Data.parentsOf I.data "plurals") I.aliases.likely own name
  let range ← (e.all "pluralRange").find? fun (r : Data.Element) => r.attribute? "start" == some first && r.attribute? "end" == some last
  range.attribute? "result"

/-- The category of a range between numbers of two categories: that of the end where nothing is said. [Plural_Ranges/prose-1/1 to 3; Plural_Ranges/prose-2/1, 2] -/
def rangeCategory (I : Locales) (name first last : String) : String := (categoryOfPair? I name first last).getD last

/-- What the range pattern of a locale has before the first number, between the two, and behind the second one.
[heading-314/prose-1/1; Number_Range_Formatting/1/item-5/1; Number_Range_Formatting/1/item-6/1; Range_Pattern_Processing/1/item-1/1] -/
def View.rangePattern (v : View) : String × String × String :=
  let pattern := (v.text? ["numbers", .of "miscPatterns" [("numberSystem", v.system)], .of "pattern" [("type", "range")]]).getD "{0}–{1}"
  match pattern.splitOn "{0}" with
  | [before, rest] => match rest.splitOn "{1}" with
    | [between, after] => (before, between, after)
    | _ => ("", "–", "")
  | _ => ("", "–", "")

/-- What stands between two numbers, with a space on each side where the first one ends or the second one begins with something else than a digit, and the pattern has no white space on either side.
[Range_Pattern_Processing/1/item-2/1; Range_Pattern_Processing/2/item-1/1; Range_Pattern_Processing/2/item-2/1; Range_Pattern_Processing/prose-1/1] -/
def spaced (between : String) (isDigit : Char → Bool) (first last : String) : String :=
  let isOther (c : Option Char) : Bool := c.any fun c => !isDigit c
  let isSpace (c : Option Char) : Bool := c.any fun c => Unicode.reference.isWhiteSpace c.toNat
  if (isOther first.toList.getLast? || isOther last.toList.head?) && !isSpace between.toList.head? && !isSpace between.toList.getLast? then "\u00a0" ++ between ++ "\u00a0" else between

/-! ## What both numbers have -/

/-- One side of a number in its tokens, from the outer end on: each part that says something, with the white space that stands behind it. What is blank at the outer end goes with the first one. -/
def tokensFrom (parts : List Part) : List (List Part) :=
  (parts.foldl (init := ([] : List (List Part))) fun done p => match done with
    | t :: ts => if p.isBlank || t.all Part.isBlank then (t ++ [p]) :: ts else [p] :: done
    | [] => [[p]]).reverse

/-- Whether a token that both numbers have at the same end is there once: when it is the same and has more than one character, of which the marks of direction in the symbol for a sign are some, and when it is no compact form.
[Collapsing_Number_Ranges/prose-6/1, 2; Collapsing_Number_Ranges/prose-8/1; Collapsing_Number_Ranges/2/item-1/1, 2; Collapsing_Number_Ranges/2/item-2/1, 2] -/
def isThereOnce (a b : List Part) : Bool :=
  let own (t : List Part) : Option Part := t.find? (!·.isBlank)
  let marks := ((a.filter (·.isBlank)).flatMap (·.text.toList)).filter fun c => Unicode.reference.isBidiControl c.toNat
  match own a, own b with
  | some p, some q => p == q && p.kind != .compact && p.kind != .scientific && 1 < p.text.length + if p.kind == .sign then marks.length else 0
  | _, _ => false

/-- A number as a range takes it apart: the unit before and behind it, or the currency by its name, and inside of that its digits and what stands around these. One that a unit says by itself, as for two days in Hebrew, has nothing but the unit. -/
structure Taken where
  unitBefore : List Part := []
  unitAfter : List Part := []
  parts : Parts
  hasNumber : Bool := true

/-- Two numbers as a range. What both have at the same end is there once, from the outer end on: the token that is the closest one to the sign between them goes. `unit` is the unit, before and behind a number, in the form for the category of the range.
[Collapsing_Number_Ranges/prose-1/1, 2; Collapsing_Number_Ranges/prose-7/1; Collapsing_Number_Ranges/prose-9/1 to 5; Collapsing_Number_Ranges/2/intro/1 to 4; Collapsing_Number_Ranges/2/item-3/1 to 3; Collapsing_Number_Ranges/2/item-4/1, 2;
Number_Range_Formatting/1/item-1/1; Number_Range_Formatting/1/item-4/1] -/
def Range.of (pattern : String × String × String) (isDigit : Char → Bool) (a b : Taken) (unit : Option (List Part × List Part)) : Range :=
  let length (n : Taken) : Nat := (((n.unitBefore ++ n.unitAfter).filter (!·.isBlank)).map (·.text.length)).sum
  let isSameSide := a.unitBefore.isEmpty == b.unitBefore.isEmpty && a.unitAfter.isEmpty == b.unitAfter.isEmpty
  let once := if a.hasNumber && b.hasNumber && isSameSide && 1 < length a && 1 < length b then unit else none
  let shared (isOpen : Bool) (x y : List (List Part)) : Nat := if isOpen then ((x.zip y).takeWhile fun (s, t) => isThereOnce s t).length else 0
  let (before₁, before₂) := (tokensFrom a.parts.before, tokensFrom b.parts.before)
  let (after₁, after₂) := (tokensFrom a.parts.after.reverse, tokensFrom b.parts.after.reverse)
  let ahead := shared (once.isSome || a.unitBefore.isEmpty && b.unitBefore.isEmpty) before₁ before₂
  let behind := shared (once.isSome || a.unitAfter.isEmpty && b.unitAfter.isEmpty) after₁ after₂
  let own (n : Taken) (before after : List (List Part)) : List Part :=
    (if once.isSome then [] else n.unitBefore) ++ (before.drop ahead).flatten ++ n.parts.inner ++ (after.drop behind).flatten.reverse ++ if once.isSome then [] else n.unitAfter
  let (first, last) := (own a before₁ after₁, own b before₂ after₂)
  let (unitBefore, unitAfter) := once.getD ([], [])
  let text (s : String) : List Part := if s == "" then [] else [{ type := "literal", text := s }]
  { before := text pattern.1 ++ unitBefore ++ (before₁.take ahead).flatten, first, sign := spaced pattern.2.1 isDigit (textOf first) (textOf last), last
    after := (after₂.take behind).flatten.reverse ++ unitAfter ++ text pattern.2.2 }

/-! ## Capitals by context (`#Context_Transform_Elements`) -/

/-- Where a name stands: in a sentence, at its beginning, in a list or a menu, or alone. -/
inductive Context where
  | middle
  | beginning
  | list
  | alone
deriving DecidableEq, Repr, Inhabited

/-- Does a name of a kind, such as `languages`, begin with a capital in a context? At the beginning of a sentence every one does, and in the middle none does by this rule. -/
def isTitlecased (I : Locales) (name usage : String) (context : Context) : Bool :=
  let of (type : String) : Bool :=
    let get (usage : String) : Option String := I.text? name ["contextTransforms", .of "contextTransformUsage" [("type", usage)], .of "contextTransform" [("type", type)]]
    -- What is said of a kind is better than what is said of all.
    (get usage <|> get "all") == some "titlecase-firstword"
  match context with
  | .middle => false
  | .beginning => true
  | .list => of "uiListOrMenu"
  | .alone => of "stand-alone"

/-- A text with its first letter in title case, as its language writes it: `i` is `İ` in Turkish. What stands before it stays. -/
def titlecaseFirst (db : Unicode.Database) (language s : String) : String :=
  let points := s.toList.map (·.toNat)
  let before := points.takeWhile fun c => !db.isCased c
  match points.drop before.length with
  | c :: rest => String.ofList ((before ++ db.mapped .title (some language) before.reverse c rest ++ rest).map Char.ofNat)
  | [] => s

/-- A name as a context asks for it. -/
def inContext (I : Locales) (name usage : String) (context : Context) (s : String) : String :=
  if isTitlecased I name usage context then titlecaseFirst Unicode.reference ((name.splitOn "_").headD "") s else s

end Intl.Numbers
