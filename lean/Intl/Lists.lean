import Intl.Locales
import Unicode.Gen.Editions

/-!
# Lists

How a locale writes a list, such as "a, b and c" (UTS #35 Part 2, `#ListPatterns`): the patterns for its beginning, its middle and its end, and how they are put together from the back or from the
front.
-/

namespace Intl.Lists

open Data (Path)

/-- The patterns of a list. -/
structure Patterns where
  two : String
  /-- The pattern for exactly three elements, where the data has one. -/
  three : Option String := none
  start : String
  middle : String
  last : String
deriving DecidableEq, Repr, Inhabited

/-- The names of the patterns in the data: the kind of a list and how short it is (`standard-short`, `or`, `unit-narrow`). `standard` has no name of its own. -/
def patternsOf? (I : Locales) (name type : String) : Option Patterns := do
  let key := if type == "standard" then [] else [("type", type)]
  let part (which : String) : Option String := I.text? name ["listPatterns", .of "listPattern" key, .of "listPatternPart" [("type", which)]]
  some { two := ← part "2", three := part "3", start := ← part "start", middle := ← part "middle", last := ← part "end" }

/-- What stands before the first place of a pattern, between the two, and behind the last one: `{0}, {1}` has `, ` between them. -/
structure Around where
  before : String
  between : String
  after : String
deriving DecidableEq, Repr, Inhabited

def Around.read (pattern : String) : Around :=
  match pattern.splitOn "{0}" with
  | [before, rest] => match rest.splitOn "{1}" with
    | [between, after] => { before, between, after }
    | _ => { before, between := rest, after := "" }
  | _ => { before := "", between := pattern, after := "" }

def Around.join (p : Around) (a b : String) : String := p.before ++ a ++ p.between ++ b ++ p.after

/-- From the back: the last two with the last pattern, then each one in front of what is there, and the first one with the first pattern. -/
def fromBack (start middle last : Around) : String → List String → String
  | first, [] => first
  | first, [second] => start.join first second
  | first, rest => start.join first (inner rest)
where
  inner : List String → String
    | [] => ""
    | [a] => a
    | [a, b] => last.join a b
    | a :: rest => middle.join a (inner rest)

/-- From the front: the first two with the first pattern, then each one behind what is there, and the last one with the last pattern. -/
def fromFront (start middle last : Around) (first : String) (rest : List String) : String :=
  match rest with
  | [] => first
  | [second] => start.join first second
  | second :: more => inner (start.join first second) more
where
  inner (soFar : String) : List String → String
    | [] => soFar
    | [z] => last.join soFar z
    | x :: rest => inner (middle.join soFar x) rest

/-- What a pattern may have (`#ListPatterns`): the ones for the beginning and the middle end with the second place, and those for the middle and the end begin with the first one. -/
def isShaped (start middle last : Around) : Bool := start.after == "" && middle.before == "" && middle.after == "" && last.before == ""

/-- A list: with the pattern for as many elements, where there is one, or with those for the beginning, the middle and the end. -/
def format (p : Patterns) : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => (Around.read p.two).join a b
  | a :: b :: c :: rest => match p.three, rest with
    | some three, [] => filled three [a, b, c]
    | _, _ => fromBack (.read p.start) (.read p.middle) (.read p.last) a (b :: c :: rest)

/-! ## Both ways give the same -/

theorem inner_front (middle last : Around) (hm : middle.before = "" ∧ middle.after = "") (hl : last.before = "") : ∀ (soFar a : String) (rest : List String), rest ≠ [] →
    fromFront.inner middle last (soFar ++ a) rest = soFar ++ fromBack.inner middle last (a :: rest)
  | soFar, a, [], h => absurd rfl h
  | soFar, a, [z], _ => by
    simp [fromFront.inner, fromBack.inner, Around.join, hl, String.append_assoc]
  | soFar, a, x :: y :: rest, _ => by
    have hb : fromBack.inner middle last (a :: x :: y :: rest) = middle.join a (fromBack.inner middle last (x :: y :: rest)) := rfl
    have hf : fromFront.inner middle last (soFar ++ a) (x :: y :: rest) = fromFront.inner middle last (middle.join (soFar ++ a) x) (y :: rest) := rfl
    rw [hb, hf]
    have := inner_front middle last hm hl (soFar ++ a ++ middle.between) x (y :: rest) (by simp)
    simp only [Around.join, hm.1, hm.2, String.empty_append, String.append_empty] at this ⊢
    rw [this]
    simp only [String.append_assoc]

/-- spec 017 FR15: from the front a list is the same as from the back, by what patterns may have. -/
theorem fromFront_eq_fromBack {start middle last : Around} (h : isShaped start middle last = true) (first : String) (rest : List String) :
    fromFront start middle last first rest = fromBack start middle last first rest := by
  simp only [isShaped, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hs, hm⟩, hm'⟩, hl⟩ := h
  match rest with
  | [] => rfl
  | [_] => rfl
  | b :: c :: rest =>
    show fromFront.inner middle last (start.join first b) (c :: rest) = start.join first (fromBack.inner middle last (b :: c :: rest))
    have e : start.join first b = start.join first "" ++ b := by simp [Around.join, hs, String.append_assoc]
    rw [e, inner_front middle last ⟨hm, hm'⟩ hl _ _ _ (by simp)]
    simp [Around.join, hs, String.append_assoc]

/-! ## Words that change (the table of `#ListPatterns`) -/

/-- A conjunction that is another one before some texts: what it is written as between the two places of a pattern, what it becomes, and before which texts. -/
structure Change where
  language : String
  /-- Whether it is for lists with "or"; else for those with "and". -/
  isOr : Bool
  before : String
  after : String
  holds : String → Bool

/-- Does a text begin with 11, 11 thousand, 11 millions, and so on, with or without something behind it? The integer has 11 in front of its groups of three digits, and what stands behind a separator and is no
such group is a fraction: `11.23 millones` begins with 11, as `11.000` does, and `111` does not. -/
def isElevens (s : String) : Bool :=
  let separators := ['.', ' ', '\u00A0', '\u202F']
  let number := s.toList.takeWhile fun c => c.isDigit || separators.contains c
  match number.splitBy fun a b => a.isDigit == b.isDigit with
  | first :: more =>
    let whole := first ++ ((more.filter fun part => part.head?.any (·.isDigit)).takeWhile fun part => part.length == 3).flatten
    whole.take 2 == ['1', '1'] && whole.length % 3 == 2
  | [] => false

/-- The same as ICU has it: 11 alone, or with a space behind it. -/
def isEleven (s : String) : Bool := s == "11" || s.startsWith "11 "

/-- Is a character a letter of the Hebrew script? A ligature such as `ײ` is one, and a mark or a sign of punctuation is none. -/
def isHebrew (c : Char) : Bool :=
  Unicode.reference.script c.toNat == .Hebrew && [.Lu, .Ll, .Lt, .Lm, .Lo].contains (Unicode.reference.generalCategory c.toNat)

/-- The changes of Spanish and Hebrew. For ICU all of the Hebrew script is a letter of it. An empty text begins with nothing, so it changes no word. -/
def changes (asIcu : Bool) : List Change := [
  { language := "es", isOr := false, before := " y {1}", after := " e {1}"
    holds := fun s => let s := s.toLower; s.startsWith "i" || (s.startsWith "hi" && !s.startsWith "hia" && !s.startsWith "hie") },
  { language := "es", isOr := true, before := " o {1}", after := " u {1}"
    holds := fun s => let l := s.toLower; l.startsWith "o" || l.startsWith "ho" || s.startsWith "8" || if asIcu then isEleven s else isElevens s },
  { language := "he", isOr := false, before := "ו{1}", after := "ו-{1}"
    holds := fun s => s.toList.head?.any fun c => !(if asIcu then Unicode.reference.script c.toNat == .Hebrew else isHebrew c) }]

/-- The change that lists of a type can have in a locale. -/
def changeOf? (asIcu : Bool) (name type : String) : Option Change :=
  (changes asIcu).find? fun c => c.language == (name.splitOn "_").headD "" && c.isOr == type.startsWith "or"

/-- The patterns with the word as it is before the texts that change it. -/
def Change.apply (c : Change) (p : Patterns) : Patterns :=
  { p with two := replaceAll p.two c.before c.after, last := replaceAll p.last c.before c.after }

/-- The patterns of a locale for a list whose last element is known: with the word that stands before this one. -/
def Patterns.before (p : Patterns) (asIcu : Bool) (name type last : String) : Patterns :=
  match changeOf? asIcu name type with
  | some c => if c.holds last then c.apply p else p
  | none => p

end Intl.Lists
