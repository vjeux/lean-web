import Unicode.Segmentation.Rule

/-!
# What rules for breaks say of a text (UAX #14 §6)

`Rules.decisions` has for every place of a text, from its start to its end, which rule decides there and what it says. A text is given by what the rules ask of each character, so that one can have another class in one place
than in another: by a dictionary, by markup, or by a tailoring.
-/

namespace Unicode.Segmentation

/-- What the rules ask of a character. [UAX #14: 2/prose-8, prose-9/1, 2] -/
structure Traits where
  point : Nat
  /-- The class that LB1 gives it, which is none of those that this rule resolves. -/
  lineBreak : LineBreak
  eastAsianWidth : EastAsianWidth
  generalCategory : GeneralCategory
  isPictographic : Bool
deriving Repr, DecidableEq

/-- Whether a character is one of some. `$EastAsian` is `(.or (.eastAsianWidth .F) (.or (.eastAsianWidth .W) (.eastAsianWidth .H)))`. [UAX #14: 6/requirement-1/1 to 3] -/
def Chars.has (c : Traits) : Chars → Bool
  | any => true
  | lineBreak value => c.lineBreak == value
  | eastAsianWidth value => c.eastAsianWidth == value
  | generalCategory value => c.generalCategory == value
  | pictographic => c.isPictographic
  | point p => Nat.beq c.point p
  | not s => !s.has c
  | and a b => a.has c && b.has c
  | or a b => a.has c || b.has c

/-! ## Whether a rule matches at a place -/

section
variable {α : Type} (see : α → Option Traits)

/-- The next character that the rules see, and what comes behind it. `see` gives nothing for one that they don't see any more. -/
def next? : (text : List α) → Option (Traits × List α)
  | [] => none
  | c :: text => match see c with
    | some own => some (own, text)
    | none => next? text

/-- Whether some number of `s` can be read so that the rest is right. -/
def afterMany (s : Chars) (isRight : List α → Bool) : (text : List α) → Bool
  | [] => isRight []
  | c :: text => match see c with
    | none => afterMany s isRight text
    | some own => isRight (c :: text) || (s.has own && afterMany s isRight text)

/-- Whether an even number of `s` can be read so that the rest is right. `isOdd` says that one of a pair has been read. -/
def afterPairs (s : Chars) (isRight : List α → Bool) : (isOdd : Bool) → (text : List α) → Bool
  | isOdd, [] => !isOdd && isRight []
  | isOdd, c :: text => match see c with
    | none => afterPairs s isRight isOdd text
    | some own => (!isOdd && isRight (c :: text)) || (s.has own && afterPairs s isRight (!isOdd) text)

/-- Whether a text begins with what the parts say, one behind the other. At the start and the end of a text no character is left. [UAX #14: 6.1/prose-5/1, 3] -/
def begins : (parts : List Part) → (text : List α) → Bool
  | [], _ => true
  | part :: parts, text => match part with
    | .one s => match next? see text with
      | some (own, text) => s.has own && begins parts text
      | none => false
    | .atEnd => match next? see text with
      | some _ => false
      | none => begins parts []
    | .oneOrEnd s => match next? see text with
      | some (own, text) => s.has own && begins parts text
      | none => begins parts []
    | .many s => afterMany see s (begins parts) text
    | .pairs s => afterPairs see s (begins parts) false text

/-- Whether a rule matches at a place. `before` has what stands in front of it, from there on: the last character first. -/
def Rule.holds (rule : Rule) (before after : List α) : Bool := begins see rule.left before && begins see rule.right after

end

/-! ## What the rules say of a text -/

/-- A character as the rules see it: `own` is for those in front of `ignore`, `second` for the others that nobody may change, and `others` for the rest. There is none for those that don't see it. -/
structure Seen where
  own : Traits
  second : Option Traits
  others : Option Traits
deriving Repr, DecidableEq

/-- The rule that decides at a place, and what it says. -/
structure Decision where
  rule : String
  says : Break
deriving Repr, DecidableEq, Inhabited

namespace Rules

variable (rules : Rules)

/-- What the rules behind `ignore` see of a character; `last` is the one before it, if there is one. They see no character of `what` whose neighbor in front is an X, or itself one that they don't see: one that
isn't in `except`, either way. `letter` is what one is taken for that is left. [UAX #14: heading-41/prose-1/1, 2; 6.1/prose-33/1, 2, prose-34, prose-35, prose-36/1, 3, prose-37, prose-38; explains: 6.1/prose-36/2] -/
def later (letter : Traits) (last : Option Traits) (own : Traits) : Option Traits := match rules.ignore.what.has own, last with
  | false, _ => some own
  | true, none => some letter
  | true, some last => if rules.ignore.except.has last then some letter else none

/-- A text as the rules see it. A character that `isInside` names goes with the one in front of it, and the rules that somebody may change don't see it. `done` has what was read of the text, the last character first. -/
def seenAfter (letter : Traits) : (done : List Seen) → (last : Option Traits) → (text : List (Traits × Bool)) → List Seen
  | done, _, [] => done.reverse
  | done, last, (own, isInside) :: text =>
    let later := rules.later letter last own
    seenAfter letter (⟨own, later, if isInside then none else later⟩ :: done) (some own) text

/-- What the rules say of a place: they are asked in their order, and the first one that matches decides. A character that the rules behind `ignore` don't see is not parted from the one in front of it, and so is one that only the
last of them don't see. Lists that say the same of every text do for one another (`Rules.decisions_congr`). [UAX #14: 6/requirement-2/1 to 4; 6.1/prose-33/1; 8.2/prose-5/3] -/
def decision (before after : List Seen) : Option Decision :=
  let of (rule : Rule) : Decision := ⟨rule.name, rule.says⟩
  match rules.first.find? (·.holds (some ∘ Seen.own) before after), after with
  | some rule, _ => some (of rule)
  | none, ⟨_, none, _⟩ :: _ => some ⟨rules.ignore.name, .no⟩
  | none, _ => match rules.second.find? (·.holds Seen.second before after), after with
    | some rule, _ => some (of rule)
    | none, ⟨_, some _, none⟩ :: _ => some ⟨"cluster", .no⟩
    | none, _ => (rules.others.find? (·.holds Seen.others before after)).map of

/-- The decisions for the places of a text from one on: in front of each character of `after`, and at the end. `done` has those before, the last one first. -/
def decisionsFrom : (done : List (Option Decision)) → (before after : List Seen) → List (Option Decision)
  | done, before, [] => (rules.decision before [] :: done).reverse
  | done, before, c :: after => decisionsFrom (rules.decision before (c :: after) :: done) (c :: before) after

/-- What the rules say of every place of a text: of `n` characters `n + 1`, that of the start first. `letter` is the character that one is taken for that stands alone. [UAX #14: 6.1/prose-5/1, 2, 3] -/
def decisions (letter : Traits) (text : List (Traits × Bool)) : List (Option Decision) := rules.decisionsFrom [] [] (rules.seenAfter letter [] none text)

end Rules

end Unicode.Segmentation
