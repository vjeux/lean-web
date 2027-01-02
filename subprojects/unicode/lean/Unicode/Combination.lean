import Unicode.Normalization.Forms

/-!
# Characters that combine, and variation sequences (chapter 3, §3.6; §3.12.1 for Korean syllables)

The kinds of characters that the standard defines by General_Category and other properties, and the sequences that they make in a
text. Two of the principles for combining marks are normative, P1 (`baseOf?`) and P5 (`areEquivalent_exchange`). The others, P2 to
P4 and P6 to P9, are advice about drawing marks, and D106 is a term for that. Grapheme clusters (D60, D61, D61b) are in the
segmentation of texts.

The definitions here say in this project's words what the ones with these numbers ask for.
-/

namespace Unicode.Database

variable (db : Database)

/-! ## Kinds of characters (§3.6.1) -/

/-- D50, a graphic character, by its General_Category: letters, marks, numbers, punctuation, symbols and spaces, but no separators
of lines and paragraphs. An implementation may decide it for private use (`isPrivateGraphic`), and by D51 they are graphic unless
it says otherwise. [Unicode Standard: 3.6.1/prose-1, prose-2, prose-3] -/
def isGraphic (c : Nat) (isPrivateGraphic : Bool := true) : Bool := match db.generalCategory c with
  | .Lu | .Ll | .Lt | .Lm | .Lo | .Mn | .Mc | .Me | .Nd | .Nl | .No | .Pc | .Pd | .Ps | .Pe | .Pi | .Pf | .Po | .Sm | .Sc | .Sk | .So
  | .Zs => true
  | .Co => isPrivateGraphic
  | _ => false

/-- The seven classes of code points that the standard has, D10a (§3.4/prose-10). [Unicode Standard: 3.4/prose-10] -/
inductive CodePointType where
  | graphic
  | format
  | control
  | privateUse
  | surrogate
  /-- D14: U+FDD0 to U+FDEF, and the last two code points of each plane. -/
  | noncharacter
  /-- D15: not assigned. -/
  | reserved
deriving Repr, DecidableEq, Inhabited

/-- The class of a code point. The separators of lines and paragraphs are format characters here, for §3.6.1/prose-2 takes them out of the graphic ones. [Unicode Standard: 3.4/prose-10] -/
def codePointType (c : Nat) : CodePointType := match db.generalCategory c with
  | .Cf | .Zl | .Zp => .format
  | .Cc => .control
  | .Co => .privateUse
  | .Cs => .surrogate
  | .Cn => if db.isNoncharacterCodePoint c then .noncharacter else .reserved
  | _ => .graphic

/-- D52, a combining character: any kind of mark. [Unicode Standard: 3.6.1/prose-12, prose-13, prose-15] -/
def isCombining (c : Nat) : Bool := match db.generalCategory c with
  | .Mn | .Mc | .Me => true
  | _ => false

/-- D51, a base character: graphic, and no mark. [Unicode Standard: 3.6.1/prose-5, requirement-1/1, 2] -/
def isBase (c : Nat) (isPrivateGraphic : Bool := true) : Bool := db.isGraphic c isPrivateGraphic && !db.isCombining c

/-- D54, an enclosing mark: `Me`. [Unicode Standard: 3.6.1/prose-21] -/
def isEnclosing (c : Nat) : Bool := db.generalCategory c = .Me

/-- D53, a nonspacing mark: `Mn`, and the enclosing ones too. [Unicode Standard: 3.6.1/prose-19] -/
def isNonspacing (c : Nat) : Bool := db.generalCategory c = .Mn || db.isEnclosing c

/-- D55, a spacing mark: every other mark. [Unicode Standard: 3.6.1/prose-23] -/
def isSpacing (c : Nat) : Bool := db.isCombining c && !db.isNonspacing c

/-! ## Jamo and Korean syllable blocks (§3.12.1) -/

/-- D122, a leading consonant, L. [Unicode Standard: 3.12.1/prose-2/1; explains: 3.12.1/prose-2/2] -/
def isLeadingJamo (c : Nat) : Bool := db.hangulSyllableType c = .Leading_Jamo

/-- D125, a vowel, V. [Unicode Standard: 3.12.1/prose-8/1; explains: 3.12.1/prose-8/2] -/
def isVowelJamo (c : Nat) : Bool := db.hangulSyllableType c = .Vowel_Jamo

/-- D128, a trailing consonant, T. [Unicode Standard: 3.12.1/prose-14/1; explains: 3.12.1/prose-14/2] -/
def isTrailingJamo (c : Nat) : Bool := db.hangulSyllableType c = .Trailing_Jamo

/-- D132, a precomposed Hangul syllable, of either kind (D130, D131). [Unicode Standard: 3.12.1/prose-1, prose-18/1, prose-20/1, prose-22; explains: 3.12.1/prose-18/2, prose-20/2] -/
def isSyllable (c : Nat) : Bool := db.hangulSyllableType c = .LV_Syllable || db.hangulSyllableType c = .LVT_Syllable

/-- D124, U+115F HANGUL CHOSEONG FILLER, for a block without a leading consonant. A choseong is as many L as stand together
(D123). [Unicode Standard: 3.12.1/prose-6/1; explains: 3.12.1/prose-6/2] -/
def choseongFiller : Nat := 0x115F

/-- D127, U+1160 HANGUL JUNGSEONG FILLER, for a block without a vowel. A jungseong is as many V as stand together (D126). [Unicode Standard: 3.12.1/prose-12/1; explains: 3.12.1/prose-12/2] -/
def jungseongFiller : Nat := 0x1160

/-- How far a sequence of jamo and syllables is in a standard Korean syllable block. -/
inductive SyllablePart where
  /-- Nothing of it is there. -/
  | nothing
  /-- Its choseong (D123). -/
  | choseong
  /-- Its jungseong (D126) as well: what is there is a block. -/
  | jungseong
  /-- Its jongseong (D129) as well. -/
  | jongseong
deriving Repr, DecidableEq

/-- What a character adds to a block, if it goes on: a syllable is what it is decomposed to, L and V, or L, V and T. -/
def SyllablePart.next (part : SyllablePart) (type : HangulSyllableType) : Option SyllablePart := match part, type with
  | .nothing, .Leading_Jamo | .choseong, .Leading_Jamo => some .choseong
  | .choseong, .Vowel_Jamo | .jungseong, .Vowel_Jamo | .nothing, .LV_Syllable | .choseong, .LV_Syllable => some .jungseong
  | .jungseong, .Trailing_Jamo | .jongseong, .Trailing_Jamo | .nothing, .LVT_Syllable | .choseong, .LVT_Syllable => some .jongseong
  | _, _ => none

/-- Whether what is there is a whole block. -/
def SyllablePart.isBlock : SyllablePart → Bool
  | .jungseong | .jongseong => true
  | _ => false

/-- How many characters of a text the longest block at its beginning has, when `length` are read and `found` of them were the last
one. [Unicode Standard: 3.12.1/prose-4, prose-10, prose-16] -/
def syllableAfter (part : SyllablePart) (length found : Nat) : (text : List Nat) → Nat
  | [] => found
  | c :: rest => match part.next (db.hangulSyllableType c) with
    | none => found
    | some part => syllableAfter part (length + 1) (if part.isBlock then length + 1 else found) rest

/-- D134, a standard Korean syllable block: a choseong, a jungseong and maybe a jongseong, in jamo or in what is canonically
equivalent to them. This is how many characters the longest one at the beginning has, or 0. -/
def syllableAtStart (text : List Nat) : Nat := db.syllableAfter .nothing 0 0 text

/-- D134, whether a text is a standard Korean syllable block, all of it. [UAX #29: 8.1/prose-3, prose-4, prose-5/1, 2, prose-7; Unicode Standard: 3.12.1/prose-24] -/
def isSyllableBlock (text : List Nat) : Bool := !text.isEmpty && db.syllableAtStart text = text.length

/-! ## Sequences that combine -/

/-- What a combining character sequence goes on with: a mark, or one of the joiners U+200D and U+200C (D56). [Unicode Standard: 3.6.1/prose-27/1, 2] -/
def isCombiningPart (c : Nat) : Bool := db.isCombining c || c = 0x200D || c = 0x200C

/-- How many characters the base at the beginning of a text has: 1 for a base character, and where bases are extended ones (D51a)
those of a syllable block. [Unicode Standard: 3.6.1/prose-9] -/
def baseAtStart (isExtended : Bool) (text : List Nat) : Nat := match text with
  | [] => 0
  | c :: _ => max (if db.isBase c then 1 else 0) (if isExtended then db.syllableAtStart text else 0)

/-- A combining character sequence in a text: where it begins, how many characters its base has, and how many follow that. -/
structure CombiningSequence where
  start : Nat
  base : Nat
  marks : Nat
deriving Repr, DecidableEq

/-- D57, a defective sequence, which has no base. [Unicode Standard: 3.6.1/prose-30] -/
def CombiningSequence.isDefective (s : CombiningSequence) : Bool := s.base = 0

/-- The sequences of a text from `start` on. Each is as long as it can be, and the next one begins after it, or after a base
without marks. `fuel` is as many steps as there are characters. -/
def combiningSequencesFrom (isExtended : Bool) : (fuel start : Nat) → (text : List Nat) → List CombiningSequence
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, start, text =>
    let base := db.baseAtStart isExtended text
    let marks := ((text.drop base).takeWhile db.isCombiningPart).length
    let length := max 1 (base + marks)
    let rest := combiningSequencesFrom isExtended fuel (start + length) (text.drop length)
    if marks = 0 then rest else ⟨start, base, marks⟩ :: rest

/-- D56, the combining character sequences of a text: at least one mark or joiner (`isCombiningPart`), with the base before it, if
there is one, and as many of them as follow. D56a, the extended ones, begin with an extended base. [Unicode Standard: 3.6.1/prose-25, prose-28] -/
def combiningSequences (text : List Nat) (isExtended : Bool := false) : List CombiningSequence :=
  db.combiningSequencesFrom isExtended text.length 0 text

/-- D61a, dependence: the place of the base that the mark at a place depends on, the one of its sequence. A mark of a defective
sequence has none. By P1 a base is before its marks. [Unicode Standard: 3.6.1/prose-17/1, 2; 3.6.4/prose-3, prose-4, requirement-2/1, prose-12; explains: 3.6.4/requirement-2/2] -/
def baseOf? (text : List Nat) (place : Nat) : Option Nat :=
  match text[place]?.any db.isCombining, (db.combiningSequences text).find? fun s => s.start ≤ place && place < s.start + s.base + s.marks with
  | true, some s => if s.isDefective then none else some s.start
  | _, _ => none

/-! ## Variation sequences (§3.6.2 of 18.0.0)

These definitions, D57a to D57h, are new in 18.0.0. The text of 17.0.0 has one sentence instead, for a graphic character and a
selector, and leaves everything else that it asks of them to another chapter. -/

/-- D57b, a variation base: a graphic character, but no selector, that NFD and NFC neither move, take apart nor compose with what
is before it: a starter, with Yes for NFD_Quick_Check and for NFC_Quick_Check. [Unicode Standard: 3.6.2/prose-4, prose-5, prose-6, prose-7, prose-8] -/
def isVariationBase (c : Nat) (isPrivateGraphic : Bool := true) : Bool :=
  db.isGraphic c isPrivateGraphic && !db.isVariationSelector c && db.isStarter c && db.nfdQuickCheck c = .Yes &&
    db.nfcQuickCheck c = .Yes

/-- D57c, a variation sequence: such a base and a selector (D57a). [Unicode Standard: 3.6.2/prose-1, prose-12] -/
def isVariationSequence (c selector : Nat) : Bool := db.isVariationBase c && db.isVariationSelector selector

/-- D57d, an assigned one: the lists of the standard have it, with what it does to the glyph. Nothing may be made of the others,
so this has nothing for them. The standardized ones (D57e) and those of emoji (D57f) are here; the ideographic ones (D57g) are
registered elsewhere, and fonts have them (spec 061 FR18). [Unicode Standard: 3.6.2/prose-15/2, prose-16, prose-17, requirement-3, requirement-7/2; explains: 3.6.2/prose-15/1, requirement-7/1, 3] -/
def assignedVariation? (c selector : Nat) : Option Variation :=
  if db.isVariationSequence c selector then db.variation? c selector else none

/-- D57h, the places of misplaced variation selectors, those without a variation base right before them. `last` is whether the
character before is one. -/
def misplacedSelectorsAfter (last : Bool) : (place : Nat) → (text : List Nat) → List Nat
  | _, [] => []
  | place, c :: rest =>
    let after := misplacedSelectorsAfter (db.isVariationBase c) (place + 1) rest
    if db.isVariationSelector c && !last then place :: after else after

/-- D57h, the places in a text at which a variation selector stands without a variation base right before it. [Unicode Standard: 3.6.2/prose-31, requirement-4] -/
def misplacedSelectors (text : List Nat) : List Nat := db.misplacedSelectorsAfter false 0 text

/-! ## Grapheme bases (§3.6.3) -/

/-- D58, a grapheme base: a character by its property, or a syllable block. [Unicode Standard: 3.6.3/prose-1] -/
def isGraphemeBaseSequence (text : List Nat) : Bool := match text with
  | [c] => db.isGraphemeBase c || db.isSyllableBlock text
  | _ => db.isSyllableBlock text

/-- D59, a grapheme extender, by its property. [Unicode Standard: 3.6.3/prose-4] -/
abbrev isGraphemeExtender (c : Nat) : Bool := db.isGraphemeExtend c

end Unicode.Database
