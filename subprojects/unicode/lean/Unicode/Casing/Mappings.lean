import Unicode.Casing.Contexts
import Unicode.Normalization.Forms

/-!
# The case of texts

The Unicode Standard, chapter 3, §3.13.2 to §3.13.5: upper, lower and title case, case folding, what case a text has, and when
two texts are the same but for their case. Both versions that are here have the same definitions; what differs is the data.
The definitions say in this project's words what the ones with these numbers ask for.

A mapping can depend on a language (`"lt"`, `"tr"` and `"az"` have own ones in `SpecialCasing.txt`), and then somebody has to
say which one it is: without one, texts have the standard's default mappings, which know no language.
-/

namespace Unicode

/-- The three cases that a text can be mapped to. -/
inductive LetterCase where
  | upper
  | lower
  | title
deriving Repr, DecidableEq, Inhabited

/-- What a special mapping has for a case. -/
def SpecialCase.mapping (s : SpecialCase) : LetterCase → List Nat
  | .upper => s.upper
  | .lower => s.lower
  | .title => s.title

namespace Database

variable (db : Database)

/-! ## Case conversion (§3.13.2) -/

/-- The full mapping of a character that no context and no language changes: Uppercase_Mapping, Lowercase_Mapping or
Titlecase_Mapping (§3.13.1). [Unicode Standard: 3.13.1/prose-1/1 to 3; explains: 3.13.1/prose-1/4] -/
def fullMapping (to : LetterCase) (c : Nat) : List Nat := match to with
  | .upper => db.uppercaseMapping c
  | .lower => db.lowercaseMapping c
  | .title => db.titlecaseMapping c

/-- The mapping with a condition that takes the place of the usual one, if all of its conditions hold. -/
def specialCase? (language : Option String) (before : List Nat) (c : Nat) (after : List Nat) : Option SpecialCase :=
  db.specialCases.find? fun s =>
    Nat.beq s.point c && (match s.language with | none => true | own => decide (own = language)) &&
      match s.context with | none => true | some context => db.isInContext context before after

/-- What a character is mapped to where it stands. `before` has the characters before it, the last one first. -/
def mapped (to : LetterCase) (language : Option String) (before : List Nat) (c : Nat) (after : List Nat) : List Nat :=
  match db.specialCase? language before c after with
  | some s => s.mapping to
  | none => db.fullMapping to c

/-- The mapping of each character of a text. The contexts are those of the text itself, and not of what comes of it. -/
def convertAfter (to : LetterCase) (language : Option String) : (before text : List Nat) → List Nat
  | _, [] => []
  | before, c :: rest => db.mapped to language before c rest ++ convertAfter to language (c :: before) rest

/-- R1, `toUppercase`. [Unicode Standard: 3.2.9/requirement-3/1, 2; 3.2.10/requirement-1; 3.13.2/prose-3] -/
def toUppercase (text : List Nat) (language : Option String := none) : List Nat :=
  db.convertAfter .upper language [] text

/-- R2, `toLowercase`. [Unicode Standard: 3.2.10/requirement-1; 3.13.2/prose-4] -/
def toLowercase (text : List Nat) (language : Option String := none) : List Nat :=
  db.convertAfter .lower language [] text

/-- R3 for a text after what is before it: the first cased character of a word has title case, those after it lower case, and
those before it stay. `starts` says of each character whether a word begins with it, and `isFound` whether the word so far has
a cased one. The text is walked over once, so the work grows with its length and not with how many words it has. -/
def titlecaseAfter (language : Option String) : (isFound : Bool) → (before : List Nat) → (starts : List Bool) → (text : List Nat) →
    List Nat
  | _, _, _, [] => []
  | isFound, before, starts, c :: rest =>
    let isFound := isFound && !(starts.head?.getD false)
    let own := match isFound, db.isCased c with
      | true, _ => db.mapped .lower language before c rest
      | false, true => db.mapped .title language before c rest
      | false, false => [c]
    own ++ titlecaseAfter language (isFound || db.isCased c) (c :: before) starts.tail rest

/-- Of each character of a word whether the word begins with it. -/
def startsOf : (word : List Nat) → List Bool
  | [] => []
  | _ :: rest => true :: rest.map fun _ => false

/-- R3, `toTitlecase`, of a text that is divided into words already. The standard divides it as UAX #29 does. [Unicode Standard: 3.2.10/requirement-1] -/
def titlecaseWords (words : List (List Nat)) (language : Option String := none) : List Nat :=
  db.titlecaseAfter language false [] (words.flatMap startsOf) words.flatten

/-- Simple case conversion, for which each character has one character: the variant of R1 and R2 that keeps the length of a
text. [UAX #44: 5.6/prose-6/1, 2; Unicode Standard: 3.13.2/requirement-1/2; explains: 3.13.2/requirement-1/1] -/
def simpleMapping (to : LetterCase) (c : Nat) : Nat :=
  ((match to with
    | .upper => db.simpleUppercaseMapping c
    | .lower => db.simpleLowercaseMapping c
    | .title => db.simpleTitlecaseMapping c).head?).getD c

/-! ## Case folding (§3.13.3) -/

/-- What a character is folded to: by the languages of Turkey and Azerbaijan, where I and İ are the capitals of two letters,
or by all others. [Unicode Standard: 3.13.3/requirement-2/1 to 3, 5] -/
def folding (isTurkic : Bool) (c : Nat) : List Nat := match isTurkic, db.turkicFoldings.lookup c with
  | true, some text => text
  | _, _ => db.caseFolding c

/-- R4, `toCasefold`. [Unicode Standard: 3.2.9/requirement-3/1, 2; 3.2.10/requirement-1; 3.13.3/prose-3, prose-4] -/
def toCasefold (text : List Nat) (isTurkic : Bool := false) : List Nat := text.flatMap (db.folding isTurkic)

/-- Simple case folding, which keeps the length of a text. [Unicode Standard: 3.13.3/prose-5/1, 2, prose-6; explains: 3.13.3/prose-5/3] -/
def simpleFolding (c : Nat) : Nat := ((db.simpleCaseFolding c).head?).getD c

/-- R5, `toNFKC_Casefold`, for identifiers. [UAX #31: 5.1.3/prose-13/1; explains: 5.1.3/prose-13/2; Unicode Standard: 3.13.3/prose-7/2 to 4, prose-8, prose-9; 3.13.5/requirement-5/3; explains: 3.13.3/prose-7/1, 5; 3.13.5/requirement-5/1, 2] -/
def toNFKCCasefold (text : List Nat) : List Nat := db.normalize .nfc (text.flatMap db.nfkcCasefold)

/-! ## What case a text has (§3.13.4) -/

/-- D139, `isLowercase(X)`: NFD of the text is in lower case already. A character without case changes nothing here. [Unicode Standard: 3.2.10/requirement-1; 3.13.4/prose-3/2, prose-4; explains: 3.13.4/prose-3/1, 3] -/
def isLowercaseText (text : List Nat) : Bool := let y := db.normalize .nfd text; db.toLowercase y == y

/-- D140, `isUppercase(X)`. [Unicode Standard: 3.13.4/prose-7] -/
def isUppercaseText (text : List Nat) : Bool := let y := db.normalize .nfd text; db.toUppercase y == y

/-- D141, `isTitlecase(X)`. `words` divides a text into words. [Unicode Standard: 3.13.4/prose-10] -/
def isTitlecaseText (words : List Nat → List (List Nat)) (text : List Nat) : Bool :=
  let y := db.normalize .nfd text; db.titlecaseWords (words y) == y

/-- D142, `isCasefolded(X)`. [Unicode Standard: 3.13.4/prose-13] -/
def isCasefoldedText (text : List Nat) : Bool := let y := db.normalize .nfd text; db.toCasefold y == y

/-- D143, `isCased(X)`: one of the three cases would change the text. [Unicode Standard: 3.13.4/prose-20] -/
def isCasedText (words : List Nat → List (List Nat)) (text : List Nat) : Bool :=
  !db.isLowercaseText text || !db.isUppercaseText text || !db.isTitlecaseText words text

/-! ## Caseless matching (§3.13.5) -/

/-- The ways to match two texts without regard to case. -/
inductive _root_.Unicode.CaselessMatching where
  /-- D144: by case folding alone. -/
  | default
  /-- D145: canonically equivalent texts match too. -/
  | canonical
  /-- D146: compatibility equivalent ones too. -/
  | compatibility
  /-- D147: for identifiers, which have no default-ignorable characters. -/
  | identifier
deriving Repr, DecidableEq, Inhabited

/-- What two texts have in common when they match. [UAX #31: 5/requirement-6/5, 6; Unicode Standard: 3.13.5/prose-4, prose-5, prose-7] -/
def caselessKey (matching : CaselessMatching) (text : List Nat) (isTurkic : Bool := false) : List Nat := match matching with
  | .default => db.toCasefold text isTurkic
  | .canonical => db.normalize .nfd (db.toCasefold (db.normalize .nfd text) isTurkic)
  | .compatibility =>
    let once := db.normalize .nfkd (db.toCasefold (db.normalize .nfd text) isTurkic)
    db.normalize .nfkd (db.toCasefold once isTurkic)
  | .identifier => db.toNFKCCasefold (db.normalize .nfd text)

/-- Whether two texts match without regard to case. [Unicode Standard: 3.2.10/requirement-1; 3.13.5/prose-3] -/
def isCaselessMatch (matching : CaselessMatching) (a b : List Nat) (isTurkic : Bool := false) : Bool :=
  db.caselessKey matching a isTurkic == db.caselessKey matching b isTurkic

end Database

end Unicode
