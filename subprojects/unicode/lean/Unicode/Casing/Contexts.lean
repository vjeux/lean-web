import Unicode.Database

/-!
# Contexts of case mappings

The Unicode Standard, chapter 3, §3.13.1: when a case mapping of `SpecialCasing.txt` holds that asks for characters before or
after its own. The five contexts are those of table 3-17. Its expressions take as many characters as they can and give none
back, so each context here leaves out what it may leave out and then looks at one character.

The definitions say in this project's words what the ones with these numbers ask for.
-/

namespace Unicode.Database

variable (db : Database)

/-! ## What contexts are made of

D135, a cased character, and D136, a case-ignorable one, are the properties `isCased` and `isCaseIgnorable`;
`derived_properties_follow_from_the_others` says that they are what these definitions make of other properties. -/

/-- What is left after a case-ignorable sequence (D137) at the beginning of a text, as long as there is one. [Unicode Standard: 3.13.1/prose-9] -/
def afterIgnorable (text : List Nat) : List Nat := text.dropWhile db.isCaseIgnorable

/-- Whether a character can be between two others that belong together: it is no starter, and no mark that stands above. -/
def isBetween (c : Nat) : Bool := match db.canonicalCombiningClass c with
  | 0 | 230 => false
  | _ => true

/-- What is left after such characters at the beginning of a text. -/
def afterBetween (text : List Nat) : List Nat := text.dropWhile db.isBetween

/-- Whether a text begins with a character of a kind. -/
def beginsWith (text : List Nat) (p : Nat → Bool) : Bool := match text with
  | [] => false
  | c :: _ => p c

/-! ## The contexts (D138, table 3-17)

`before` has the characters before the one that is mapped, the last one of them first, and `after` those after it. -/

/-- `Final_Sigma`: a cased character is before it and none is after it, whatever case-ignorable ones are between them. [Unicode Standard: 3.13.1/table-1, prose-13/1 to 4] -/
def isFinalSigma (before after : List Nat) : Bool :=
  beginsWith (db.afterIgnorable before) db.isCased && !beginsWith (db.afterIgnorable after) db.isCased

/-- `After_Soft_Dotted`: a character with a dot that a mark above takes away is before it. [Unicode Standard: 3.13.1/table-1] -/
def isAfterSoftDotted (before : List Nat) : Bool := beginsWith (db.afterBetween before) db.isSoftDotted

/-- `More_Above`: a mark above is after it. [Unicode Standard: 3.13.1/table-1] -/
def isMoreAbove (after : List Nat) : Bool :=
  beginsWith (db.afterBetween after) fun c => Nat.beq (db.canonicalCombiningClass c) 230

/-- `Before_Dot`: U+0307 COMBINING DOT ABOVE is after it. [Unicode Standard: 3.13.1/table-1] -/
def isBeforeDot (after : List Nat) : Bool := beginsWith (db.afterBetween after) (Nat.beq 0x307)

/-- `After_I`: a capital I is before it. [Unicode Standard: 3.13.1/table-1] -/
def isAfterI (before : List Nat) : Bool := beginsWith (db.afterBetween before) (Nat.beq 0x49)

/-- Whether a character is in a context, by what is before it and after it. `SpecialCasing.txt` writes `Not_` for the opposite
of one. [Unicode Standard: 3.13.1/prose-10] -/
def isInContext (context : CaseContext) (before after : List Nat) : Bool := match context with
  | .finalSigma => db.isFinalSigma before after
  | .afterSoftDotted => db.isAfterSoftDotted before
  | .moreAbove => db.isMoreAbove after
  | .notBeforeDot => !db.isBeforeDot after
  | .afterI => db.isAfterI before

end Unicode.Database
