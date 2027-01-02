import Unicode.Table

/-!
# What the files of the Character Database say

The types of what is not the value of a property: the conditions of case mappings, the statuses of domain names, collation
elements, and the sequences of emoji. The values of the properties are generated (`Unicode.Gen.Values`), and how they are found by
their names is here. -/

namespace Unicode

/-! ## Names -/

/-- A type whose values have names (UAX #44 §5.8.2). -/
class Named (α : Type) where
  /-- Each value with its names: the short one, the long one and the others. -/
  all : List (α × List String)

/-- What of a name counts in loose matching (UAX44-LM3): all of it but white space, `_`, `-` and a first `is`, in small letters.
The name of a value that is only `IS` keeps it. [UAX #44: 5.8/prose-3/2; 5.9.3/prose-2/1, 2, prose-6/1, 4; explains: 5.8/prose-3/3 to 5; 5.9.3/prose-6/2, 3, 5; UTS #18: 1.2.4/requirement-1/3; 1.2.4/requirement-7/1 to 3; 1.2.5/requirement-1/1, 2] -/
def looseName (name : String) : List Char :=
  let own := (name.toList.filter fun c => !c.isWhitespace && c != '_' && c != '-').map Char.toLower
  match own with
  | 'i' :: 's' :: c :: rest => c :: rest
  | _ => own

/-- The names of a value. [UAX #24: 4.3/requirement-1/1; explains: 4.3/requirement-1/3, 4; UAX #44: 5.8/table-1; 5.9/requirement-1/1; Unicode Standard: 3.5.2/prose-3/1; 3.5.9/prose-10; explains: 3.5.2/prose-3/2] -/
def Named.names {α : Type} [Named α] [DecidableEq α] (value : α) : List String :=
  match (Named.all (α := α)).find? (·.1 = value) with
  | some (_, names) => names
  | none => []

/-- The value with a name, exactly as the files have it. -/
def Named.ofName? (α : Type) [Named α] (name : String) : Option α :=
  ((Named.all (α := α)).find? (·.2.contains name)).map (·.1)

/-- The value with a name, by loose matching. No two values of a type have names that are the same then: `cargo xtask gen`
looks. [UAX #24: 2.5/requirement-2/3; 4.3/requirement-1/2; explains: 2.5/requirement-2/2, 4; UAX #44: 5.9/requirement-1/2; 5.9.3/prose-1/1, 2, requirement-1/1; Unicode Standard: 3.4/prose-26/1 to 3; UTS #18: 1.2.2/requirement-1/3, 4; 1.2.4/requirement-1/1 to 3] -/
def Named.ofLooseName? (α : Type) [Named α] (name : String) : Option α :=
  ((Named.all (α := α)).find? (·.2.any (looseName · = looseName name))).map (·.1)

/-! ## Case (`SpecialCasing.txt`) -/

/-- A context of a case mapping (the Unicode Standard, chapter 3, table 3-17). -/
inductive CaseContext where
  | finalSigma
  | afterSoftDotted
  | moreAbove
  /-- `Not_Before_Dot` in the file. -/
  | notBeforeDot
  | afterI
deriving Repr, DecidableEq

/-- A case mapping that holds in a language, in a context, or in both, in the place of the usual one. [UAX #44: 5.6/prose-8/1; explains: 5.6/prose-8/3, 4; Unicode Standard: 3.13/prose-4/1; explains: 3.13/prose-4/2] -/
structure SpecialCase where
  point : Nat
  lower : List Nat
  title : List Nat
  upper : List Nat
  /-- By its short name, `tr`. -/
  language : Option String
  context : Option CaseContext
deriving Repr, DecidableEq

/-! ## Domain names (`IdnaMappingTable.txt`, UTS #46 §5) -/

inductive IdnaStatus where
  | valid
  | ignored
  | mapped
  | deviation
  | disallowed
deriving Repr, DecidableEq, Inhabited

/-- What the file says of valid characters that IDNA2008 has not. Nothing has to follow it (UTS #46 §5). -/
inductive Idna2008 where
  | allowed
  /-- `NV8`: IDNA2008 has it in no version of Unicode. -/
  | nv8
  /-- `XV8`: IDNA2008 has it not in this one. -/
  | xv8
deriving Repr, DecidableEq, Inhabited

/-! ## Collation (`allkeys.txt`, UTS #10 §9.1) -/

/-- `[.1C47.0020.0002]`, or `[*0209.0020.0002]` for a variable one. -/
structure CollationElement where
  isVariable : Bool
  primary : Nat
  secondary : Nat
  tertiary : Nat
deriving Repr, DecidableEq

/-- An element from its number: a bit, 16 bits, 9 and 5, the first one lowest. -/
def CollationElement.ofNumber (n : Nat) : CollationElement :=
  { isVariable := n.testBit 0, primary := n / 2 % 0x10000, secondary := n / 0x20000 % 0x200, tertiary := n / 0x4000000 % 0x20 }

/-! ## Sequences -/

/-- The properties of strings (UTS #51 §1.4), by the lists of `emoji-sequences.txt` and `emoji-zwj-sequences.txt`. -/
inductive EmojiSequence where
  | basicEmoji
  | keycap
  | modifier
  | flag
  | tag
  | zwj
deriving Repr, DecidableEq, Inhabited

/-- For which places in a word a glyph is. -/
structure Shapes where
  isolate : Bool
  initial : Bool
  medial : Bool
  final : Bool
deriving Repr, DecidableEq

/-- What a character with a variation selector is. -/
inductive Variation where
  | textStyle
  | emojiStyle
  /-- Another glyph than the usual one, in some places of a word only, where the file names any. -/
  | glyph (only : Option Shapes)
deriving Repr, DecidableEq

/-- A line of `NormalizationCorrections.txt`: a decomposition mapping that a version of the standard corrected. -/
structure NormalizationCorrection where
  point : Nat
  original : List Nat
  corrected : List Nat
  version : String
deriving Repr, DecidableEq

end Unicode
