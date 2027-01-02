import Unicode.Gen.Editions
import Unicode.Gen.Properties

/-!
# The Character Database

`Unicode.Gen.Database` has a function for each property. Here is what the other files say, by functions of the same kind, and how
a property is found by its name. A version is a value of `Database`: every function takes one, so several versions answer side by
side (spec 061 FR7). -/

namespace Unicode

/-- The property with a name, exactly as `PropertyAliases.txt` has it. No two have the same (UAX #44 §5.8.1). [UAX #44: 2/requirement-1/1, requirement-2; 5.3/table-1; Unicode Standard: 3.2.2/requirement-1; 3.4/prose-17; 3.5.1/prose-3, prose-15/1; 3.5.5/requirement-2/2; explains: 3.5.1/prose-15/2; 3.5.5/requirement-2/1] -/
def property? (name : String) : Option Property := properties.find? (·.names.contains name)

/-- The property with a name, by loose matching (UAX44-LM3). [UTS #18: 1.2.4/requirement-1/1 to 3] -/
def propertyByLooseName? (name : String) : Option Property := properties.find? (·.names.any (looseName · = looseName name))

/-- The place of a named value of a property by one of its names, exactly as `PropertyValueAliases.txt` has it. -/
def Property.place? (p : Property) (name : String) : Option Nat := p.values.findIdx? (·.contains name)

/-- UAX #44 §5.7.1/requirement-3 and §5.7.1/table-1: the values of General_Category that a value stands for: seven of them, and LC, are groups, which no code point has by itself, and every other one stands for itself. [UAX #44: 5.7.1/requirement-3/1, 2] -/
def GeneralCategory.members : GeneralCategory → List GeneralCategory
  | .LC => [.Lu, .Ll, .Lt]
  | .L => [.Lu, .Ll, .Lt, .Lm, .Lo]
  | .M => [.Mn, .Mc, .Me]
  | .N => [.Nd, .Nl, .No]
  | .P => [.Pc, .Pd, .Ps, .Pe, .Pi, .Pf, .Po]
  | .S => [.Sm, .Sc, .Sk, .So]
  | .Z => [.Zs, .Zl, .Zp]
  | .C => [.Cc, .Cf, .Cs, .Co, .Cn]
  | other => [other]

/-- UAX #44 §5.14/prose-9: whether a code point was there in a version, as `\p{age=V3_0}` means it: its Age is that version or an older one. What has none was in no version. The ages are in the order of the versions, and the one for none is behind them. [UAX #44: 5.14/prose-9/2, 3; explains: 5.14/prose-9/1, 4] -/
def Database.wasAssignedIn (db : Database) (version : Age) (c : Nat) : Bool := version != .Unassigned && Nat.ble (db.age c).ctorIdx version.ctorIdx

/-- The version with a number, of those that are here. -/
def edition? (version : String) : Option Database := editions.find? (·.version = version)

namespace Database

variable (db : Database)

/-- The collation elements that a number of the tables stands for. Numbers from 80000000 on have where they are and how many. -/
def collationElements (number : Nat) : List CollationElement :=
  match Nat.blt number 0x80000000 with
  | true => [.ofNumber number]
  | false =>
    let place := Nat.sub number 0x80000000
    (db.collationPoolTable.slice (Nat.mod place 32) (Nat.div place 32)).map .ofNumber

/-- The entry of the default table of collation elements (DUCET) for a string, if it has one: a character, or a contraction. [UTS #10: 6.7/data-1; 6.7/data-2; 12.1/data-4/1, 2] -/
def collationEntry? : (string : List Nat) → Option (List CollationElement)
  | [] => none
  | [c] => match db.collationTable.get c with
    | 0 => none
    | n => some (db.collationElements n)
  | string => match db.contractions.find string with
    | 0 => none
    | n => some (db.collationElements n)

/-- The base of a character's implicit weights, if its script has one: `@implicitweights` in `allkeys.txt` (UTS #10 §10.1.3). -/
def implicitBase? (c : Nat) : Option Nat :=
  (db.implicitWeights.find? fun (first, last, _) => first ≤ c ∧ c ≤ last).map (·.2.2)

/-- In which list of recommended emoji a string is, if it is in one (UTS #51). None is in two. [UTS #51: 1.4.6/prose-2, prose-5, prose-7/2, prose-8/2, prose-9/2, prose-10/2, prose-12/2, prose-13/1; a.1/table-1; explains: 1.4.6/prose-7/1, prose-8/1, prose-9/1, prose-10/1, prose-12/1, prose-13/2] -/
def emojiSequence? (string : List Nat) : Option EmojiSequence :=
  match db.emoji.find string with
  | 0 => none
  | n + 1 => some (.ofNat n)

/-- What a character with a variation selector is, if the standard has it (`StandardizedVariants.txt`,
`emoji-variation-sequences.txt`). [UTS #51: a.1/table-1; Unicode Standard: 3.6.2/prose-19, prose-24] -/
def variation? (c selector : Nat) : Option Variation :=
  match db.variations.find [c, selector] with
  | 0 => none
  | 1 => some .textStyle
  | 2 => some .emojiStyle
  -- 4 and, for the places that it is for, 8, 16, 32 and 64.
  | n => some (.glyph (if n = 4 then none else some ⟨n.testBit 3, n.testBit 4, n.testBit 5, n.testBit 6⟩))

/-- spec 061 FR20: the strings of each version are in order. By `Strings.find_iff` each has the one number that is in its tree,
and no other string has any. -/
theorem strings_are_ordered : ∀ db ∈ editions, db.contractions.isOrdered 0 codePoints = true ∧
    db.emoji.isOrdered 0 codePoints = true ∧ db.variations.isOrdered 0 codePoints = true := by
  decide +kernel

end Database

end Unicode
