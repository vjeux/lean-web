import Unicode.Gen.Values

/-!
# What a rule for breaks is (UAX #14 §6, UAX #29 §1.1)

A rule has what stands in front of a place, a sign, and what stands behind it, and the first rule of a list that matches at a place decides there. The lists are data of each version: `cargo xtask gen` reads them from the
formulas of the annexes, one definition for each formula, and `Unicode.Segmentation.Rules` says what a list makes of a text.
-/

namespace Unicode.Segmentation

/-- Characters, by what a formula says of them. A name of two letters is a class of lines, and `&`, `-` and `^` put sets together. [UAX #14: 6/requirement-1/1 to 3] -/
inductive Chars where
  /-- `ALL`. -/
  | any
  /-- `BK`, which is short for `\p{lb=BK}`. -/
  | lineBreak (value : LineBreak)
  /-- `\p{ea=F}`, of which `$EastAsian` is made. -/
  | eastAsianWidth (value : EastAsianWidth)
  /-- `\p{Pi}`. -/
  | generalCategory (value : GeneralCategory)
  /-- `\p{Extended_Pictographic}`. -/
  | pictographic
  /-- One character, `[◌]`. -/
  | point (c : Nat)
  /-- `[^SP]`. -/
  | not (s : Chars)
  /-- `[\p{Pi}&QU]`; `[OP-$EastAsian]` is `[OP&[^$EastAsian]]`. -/
  | and (a b : Chars)
  /-- `(AL | HL)`. -/
  | or (a b : Chars)
deriving Repr, DecidableEq

/-- A part of one side of a rule. -/
inductive Part where
  | one (s : Chars)
  /-- `sot` or `eot`: the start or the end of the text. [UAX #14: 6.1/prose-5/1] -/
  | atEnd
  /-- `( sot | [^$EastAsian] )`. -/
  | oneOrEnd (s : Chars)
  /-- `SP*`: any number of them, none among them. -/
  | many (s : Chars)
  /-- `(RI RI)*`. -/
  | pairs (s : Chars)
deriving Repr, DecidableEq

/-- What a rule says of a place. [UAX #14: 6/prose-3, prose-4, prose-5; 2/prose-11] -/
inductive Break where
  /-- `×`: no line ends there. -/
  | no
  /-- `÷`: one can end there. -/
  | allowed
  /-- `!`: one has to. -/
  | mandatory
deriving Repr, DecidableEq, Inhabited

/-- A rule. Each side goes from the place on, so that the first part of `left` is the one next to it. -/
structure Rule where
  name : String
  left : List Part
  says : Break
  right : List Part
deriving Repr, DecidableEq

/-- The rule after which some characters are not seen any more (LB9): those of `what`, unless they come behind one of `except` or at the start of the text. Such a one that is left is taken for another character
(LB10). [UAX #14: 6.1/prose-34, prose-35, prose-36/1, prose-38] -/
structure Ignore where
  name : String
  what : Chars
  except : Chars
  /-- The character whose properties one has that is left. -/
  takenFor : Nat
deriving Repr, DecidableEq

/-- All rules in their order. Those of §6.1, which nobody may change, are in front: `first` up to LB8a, then `ignore`, which is LB9 and LB10, and `second`, which is LB11 and LB12. `others` are those of §6.2.
[UAX #14: 6.1/requirement-1] -/
structure Rules where
  first : List Rule
  ignore : Ignore
  second : List Rule
  others : List Rule
deriving Repr, DecidableEq

end Unicode.Segmentation
