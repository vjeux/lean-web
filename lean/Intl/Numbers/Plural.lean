import EcmaEngine.Binary64.Digits
import Intl.Syntax.Tree
import Intl.Locale.Data

/-!
# Plural rules

The category of a number in a language (UTS #35 Part 3, `#Language_Plural_Rules`): the operands that a rule can ask about, the conditions as
the grammar there reads them, and the rules of a release.
-/

namespace Intl.Numbers

open Ecma (Name)
open Data (Release)
open Syntax (Grammar Tree)

/-- A number as it is written: decimal digits, how many of them stand behind the point, and the exponent of a compact or a scientific form (`1.2c6`). [Language_Plural_Rules/requirement-7/1, 3, 4, 6] -/
structure Written where
  digits : Nat
  scale : Nat
  exponent : Int := 0
deriving DecidableEq, Repr, Inhabited

/-- Ten to a power. -/
def tenTo (n : Nat) : Nat := 10 ^ n

/-- The digits and how many are behind the point, when the exponent has moved it (`#Operands`). [Operands/prose-2/1 to 3; Operands/table-2] -/
def Written.shifted (w : Written) : Nat × Nat :=
  if w.exponent ≤ w.scale then (w.digits, (w.scale - w.exponent).toNat) else (w.digits * tenTo (w.exponent - w.scale).toNat, 0)

/-- The same number with a power of ten taken out: 1200000 as `1.2c6`. -/
def Written.takeOut (w : Written) (exponent : Int) : Written :=
  let scale := w.scale + exponent - w.exponent
  if 0 ≤ scale then { digits := w.digits, scale := scale.toNat, exponent } else { digits := w.digits * tenTo (-scale).toNat, scale := 0, exponent }

/-- How many zeros end a number, of at most so many digits. -/
def zerosAtEnd : (most n : Nat) → Nat
  | 0, _ => 0
  | most + 1, n => if n % 10 == 0 then zerosAtEnd most (n / 10) + 1 else 0

/-- The value of an operand: digits, and how many are behind the point (`#Operands`). Only `n` can have some there, and only the exponent can be negative. [Operands/prose-1/1 to 3; Operands/table-1; Operands/table-2] -/
def Written.operand (w : Written) (c : Nat) : Option (Int × Nat) :=
  let (digits, scale) := w.shifted
  let fraction := digits % tenTo scale
  let zeros := zerosAtEnd scale fraction
  match Char.ofNat c with
  | 'n' => some (digits, scale)
  | 'i' => some ((digits / tenTo scale : Nat), 0)
  | 'v' => some (scale, 0)
  | 'w' => some ((scale - zeros : Nat), 0)
  | 'f' => some (fraction, 0)
  | 't' => some ((fraction / tenTo zeros : Nat), 0)
  | 'c' | 'e' => some (w.exponent, 0)
  | _ => none

/-- A number that is written with a point or without one, such as `1.20`, and with an exponent, such as `1.2c6`. A sign says nothing. [Language_Plural_Rules/requirement-7/2, 5, 7, 8] -/
def Written.read (s : String) : Option Written := do
  let s := replaceAll (replaceAll (replaceAll s "-" "") "+" "") "e" "c"
  let (number, exponent) ← match s.splitOn "c" with
    | [number] => some (number, 0)
    | [number, exponent] => (readNumber exponent).map (number, ·)
    | _ => none
  match number.splitOn "." with
  | [whole] => some { digits := ← readNumber whole, scale := 0, exponent }
  | [whole, fraction] => some { digits := ← readNumber (whole ++ fraction), scale := fraction.length, exponent }
  | _ => none

/-- The magnitude of a number that is not 0: ⌊log₁₀ x⌋ -/
def Written.magnitude (w : Written) : Int := (Nat.toDigits 10 w.digits).length - 1 - w.scale + w.exponent

/-! ## Conditions -/

mutual

/-- The values and the ranges of a list, as ranges. [Relations/1/item-5/1, 2] -/
def rangesOf : Tree → List (Nat × Nat)
  | .unit _ => []
  | .node n parts =>
    if n == n%"range" then
      match (parts.filter (·.isA n%"value")).map (·.number) with
      | [first, last] => [(first, last)]
      | _ => []
    else if n == n%"value" then [(Tree.number (.node n parts), Tree.number (.node n parts))]
    else rangesOfAll parts

def rangesOfAll : List Tree → List (Nat × Nat)
  | [] => []
  | t :: ts => rangesOf t ++ rangesOfAll ts

end

/-- Does a relation hold (`#Relations`)? A range stands for the integers in it, so a number with a fraction is in none, unless the relation
says `within`. `operand` gives the value of an operand, by its letter. [Relations/1/intro/1, 2; Relations/1/item-1/1; Relations/1/item-2/1; Relations/1/item-3/1; Relations/1/item-4/1; Relations/1/item-6/1; Relations/1/item-7/1; Relations/prose-1/1 to 3; Relations/prose-2/1; Relations/table-1; Relations/table-2; Relations/table-3; Relations/table-4; Operands/prose-3/1 to 3; Language_Plural_Rules/requirement-8/1, 2; Language_Plural_Rules/table-1; Samples/prose-2/1, 2] -/
def relationHolds (operand : Nat → Option (Int × Nat)) (relation : Tree) : Option Bool := do
  let kind ← relation.parts.head?
  let expr ← (kind.all n%"expr").head?
  let letter ← (expr.all n%"operand").head?
  let (digits, scale) ← operand (← letter.units.head?)
  let digits : Int := match (expr.all n%"value").head? with
    | some modulus => digits % (modulus.number * tenTo scale : Nat)
    | none => digits
  let isWithin := kind.isA n%"within_relation"
  let isIn := (kind.parts.flatMap rangesOf).any fun (first, last) =>
    (first * tenTo scale : Nat) ≤ digits && digits ≤ (last * tenTo scale : Nat) && (isWithin || digits % (tenTo scale : Nat) == 0)
  -- `not` and `!=`. No other word of a relation has an `o`.
  let isNot := kind.own.contains 33 || kind.own.contains 111
  some (isIn != isNot)

/-- Does a condition hold: one of its parts, of which every relation holds? [Plural_rules_syntax/prose-15/1, 2; Plural_rules_syntax/prose-16/1] -/
def conditionHolds (operand : Nat → Option (Int × Nat)) (condition : Tree) : Bool :=
  (condition.all n%"and_condition").any fun all => (all.all n%"relation").all fun relation => relationHolds operand relation == some true

/-! ## The rules of a release -/

/-- The categories in the order in which their rules are asked (`#Plural_rules_syntax`). [Language_Plural_Rules/requirement-6/1, 2; Language_Plural_Rules/prose-19/1; Language_Plural_Rules/prose-20/1; Language_Plural_Rules/prose-21/1; Language_Plural_Rules/prose-22/1; Language_Plural_Rules/prose-23/1; Plural_rules_syntax/prose-5/1; Plural_rules_syntax/prose-8/1] -/
def categories : List String := ["zero", "one", "two", "few", "many", "other"]

/-- The rules of a language: the condition of each category but `other`, in the order of `categories`. -/
abbrev Rules := List (String × Tree)

/-- The condition of a rule, without its samples and without the white space that may stand between its words. [Plural_rules_syntax/data-4/1 to 5; Plural_rules_syntax/prose-14/1] -/
def readCondition (numbers : Grammar) (rule : String) : Option Tree :=
  let condition := (rule.splitOn "@").headD ""
  numbers.parse? n%"condition" ((condition.toList.filter fun c => !c.isWhitespace).map (·.toNat))

/-- The rules in an element `pluralRules`. [Plural_rules_syntax/prose-4/1, 2; Plural_rules_syntax/prose-6/1; Plural_rules_syntax/requirement-1/1; Plural_rules_syntax/prose-8/1, 2; Plural_rules_syntax/requirement-5/1, 2; Plural_rules_syntax/requirement-7/1] -/
def readRules (numbers : Grammar) (rules : Data.Element) : Rules :=
  categories.filterMap fun category =>
    if category == "other" then none
    else do
      let rule ← (rules.all "pluralRule").find? fun rule => rule.attribute? "count" == some category
      some (category, ← readCondition numbers rule.text)

/-- The category whose condition is the first one that holds, and `other` if none does. [Plural_rules_syntax/prose-9/1; Plural_rules_syntax/prose-10/1; Plural_rules_syntax/prose-11/1, 2; Language_Plural_Rules/prose-24/1 to 3; Language_Plural_Rules/prose-25/1, 2; Plural_rules_syntax/requirement-2/1 to 3] -/
def Rules.selectBy (rules : Rules) (operand : Nat → Option (Int × Nat)) : String :=
  match rules.find? fun (_, condition) => conditionHolds operand condition with
  | some (category, _) => category
  | none => "other"

/-- The category of a number, by the operands of its digits. -/
def Rules.select (rules : Rules) (w : Written) : String := rules.selectBy w.operand

/-- The categories that a language has. -/
def Rules.categories (rules : Rules) : List String := rules.map (·.1) ++ ["other"]

end Intl.Numbers
