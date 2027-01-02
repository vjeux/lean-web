import Intl.Numbers.Plural

/-!
# The category of a number as ICU has it

V8, SpiderMonkey and JavaScriptCore have the categories from ICU, which asks the rules in another order than UTS #35 and has the operands of a number as `double` (`docs/spec-issues/uts35-as-icu-finds-it.md`). Nothing here is from a sentence of the text, and no mark
names it. The order is that of the rules in ICU's own data, `plurals.txt`, which its generator writes by the alphabet; the operands are those of `number_decimalquantity.cpp` of ICU 78.3:

* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/number_decimalquantity.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/data/misc/plurals.txt
-/

namespace Intl.Numbers

/-- The Number (ECMA-262 §6.1.6.1) nearest to a number with some digits behind the point, exactly. -/
def nearestNumber (digits scale : Nat) : Int × Nat :=
  match EcmaEngine.Binary64.toMath (.ofMath (Ecma.decimalValue false digits (-scale))) with
  | some (.int n) => (n, 0)
  -- What is behind the point is a sum of halves, quarters and so on.
  | some (.frac q _) => (q.num * (5 ^ q.den.log2 : Nat), q.den.log2)
  | _ => (digits, scale)

/-- The digits of a fraction that ICU looks at: the first ones, until they are more than 10¹⁸ as a number (`toFractionLong`, lines 643 to 660). -/
def firstDigits (fraction scale : Nat) : Nat :=
  (List.range scale).foldl (init := 0) fun all place => if all ≤ tenTo 18 then 10 * all + fraction / tenTo (scale - 1 - place) % 10 else all

/-- The value of an operand (`getPluralOperand`, lines 271 to 295): of a whole number the last 18 digits (`toLong`, lines 625 to 641), of a fraction the first ones, and each as the Number nearest to it. -/
def Written.operandByIcu (w : Written) (c : Nat) : Option (Int × Nat) :=
  let (digits, scale) := w.shifted
  let fraction := firstDigits (digits % tenTo scale) scale
  match Char.ofNat c with
  | 'n' => some (nearestNumber digits scale)
  | 'i' => some (nearestNumber (digits / tenTo scale % tenTo 18) 0)
  | 'f' => some (nearestNumber fraction 0)
  | 't' => some (nearestNumber (fraction / tenTo (zerosAtEnd scale fraction)) 0)
  | _ => w.operand c

/-- The category of a number: the rules are asked in the order of the alphabet. -/
def Rules.selectByIcu (rules : Rules) (w : Written) : String := Rules.selectBy (rules.mergeSort fun a b => a.1 ≤ b.1) w.operandByIcu

end Intl.Numbers
