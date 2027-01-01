import Intl.Numbers.Rbnf

/-!
# Numbers by rules

Rules of the form that UTS #35 Part 3 builds up in `#RBNF_Syntax`, block by block: here for Esperanto, whose numbers are as regular as those of the text.
-/

namespace Intl.Numbers.Rbnf.Test

/-- What the blocks 2 to 8 of `#RBNF_Syntax` have, each in a line of its own: numbers that are counted from 0 on, tens, hundreds, greater ones, numbers that are written in digits, negative ones and fractions. -/
def words : String := "nul; unu; du; tri; kvar; kvin; ses; sep; ok; naŭ; dek; dek unu; dek du; dek tri; dek kvar; dek kvin; dek ses; dek sep; dek ok; dek naŭ;
20: dudek[ >>]; 30: tridek[ >>]; 40: kvardek[ >>]; 50: kvindek[ >>]; 60: sesdek[ >>]; 70: sepdek[ >>]; 80: okdek[ >>]; 90: naŭdek[ >>];
100: cent[ >>]; 200: <<cent[ >>];
1000: mil[ >>]; 2000: << mil[ >>]; 1,000,000: << miliono[ >>];
1,000,000,000: =#,##0=;
-x: malpli ol nulo je >>;
x.x: << komo >>;"

/-- How a number reads by them. Digits stand as a program would write them without groups. -/
def say (digits : Nat) (scale : Nat := 0) (isNegative : Bool := false) : String :=
  let rules : RuleSet := { name := "", rules := readRules words }
  let world : World := { sets := [rules], category := fun _ _ => "other", write := fun _ n => toString n.digits, point := '.' }
  world.format fuel rules { digits, scale, isNegative }

/-- spec 017 FR5 (`#RBNF_Syntax`, blocks 2 to 8 and table 1): the first twenty rules have the numbers from 0 on, a part in brackets is left out for a multiple, and what `<<` and `>>` stand for depends on the rule. Negative numbers and those with a fraction have
a rule of their own, and behind the point each digit is said by itself. -/
def numbersByTheRules : Bool :=
  [0, 19, 20, 24, 100, 340, 999, 1001, 25340, 1000000, 2000003].map (say ·) ==
      ["nul", "dek naŭ", "dudek", "dudek kvar", "cent", "tricent kvardek", "naŭcent naŭdek naŭ", "mil unu", "dudek kvin mil tricent kvardek", "unu miliono", "du miliono tri"] &&
    say 123456 3 == "cent dudek tri komo kvar kvin ses" && say 7 0 true == "malpli ol nulo je sep" && say 15 1 true == "malpli ol nulo je unu komo kvin" && say 1000000000 == "1000000000"

#guard numbersByTheRules

end Intl.Numbers.Rbnf.Test
