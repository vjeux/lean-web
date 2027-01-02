import Web.InfraRun

/-!
# The functions of real numbers in a run

The machine has a sine and a square root as what they are, and compares none of them yet (spec 011 FR8). So where steps go on with such a number, a test gives its program these functions as
operations of the host, which answers with fractions that are right in 60 bits behind the point.
-/

namespace Web.RealsRun

open Ecma Machine Notation Web.InfraTest

/-! ## In 64 bits behind the point -/

def one : Int := 2 ^ 64
def fixedPi : Int := 0x3243F6A8885A308D3
def times (a b : Int) : Int := a * b / one

/-- The sum of a series: each term is the one before it by `next`, which gets its number. -/
def series (next : Nat → Int → Int) : (fuel n : Nat) → (term sum : Int) → Int
  | 0, _, _, sum => sum
  | fuel + 1, n, term, sum => series next fuel (n + 1) (next n term) (sum + term)

/-- The angle within half a turn on both sides of 0 that is as far around; `pi` is π in the same unit. -/
def reduced (pi x : Int) : Int := x - (x + pi) / (2 * pi) * (2 * pi)
/-- The sine and the cosine in a unit of their own, by `terms` of their series. -/
def sineIn (one pi : Int) (terms : Nat) (x : Int) : Int := let x := reduced pi x; let square := x * x / one; series (fun n t => -(t * square / one) / ((2 * n + 2) * (2 * n + 3))) terms 0 x 0
def cosineIn (one pi : Int) (terms : Nat) (x : Int) : Int := let x := reduced pi x; let square := x * x / one; series (fun n t => -(t * square / one) / ((2 * n + 1) * (2 * n + 2))) terms 0 one 0

def sine : Int → Int := sineIn one fixedPi 24
def cosine : Int → Int := cosineIn one fixedPi 24

/-- The root of a number that isn't negative, from above. -/
def root (x : Int) : Int :=
  let rec go : (fuel : Nat) → Int → Int
    | 0, r => r
    | fuel + 1, r => go fuel ((r + x * one / r) / 2)
  if x = 0 then 0 else go 100 (x + one)

/-- The angle of a tangent: that of an eighth of it by a series, whose tangent comes from halving the angle three times. -/
def arctangent (x : Int) : Int :=
  let half (x : Int) : Int := x * one / (one + root (one + times x x))
  let small := half (half (half x))
  let rec go (square : Int) : (fuel n : Nat) → (power sum : Int) → Int
    | 0, _, _, sum => sum
    | fuel + 1, n, power, sum => go square fuel (n + 1) (-times power square) (sum + power / (2 * n + 1))
  8 * go (times small small) 24 0 small 0

/-- 192 bits behind the point, and π in them: 16 times the arctangent of a fifth without 4 times that of a 239th. -/
def fine : Int := 2 ^ 192
def finePi : Int :=
  let arctangentOfOneIn (n : Nat) : Int := (List.range 90).foldl (fun sum (i : Nat) => sum + (if i % 2 = 0 then 1 else -1) * (fine / ((n ^ (2 * i + 1) * (2 * i + 1) : Nat) : Int))) 0
  16 * arctangentOfOneIn 5 - 4 * arctangentOfOneIn 239

/-- The tangent: none where the cosine is nothing. Close to a quarter of a turn the cosine has few digits, so that it takes more bits than the others. -/
def tangent (x : Int) : Option Int :=
  let x := x * (fine / one)
  let c := cosineIn fine finePi 40 x
  if c = 0 then none else some (sineIn fine finePi 40 x * one / c)

/-- The natural logarithm of 2. -/
def logarithmOfTwo : Int := 0xB17217F7D1CF79AB

/-- e to the power of a number: that of the rest that is less than the logarithm of 2, and as many times 2 as that goes into it. -/
def exponential (x : Int) : Int :=
  let twos := x / logarithmOfTwo
  let rest := series (fun n t => times t (x - twos * logarithmOfTwo) / (n + 1)) 26 0 one 0
  if 0 ≤ twos then rest * 2 ^ twos.toNat else rest / 2 ^ (-twos).toNat

/-- The natural logarithm of a number above 0: as many times that of 2 as the number has twos in it, and that of the rest, between 1 and 2, by the series of the inverse hyperbolic tangent. -/
def logarithm (x : Int) : Option Int :=
  if x ≤ 0 then none else
  let twos : Int := (x.toNat.log2 : Int) - 64
  let rest := if 0 ≤ twos then x / 2 ^ twos.toNat else x * 2 ^ (-twos).toNat
  let z := (rest - one) * one / (rest + one)
  let rec go (square : Int) : (fuel n : Nat) → (power sum : Int) → Int
    | 0, _, _, sum => sum
    | fuel + 1, n, power, sum => go square fuel (n + 1) (times power square) (sum + power / (2 * n + 1))
  some (twos * logarithmOfTwo + 2 * go (times z z) 26 0 z 0)

/-- The operations, by the names that the texts have for them. -/
def functions : List (Name × (Int → Option Int)) :=
  [(n%"TheSineOf", some ∘ sine), (n%"TheCosineOf", some ∘ cosine), (n%"TheTangentOf", tangent), (n%"TheInverseTangentOf", some ∘ arctangent), (n%"TheSquareRootOf", some ∘ root),
    (n%"TheExponentialOf", some ∘ exponential), (n%"TheNaturalLogarithmOf", logarithm)]

/-! ## As operations of a host -/

/-- What the host answers for one of them and a rational number. -/
def answered (alg : AlgId) (args : List (Value M)) : Option (StoreOp M) :=
  let value (x : Int) : StoreOp M := fun σ => .value (.math (.ofRat (mkRat x (2 ^ 64)))) σ ()
  let number : Value M → Option Rat
    | .math x => x.rat?
    | .num x => (M.numMath x).bind (·.rat?)
    | _ => none
  match args with
  | [] => if Nat.beq alg n%"Pi" then some (value fixedPi) else none
  | [x] => do value (← (← functions.find? (Nat.beq alg ·.1)).2 ((← number x) * one).floor)
  | _ => none

def host : HostOps M := (Web.host M answered).toOps

/-- What a program has in the place of the steps of these operations. -/
def ofTheHost : List Alg := (n%"Pi" :: functions.map (·.1)).map fun name =>
  { id := name, clause := n%"case", params := if Nat.beq name n%"Pi" then [] else [{ name := n%"number" }], body := .hostDefined }

/-- Whether a number of 64 bits behind the point is one with fourteen decimals, but for the last of them. -/
def isNear (x : Int) (decimals : Int) : Bool := (x * 10 ^ 14 - decimals * one).natAbs ≤ (one * 2).natAbs

/-- spec 004 FR10: the functions by which the tests of drawings go give what they are called for: values that every table has, on both sides of 0 and around more than once. -/
def functions_are_right : Bool :=
  isNear fixedPi 314159265358979 && isNear (sine one) 84147098480790 && isNear (sine (-one)) (-84147098480790) && isNear (sine (7 * one)) 65698659871879 && isNear (cosine one) 54030230586814 &&
    isNear (cosine (-9 * one)) (-91113026188468) && isNear (cosine 0) (10 ^ 14) && isNear (root (2 * one)) 141421356237310 && isNear (root (one / 4)) (5 * 10 ^ 13) && root 0 == 0 &&
    isNear (arctangent one) 78539816339745 && isNear (arctangent (-3 * one)) (-124904577239825) && isNear (arctangent (one / 2)) 46364760900081 && arctangent 0 == 0
    && (tangent one).any (isNear · 155740772465490) && (tangent (-one / 4)).any (isNear · (-25534192122104)) && finePi / (fine / one) == fixedPi &&
    (tangent (fixedPi / 2 - one / 2 ^ 40)).any (fun x => (x - 2 ^ 40 * one).natAbs ≤ (2 ^ 20 * one).natAbs) && isNear (exponential one) 271828182845905 && isNear (exponential (-2 * one)) 13533528323661 &&
    exponential 0 == one && isNear (exponential (5 * one)) 14841315910257660 && (logarithm (2 * one)).any (isNear · 69314718055995) && (logarithm (one / 10)).any (isNear · (-230258509299405)) &&
    (logarithm (100 * one)).any (isNear · 460517018598809) && logarithm one == some 0 && logarithm 0 == none

#guard functions_are_right

end Web.RealsRun
