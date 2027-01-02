import Wasm.Gen.NumericsScalar
import Wasm.Text.Lexer

/-!
# Numbers in a text

`TuN`, `TsN`, `TiN` and `TfN`. A literal that is too large for its type is refused, and one of a floating-point type is rounded once, from its exact value (spec 016 FR2, FR10).
-/

namespace Wasm.Text

def digit? (c : Char) : Option Nat := if 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 then some (c.toNat - 0x30) else none

/-- A natural number, in decimal or hexadecimal digits. -/
def nat? : List Char → Option Nat
  | '0' :: 'x' :: cs => number? 16 hexdigit? cs
  | cs => number? 10 digit? cs

/-- The sign in front: whether it is negative, and whether one is there. -/
def sign : List Char → Bool × Bool × List Char
  | '+' :: cs => (false, true, cs)
  | '-' :: cs => (true, true, cs)
  | cs => (false, false, cs)

/-- `TuN`: none if it is no number, and an error if it is too large. -/
def unsigned? (N : Nat) (text : List Char) : Option (Option (uN N)) := (nat? text).map (uN.mk? N)

/-- `TiN`, which is `TuN`, also behind a plus sign, or `TsN`. -/
def integer? (N : Nat) (text : List Char) : Option (Option (iN N)) :=
  let (negative, _, digits) := sign text
  (nat? digits).map fun (n : Nat) => if negative then if n ≤ 2 ^ (N - 1) then some (BitVec.ofInt N (-(n : Int))) else none else uN.mk? N n

/-- The digits up to a sign that is none, and what is behind them. -/
def digitsUpTo (isDigit : Char → Bool) : List Char → List Char × List Char := List.span fun c => isDigit c || c == '_'

/-- `base ^ e` for a whole number `e`. -/
def power (base : Nat) (e : Int) : Rat := if 0 ≤ e then ((base ^ e.toNat : Nat) : Rat) else 1 / ((base ^ (-e).toNat : Nat) : Rat)

/-- `Tfloat` and `Thexfloat` behind the prefix: digits, digits behind a point, and an exponent. -/
def magnitude? (base : Nat) (d? : Char → Option Nat) (isExponent : Char → Bool) (expBase : Nat) (cs : List Char) : Option Rat := do
  let (whole, rest) := digitsUpTo (fun c => (d? c).isSome) cs
  let w ← number? base d? whole
  let (q, rest) ← match rest with
    | '.' :: rest =>
      let (part, rest) := digitsUpTo (fun c => (d? c).isSome) rest
      if part.isEmpty then some ((w : Rat), rest)
      else do
        let p ← number? base d? part
        some ((w : Rat) + (p : Rat) / ((base ^ (part.filter (· ≠ '_')).length : Nat) : Rat), rest)
    | rest => some ((w : Rat), rest)
  match rest with
  | [] => some q
  | c :: rest =>
    if isExponent c then do
      let (negative, _, digits) := sign rest
      let e ← number? 10 digit? digits
      some (q * power expBase (if negative then -e else e))
    else none

/-- `TfNmag`. -/
def floatMagnitude? (N : Nat) (cs : List Char) : Option (Option (FNMag N)) :=
  match cs with
  | ['i', 'n', 'f'] => some (some .INF)
  | ['n', 'a', 'n'] => some (do let n ← Spec.canon_ N; if h : FNMag.NAN_ok N n then some (.NAN n h) else none)
  | 'n' :: 'a' :: 'n' :: ':' :: '0' :: 'x' :: digits => (number? 16 hexdigit? digits).map fun n => if h : FNMag.NAN_ok N n then some (.NAN n h) else none
  | _ =>
    let q := match cs with
      | '0' :: 'x' :: cs => magnitude? 16 hexdigit? (fun c => c == 'p' || c == 'P') 2 cs
      | cs => magnitude? 10 digit? (fun c => c == 'e' || c == 'E') 10 cs
    q.map fun q => (Spec.ieee_ N q).filter (· ≠ .INF)

/-- `TfN` -/
def float? (N : Nat) (text : List Char) : Option (Option (fN N)) :=
  let (negative, _, cs) := sign text
  (floatMagnitude? N cs).map (·.map fun m => if negative then .NEG m else .POS m)

/-- Whether a word is a number, of any type. -/
def isNumber (text : List Char) : Bool :=
  let (_, _, cs) := sign text
  (nat? cs).isSome || (floatMagnitude? 64 cs).isSome

end Wasm.Text
