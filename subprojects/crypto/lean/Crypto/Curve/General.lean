import Crypto.Curve.Nonce
import Crypto.Number.BinaryPolynomial

/-!
# Curves of any parameters

What SEC 1 has in its clauses 2 and 3, for prime and for binary fields: what a curve is, how its points add up, their strings of bytes, keys, ECDH and ECDSA. Node's `crypto` has 82 curves by name, and a key can have
others in it, so the parameters are values here. `Crypto.Curve` has the three of Web Crypto with the proofs that their sums stay on the curve.
-/

namespace Crypto.Ec

/-- The field that the coordinates are from: the numbers modulo a prime p (see SEC 1, 2.1.1), or the binary polynomials modulo f of degree m (see SEC 1, 2.1.2). An element is a number below
p or 2^m; that of a polynomial has its coefficients as bits. -/
inductive BaseField where
  /-- [SEC 1: C.1/4] -/
  | prime (p : Nat)
  /-- [GB/T 32918.1: Part 1, 3.1.3/6; Part 1, 5.3.1/2; Part 1, A.2.1.1/1, 2; GB/T 32918.2: Part 2, 5.2/2; SEC 1: C.1/4] -/
  | binary (m f : Nat)
deriving DecidableEq, Repr

namespace BaseField

/-- How many elements there are: q. -/
def order : BaseField → Nat
  | .prime p => p
  -- [SEC 1: 2.1.2/3, 4]
  | .binary m _ => 2 ^ m

/-- ⌈log₂ q⌉. -/
def bits : BaseField → Nat
  -- [GB/T 32918.1: Part 1, 4.2.5/2]
  | .prime p => Number.len (p - 1)
  | .binary m _ => m

/-- How many bytes an element has, ⌈log₂ q / 8⌉ (see SEC 1, 2.3.5). [GB/T 32918.1: Part 1, 4.2.5/2; SEC 1: 2.3.5/5] -/
def bytes (F : BaseField) : Nat := Number.ceilDiv F.bits 8

/-- An element as an integer (see SEC 1, 2.3.9): "If q is an odd prime, then x = α (no conversion is required)" (SP 800-56A, C.3), and of 2^m elements each has the bits of its integer as its coefficients, the one of the highest power first,
x = Σ2^{(m−i)}s_i. So it is the number that an element is here. [GB/T 32918.1: Part 1, 4.2.7/1 to 8; SEC 1: 2.3.9/1, 2, 4, 5, 8, 9, 11, 13, 14] -/
def integer (_ : BaseField) (a : Nat) : Nat := a

def add : BaseField → Nat → Nat → Nat
  | .prime p, a, b => (a + b) % p
  -- [GB/T 32918.1: Part 1, 3.1.3/9; Part 1, A.2.1.1/5; SEC 1: 2.1.2/6, 9]
  | .binary _ _, a, b => a ^^^ b

def neg : BaseField → Nat → Nat
  | .prime p, a => (p - a) % p
  -- [SEC 1: 2.1.2/12]
  | .binary _ _, a => a

/-- [SEC 1: 2.1.1/16; 2.1.2/17] -/
def sub (F : BaseField) (a b : Nat) : Nat := F.add a (F.neg b)

def mul : BaseField → Nat → Nat → Nat
  | .prime p, a, b => a * b % p
  -- [GB/T 32918.1: Part 1, 3.1.3/10, 11; Part 1, A.2.1.1/6; SEC 1: 2.1.2/7, 9]
  | .binary m f, a, b => BinaryPolynomial.mulMod m f a b

/-- The inverse of an element that is not 0. -/
def inv : BaseField → Nat → Nat
  -- [GB/T 32918.1: Part 1, B.1.2/2]
  | .prime p, a => ((Nat.extendedGcd a p).coeffA % (p : Int)).toNat
  -- [GB/T 32918.1: Part 1, B.1.2/2; SEC 1: 2.1.2/14]
  | .binary m f, a => BinaryPolynomial.inverse m f a

/-- [SEC 1: 2.1.1/16; 2.1.2/17] -/
def div (F : BaseField) (a b : Nat) : Nat := F.mul a (F.inv b)

def square (F : BaseField) (a : Nat) : Nat := F.mul a a

/-- An element of the prime field from a number, and of a binary one from the coefficients of a polynomial. -/
def ofNat : BaseField → Nat → Nat
  | .prime p, n => n % p
  | .binary _ f, n => BinaryPolynomial.mod n f

/-- The bytes of an element (see SEC 1, 2.3.5; SP 800-186, F.1; GB/T 32918.1, 4.2.5): a polynomial with the coefficient of the highest power first, which is how its number is
written. [GB/T 32918.1: Part 1, 3.1.3/7, 8; Part 1, 4.2.5/1 to 6; Part 1, A.2.1.1/3; SEC 1: 2.3.5/1, 4, 5, 11 to 13, 15, 17, 18, 20, 22, 23] -/
def encode (F : BaseField) (a : Nat) : ByteArray := ofNatBE F.bytes a

/-- The element of a string of bytes (see SEC 1, 2.3.6; GB/T 32918.1, 4.2.6), or `none` when it has another length or its number is no element. [SEC 1: 2.3.6/1, 5] -/
def decode (F : BaseField) (bytes : ByteArray) : Option Nat :=
  -- [GB/T 32918.1: Part 1, 4.2.6/3, 5; SEC 1: 2.3.6/6, 9, 15, 19, 20]
  let n := toNatBE bytes
  -- [GB/T 32918.1: Part 1, 4.2.6/1, 2, 4, 5; SEC 1: 2.1.2/3, 4; 2.3.6/4, 14, 16, 18, 21; C.1/45]
  if bytes.size = F.bytes ∧ n < F.order then some n else none

/-! ## Square roots, traces and quadratic equations -/

/-- The least i with t^(2^i) = 1, for i below m (see SP 800-186, E.3, step 5a). -/
def leastSquares (p : Nat) : (fuel : Nat) → (t i : Nat) → Nat
  | 0, _, i => i
  | fuel + 1, t, i => if t = 1 then i else leastSquares p fuel (t * t % p) (i + 1)

/-- Step 5 of the algorithm of Tonelli and Shanks. -/
def shanksRounds (p : Nat) : (fuel : Nat) → (x t m c : Nat) → Option Nat
  | 0, _, _, _, _ => none
  | fuel + 1, x, t, m, c =>
    if t = 1 then some x
    else
      let i := leastSquares p m t 0
      if i ≥ m then none
      else
        let b := Nat.powMod c (2 ^ (m - i - 1)) p
        shanksRounds p fuel (x * b % p) (t * b * b % p) i (b * b % p)

/-- A square root modulo an odd prime (see SP 800-186, E.3; GB/T 32918.1, B.1.4), or `none` for a number that has none. When p is 3 modulo 4 it's a power of the number; otherwise the
algorithm of Tonelli and Shanks finds it, with the least number that has none itself. [GB/T 32918.1: Part 1, B.1.4/1, 5, 6] -/
def rootModPrime (p n : Nat) : Option Nat :=
  -- [GB/T 32918.1: Part 1, B.1.4/2]
  if n = 0 then some 0
  -- [GB/T 32918.1: Part 1, B.1.4/7]
  else if p % 4 = 3 then
    -- [GB/T 32918.1: Part 1, B.1.4/8]
    let x := Nat.powMod n ((p + 1) / 4) p
    -- [GB/T 32918.1: Part 1, B.1.4/3, 4, 9, 10]
    if x * x % p = n then some x else none
  else
    let (s, q) := Number.split (p - 1)
    match (List.range 1000).find? fun (z : Nat) => Number.jacobi (z : Int) p == -1 with
    | none => none
    | some z => shanksRounds p (s + 1) (Nat.powMod n ((q + 1) / 2) p) (Nat.powMod n q p) s (Nat.powMod z q p)

/-- The square root of an element of a binary field, a^(2^(m-1)) (see SP 800-186, E.1). [SEC 1: 2.3.4/23] -/
def rootOfBinary (m f a : Nat) : Nat := BinaryPolynomial.squares m f (m - 1) a

/-- Tr(a) = a + a² + a⁴ + … + a^(2^(m-1)), which is 0 or 1 (see SP 800-186, E.2; GB/T 32918.1, B.1.5). [GB/T 32918.1: Part 1, B.1.5/1, 2, 6 to 10] -/
def trace (m f a : Nat) : Nat := (List.range (m - 1)).foldl (fun t _ => BinaryPolynomial.mulMod m f t t ^^^ a) a

/-- The half-trace a + a⁴ + a¹⁶ + … + a^(2^(m-1)) of a field with an odd m (see SP 800-186, E.2, step 3; GB/T 32918.1, B.1.5). [GB/T 32918.1: Part 1, B.1.5/11 to 17] -/
def halfTrace (m f a : Nat) : Nat := (List.range ((m - 1) / 2)).foldl (fun t _ => BinaryPolynomial.squares m f 2 t ^^^ a) a

/-- An element with the trace 1: one of the powers of x has it, for the trace of a sum is the sum of the traces and not always 0. [GB/T 32918.1: Part 1, B.1.6/21] -/
def withTrace (m f : Nat) : Option Nat := ((List.range m).map (1 <<< ·)).find? fun a => trace m f a == 1

/-- A solution of z² + z = w, or `none` when there is none (see SP 800-186, E.2; GB/T 32918.1, B.1.6: the half-trace for an odd m, and the algorithm for any basis otherwise). [GB/T 32918.1: Part 1, B.1.6/1, 4 to 7] -/
def solve (m f w : Nat) : Option Nat :=
  -- [GB/T 32918.1: Part 1, B.1.6/16]
  if m % 2 = 1 then
    -- [GB/T 32918.1: Part 1, B.1.6/17]
    let z := halfTrace m f w
    -- [GB/T 32918.1: Part 1, B.1.6/18, 19; SEC 1: 2.3.4/26]
    if BinaryPolynomial.mulMod m f z z ^^^ z = w then some z else none
  -- [GB/T 32918.1: Part 1, B.1.6/20, 21]
  else (withTrace m f).bind fun t =>
    let square := fun a => BinaryPolynomial.mulMod m f a a
    -- [GB/T 32918.1: Part 1, B.1.6/22 to 25]
    let (z, v) := (List.range (m - 1)).foldl (fun (z, v) _ => (square z ^^^ BinaryPolynomial.mulMod m f (square v) t, square v ^^^ w)) (0, w)
    -- [GB/T 32918.1: Part 1, B.1.6/26, 27; SEC 1: 2.3.4/26]
    if v ≠ 0 then none else some z

end BaseField

/-! ## Curves and points -/

/-- The parameters of a curve, T = (p, a, b, G, n, h) or (m, f(x), a, b, G, n, h) (see SEC 1, 3.1.1 and 3.1.2), with the seed that some have beside them: y² = x³ + a x + b over a prime
field (2.2.1), and y² + x y = x³ + a x² + b over a binary one (2.2.2), with a base point of the order n. -/
structure Domain where
  /-- [GB/T 32918.2: Part 2, 5.2/1; SEC 1: 3.1.1/1, 3; 3.1.2/2; 3.1.2.2.1/3] -/
  field : BaseField
  -- [GB/T 32918.1: Part 1, 5.2.1/4, 7; Part 1, 5.3.1/4, 7; GB/T 32918.2: Part 2, 5.2/3 to 5; SEC 1: 3.1.1/1, 3, 5; 3.1.1.1/11; 3.1.1.2.1/3; 3.1.2/2, 5; 3.1.2.1/14; 3.1.2.2.1/3; 4.1.1/6; 6.1.1/8]
  (a b gx gy n h : Nat)
  /-- [GB/T 32918.1: Part 1, 5.2.1/3; Part 1, 5.3.1/3; SEC 1: 3.1.1/8; 3.1.2/8] -/
  seed : Option ByteArray := none
deriving DecidableEq

/-- The point at infinity, or one with its coordinates. -/
inductive Point where
  /-- [GB/T 32918.1: Part 1, 3.2.1/5] -/
  | infinity
  | affine (x y : Nat)
deriving DecidableEq, Repr

namespace Domain

/-- The base point G. [GB/T 32918.2: Part 2, 5.2/4] -/
def base (T : Domain) : Point := .affine T.gx T.gy

/-- x³ + a x + b, or x³ + a x² + b for a binary field. -/
def right (T : Domain) (x : Nat) : Nat :=
  let F := T.field
  match F with
  -- [GB/T 32918.1: Part 1, 3.2.1/2; Part 1, 4.2.9/22; Part 1, A.1.2.2/1; Part 1, A.5.2/5; Part 1, C.2/1; GB/T 32918.2: Part 2, A.2/1; GB/T 32918.5: Part 5, A.2/1; SEC 1: 2.3.4/21; 3.1.1.1/12]
  | .prime _ => F.add (F.add (F.mul (F.square x) x) (F.mul T.a x)) T.b
  -- [GB/T 32918.1: Part 1, 3.2.2/2; Part 1, A.2.2.2/1; Part 1, C.3/1; GB/T 32918.2: Part 2, A.3/1; SEC 1: 2.2.2/3; 3.1.2/4; 3.1.2.1/15]
  | .binary _ _ => F.add (F.mul (F.square x) (F.add x T.a)) T.b

/-- Whether a point is one of the curve: its coordinates are elements of the field, and the equation holds for them (see SEC 1, 2.2.1 and 2.2.2; SP 800-186, D.1.1.1 and D.1.4.1). -/
def isOn (T : Domain) : Point → Bool
  -- [GB/T 32918.1: Part 1, 3.2.1/4; Part 1, 3.2.2/4, 5; Part 1, A.1.2.2/1; Part 1, A.2.2.2/1]
  | .infinity => true
  | .affine x y =>
    let F := T.field
    let left := match F with
      -- [GB/T 32918.1: Part 1, 3.2.1/2; Part 1, 5.2.2/9; Part 1, 6.2.1/5; Part 1, C.2/1; GB/T 32918.2: Part 2, A.2/1; GB/T 32918.5: Part 5, A.2/1; SEC 1: 3.1.1.1/12; 3.1.1.2.1/13; 3.2.3.1/9]
      | .prime _ => F.square y
      -- [GB/T 32918.1: Part 1, 3.2.2/2; Part 1, 4.2.9/24, 25; Part 1, 5.3.2/9; Part 1, 6.2.2/5; Part 1, A.2.2.2/1; Part 1, C.3/1; GB/T 32918.2: Part 2, A.3/1; SEC 1: 2.2.2/3; 3.1.2/4; 3.1.2.1/15; 3.1.2.2.1/15; 3.2.2.1/12; 3.2.3.1/12]
      | .binary _ _ => F.add (F.square y) (F.mul x y)
    -- [GB/T 32918.1: Part 1, 3.2.1/4; Part 1, 3.2.2/4; Part 1, 6.2.1/4; Part 1, 6.2.2/4; Part 1, A.1.2.2/1; Part 1, A.2.2.2/1; SEC 1: 3.2.2.1/8, 11; 3.2.3.1/8]
    decide (x < F.order) && decide (y < F.order) && left == T.right x

/-- The point that is added to another one to give the point at infinity: (x, -y), or (x, x + y) for a binary field (see SEC 1, 2.2.1 and 2.2.2, rule 3; SP 800-186, A.1.1 and
A.2.1). -/
def neg (T : Domain) : Point → Point
  | .infinity => .infinity
  | .affine x y => .affine x (match T.field with
    -- [GB/T 32918.1: Part 1, 3.2.3.1/4; Part 1, A.1.2.2/5; SEC 1: 2.2.1/20]
    | .prime _ => T.field.neg y
    -- [GB/T 32918.1: Part 1, 3.2.3.2/4; Part 1, A.2.2.2/5; SEC 1: 2.2.2/19, 20]
    | .binary _ _ => x ^^^ y)

/-- The sum of two points (see SEC 1, 2.2.1 and 2.2.2; SP 800-186, A.1.1 and A.2.1; GB/T 32918.1, 3.2.3.1 and 3.2.3.2). [SEC 1: 2.2.2/29] -/
def add (T : Domain) : Point → Point → Point
  -- [GB/T 32918.1: Part 1, 3.2.3.1/2, 3; Part 1, 3.2.3.2/2, 3; Part 1, A.1.2.2/3, 4; Part 1, A.2.2.2/3, 4; SEC 1: 2.2.2/13, 16]
  | .infinity, q => q
  -- [GB/T 32918.1: Part 1, 3.2.3.1/3; Part 1, 3.2.3.2/3; Part 1, A.1.2.2/4; Part 1, A.2.2.2/4; SEC 1: 2.2.2/16]
  | p, .infinity => p
  | .affine x1 y1, .affine x2 y2 =>
    let F := T.field
    if x1 = x2 then
      -- [GB/T 32918.1: Part 1, 3.2.3.1/4; Part 1, 3.2.3.2/4; Part 1, A.1.2.2/5, 6, 10; Part 1, A.2.2.2/5, 6; SEC 1: 2.2.2/19, 26]
      if T.neg (.affine x2 y2) = .affine x1 y1 then .infinity
      -- [GB/T 32918.1: Part 1, A.1.2.2/6]
      else match F with
        | .prime _ =>
          -- [GB/T 32918.1: Part 1, 3.2.3.1/8; Part 1, A.1.2.2/10]
          let l := F.div (F.add (F.mul (F.ofNat 3) (F.square x1)) T.a) (F.add y1 y1)
          -- [GB/T 32918.1: Part 1, 3.2.3.1/7; Part 1, A.1.2.2/7]
          let x3 := F.sub (F.square l) (F.add x1 x1)
          -- [GB/T 32918.1: Part 1, 3.2.3.1/7; Part 1, A.1.2.2/7]
          .affine x3 (F.sub (F.mul l (F.sub x1 x3)) y1)
        -- [GB/T 32918.1: Part 1, A.2.2.2/10]
        | .binary _ _ =>
          -- [GB/T 32918.1: Part 1, 3.2.3.2/8; Part 1, A.2.2.2/12; SEC 1: 2.2.2/26, 28]
          let l := F.add x1 (F.div y1 x1)
          -- [GB/T 32918.1: Part 1, 3.2.3.2/7; Part 1, A.2.2.2/11; SEC 1: 2.2.2/28]
          let x3 := F.add (F.add (F.square l) l) T.a
          -- [GB/T 32918.1: Part 1, 3.2.3.2/7; Part 1, A.2.2.2/11; SEC 1: 2.2.2/28]
          .affine x3 (F.add (F.square x1) (F.mul (F.add l 1) x3))
    else match F with
      -- [GB/T 32918.1: Part 1, A.1.2.2/9]
      | .prime _ =>
        -- [GB/T 32918.1: Part 1, 3.2.3.1/6; Part 1, A.1.2.2/9]
        let l := F.div (F.sub y2 y1) (F.sub x2 x1)
        -- [GB/T 32918.1: Part 1, 3.2.3.1/5; Part 1, A.1.2.2/7]
        let x3 := F.sub (F.sub (F.square l) x1) x2
        -- [GB/T 32918.1: Part 1, 3.2.3.1/5; Part 1, A.1.2.2/7]
        .affine x3 (F.sub (F.mul l (F.sub x1 x3)) y1)
      | .binary _ _ =>
        -- [GB/T 32918.1: Part 1, 3.2.3.2/6; Part 1, A.2.2.2/8; SEC 1: 2.2.2/22, 24]
        let l := F.div (F.add y1 y2) (F.add x1 x2)
        -- [GB/T 32918.1: Part 1, 3.2.3.2/5; Part 1, A.2.2.2/7; SEC 1: 2.2.2/24]
        let x3 := F.add (F.add (F.add (F.add (F.square l) l) x1) x2) T.a
        -- [GB/T 32918.1: Part 1, 3.2.3.2/5; Part 1, A.2.2.2/7; SEC 1: 2.2.2/24]
        .affine x3 (F.add (F.add (F.mul l (F.add x1 x3)) x3) y1)

/-- The multiple by the lowest `i` bits of k, after what is there of the others. -/
def mulRounds (T : Domain) (k : Nat) (q : Point) : (i : Nat) → (sum : Point) → Point
  -- [GB/T 32918.1: Part 1, A.3.2/9]
  | 0, sum => sum
  -- [GB/T 32918.1: Part 1, A.3.2/7]
  | i + 1, sum =>
    -- [GB/T 32918.1: Part 1, A.3.2/8; SEC 1: 2.2.2/32]
    let sum := T.add sum sum
    -- [GB/T 32918.1: Part 1, A.3.2/8; SEC 1: 2.2.2/32]
    mulRounds T k q i (if k.testBit i then T.add sum q else sum)

/-- [k]Q, by doubling and adding (see SEC 1, 2.2.1; GB/T 32918.1, 3.2.4 and A.3.2, the first algorithm). [GB/T 32918.1: Part 1, A.3.1/1, 3, 4; Part 1, A.3.2/4 to 7; SEC 1: 2.2.2/32, 33] -/
def mul (T : Domain) (k : Nat) (q : Point) : Point := T.mulRounds k q (Number.len k) .infinity

/-! ## Strings of bytes -/

/-- How a point is written: with both coordinates, with x and one bit of y, or with both coordinates and that bit (see SEC 1, 2.3.3; GB/T 32918.1, 4.1 and 4.2.8, which has the
third form too). -/
inductive Form where
  | uncompressed
  | compressed
  | hybrid
deriving DecidableEq, Repr

/-- The bit that stands for y: whether y is odd, or for a binary field the lowest coefficient of y / x, and 0 for x = 0 (see SEC 1, 2.3.3, step 2.2; SP 800-186, D.2.1 and D.2.2;
GB/T 32918.1, A.5.2 and A.5.3). -/
def bitOf (T : Domain) (x y : Nat) : Nat :=
  match T.field with
  -- [GB/T 32918.1: Part 1, A.5.2/2, 3; SEC 1: 2.3.3/19]
  | .prime _ => y % 2
  -- [GB/T 32918.1: Part 1, A.5.3/1, 2; SEC 1: 2.3.3/21]
  | .binary _ _ => if x = 0 then 0 else T.field.div y x % 2

/-- The bytes of a point (see SEC 1, 2.3.3; GB/T 32918.1, 4.2.8). [SEC 1: 2.3.3/1, 4, 5] -/
def encode (T : Domain) (form : Form) : Point → ByteArray
  -- [GB/T 32918.1: Part 1, 4.1/7; SEC 1: 2.3.3/6]
  | .infinity => ByteArray.empty.push 0
  -- [GB/T 32918.1: Part 1, 4.2.8/1]
  | .affine x y =>
    let F := T.field
    -- [GB/T 32918.1: Part 1, 4.2.8/6, 15; SEC 1: 2.3.3/17]
    let bit := UInt8.ofNat (T.bitOf x y)
    -- [GB/T 32918.1: Part 1, 4.1/8]
    match form with
    -- [GB/T 32918.1: Part 1, 4.1/10; Part 1, 4.2.8/2, 9 to 12; SEC 1: 2.3.3/2, 6, 26, 28, 30]
    | .uncompressed => ByteArray.empty.push 4 ++ F.encode x ++ F.encode y
    -- [GB/T 32918.1: Part 1, 4.1/9; Part 1, 4.2.8/3 to 5, 7, 8; Part 1, A.5.2/3; SEC 1: 2.3.3/2, 6, 13, 15, 23]
    | .compressed => ByteArray.empty.push (2 + bit) ++ F.encode x
    -- [GB/T 32918.1: Part 1, 4.1/11; Part 1, 4.2.8/2, 13, 14, 16, 17]
    | .hybrid => ByteArray.empty.push (6 + bit) ++ F.encode x ++ F.encode y

/-- The point with this x whose y has this bit (see SEC 1, 2.3.4, step 2.4; SP 800-186, D.2.1 and D.2.2; GB/T 32918.1, A.5.2 and A.5.3), or `none` when there is none. When y is 0,
only an even one is there. -/
def withX (T : Domain) (x bit : Nat) : Option Point :=
  match T.field with
  -- [GB/T 32918.1: Part 1, A.5.2/1, 4 to 7; SEC 1: 2.3.4/21]
  | .prime p => (BaseField.rootModPrime p (T.right x)).bind fun y =>
    -- [GB/T 32918.1: Part 1, A.5.2/8; SEC 1: 2.3.4/21]
    if y % 2 = bit then some (.affine x y) else if y = 0 then none else some (.affine x (p - y))
  | .binary m f =>
    let F := T.field
    -- [GB/T 32918.1: Part 1, A.5.3/4, 5; SEC 1: 2.3.4/23]
    if x = 0 then some (.affine 0 (BaseField.rootOfBinary m f T.b))
    else
      -- [GB/T 32918.1: Part 1, A.5.3/6; SEC 1: 2.3.4/25]
      let beta := F.add (F.add x T.a) (F.mul T.b (F.square (F.inv x)))
      -- [GB/T 32918.1: Part 1, A.5.3/5, 7 to 10; SEC 1: 2.3.4/25, 26]
      (BaseField.solve m f beta).map fun z => .affine x (F.mul x (if z % 2 = bit then z else z ^^^ 1))

/-- The point of a string of bytes (see SEC 1, 2.3.4; GB/T 32918.1, 4.2.9), or `none` when it is of no point of the curve. `allowHybrid` says whether the third form is one. [SEC 1: 2.3.4/1, 5; C.2/37] -/
def decode (T : Domain) (bytes : ByteArray) (allowHybrid : Bool := false) : Option Point :=
  let F := T.field
  let l := F.bytes
  let first := (bytes[0]?).getD 0
  -- [SEC 1: 2.3.4/4]
  if bytes.size = 1 then if first = 0 then some .infinity else none
  -- [GB/T 32918.1: Part 1, 4.2.9/2; SEC 1: 2.3.4/4, 9]
  else if bytes.size = l + 1 then
    -- [GB/T 32918.1: Part 1, 4.2.9/4 to 11; SEC 1: 2.3.4/2, 11, 13, 14, 16, 17, 19]
    if first = 2 ∨ first = 3 then (F.decode (bytes.extract 1 bytes.size)).bind (T.withX · (first.toNat - 2)) else none
  -- [GB/T 32918.1: Part 1, 4.2.9/1, 12; SEC 1: 2.3.4/4, 29]
  else if bytes.size = 2 * l + 1 then do
    -- [GB/T 32918.1: Part 1, 4.2.9/4, 5; SEC 1: 2.3.4/2, 31, 36, 37]
    let x ← F.decode (bytes.extract 1 (l + 1))
    -- [GB/T 32918.1: Part 1, 4.2.9/4, 15, 20; SEC 1: 2.3.4/2, 31, 39, 40]
    let y ← F.decode (bytes.extract (l + 1) bytes.size)
    -- [GB/T 32918.1: Part 1, 4.2.9/13, 16, 17, 21; SEC 1: 2.3.4/33]
    let isForm := first = 4 ∨ allowHybrid ∧ (first = 6 ∨ first = 7) ∧ T.bitOf x y = first.toNat - 6
    -- [GB/T 32918.1: Part 1, 4.2.9/3, 14, 18, 22 to 26; SEC 1: 2.3.4/34, 42]
    if isForm ∧ T.isOn (.affine x y) then some (.affine x y) else none
  else none

/-! ## Keys -/

/-- The cofactor by the order of the field and that of the base point, ⌊(√q + 1)² / n⌋, where (√q + 1)² is q + 1 + √(4 q) (see SEC 1, 3.1.1.2.1, step 6, and 3.1.2.2.1, step 7). [GB/T 32918.1: Part 1, 5.2.2/12; Part 1, 5.3.2/12; SEC 1: 3.1.1.2.1/16; 3.1.2.2.1/18; C.2/25] -/
def cofactorOf (q n : Nat) : Nat := (q + 1 + Number.root (4 * q)) / n

/-- Whether a point can be a public key: one of the curve and not at infinity, whose multiple by n is (see SEC 1, 3.2.2.1; SP 800-186, D.1.1.2 and D.1.4.2; SP 800-56A, 5.6.2.3.3;
GB/T 32918.1, 6.2.1 and 6.2.2). [GB/T 32918.1: Part 1, 6.2.1/1 to 7; Part 1, 6.2.2/1 to 7; SEC 1: 3.2.2/3, 6; 3.2.2.1/1 to 3, 6, 8, 11, 12, 14, 16; 4.1.2/7; 6.1.2/11, 13] -/
def isPublicKey (T : Domain) (q : Point) : Bool := q != .infinity && T.isOn q && T.mul T.n q == .infinity

/-- The same without the multiple by n (see SEC 1, 3.2.3.1; SP 800-56A, 5.6.2.3.4). [SEC 1: 3.2.3/6, 9; 3.2.3.1/1 to 3, 6, 8, 9, 12, 14; 6.1.2/11, 13] -/
def isPublicKeyInPart (T : Domain) (q : Point) : Bool := q != .infinity && T.isOn q

/-- The public key of a private one from 1 to n - 1 (see SEC 1, 3.2.1; FIPS 186-5, 6.2.1; GB/T 32918.1, 6.1). [GB/T 32918.1: Part 1, 6.1/4; GB/T 32918.2: Part 2, 5.3/1, 2; Part 2, A.2/19 to 22; Part 2, A.3/16 to 20; GB/T 32918.5: Part 5, A.2/15 to 17; SEC 1: 3.2/2; 3.2.1/8; 4.1.2/3; 6.1.2/3, 6] -/
def publicKey (T : Domain) (d : Nat) : Option Point := if 0 < d ∧ d < T.n then some (T.mul d T.base) else none

/-- The x-coordinate that both sides compute (see SEC 1, 3.3.1; SP 800-56A, 5.7.1.2 with a cofactor of 1), or `none` when the point is at infinity. With `cofactor`, the private key is
first multiplied by h (see SEC 1, 3.3.2; SP 800-56A, 5.7.1.2). [SEC 1: 3.3.1/1, 4, 6, 8, 9; 3.3.2/1, 4, 6, 8, 9] -/
def agree (T : Domain) (d : Nat) (q : Point) (cofactor : Bool := false) : Option ByteArray :=
  -- [SEC 1: 3.3.1/12; 3.3.2/12; 6.1.1/6; 6.1.3/13, 15]
  match T.mul (if cofactor then T.h * d else d) q with
  -- [SEC 1: 3.3.1/14; 3.3.2/14; 6.1.3/14]
  | .infinity => none
  -- [SEC 1: 3.3.1/16; 3.3.2/16; 6.1.3/17]
  | .affine x _ => some (T.field.encode x)

/-- What party U of the (Cofactor) Ephemeral Unified Model does (SP 800-56A, 6.1.2.2): it "shall execute the following actions to a) establish a shared secret value Z with party V, and b) derive secret keying material from Z". "Generate an ephemeral
key pair (d_{e,U,} Q_{e,U}) from the domain parameters D", of which d is given; "Send the public key Q_{e,U} to party V. Receive an ephemeral public key Q_{e,V} (purportedly) from party V", which is `exchange`; "Verify that Q_{e,V} is a valid
ephemeral public key for the parameters D as specified in Section 5.6.2.3"; "Use the ECC CDH primitive in Section 5.7.1.2 to derive a shared secret Z from the set of domain parameters D, party U’s ephemeral private key d_{e,U}, and party V’s
ephemeral public key Q_{e,V}"; and "Use the agreed-upon key-derivation method to derive secret keying material with the specified length from the shared secret value Z and other input", which is `method`. `none` is the error indicator, wherever it
comes from. Party V does the same. [SEC 1: 6.1.1/3, 4; 6.1.3/1, 7, 9, 10] -/
def ephemeralUnified (T : Domain) (d : Nat) (exchange : Point → Option Point) (method : ByteArray → Option ByteArray) : Option ByteArray := do
  -- [SEC 1: 6.1.2/9]
  let theirs ← exchange (← T.publicKey d)
  guard (T.isPublicKey theirs)
  -- [SEC 1: 6.1.3/19 to 21]
  method (← T.agree d theirs (cofactor := true))

end Domain

/-! ## ECDSA -/

namespace Ecdsa

/-- A signature of the number e of a digest with the private key d and the number k (see FIPS 186-5, 6.4.1, steps 3 to 12; SEC 1, 4.1.3, steps 1 to 6), or `none` when d or k is not
from 1 to n - 1, or when r or s is 0 and another k has to be drawn. The order has to be a prime (see SEC 1, 3.1.1 and 3.1.2), so that every number below it has an inverse; an even one, as
the two groups of RFC 2409 have, gives no signatures. -/
def signNumber (T : Domain) (e d k : Nat) : Option (Nat × Nat) :=
  -- [SEC 1: 4.1.3/6]
  if T.n % 2 = 1 ∧ 0 < d ∧ d < T.n ∧ 0 < k ∧ k < T.n then
    -- [SEC 1: 4.1.3/6]
    match T.mul k T.base, Number.inverse k T.n with
    | .affine x _, some inverse =>
      -- [SEC 1: 4.1.3/8, 10]
      let r := T.field.integer x % T.n
      -- [SEC 1: 4.1.3/27]
      let s := inverse * (e + r * d) % T.n
      -- [SEC 1: 4.1.3/10, 28, 30]
      if r = 0 ∨ s = 0 then none else some (r, s)
    | _, _ => none
  else none

/-- Whether (r, s) is a signature of the number e of a digest by the public key Q (see FIPS 186-5, 6.4.2, steps 1 and 4 to 9; SEC 1, 4.1.4). -/
def verifyNumber (T : Domain) (e : Nat) (q : Point) (r s : Nat) : Bool :=
  -- [SEC 1: 4.1.4/12]
  if T.n % 2 = 1 ∧ 0 < r ∧ r < T.n ∧ 0 < s ∧ s < T.n then
    -- [SEC 1: 4.1.4/28]
    match Number.inverse s T.n with
    | none => false
    -- [SEC 1: 4.1.4/28, 29]
    | some w => match T.add (T.mul (e * w % T.n) T.base) (T.mul (r * w % T.n) q) with
      -- [SEC 1: 4.1.4/30]
      | .infinity => false
      -- [SEC 1: 4.1.4/32, 33, 35]
      | .affine x _ => T.field.integer x % T.n == r
  -- [SEC 1: 4.1.4/35]
  else false

/-- [SEC 1: 4.1.1/3, 4; 4.1.3/1 to 3, 12 to 14] -/
def sign (T : Domain) (hash : Hash) (d k : Nat) (message : ByteArray) : Option (Nat × Nat) := signNumber T (Crypto.Ecdsa.leftmostBits T.n (hash.digest message)) d k

/-- [SEC 1: 4.1.1/10; 4.1.2/6; 4.1.4/1, 4, 6, 9, 14 to 16] -/
def verify (T : Domain) (hash : Hash) (q : Point) (message : ByteArray) (r s : Nat) : Bool := verifyNumber T (Crypto.Ecdsa.leftmostBits T.n (hash.digest message)) q r s

end Ecdsa

end Crypto.Ec
