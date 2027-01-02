import Crypto.Curve.Ed25519
import Crypto.Curve.Ed448
import Crypto.Curve.Parameters
import Crypto.Curve.Shapes
import Crypto.Curve.Sm2
import Crypto.Curve.Sm2Numbers
import Crypto.Curve.X25519
import Crypto.Curve.X448
import Crypto.Dsa.Parameters
import Crypto.Number.PrimeGeneration
import Crypto.Number.Secrets
import Crypto.Test.Curves

/-!
# Parameters, other shapes, and computations with numbers

Which curves are valid by SEC 1 and by GB/T 32918.1, what a seed gives, how the points of Montgomery's and Edwards' curves add up beside the ladders of RFC 7748 and the curve of RFC 8032, and each computation that the texts have for numbers,
by another way to the same result.
-/

namespace Crypto.Test.Parameters

open Crypto.Ec Crypto.Number

/-- A test for primes by these bases, which tells all numbers here apart. -/
def isPrime (w : Nat) : Draws Bool := pure (2 ≤ w && ([2, 3, 5, 7, 11, 13] : List Nat).all fun a => a % w == 0 || let (b, m) := split (w - 1); w == 2 || !isWitness w b m (a % w))

def holds (own : Draws Bool) : Bool := own.from? [] == some true

/-! ## Curves -/

/-- The level of a field by its size alone: that of its prime's length, or the one between whose double and the next one's double the degree is. -/
def levelOf : BaseField → Option Nat
  | .prime p => (levels.find? fun (_, bits, _) => len p == bits).map (·.1)
  | .binary m f => if (binaryFields.lookup m).any (·.contains f) then (levels.find? fun (level, _, next) => 2 * level < m && m < 2 * next).map (·.1) else none

/-- Whether each of these curves is valid at the level of its field and at no other: so many, of which so many have no level. -/
def areValid (all : List Domain) (many without : Nat) : Bool :=
  all.all (fun T => levels.all fun (level, _) => holds (T.isValid level isPrime) == (levelOf T.field == some level)) && all.length == many && (all.filter fun T => (levelOf T.field).isNone).length == without

/-- spec 063 FR19: each curve of SEC 2, SP 800-186 and the Chinese standard is valid at the level of its field, and at no other; and none is at any level whose field has none, as those of Brainpool with 160, 320 and 512 bits. -/
def curves_are_valid (_ : Unit) : Bool := areValid (Sec2.curves.map (·.domain)) 20 0
@[inherit_doc curves_are_valid] def other_curves_are_valid (_ : Unit) : Bool := areValid ((Sp800186.curves ++ Sm2.curves ++ Brainpool.curves).map (·.domain)) 27 6

/-- P-256 with one thing changed. -/
def changed (change : Domain → Domain) : Domain := change Sp800186.p256.domain

/-- spec 063 FR19: each check by itself: with one parameter that is wrong a curve isn't valid, whichever it is. -/
def each_parameter_is_checked (_ : Unit) : Bool :=
  let T := Sp800186.p256.domain
  let K := (Sp800186.curves.find? (·.name == "K-233")).map (·.domain)
  let wrong : List Domain := [
    changed fun T => { T with a := T.a + T.field.order }, changed fun T => { T with b := T.b + T.field.order }, changed fun T => { T with gx := T.gx + T.field.order }, changed fun T => { T with gy := T.gy + T.field.order },
    changed fun T => { T with gy := T.gy + 1 }, changed fun T => { T with n := T.n + 2 }, changed fun T => { T with n := 3 * T.n }, changed fun T => { T with h := 2 }, changed fun T => { T with h := 0 }, changed fun T => { T with n := 0 }]
  holds (T.isValid 128 isPrime) && wrong.all (fun own => !holds (own.isValid 128 isPrime) && !holds (own.isValidForSm2 isPrime)) &&
    K.any fun K => holds (K.isValid 112 isPrime) && !holds ({ K with b := 0 }.isValid 112 isPrime) && !holds ({ K with h := 2 }.isValid 112 isPrime) && holds (K.isValidForSm2 isPrime) &&
      !holds ({ K with h := 2 }.isValidForSm2 isPrime) && holds ({ K with h := 2 }.isValidForSm2 isPrime (checksCofactor := false))

/-- A curve of 192 bits with as many points as its prime says, y² = x³ + 3 (found with 4 p = 1 + 3 V²), on which logarithms are sums. -/
def anomalous : Domain :=
  let p := 0xc0000000000000000000002b800000000000000000000277
  { field := .prime p, a := 0, b := 3, gx := 1, gy := 2, n := p, h := 1 }

/-- A curve of 192 bits with p + 1 points, y² = x³ + x for a p that is 3 modulo 4, whose logarithms go to the field of p² elements: p² is 1 modulo n. -/
def supersingular : Domain :=
  { field := .prime 0x800000000000000000000000000000000000000000013ee3, a := 1, b := 0, gx := 0x0fd0cbf968535c3e721f7ae7b0ead6a27323638dc9febd44, gy := 0x39801ef6511fea6d1afefbb8f624b6909df363103dfc4ecb
    n := 0x200000000000000000000000000000000000000000004fb9, h := 4 }

/-- spec 063 FR19: the two classes of curves with easy logarithms are refused for that alone: all other checks hold, the first one has the order p, and for the second p² is 1 modulo n. -/
def weak_curves_are_refused (_ : Unit) : Bool :=
  [anomalous, supersingular].all (fun T => T.isSmooth && T.isOn T.base && T.mul T.n T.base == .infinity && holds (isPrime T.n) && T.h == Domain.cofactorOf T.field.order T.n && holds (T.field.isFor 80 isPrime) &&
    !holds (T.isValid 80 isPrime) && !holds (T.isValidForSm2 isPrime)) &&
  anomalous.n == anomalous.field.order && supersingular.field.order ^ 2 % supersingular.n == 1 && hasLargeDegree 2 7 2 1 && !hasLargeDegree 2 7 3 1

/-- The curves of OpenSSL's whose b comes of the seed in a normal basis, which isn't here, or reversed, as the texts say of them. -/
def otherwise : List String := ["sect163r1", "sect163r2", "sect193r1", "sect193r2", "sect233r1", "sect283r1", "sect409r1", "sect571r1", "wap-wsg-idm-ecid-wtls3", "wap-wsg-idm-ecid-wtls5", "wap-wsg-idm-ecid-wtls11", "wap-wsg-idm-ecid-wtls10"]

/-- spec 063 FR19: b comes of the seed with SHA-1 on each curve that has one, over a prime field with its negative as the other root, and it doesn't come of it with SHA-256 or of another seed. -/
def seeds_fit (_ : Unit) : Bool :=
  let all := (OpenSsl.curves.filter fun (name, T) => T.seed.isSome && !otherwise.contains name)
  10 ≤ all.length && all.all fun (_, T) =>
    let own := coefficients T.field .sha1 (T.seed.getD .empty) T.a
    T.isOfSeed == some true && T.isOfSeed .sha256 == some false && { T with seed := T.seed.map fun (seed : ByteArray) => seed.push 0 }.isOfSeed == some false &&
      match T.field with
      | .prime p => own.length == 2 && own.sum == p
      | .binary .. => own.length == 1

/-- spec 063 FR19: a base point from a seed is a point of the order n, and another one for another seed. The one of P-256 and the seed 00 01 … 13 with SHA-256 was computed by a program of a few lines beside this one. -/
def base_points_of_seeds (_ : Unit) : Bool :=
  let T := Sp800186.p256.domain
  let seed := tabulate 20 (·.toUInt8)
  let K := (Sp800186.curves.find? (·.name == "K-233")).map (·.domain)
  T.baseOfSeed .sha256 seed 100 == some (.affine 0x39397abf2a47bafb324816912c42465f95cc8102cd5e51adbd65fd0365b40f03 0x6ce6077c82b8c13342702086f2a56b51c813aa646b35527b357ac9338700be06) && T.baseOfSeed .sha256 (seed.push 0) 100 != T.baseOfSeed .sha256 seed 100 && T.baseOfSeed .sha256 seed 0 == none &&
    K.any fun K => (K.baseOfSeed .sha256 seed 100).any K.isPublicKey

/-- The points of a curve over a small field, with the one at infinity. -/
def pointsOf (T : Domain) : List Point :=
  let all := List.range T.field.order
  .infinity :: all.flatMap fun x => (all.filter fun y => T.isOn (.affine x y)).map (.affine x)

/-- The smooth curves over a field. -/
def curvesOver (field : BaseField) : List Domain :=
  let all := List.range field.order
  (all.flatMap fun a => all.map fun b => { field, a, b, gx := 0, gy := 0, n := 1, h := 1 : Domain }).filter Domain.isSmooth

/-- spec 063 FR3: what SEC 1, 2.2.1 and 2.2.2 say of the rule of sums: the points of every curve over the fields of 5, 7, 8 and 16 elements, and of one of each over 11 and 13, are an abelian group by the rule of sums: sums stay on the curve, the one at infinity changes nothing, every point has its inverse, and neither the
order of two points nor the brackets around three change a sum. -/
def points_are_a_group (_ : Unit) : Bool :=
  let f := BinaryPolynomial.ofExponents
  let all := [.prime 5, .prime 7, .binary 3 (f [3, 1, 0])].flatMap curvesOver ++ ((curvesOver (.binary 4 (f [4, 1, 0]))).filter fun T => T.a < 2) ++ [.prime 11, .prime 13].flatMap fun F => (curvesOver F).take 12
  100 ≤ all.length && all.all fun T =>
    let own := pointsOf T
    let sums := own.toArray.map fun p => own.toArray.map (T.add p)
    let place (p : Point) : Nat := (own.idxOf? p).getD own.length
    let table := sums.map (·.map place)
    let at_ (i j : Nat) : Nat := (table[i]!)[j]!
    let n := own.length
    (List.range n).all fun i => at_ 0 i == i && at_ i (place (T.neg (own.getD i .infinity))) == 0 && (List.range n).all fun j => at_ i j < n && at_ i j == at_ j i &&
      (List.range n).all fun k => at_ (at_ i j) k == at_ i (at_ j k)

/-- y² = x³ + x + 1 over the field of 19 elements. -/
def over19 : Domain := { field := .prime 19, a := 1, b := 1, gx := 10, gy := 2, n := 21, h := 1 }

/-- spec 063 FR3: the example of a curve over 19 elements (see GB/T 32918.1, A.1.2.2): its 21 points, one sum and one point twice. -/
def curve_over_19 : Bool :=
  (pointsOf over19).drop 1 == ([(0, 1), (0, 18), (2, 7), (2, 12), (5, 6), (5, 13), (7, 3), (7, 16), (9, 6), (9, 13), (10, 2), (10, 17), (13, 8), (13, 11), (14, 2), (14, 17), (15, 3), (15, 16), (16, 3), (16, 16)].map fun (x, y) => .affine x y) &&
    over19.add (.affine 10 2) (.affine 9 6) == .affine 16 3 && over19.add (.affine 10 2) (.affine 10 2) == .affine 15 16 && over19.mul 2 (.affine 10 2) == .affine 15 16
#guard curve_over_19

/-! ## Montgomery's and Edwards' curves -/

/-- Numbers of every size for multiples. -/
def scalars : List Nat := [1, 2, 3, 8, 9, 0x1234567, 2 ^ 251 - 3, 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5]

/-- The u-coordinate of a point, 0 for the one at infinity. -/
def uOf : Point → Nat | .infinity => 0 | .affine u _ => u

/-- spec 063 FR3: the three curves that SP 800-186 prints beside edwards448 hold together, their base points are public keys, and one that is not on the curve, one of small order and the neutral one are none. -/
def other_shapes_hold (_ : Unit) : Bool :=
  let (M, W) := (Sp800186.curve25519, Sp800186.curve448)
  let (E, G) := (Sp800186.edwards25519, Sp800186.edwards448)
  holds (isPrime M.domain.n) && holds (isPrime W.domain.n) && holds (isPrime E.domain.n) && [M, W].all (fun own => own.again.all Curves.isAgain && own.domain.isPublicKey own.domain.base && !own.domain.isPublicKey .infinity && own.domain.isOn (.affine 0 0) && own.domain.isPublicKeyInPart (.affine 0 0) && !own.domain.isPublicKey (.affine 0 0) &&
    !own.domain.isPublicKeyInPart (.affine own.domain.gu (own.domain.gv + 1)) && !own.domain.isOn (.affine (own.domain.gu + own.domain.p) own.domain.gv)) &&
  [E, G].all fun own => own.again.all Curves.isAgain && own.domain.isPublicKey own.domain.base && !own.domain.isPublicKey Edwards.zero && own.domain.isPublicKeyInPart (0, own.domain.p - 1) && !own.domain.isPublicKey (0, own.domain.p - 1) &&
    !own.domain.isPublicKeyInPart (own.domain.gx, own.domain.gy + 1)

/-- spec 063 FR3: multiples by the rule of sums are those of RFC 7748's ladders, whatever the point's other coordinate is, and multiples on edwards25519 those of RFC 8032's curve; sums with the inverse are neutral. -/
def multiples_agree (_ : Unit) : Bool :=
  let (M, W, E) := (Sp800186.curve25519.domain, Sp800186.curve448.domain, Sp800186.edwards25519.domain)
  scalars.all fun k =>
    -- The ladder clears and sets some bits of its number first, and this is one that it leaves as it is.
    let (k1, k2) := (2 ^ 254 + 8 * (k % 2 ^ 251), 2 ^ 447 + 4 * k)
    X25519.derive (ofNatLE 32 k1) (ofNatLE 32 9) == some (ofNatLE 32 (uOf (M.mul k1 M.base))) && X448.derive (ofNatLE 56 k2) (ofNatLE 56 5) == some (ofNatLE 56 (uOf (W.mul k2 W.base))) &&
      E.mul k E.base == (let q := Ed25519.mul k Ed25519.B; (q.x.val, q.y.val)) && M.add (M.mul k M.base) (M.neg (M.mul k M.base)) == .infinity && E.add (E.mul k E.base) (E.neg (E.mul k E.base)) == Edwards.zero &&
      M.mul (k + 1) M.base == M.add (M.mul k M.base) M.base && W.mul (k + 1) W.base == W.add (W.mul k W.base) W.base && E.mul (k + 1) E.base == E.add (E.mul k E.base) E.base

/-- The curve of RFC 7748, 4.2 to which curve448 is birationally equivalent, with the base point that stands there. -/
def ofCurve448 : Edwards where
  p := 2 ^ 448 - 2 ^ 224 - 1
  a := 1
  d := 611975850744529176160423220965553317543219696871016626328968936415087860042636474891785599283666020414768678979989378147065462815545017
  gx := 345397493039729516374008604150537410266655260075183290216406970281645695073672344430481787759340633221708391583424041788924124567700732
  gy := 363419362147803445274661903944002267176820680343659030140745099590306164083365386343198191849338272965044442230921818680526749009182718
  n := 2 ^ 446 - 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d
  h := 4

/-- sqrt(-486664) and sqrt(156324), each the root that takes the one base point to the other. For curve25519 it's the α of SP 800-186, B.1. -/
def roots : Nat × Nat :=
  (51042569399160536130206135233146329284152202253034631822681833788666877215207, 197888467295464439538354009753858038256835152591059802148199779196087404232002515713604263127793030747855424464185691766453844835192428)

/-- spec 063 FR3: RFC 7748's maps, in both directions. Between curve25519 and edwards25519 they take multiples of one base point to those of the other, and back; with the other root they do so for the other v, which erratum 4730 gives the base point. The 4-isogeny from edwards448 takes its multiples to those of curve448's base point, and
the one to it gives four times as many, for the two together are [4]. The map to the other curve takes the base point to the one that stands there, a sum to the sum and the point (0, -1), and back what it was. -/
def maps_of_rfc7748 (_ : Unit) : Bool :=
  let (M, W) := (Sp800186.curve25519.domain, Sp800186.curve448.domain)
  let (E, G, C) := (Sp800186.edwards25519.domain, Sp800186.edwards448.domain, ofCurve448)
  let (root, other) := roots
  let half := (0, C.p - 1)
  root * root % M.p == M.p - 486664 && other * other % W.p == 156324 &&
  M.base == .affine 9 14781619447589544791020593568409986887264606134616475288964881837755586237401 && M.neg M.base == .affine 9 43114425171068552920764898935933967039370386198203806730763910166200978582548 &&
  [(root, M.base), (M.p - root, M.neg M.base)].all (fun (root, P) => toEdwards25519 M.field root P == E.base && ofEdwards25519 M.field root E.base == P) && ofEdwards448 W.field G.base == W.base && toEdwards448 W.field W.base == G.mul 4 G.base && toEdwardsOf448 W.field other W.base == C.base && ofEdwardsOf448 W.field other C.base == W.base &&
  toEdwards25519 M.field root .infinity == (0, 1) && toEdwards25519 M.field root (.affine 0 0) == (0, M.p - 1) && ofEdwards25519 M.field root (0, 1) == .infinity && ofEdwards25519 M.field root (0, M.p - 1) == .affine 0 0 &&
  toEdwardsOf448 W.field other .infinity == half && toEdwardsOf448 W.field other (.affine 0 0) == (0, 1) && ofEdwardsOf448 W.field other half == .infinity && ofEdwardsOf448 W.field other (0, 1) == .affine 0 0 &&
  toEdwards448 W.field .infinity == (0, 1) && ofEdwards448 W.field (0, 1) == .infinity &&
  C.isOn C.base && C.mul C.n C.base == half && !C.isPublicKey C.base && C.isPublicKey (C.add C.base half) &&
  scalars.all fun k =>
    let (P, Q) := (M.mul k M.base, W.mul k W.base)
    toEdwards25519 M.field root P == E.mul k E.base && ofEdwards25519 M.field root (E.mul k E.base) == P && ofEdwards448 W.field (G.mul k G.base) == Q && toEdwards448 W.field Q == G.mul (4 * k) G.base &&
      ofEdwardsOf448 W.field other (toEdwardsOf448 W.field other Q) == Q && toEdwardsOf448 W.field other (W.add Q W.base) == C.add (C.add (toEdwardsOf448 W.field other Q) C.base) half

/-! ## Numbers -/

/-- The prime numbers below 400, and some primes of each remainder modulo 8 that are longer. -/
def small : List Nat := (List.range 400).filter isPrimeByDivision

-- spec 063 FR19: division finds the primes that nothing below them divides.
#guard small == (List.range 400).filter fun n => 2 ≤ n && (List.range n).all fun d => d < 2 || n % d != 0
#guard isPrimeByDivision 65537 && !isPrimeByDivision (65537 * 3) && !isPrimeByDivision (257 * 257) && !isPrimeByDivision 0 && !isPrimeByDivision 1

-- spec 063 FR19: the primes up to a limit, and that division by them in front of a test changes no answer of it, and asks nothing of a generator for a number that they divide.
#guard primesUpTo 400 == small ++ [] && primesUpTo 1 == [] && primesUpTo 2 == [2]
#guard (List.range 2000).all fun w => holds (behindDivision (primesUpTo 30) isPrime w) == holds (isPrime w)
#guard (behindDivision (primesUpTo 30) (Test.run ⟨1, false⟩) (29 * 1009)).from? [] == some false && (behindDivision (primesUpTo 30) (Test.run ⟨1, false⟩) 1009).from? [] == none && (behindDivision (primesUpTo 30) (Test.run ⟨1, false⟩) 1009).from? [5] == some true

-- spec 063 FR19: each sieve marks what one of its primes divides, from a start of any remainder on, and one of its own primes too.
#guard [0, 1, 2, 7, 100, 1009].all fun y => sieve y 60 [2, 3, 5, 7, 11] == (Array.range 61).map fun i => [2, 3, 5, 7, 11].any fun p => (y + i) % p == 0
#guard [0, 1, 6, 7, 100, 1009].all fun y => [1, 13, 26, 2 * 13 * 17].all fun h => sieveProgression y h 50 [3, 5, 7, 11] == (Array.range 51).map fun i => [3, 5, 7, 11].any fun p => (y + i * h) % p == 0

-- spec 063 FR3: the order of a number modulo a prime is the least power that is 1, `isOrder` says it of that one alone, and a number of a wanted order has it.
#guard (small.filter (3 ≤ ·)).all fun p => (List.range p).all fun g => g < 2 || (order g p == ((List.range p).drop 1).find? fun k => g ^ k % p == 1)
#guard [7, 31, 73, 97].all fun p => (List.range p).all fun g => g < 2 || ((List.range p).drop 1).all fun k => (p - 1) % k != 0 || isOrder g p k == (order g p == some k)
#guard ((List.range 97).filter fun k => 0 < k && 96 % k == 0).all fun t => ((withOrder 97 t).from? [1, 0, 96, 127, 5]).any fun u => u == 1 && t == 1 || order u 97 == some t
#guard (withOrder 97 96).from? [96, 2] == none && primeDivisors 360 == [2, 3, 5] && primeDivisors 97 == [97] && primeDivisors 1 == []

-- spec 063 FR3: Lucas' sequences by halves are those of their recurrences, for numbers of either sign.
#guard [3, 7, 101, 65537].all fun p => [(1, 1), (1, -1), (3, 5), (-4, 7), (100, -99)].all fun ((x, y) : Int × Int) => ((List.range 40).drop 1).all fun k =>
  let (u, v) := Sm2.lucasByRecurrence x y k
  lucasSequence p x y k == (u % p, v % p)

-- spec 063 FR19: the powers and inverses of SM2's first part are those of the library, in prime and binary fields; and bits and bytes give each other.
#guard [Ec.BaseField.prime 19, .prime 31, .binary 5 0b100101, .binary 3 0b1011].all fun F => ((List.range F.order).drop 1).all fun g =>
  Sm2.inverseByPower F g == F.inv g && ((List.range (2 * F.order)).drop 1).all fun a => Sm2.power F g a == (List.range a).foldl (fun own _ => F.mul own g) 1
#guard (List.range 70000).all fun n => n % 977 != 0 || [n.toUInt8, (n / 256).toUInt8].all fun b => bitsOfOctets ⟨#[b, 5]⟩ == toBits 16 (b.toNat * 256 + 5)
#guard (List.range 20).all fun size => octetsOfBits (List.replicate size false ++ [true]) == (zeros (size / 8)).push 1
-- Its test for primes tells each odd number from 3 to 401 by all the bases that there are, and never calls a prime composite: the base u - 1 shows nothing.
#guard (List.range 200).all fun i => let u := 2 * i + 3; (Sm2.isProbablyPrime u (u - 2)).from? ((List.range u).drop 2) == some (isPrimeByDivision u)
#guard [9, 15, 21, 25, 561].all fun u => (Sm2.isProbablyPrime u 1).from? [u - 1] == some true && (Sm2.isProbablyPrime u 1).from? [u] == none && (Sm2.isProbablyPrime u 2).from? [0, 1, u - 1, 2] == some false

-- spec 063 FR19: the bytes of a signature with SM2 give its numbers, and another length gives none.
#guard let T := Sm2.sm2p256v1.domain; [(1, 2), (T.n - 1, 255), (7, T.n - 1)].all fun pair => Sm2.ofOctets? T (Sm2.octetsOf T pair) == some pair && (Sm2.octetsOf T pair).size == 64 && (Sm2.ofOctets? T ((Sm2.octetsOf T pair).push 0)).isNone

-- spec 063 FR3: a square root by two powers, for primes that are 5 modulo 8, and by Lucas' sequences, for those that are 1, is one, and each finds none where there is none.
#guard (small.filter (· % 8 == 5)).all fun p => ((List.range p).drop 1).all fun g => match rootByPowers p g with
  | some y => y < p && y * y % p == g
  | none => jacobi (g : Int) p == -1
#guard (small.filter (· % 8 == 1)).all fun p => ((List.range p).drop 1).all fun g => match (rootByLucas p g).from? ((List.range p).drop 1) with
  | some (some y) => y < p && y * y % p == g
  | some none => jacobi (g : Int) p == -1
  | none => false

/-- A test that needs no numbers, for numbers that are small. -/
def few : Test := ⟨0, false⟩

-- spec 063 FR3: what is left of a number without its small factors, if that is large enough and a prime.
#guard (nearlyPrime (2 ^ 4 * 3 ^ 2 * 1009) 7 1000 ⟨2, false⟩).from? [2, 3] == some (some (144, 1009)) && (nearlyPrime (2 ^ 4 * 11 * 1009) 7 1000 ⟨2, false⟩).from? [2, 3] == some none && (nearlyPrime (8 * 1009) 7 1010 few).from? [] == some none &&
  (nearlyPrime 1009 7 1000 ⟨2, false⟩).from? [2, 3] == some (some (1, 1009)) && (nearlyPrime 1009 7 1010 few).from? [] == some none

-- spec 063 FR19: the lengths of auxiliary primes at each limit of the table.
#guard [(2048, 141, 866, 353), (3071, 141, 866, 353), (3072, 171, 1347, 579), (4095, 171, 1347, 579), (4096, 201, 1829, 804), (8192, 201, 1829, 804)].all fun (nlen, least, probable, proved) =>
  areAuxiliaryLengths nlen false least probable && !areAuxiliaryLengths nlen false least (probable + 1) && !areAuxiliaryLengths nlen false (least - 1) probable && !areAuxiliaryLengths nlen false probable (least - 1) &&
    areAuxiliaryLengths nlen true least proved && !areAuxiliaryLengths nlen true least (proved + 1) && !areAuxiliaryLengths nlen false least probable (hasMod8 := true) && areAuxiliaryLengths nlen false least (probable - 3) (hasMod8 := true)
#guard !areAuxiliaryLengths 2047 false 200 200
-- No primes come of lengths that are not in the table, before anything is computed.
#guard provablePrimes .sha256 2048 65537 224 5 (140, 200, 200, 200) == none && provablePrimes .sha256 2048 65537 224 5 (200, 200, 250, 245) == none
#guard (primesWithProvedDivisors .sha256 2048 65537 224 5 (200, 200, 140, 200) isPrime).from? [] == some none && (primesWithProvedDivisors .sha256 2048 65537 224 5 (200, 200, 500, 505) isPrime (none, some 1)).from? [] == some none
#guard (primesWithProbableDivisors 2048 65537 (140, 200, 200, 200) isPrime isPrime).from? [] == some none && (primesWithProbableDivisors 2048 65537 (200, 200, 500, 508) isPrime isPrime).from? [] == some none

-- spec 063 FR19: a seed has twice as many bits as the strength of the key, and there is none for a length that no key has; the one for DSA is not below 2^(N-1).
#guard (seedFor 2048).from? [5] == some (some (224, 5)) && (seedFor 3072).from? [2 ^ 256 - 1] == some (some (256, 2 ^ 256 - 1)) && (seedFor 2048).from? [2 ^ 224] == none && (seedFor 2047).from? [5] == some none && (seedFor 2049).from? [5] == some none
#guard (Dsa.firstSeed 160 160).from? [2 ^ 159 - 1, 2 ^ 159] == some (some (2 ^ 159)) && (Dsa.firstSeed 224 223).from? [1] == some none && (Dsa.firstSeed 192 256).from? [1] == some none && (Dsa.firstSeed 256 300).from? [2 ^ 255] == some (some (2 ^ 255))

-- spec 063 FR14: the third way to a number takes each from 1 to n - 1 equally often, and refuses the last strings that would change that, and the ones that are too short.
#guard [2, 3, 7, 11, 16].all fun n => [4, 5, 7].all fun length =>
  let all := (List.range (2 ^ length)).filterMap (fromWholeRounds length · n)
  all.all (fun k => 1 ≤ k && k < n) && ((List.range n).drop 1).all fun k => all.count k == 2 ^ length / (n - 1)
#guard (byWholeRounds 11 4).from? [10, 15, 9] == some 10 && (byWholeRounds 11 4).from? [10, 15] == none && fromWholeRounds 3 1 11 == none && fromWholeRounds 3 1 1 == none

/-- spec 063 FR14, FR19: key pairs by either method have a private key in the interval and its public key, and none comes for an order that is too short, a string that is too short, or when the numbers end; a string has the length that the table of
SP 800-186's curves requires or recommends. -/
def key_pairs (_ : Unit) : Bool :=
  let T := Sp800186.p256.domain
  let pair (byTest : Bool) (draws : List Nat) := (keyPair T.n forEcdsa byTest T.publicKey).from? draws
  let D : Dsa.Domain := ⟨23, 11, 4⟩
  pair false [T.n - 2] == some (some (T.n - 1, T.neg T.base)) && pair false [T.n - 1] == some (some (1, T.base)) && pair true [T.n, T.n - 1, 0] == some (some (1, T.base)) && pair true [T.n - 2] == some (some (T.n - 1, T.neg T.base)) &&
  pair true [T.n - 1] == none && pair false [] == none && (keyPair (2 ^ 223 - 1) forEcdsa false some).from? [1] == some none && (keyPair (2 ^ 224 - 1) forEcdsa false some).from? [1] == some (some (2, 2)) &&
  (keyPair D.q (2 ≤ ·) true (Dsa.publicKey D)).from? [15, 10, 2] == some (some (3, 64 % 23)) && (keyPair T.n forEcdsa false T.publicKey (length := 256)).from? [1] == some none &&
  -- SM2's d is not n - 1, whose 1 + d has no inverse.
  (Sm2.keyPair Sm2.sm2p256v1.domain).from? [Sm2.sm2p256v1.domain.n - 2, 4] == some (some (5, Sm2.sm2p256v1.domain.mul 5 Sm2.sm2p256v1.domain.base)) &&
  isLongEnough 256 288 == some true && isLongEnough 256 287 == some false && isLongEnough 256 351 true == some false && isLongEnough 256 352 true == some true && isLongEnough 233 10 == none

-- spec 063 FR2: the bits of a number, and which number bits are.
#guard (List.range 70).all fun n => toBits 7 n == (List.range 7).map fun i => n / 2 ^ (6 - i) % 2 == 1
#guard toBits 3 9 == [false, false, true] && ofBits [true, false, true] == 5 && ofBits [] == 0

-- spec 063 FR19: the formula gives each number of the tables for RSA, for both errors, with auxiliary primes of the least length of each size, and those for DSA but one; and for primes alone half of the exponent.
#guard [(1024, 140, 112), (1536, 170, 128), (2048, 200, 144)].all fun (bits, least, strength) => [(false, 100), (true, strength)].all fun (isStrong, e) => rsaRounds bits isStrong == (do return (← roundsFor least e, ← roundsFor bits e))
#guard [(512, 100, 80), (1024, 140, 112), (1536, 170, 128)].all fun (bits, least, strength) => [(false, 100), (true, strength)].all fun (isStrong, e) => rsaRoundsOf2013 bits isStrong == (do return (← roundsFor least e, ← roundsFor bits e))
#guard [(1024, 160, 80), (2048, 224, 112), (3072, 256, 128)].all fun (l, n, e) => dsaRounds l n == (do return (roundsForAny e, ← roundsFor l e, ← roundsFor n e))
#guard dsaRounds 2048 256 == some (roundsForAny 112, 3, 27) && roundsFor 2048 112 == some 3 && roundsFor 256 112 == some 20 && roundsFor 256 128 == some 27
-- A longer number needs fewer rounds, one that is smaller more, and for very short ones the formula has no answer.
#guard ([256, 512, 1024, 2048, 4096].map fun k => roundsFor k 100) == [some 16, some 7, some 4, some 2, some 1] && roundsFor 8 100 == none && dsaRounds 1024 224 == none && rsaRounds 512 true == none && rsaRoundsOf2013 2048 true == none

/-- spec 063 FR19: p and q of 1024 and 160 bits that came of a seed by the method of the editions before 2009: those of the domain that Java's own provider has had for DSA since its first versions, with their seed and counter. No other counter and no
other seed gives them. -/
def primes_of_old_editions (_ : Unit) : Bool :=
  let own : Dsa.Probable := ⟨0xfd7f53811d75122952df4a9c2eece4e7f611b7523cef4400c31e3f80b6512669455d402251fb593d8d58fabfc5f5ba30f6cb9b556cd7813b801d346ff26660b76b9950a5a49f9fe8047b1022c24fbba9d7feb7c61bf83b57e7c6a8a6150f04fb83f6d3c51ec3023554135a169132f675f3ae2b61d72aeff22203199dd14801c7,
    0x9760508f15230bccb292b982a2eb840bf0581cf5, ⟨0x8d5155894229d5e689ee01e6018a237e2cae64cd, 160⟩, 92⟩
  let isRight (own : Dsa.Probable) := holds (Dsa.arePrimesOfOldEditions own isPrime isPrime)
  isRight own && ([{ own with counter := 91 }, { own with counter := 93 }, { own with counter := 4096 }, { own with q := own.q + 2 }, { own with p := own.p + 2 * own.q }, { own with seed := own.seed.add 1 }, { own with seed := ⟨own.seed.value, 161⟩ }] :
    List Dsa.Probable).all fun other => !isRight other

/-- spec 063 FR19: p and q for Diffie-Hellman from a seed, with the counter that says which candidate p was, and their generator (RFC 2631, 2.2.1, with its errata). The numbers are those of another program that was written from the text. No other counter, no other seed and no other number is right, nor lengths below
the text's. -/
def agreement_parameters (_ : Unit) : Bool :=
  let all : List (Nat × Nat × Dsa.Probable × Nat) := [(512, 160, ⟨0x858655a25b695c7b906ef5793c0b77c48e364aaa332adcde131a69e50739cdc8516fdb8ff13579162bec5de0f06b42c79eda8b29315f598bde02be49e0b09073, 0xad81707dd2c4a0e3c70d9baa1fa4a9d6ecd5a39b, ⟨0x90283a9a473852e53cde1ad7209471da96d349, 160⟩, 59⟩, 0x3fc15d45d0983f68c2ae2fadcd5620407621d79662b47c7ce8cee12771f879a926df2e13d42ac335d93ba8e4a5998941353bb20b059600e370e7584386242415),
    (1024, 224, ⟨0xf4eaf3394e8b8d13fa816b3fed96e4f7103fdac7680be1c53f2f398cec3fba23b49590041269216691cb99623323f3562ff5191ecbb9350b1b400bb9ebd4e3810ea9f1f73efa9402f97e61faca226e1794fd853cf267895030ed11340a3b9391a7e9c4358d9f7bb3cbc0134264601c3ccf6683f87de3a6ba9c036127697f1ed3, 0x8d3e8c9ee0f6a2d7db60e33bb57482730599fad921aa4cd7f8a3cc63, ⟨0xda8f93419de3fc3071dd8d200d6da6f63893ea76f6c0965775acf35e25595813, 256⟩, 312⟩, 0x32ce07603647a20b9a262c2d8ee48ccd927a40be091ab5fbb056f08ac0fa4f6090481013c709b2bf7781187efd5630bc26446a62fce4a229b644df0eeee061b6283cbb053f67a593dac2ac6627d7095567ec851c0e15428941ea0d63d23569091bbc72e66c92e315999bba4c11010f525ffea1555d2cb9b564a891628c13518d)]
  let isRight (own : Dsa.Probable) := holds (Dsa.areAgreementPrimes own isPrime isPrime)
  all.all (fun (l, m, own, g) =>
    (Dsa.agreementPrimes l m own.seed.length isPrime isPrime [own.seed.value]).map (·.1) == some (some own) && isRight own && Dsa.agreementGenerator own.p own.q == some ((own.p - 1) / own.q, g) &&
    ([{ own with counter := own.counter + 1 }, { own with counter := 4096 }, { own with q := own.q + 2 }, { own with p := own.p + 2 * own.q }, { own with seed := own.seed.add 1 }, { own with seed := ⟨own.seed.value, own.seed.length + 8⟩ }] : List Dsa.Probable).all fun other => !isRight other) &&
  [(511, 160, 160), (512, 159, 160), (512, 160, 159), (160, 160, 160)].all fun (l, m, size) => (Dsa.agreementPrimes l m size isPrime isPrime [0]).map (·.1) == some none

end Crypto.Test.Parameters
