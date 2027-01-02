import Crypto.Curve.Parameters
import Crypto.Curve.Shapes
import Crypto.Curve.Sm2
import Crypto.Curve.Sm2Numbers
import Crypto.Dsa.Dsa
import Crypto.Run.Primes
import Crypto.Run.Rsa

/-!
# Parameters of curves, other shapes, SM2, and numbers

Whether the parameters of a curve are valid and come from a seed, points of Montgomery's and Edwards' curves, signatures with SM2, key pairs from a generator's bits, and the computations with numbers that the texts of
curves and keys have besides.
-/

namespace Crypto.Run

open Protocol (Json)
open Request
open Crypto.Number Crypto.Ec

/-! ## Curves -/

/-- The field of a request: `p`, or `exponents` of the polynomial of a binary field. -/
def fieldOf (r : Json) : Except String Ec.BaseField := do
  match (r.field? "exponents").bind Json.arr? with
  | some all =>
    let exponents := all.filterMap Json.nat?
    return .binary (exponents.headD 0) (BinaryPolynomial.ofExponents exponents)
  | none => return .prime (← number r "p")

/-- The curve of a request: one by its name, or one that is written out: its field, and `a`, `b`, `gx`, `gy`, `n`, `h`, and a `seed`. -/
def curveOf (r : Json) : Except String Ec.Domain := do
  if (r.field? "curve").isSome then
    let name ← string r "curve"
    let some own := curveNamed name | throw s!"no curve `{name}`"
    return own
  let field ← fieldOf r
  let seed ← if (r.field? "seed").isSome then some <$> bytes r "seed" else pure none
  return { field, a := ← number r "a", b := ← number r "b", gx := ← number r "gx", gy := ← number r "gy", n := ← number r "n", h := ← nat r "h", seed }

/-- What an algorithm says with a test for primes by `bases` or by the numbers of a generator. -/
def told (r : Json) (say : (Nat → Draws Bool) → Draws Bool) : Answer := do
  match say (← testOf r) (← numbers r "draws") with
  | some (valid, _) => return .obj [("valid", .bool valid)]
  | none => return failed "no more numbers of the generator"

/-- Whether the parameters of a curve are valid for a security level, or with `sm2` for SM2, which `without cofactor` leaves the cofactor to somebody else (see SEC 1, 3.1.1.2.1 and 3.1.2.2.1; GB/T 32918.1, 5.2.2 and 5.3.2). -/
def curveCheck (r : Json) : Answer := do
  let T ← curveOf r
  if flag r "sm2" then told r fun isPrime => T.isValidForSm2 isPrime (!flag r "without cofactor") else
    let level ← nat r "level"
    told r (T.isValid level)

/-- What a seed gives: the coefficients b that it allows, whether the curve's own is one of them, and with `fuel` the base point (see SEC 1, 3.1.3.1 and 3.1.3.2). -/
def curveSeed (r : Json) : Answer := do
  let (T, h) := (← curveOf r, ← hashNamed ((r.field? "hash").bind Json.str? |>.getD "SHA-1"))
  let some seed := T.seed | return failed "the curve has no seed"
  let base := match (nat? r "fuel").map (T.baseOfSeed h seed ·) with
    | none => []
    | some none => [("base", .str "failure")]
    | some (some q) => [("base", shownPoint q)]
  return .obj ([("coefficients", .arr ((Ec.coefficients T.field h seed T.a).map ofNumber)), ("fits", .bool ((T.isOfSeed h).getD false))] ++ base)

/-! ## Montgomery's and Edwards' curves -/

/-- RFC 7748's two curves with the root that its maps have: sqrt(-486664) modulo 2^255 - 19, and sqrt(156324) modulo 2^448 - 2^224 - 1. -/
def montgomeryNamed (name : String) : Except String (Ec.Montgomery × Nat) :=
  match name with
  | "Curve25519" => .ok (Sp800186.curve25519.domain, 51042569399160536130206135233146329284152202253034631822681833788666877215207)
  | "Curve448" => .ok (Sp800186.curve448.domain, 197888467295464439538354009753858038256835152591059802148199779196087404232002515713604263127793030747855424464185691766453844835192428)
  | other => .error s!"no curve `{other}` of Montgomery's"

def edwardsNamed (name : String) : Except String Ec.Edwards :=
  match name with
  | "Edwards25519" => .ok Sp800186.edwards25519.domain
  | "Edwards448" => .ok Sp800186.edwards448.domain
  | other => .error s!"no curve `{other}` of Edwards'"

/-- A point with its coordinates in two fields, or the one at infinity where they aren't there. -/
def pointAt (r : Json) (one two : String) : Except String Ec.Point := do
  if (r.field? one).isNone then return .infinity
  return .affine (← number r one) (← number r two)

def shownPair (q : Nat × Nat) : Json := .obj [("x", ofNumber q.1), ("y", ofNumber q.2)]

/-- Points of Montgomery's curves: `k` times the one of a request or the base point, the sum with another one, and whether it's a public key, in part or whole (SP 800-186, A.1.2, D.1.2.1 and D.1.2.2). -/
def montgomeryPoint (r : Json) : Answer := do
  let (T, _) ← montgomeryNamed (← string r "curve")
  let own ← pointAt r "u" "v"
  match ← string r "ask" with
  | "multiple" => return shownPoint (T.mul (← number r "k") (if own = .infinity then T.base else own))
  | "sum" => return shownPoint (T.add own (← pointAt r "other u" "other v"))
  | "inverse" => return shownPoint (T.neg own)
  | "check" => return .obj [("on the curve", .bool (T.isOn own)), ("in part", .bool (T.isPublicKeyInPart own)), ("valid", .bool (T.isPublicKey own))]
  | other => throw s!"nothing called `{other}` to ask of a point"

/-- The same of Edwards' curves (SP 800-186, A.1.3, D.1.3.1 and D.1.3.2). -/
def edwardsPoint (r : Json) : Answer := do
  let T ← edwardsNamed (← string r "curve")
  let pair (one two : String) : Except String (Nat × Nat) := do
    if (r.field? one).isNone then return T.base
    return (← number r one, ← number r two)
  let own ← pair "x" "y"
  match ← string r "ask" with
  | "multiple" => return shownPair (T.mul (← number r "k") own)
  | "sum" => return shownPair (T.add own (← pair "other x" "other y"))
  | "inverse" => return shownPair (T.neg own)
  | "check" => return .obj [("on the curve", .bool (T.isOn own)), ("in part", .bool (T.isPublicKeyInPart own)), ("valid", .bool (T.isPublicKey own))]
  | other => throw s!"nothing called `{other}` to ask of a point"

/-- RFC 7748's maps between its curves, each by what it goes to, and back. -/
def mappedPoint (r : Json) : Answer := do
  let (to, back) := (← string r "to", flag r "back")
  let pair : Except String (Nat × Nat) := return (← number r "x", ← number r "y")
  match to with
  | "edwards25519" =>
    let (T, root) ← montgomeryNamed "Curve25519"
    if back then return shownPoint (Ec.ofEdwards25519 T.field root (← pair)) else return shownPair (Ec.toEdwards25519 T.field root (← pointAt r "u" "v"))
  | "the Edwards curve of curve448" =>
    let (T, root) ← montgomeryNamed "Curve448"
    if back then return shownPoint (Ec.ofEdwardsOf448 T.field root (← pair)) else return shownPair (Ec.toEdwardsOf448 T.field root (← pointAt r "u" "v"))
  | "edwards448" =>
    let (T, _) ← montgomeryNamed "Curve448"
    if back then return shownPoint (Ec.ofEdwards448 T.field (← pair)) else return shownPair (Ec.toEdwards448 T.field (← pointAt r "u" "v"))
  | other => throw s!"no map to `{other}`"

/-- RFC 7748's second kind of test vectors: so many times k becomes the result, and u what k was before. -/
def iterated (derive : ByteArray → ByteArray → Option ByteArray) : (count : Nat) → (k u : ByteArray) → Option (ByteArray × ByteArray)
  | 0, k, u => some (k, u)
  | count + 1, k, u => match derive k u with
    | some own => iterated derive count own k
    | none => none

/-- That iteration for X25519 or X448, from any two strings on. -/
def iteratedLadder (r : Json) : Answer := do
  let derive ← match ← string r "curve" with
    | "Curve25519" => pure X25519.derive
    | "Curve448" => pure X448.derive
    | other => throw s!"no ladder for `{other}`"
  match iterated derive (← nat r "count") (← bytes r "k") (← bytes r "u") with
  | some (k, u) => return .obj [("k", .ofHex k), ("u", .ofHex u)]
  | none => return failed "a string of another length"

/-! ## SM2 -/

/-- The identifier of a signer: `id` in octets, or the one that GM/T 0009 gives where nobody says another. OpenSSL takes the empty one then. -/
def signerOf (r : Json) : Except String ByteArray := do
  if (r.field? "id").isSome then bytes r "id" else return "1234567812345678".toUTF8

/-- A signature with SM2, and on request what is computed on the way (GB/T 32918.2, 6.1). -/
def sm2Sign (r : Json) : Answer := do
  let (T, h, id, d, k) := (← curveOf r, ← hashNamed ((r.field? "hash").bind Json.str? |>.getD "SM3"), ← signerOf r, ← number r "d", ← number r "k")
  let message ← bytes r "message"
  match Sm2.sign T h id d k message with
  | none => return failed "no signature"
  | some (one, two) =>
    let own := [("r", ofNumber one), ("s", ofNumber two)]
    if flag r "as bytes" then return .obj [("signature", .ofHex (Sm2.octetsOf T (one, two)))]
    if !flag r "steps" then return .obj own
    let own' := T.mul d T.base
    let shown (name : String) (q : Ec.Point) : List (String × Json) := match q with
      | .infinity => []
      | .affine x y => [(name ++ " x", ofNumber x), (name ++ " y", ofNumber y)]
    let t := (one + two) % T.n
    return .obj (own ++ shown "public" own' ++ [("z", .ofHex ((Sm2.identity T h id own').getD .empty)), ("e", ofNumber ((Sm2.number T h id own' message).getD 0))] ++ shown "kG" (T.mul k T.base) ++
      [("inverse", ofNumber ((Number.inverse (1 + d) T.n).getD 0)), ("t", ofNumber t)] ++ shown "sG" (T.mul two T.base) ++ shown "tP" (T.mul t own') ++ shown "sum" (T.add (T.mul two T.base) (T.mul t own')))

/-- Whether r and s, or the bytes of both in `signature`, are a signature with SM2 of a message, or of the number e by itself, by a public key that is one (GB/T 32918.2, 7.1). -/
def sm2Verify (r : Json) : Answer := do
  let T ← curveOf r
  let pair ← if (r.field? "signature").isSome then pure (Sm2.ofOctets? T (← bytes r "signature")) else pure (some (← number r "r", ← number r "s"))
  let some (one, two) := pair | return .obj [("valid", .bool false)]
  let some q ← pointOf T r | return .obj [("valid", .bool false)]
  if (r.field? "e").isSome then return .obj [("valid", .bool (T.isPublicKey q && Sm2.verifyNumber T (← number r "e") q one two))]
  let h ← hashNamed ((r.field? "hash").bind Json.str? |>.getD "SM3")
  return .obj [("valid", .bool (T.isPublicKey q && Sm2.verify T h (← signerOf r) q (← bytes r "message") one two))]

/-! ## Key pairs and numbers -/

/-- A key pair from a generator's numbers, on a curve or in a group of DSA (FIPS 186-5, A.2.1 and A.2.2; FIPS 186-4, B.1.1 and B.1.2), and with `sm2` one for SM2 (see GB/T 32918.1, 6.1). -/
def keyPairOf (r : Json) : Answer := do
  let (draws, byTest) := (← numbers r "draws", ← string r "method")
  unless ["extra bits", "testing"].contains byTest do throw s!"no method `{byTest}`"
  let byTest := byTest == "testing"
  if (r.field? "q").isSome then
    let T : Dsa.Domain := ⟨← number r "p", ← number r "q", ← number r "g"⟩
    let isAllowed := fun q => Dsa.lengths.contains (len T.p, len q)
    match keyPair T.q isAllowed byTest (Dsa.publicKey T) ((nat? r "length").getD (len T.q + 64)) draws with
    | some (some (x, y), _) => return .obj [("x", ofNumber x), ("y", ofNumber y)]
    | _ => return failed "ERROR"
  let T ← curveOf r
  if flag r "sm2" then
    match Sm2.keyPair T draws with
    | some (some (d, .affine x y), _) => return .obj [("d", ofNumber d), ("x", ofNumber x), ("y", ofNumber y)]
    | _ => return failed "ERROR"
  let isAllowed := if flag r "any order" then fun n => decide (2 ≤ n) else forEcdsa
  let length := (nat? r "length").getD (len T.n + 64)
  let allowed := (isLongEnough (len (T.field.order - 1)) length (flag r "recommended")).getD true
  if !byTest && !allowed then return failed "fewer bits than the table asks for"
  match keyPair T.n isAllowed byTest T.publicKey length draws with
  | some (some (d, q), _) => return .obj (("d", ofNumber d) :: match q with | .affine x y => [("x", ofNumber x), ("y", ofNumber y)] | .infinity => [])
  | _ => return failed "ERROR"

/-- The bits of a number, and the number of bits (FIPS 186-5, B.2.1 and B.2.2). -/
def numberBits (r : Json) : Answer := do
  if (r.field? "bits").isSome then
    let text ← string r "bits"
    unless text.all fun c => c == '0' || c == '1' do throw "`bits` has something else than 0 and 1"
    return .obj [("number", ofNumber (ofBits (text.toList.map (· == '1'))))]
  let own ← number r "number"
  return .obj [("bits", .str (String.ofList ((toBits (← nat r "count") own).map fun b => if b then '1' else '0')))]

/-- A seed for the primes of RSA or DSA from a generator's numbers (FIPS 186-5, A.1.2.1; FIPS 186-4, A.1.2.1.1). -/
def firstSeedOf (r : Json) : Answer := do
  let draws ← numbers r "draws"
  let ofDsa : Except String (Option (Nat × Nat)) := do
    let (n, length) := (← nat r "n", ← nat r "length")
    return (Dsa.firstSeed n length draws).bind fun (own, _) => own.map (length, ·)
  let ofRsa : Except String (Option (Nat × Nat)) := return (seedFor (← nat r "bits") draws).bind (·.1)
  match ← if (r.field? "n").isSome then ofDsa else ofRsa with
  | some (length, seed) => return .obj [("seed", .ofHex (ofNatBE (ceilDiv length 8) seed))]
  | none => return failed "FAILURE"

/-- The computations with numbers that the texts have besides their keys, each by what it is called (FIPS 186-5, B.7 and B.8; GB/T 32918.1, B.1.3, B.1.4, B.1.7 to B.1.9 and B.1.11). -/
def numberFacts (r : Json) : Answer := do
  let signed (name : String) : Except String Int := do
    let own := Int.ofNat (← number r name)
    return if flag r s!"{name} is negative" then -own else own
  let root? (own : Option Nat) : Json := match own with | some y => .obj [("root", ofNumber y)] | none => failed "no square root"
  let primes := (((r.field? "primes").bind Json.arr?).getD []).filterMap Json.nat?
  let marked (own : Array Bool) : Json := .obj [("divisible", .arr (((List.range own.size).filter fun i => own[i]!).map fun i => .num (Int.ofNat i)))]
  match ← string r "ask" with
  | "prime by division" => return .obj [("prime", .bool (isPrimeByDivision (← number r "value")))]
  | "sieve" => return marked (sieve (← number r "from") (← nat r "count") primes)
  | "sieve in steps" => return marked (sieveProgression (← number r "from") (← number r "step") (← nat r "count") primes)
  | "order" => match order (← number r "g") (← number r "p") with
    | some k => return .obj [("order", ofNumber k)]
    | none => return failed "no order"
  | "is order" => return .obj [("correct", .bool (isOrder (← number r "g") (← number r "p") (← number r "order")))]
  | "element of an order" => match withOrder (← number r "p") (← number r "order") (← numbers r "draws") with
    | some (u, _) => return .obj [("element", ofNumber u)]
    | none => return failed "no more numbers of the generator"
  | "lucas sequence" =>
    let (x, y, k) := (← signed "x", ← signed "y", ← number r "k")
    let p ← number r "p"
    -- By the recurrence for a small k, and for one that is 0, which the other way does not take.
    let (u, v) := if flag r "by recurrence" ∨ k = 0 then let (u, v) := Ec.Sm2.lucasByRecurrence x y k; (u % p, v % p) else lucasSequence p x y k
    return .obj [("u", ofNumber u.toNat), ("v", ofNumber v.toNat)]
  | "octets of bits" =>
    let text ← string r "bits"
    unless text.all fun c => c == '0' || c == '1' do throw "`bits` has something else than 0 and 1"
    return .obj [("octets", .ofHex (octetsOfBits (text.toList.map (· == '1'))))]
  | "bits of octets" => return .obj [("bits", .str (String.ofList ((bitsOfOctets (← bytes r "octets")).map fun b => if b then '1' else '0')))]
  | "power" => return .obj [("power", ofNumber (Ec.Sm2.power (← fieldOf r) (← number r "g") (← number r "a")))]
  | "inverse by a power" => return .obj [("inverse", ofNumber (Ec.Sm2.inverseByPower (← fieldOf r) (← number r "g")))]
  | "probably prime" => match Ec.Sm2.isProbablyPrime (← number r "value") (← nat r "rounds") (← numbers r "draws") with
    | some (isPrime, _) => return .obj [("prime", .bool isPrime)]
    | none => return failed "no more numbers of the generator"
  | "root by powers" => return root? (rootByPowers (← number r "p") (← number r "g"))
  | "root by lucas" => match rootByLucas (← number r "p") (← number r "g") (← numbers r "draws") with
    | some (own, _) => return root? own
    | none => return failed "no more numbers of the generator"
  | "nearly prime" => match nearlyPrime (← number r "value") (← nat r "most") (← number r "least") ⟨(nat? r "rounds").getD 0, flag r "lucas"⟩ (← numbers r "draws") with
    | some (some (h, v), _) => return .obj [("h", ofNumber h), ("v", ofNumber v)]
    | some (none, _) => return failed "not an approximate prime"
    | none => return failed "no more numbers of the generator"
  | "auxiliary lengths" => return .obj [("allowed", .bool (areAuxiliaryLengths (← nat r "bits") (flag r "proved") (← nat r "one") (← nat r "two") (flag r "modulo 8")))]
  | other => throw s!"nothing called `{other}` to ask of numbers"

def ofParameters : List (String × (Json → Answer)) := [
  ("curve check", curveCheck), ("curve seed", curveSeed), ("montgomery point", montgomeryPoint), ("edwards point", edwardsPoint), ("mapped point", mappedPoint), ("iterated ladder", iteratedLadder), ("sm2 sign", sm2Sign), ("sm2 verify", sm2Verify),
  ("key pair", keyPairOf), ("number bits", numberBits), ("first seed", firstSeedOf), ("number facts", numberFacts)]

end Crypto.Run
