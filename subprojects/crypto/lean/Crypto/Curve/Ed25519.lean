import Crypto.Curve.Edwards
import Crypto.Hash.Function
import Crypto.Number.Primes

/-!
# Ed25519

RFC 8032, 5.1: signatures with edwards25519, the twisted Edwards curve -x² + y² = 1 + d x² y² over the field of 2^255 - 19. Its
addition (3) is complete, since d is not a square and -1 is: a sum is a point of the curve whatever the points are.
-/
namespace Crypto

namespace Ed25519

/-- The modulus (RFC 8032, 5.1). -/
abbrev p : Nat := 2 ^ 255 - 19

instance : IsPrime p := ⟨Primes.p25519⟩

/-- d = -121665/121666 (5.1). -/
def d : Field p := -121665 / 121666

/-- The order L of the base point (5.1). -/
def L : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

/-- A square root of -1: 2^((p - 1)/4) (5.1.3). -/
def sqrtM1 : Field p := 2 ^ ((p - 1) / 4)

set_option maxRecDepth 100000 in
theorem sqrtM1_square : sqrtM1 * sqrtM1 = -1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem d_power : d ^ ((p - 1) / 2) = -1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem minus_one_ne_one : (-1 : Field p) ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem minus_one_ne_zero : (-1 : Field p) ≠ 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem two_ne_zero : (2 : Field p) ≠ 0 := by decide +kernel

/-- spec 063 FR5: d is not a square: its power (p - 1)/2 is -1, where that of a square is 1 (Euler's criterion, one way). -/
theorem d_not_square (z : Field p) : z * z ≠ d := by
  intro h
  have nonzero : z ≠ 0 := by
    intro zero
    have : d ^ ((p - 1) / 2) = 0 := by rw [← h, zero, Field.zero_mul, Field.zero_pow (by decide)]
    rw [d_power] at this
    exact minus_one_ne_zero this
  have : d ^ ((p - 1) / 2) = 1 := by
    rw [← h, show z * z = z ^ 2 by rw [show (2 : Nat) = 0 + 1 + 1 from rfl, Field.pow_succ, Field.pow_succ, Field.pow_zero,
      Field.one_mul], Field.pow_mul', show 2 * ((p - 1) / 2) = p - 1 by decide, Field.pow_sub_one nonzero]
  rw [d_power] at this
  exact minus_one_ne_one this

/-- A point of edwards25519 (RFC 8032, 5.1). -/
structure Point where
  x : Field p
  y : Field p
  on : -1 * x * x + y * y = 1 + d * x * x * y * y
deriving DecidableEq

/-- The neutral element (0, 1) (3). -/
def Point.zero : Point := ⟨0, 1, by decide⟩

theorem plus_ne (P Q : Point) : 1 + d * P.x * Q.x * P.y * Q.y ≠ 0 := by
  have := Edwards.denominator_ne sqrtM1_square two_ne_zero d_not_square (e := -1) (by decide +kernel) P.on Q.on
  intro zero; exact this (by grind)

theorem minus_ne (P Q : Point) : 1 - d * P.x * Q.x * P.y * Q.y ≠ 0 := by
  have := Edwards.denominator_ne sqrtM1_square two_ne_zero d_not_square (e := 1) (by decide +kernel) P.on Q.on
  intro zero; exact this (by grind)

/-- The sum of two points (RFC 8032, 3, with a = -1). -/
def add (P Q : Point) : Point :=
  ⟨(P.x * Q.y + Q.x * P.y) / (1 + d * P.x * Q.x * P.y * Q.y), (P.y * Q.y - (-1) * P.x * Q.x) / (1 - d * P.x * Q.x * P.y * Q.y),
    Edwards.add_on_curve P.on Q.on (plus_ne P Q) (minus_ne P Q)⟩

instance : Add Point := ⟨add⟩

/-- The point with the other x (3). -/
def neg (P : Point) : Point := ⟨-P.x, P.y, by have := P.on; grind⟩

/-- The multiple from the bits of `k` below `n`, after `acc`, by double-and-add from the most significant one. -/
def mulGo (q : Point) (k : Nat) : (n : Nat) → (acc : Point) → Point
  | 0, acc => acc
  | n + 1, acc =>
    let acc := acc + acc
    mulGo q k n (if k.testBit n then acc + q else acc)

/-- [k]Q. -/
def mul (k : Nat) (q : Point) : Point := mulGo q k (k.log2 + 1) .zero

set_option maxRecDepth 100000 in
/-- The base point B (5.1), with y = 4/5 and x even. -/
def B : Point := ⟨15112221349535400772501151409588531511454012693041857206046113283949847762202,
  46316835694926478169428394003475163141307993866256225615783033603165251855960, by decide +kernel⟩

/-- Whether a point has small order: 8 times it is the neutral element. -/
def isSmallOrder (P : Point) : Bool := mul 8 P == .zero

/-! ## Points as bytes -/

/-- The 32 bytes of a point (5.1.2): y in little-endian order, with the least significant bit of x as the last bit. -/
def encode (P : Point) : ByteArray := ofNatLE 32 (P.y.val + 2 ^ 255 * (P.x.val % 2))

/-- When v x² = -u, x times a root of -1 is a root (5.1.3, step 3). -/
theorem times_sqrtM1 {u v x : Field p} (h : v * (x * x) = -u) : v * (x * sqrtM1 * (x * sqrtM1)) = u := by
  have i := sqrtM1_square
  generalize sqrtM1 = m at i ⊢
  rw [show v * (x * m * (x * m)) = v * (x * x) * (m * m) by grind, h, i]; grind

/-- An x with v x² = u, if there is one (5.1.3, steps 2 and 3): the candidate u v³ (u v⁷)^((p - 5)/8), or that times a root of -1.
-/
def root? (u v : Field p) : Option { r : Field p // v * (r * r) = u } :=
  let x := Field.ratioRoot u v
  if h : v * (x * x) = u then some ⟨x, h⟩ else if h : v * (x * x) = -u then some ⟨x * sqrtM1, times_sqrtM1 h⟩ else none

/-- `root?` finds a root whenever there is one. -/
theorem root?_isSome {u v t : Field p} (h : v * (t * t) = u) : (root? u v).isSome := by
  have candidate := Field.ratioRoot_square (by decide) h
  unfold root?
  generalize Field.ratioRoot u v = x at candidate ⊢
  dsimp only
  split
  · rfl
  · next no => rw [dite_eq_left (candidate.resolve_left no)]; rfl

/-- Of r and -r, the one whose least significant bit is `x0` (5.1.3, step 4). -/
def withBit (r : Field p) (x0 : Nat) : Field p := if r.val % 2 = x0 then r else -r

theorem withBit_square (r : Field p) (x0 : Nat) : withBit r x0 * withBit r x0 = r * r := by
  unfold withBit; split <;> grind

/-- The equation of the curve is v x² = u (5.1.3, step 2). -/
theorem on_of_root {x y : Field p} (h : (d * y * y + 1) * (x * x) = y * y - 1) : -1 * x * x + y * y = 1 + d * x * x * y * y := by
  generalize d = e at h ⊢
  grind

/-- The point with a y-coordinate and the least significant bit of its x (5.1.3, steps 2 to 4). There is none when
x² = (y² - 1)/(d y² + 1) has no root. When x is 0 and its bit 1, there is none either if `strict`, as step 4 says; without that
check the point is the one with x = 0. It is a `bind` and no `match`, since the kernel unfolds a `match` first, and would then
compute `root?` of variables. -/
def ofY (strict : Bool) (y : Field p) (x0 : Nat) : Option Point :=
  (root? (y * y - 1) (d * y * y + 1)).bind fun r =>
    if strict ∧ r.val = 0 ∧ x0 = 1 then none
    else some ⟨withBit r.val x0, y, on_of_root ((congrArg _ (withBit_square r.val x0)).trans r.property)⟩

/-- The point of 32 bytes (5.1.3): `none` when y is not below p, when no x goes with it, or when x would be 0 with its bit 1. -/
def decode (bytes : ByteArray) : Option Point :=
  if h : bytes.size = 32 ∧ toNatLE bytes % 2 ^ 255 < p then ofY true ⟨toNatLE bytes % 2 ^ 255, h.2⟩ (toNatLE bytes >>> 255) else none

/-- The point of 32 bytes as BoringSSL and OpenSSL read a public key: without two of the checks of 5.1.3, so that y counts modulo p
and x = 0 may have its bit 1 (spec 063 FR16). -/
def decodeLenient (bytes : ByteArray) : Option Point :=
  if bytes.size = 32 then ofY false ((toNatLE bytes % 2 ^ 255 : Nat) : Field p) (toNatLE bytes >>> 255) else none

/-- d y² + 1 is not 0 (5.1.3, step 2): d would be a square, since -1 is. -/
theorem denominator_ne_zero (y : Field p) : d * y * y + 1 ≠ 0 := by
  intro h
  have nz : y ≠ 0 := by intro zero; rw [zero] at h; exact minus_one_ne_zero (by grind)
  have i := sqrtM1_square
  refine d_not_square (sqrtM1 / y) (Edwards.square nz ?_)
  rw [i]
  generalize d = e at h ⊢
  grind

/-- Two roots of v x² = u, for v other than 0, are the same or opposite. -/
theorem root_unique {u v r x : Field p} (nz : v ≠ 0) (hr : v * (r * r) = u) (hx : v * (x * x) = u) : r = x ∨ r = -x := by
  have : v * ((r - x) * (r + x)) = 0 := by grind
  rcases Lean.Grind.Field.of_mul_eq_zero this with a | a
  · exact absurd a nz
  · rcases Lean.Grind.Field.of_mul_eq_zero a with a | a
    · left; grind
    · right; grind

/-- Of r = ± x, the one whose last bit is that of x is x. -/
theorem withBit_eq {r x : Field p} (h : r = x ∨ r = -x) : withBit r (x.val % 2) = x := by
  unfold withBit
  by_cases zero : x = 0
  · have : r = 0 := by rcases h with a | a <;> rw [a, zero]; grind
    rw [this, zero, ite_eq_left rfl]
  · have parity := Field.neg_val_mod_two (by decide) zero
    rcases h with a | a
    · rw [a, ite_eq_left rfl]
    · rw [a, parity]
      have : x.val % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [ite_eq_right (by omega)]; grind

/-- When r = ± x is 0, x is 0. -/
theorem zero_of_root {r x : Field p} (h : r = x ∨ r = -x) (zero : r = 0) : x = 0 := by
  rcases h with a | a <;> rw [zero] at a <;> grind

/-- A point is its coordinates. -/
theorem Point.mk_eq {x y : Field p} {on : -1 * x * x + y * y = 1 + d * x * x * y * y} {P : Point} (hx : x = P.x) (hy : y = P.y) :
    (⟨x, y, on⟩ : Point) = P := by
  subst hx hy; rfl

/-- A point is found from its y and the last bit of its x. -/
theorem ofY_self (strict : Bool) (P : Point) : ofY strict P.y (P.x.val % 2) = some P := by
  have root : (d * P.y * P.y + 1) * (P.x * P.x) = P.y * P.y - 1 := by
    have on := P.on
    generalize d = e at on ⊢
    grind
  obtain ⟨⟨r, spec⟩, hr⟩ := Option.isSome_iff_exists.mp (root?_isSome root)
  have either := root_unique (denominator_ne_zero P.y) spec root
  have kept : ¬(strict = true ∧ r = 0 ∧ P.x.val % 2 = 1) := by
    rintro ⟨_, zero, one⟩
    rw [zero_of_root either zero, Field.val_zero] at one; exact absurd one (by decide)
  unfold ofY
  rw [hr, Option.bind_some, ite_eq_right kept]
  exact congrArg some (Point.mk_eq (withBit_eq either) rfl)

/-- spec 063 FR5: decoding the bytes of a point gives the point, whatever the point is: no point is refused. -/
theorem decode_encode (P : Point) : decode (encode P) = some P := by
  have hy := P.y.lt
  have hx : P.x.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have n : toNatLE (encode P) = P.y.val + 2 ^ 255 * (P.x.val % 2) :=
    toNatLE_ofNatLE (by simp only [p] at hy; omega)
  have hmod : (P.y.val + 2 ^ 255 * (P.x.val % 2)) % 2 ^ 255 = P.y.val := by simp only [p] at hy; omega
  have hdiv : (P.y.val + 2 ^ 255 * (P.x.val % 2)) >>> 255 = P.x.val % 2 := by
    rw [Nat.shiftRight_eq_div_pow]; simp only [p] at hy; omega
  unfold decode
  simp only [n, hmod, hdiv]
  rw [dite_eq_left ⟨size_ofNatLE _ _, hy⟩]
  exact ofY_self true P

/-- What `ofY` gives has that y, and that bit when `strict`. -/
theorem ofY_spec {strict : Bool} {y : Field p} {x0 : Nat} {P : Point} (h : ofY strict y x0 = some P) :
    P.y = y ∧ (strict = true → x0 < 2 → P.x.val % 2 = x0) := by
  unfold ofY at h
  obtain ⟨⟨r, spec⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · simp at h
  · next kept =>
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨rfl, fun s bit => ?_⟩
    subst s
    show (withBit r x0).val % 2 = x0
    unfold withBit
    split
    · next same => exact same
    · next other =>
      have : r.val % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases zero : r = 0
      · rw [zero, Field.val_zero] at other
        exact absurd ⟨rfl, zero, by omega⟩ kept
      · rw [Field.neg_val_mod_two (by decide) zero]; omega

/-- The bytes that a point was decoded from are its bytes: each point has only one encoding that `decode` takes. -/
theorem encode_decode {bytes : ByteArray} {P : Point} (h : decode bytes = some P) : encode P = bytes := by
  unfold decode at h
  split at h
  · next ok =>
    obtain ⟨size, _⟩ := ok
    have lt := toNatLE_lt bytes
    rw [size] at lt
    have bit : toNatLE bytes >>> 255 < 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
    obtain ⟨hy, hx⟩ := ofY_spec h
    unfold encode
    rw [hx rfl bit, hy]
    have whole : toNatLE bytes % 2 ^ 255 + 2 ^ 255 * (toNatLE bytes >>> 255) = toNatLE bytes := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.mod_add_div _ _
    show ofNatLE 32 (toNatLE bytes % 2 ^ 255 + 2 ^ 255 * (toNatLE bytes >>> 255)) = bytes
    rw [whole, ← size, ofNatLE_toNatLE]
  · simp at h

/-- spec 063 FR5: bytes are those of a point exactly when they decode to it. So it is the same whether a verifier compares the bytes
of [S]B - [k]A' with those of R, as BoringSSL and OpenSSL do, or decodes R and compares the points, as RFC 8032, 5.1.7 says. -/
theorem encode_eq_iff {bytes : ByteArray} {P : Point} : encode P = bytes ↔ decode bytes = some P :=
  ⟨fun h => h ▸ decode_encode P, encode_decode⟩

/-- Reading leniently gives the same point wherever `decode` gives one. -/
theorem decodeLenient_of_decode {bytes : ByteArray} {P : Point} (h : decode bytes = some P) : decodeLenient bytes = some P := by
  rw [← encode_decode h]
  have hy := P.y.lt
  have hx : P.x.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have n : toNatLE (encode P) = P.y.val + 2 ^ 255 * (P.x.val % 2) := toNatLE_ofNatLE (by simp only [p] at hy; omega)
  have hmod : (P.y.val + 2 ^ 255 * (P.x.val % 2)) % 2 ^ 255 = P.y.val := by simp only [p] at hy; omega
  have hdiv : (P.y.val + 2 ^ 255 * (P.x.val % 2)) >>> 255 = P.x.val % 2 := by
    rw [Nat.shiftRight_eq_div_pow]; simp only [p] at hy; omega
  have cast : ((P.y.val : Nat) : Field p) = P.y := Field.ext (by rw [Field.val_natCast, Nat.mod_eq_of_lt hy])
  unfold decodeLenient
  rw [n, hmod, hdiv, cast, ite_eq_left (show (encode P).size = 32 from size_ofNatLE _ _)]
  exact ofY_self false P

/-! ## Keys and signatures -/

/-- SHA-512, which Ed25519 uses (5.1). -/
def sha512 (m : ByteArray) : ByteArray := Hash.sha512.digest m

/-- The secret scalar of a private key (5.1.5, steps 2 and 3): the first half of its digest, pruned, as a little-endian number. -/
def secretScalar (h : ByteArray) : Nat :=
  toNatLE (tabulate 32 fun i => if i = 0 then h[0]! &&& 248 else if i = 31 then (h[31]! &&& 127) ||| 64 else h[i]!)

/-- The public key of a private key of 32 bytes (5.1.5). -/
def publicKey (seed : ByteArray) : Option ByteArray :=
  if seed.size = 32 then some (encode (mul (secretScalar (sha512 seed)) B)) else none

/-- dom2(F, C) (2): empty for Ed25519, and for the two others their prefix, F, the context's length and the context, which is empty where none is given. F is 0 for Ed25519ctx and 1 for Ed25519ph. -/
def dom2 (context : Option ByteArray) (isHashed : Bool := false) : ByteArray :=
  match context, isHashed with
  | none, false => .empty
  | context, _ =>
    let c := context.getD .empty
    ("SigEd25519 no Ed25519 collisions".toUTF8.push (if isHashed then 1 else 0)).push c.size.toUInt8 ++ c

/-- PH: "For Ed25519ph, phflag=1 and PH is SHA512 instead. That is, the input is hashed using SHA-512 before signing with Ed25519" (5.1). For the two others it's the message itself. -/
def preHash (isHashed : Bool) (message : ByteArray) : ByteArray := if isHashed then sha512 message else message

/-- A signature of a message (5.1.6) with a private key of 32 bytes: Ed25519, Ed25519ctx with a context of at most 255 bytes, or Ed25519ph with `isHashed`.
`none` when the key or the context has another length. -/
def sign (seed message : ByteArray) (context : Option ByteArray := none) (isHashed : Bool := false) : Option ByteArray :=
  if seed.size = 32 ∧ (context.map (·.size)).getD 0 ≤ 255 then
    let message := preHash isHashed message
    let dom := dom2 context isHashed
    let h := sha512 seed
    let s := secretScalar h
    let A := encode (mul s B)
    let r := toNatLE (sha512 (dom ++ h.extract 32 64 ++ message))
    let R := encode (mul (r % L) B)
    let k := toNatLE (sha512 (dom ++ R ++ A ++ message))
    some (R ++ ofNatLE 32 ((r + k * s) % L))
  else none

/-- How a verifier decides, where RFC 8032, 5.1.7 leaves it open or where implementations depart from it (spec 063 DEC-5, FR16).
Whether R is compared as bytes or as a point is no choice: `encode_eq_iff`. -/
structure Rule where
  /-- [8][S]B = [8]R + [8][k]A', rather than [S]B = R + [k]A', which step 3 calls sufficient but not required. -/
  cofactored : Bool
  /-- k modulo L, as BoringSSL, OpenSSL and NSS take it, where step 2 takes the whole number. The two differ only for a key with a
  part of small order, and only without the cofactor. -/
  reduceK : Bool
  /-- The public key decoded as 5.1.3 says, as NSS does; otherwise with `decodeLenient`, as BoringSSL and OpenSSL do. -/
  strictKey : Bool
  /-- A public key or an R of small order refused, as the pinned Web Crypto standard asks. -/
  refuseSmallOrder : Bool

/-- The rule of RFC 8032 itself: the equation with the cofactor, k whole, the key decoded by 5.1.3, and nothing more refused. The
texts of certificates (RFC 8410), of TLS (see RFC 9846, 4.3.3) and of signatures over HTTP messages (see RFC 9421, 3.3.6) ask for it. -/
def Rule.rfc : Rule := { cofactored := true, reduceK := false, strictKey := true, refuseSmallOrder := false }

/-- The rule of the pinned Web Crypto standard (Ed25519, Verify), whatever a browser does: a key or an R that is no point or one
of small order is refused, and the equation is RFC 8032's without the cofactor, with the k of its step 2, which is whole. -/
def Rule.webCrypto : Rule := { cofactored := false, reduceK := false, strictKey := true, refuseSmallOrder := true }

/-- Whether a signature of 64 bytes is one of a message by a public key of 32 (5.1.7), by a rule. -/
def verify (rule : Rule) (key message signature : ByteArray) (context : Option ByteArray := none) (isHashed : Bool := false) : Bool :=
  if signature.size = 64 ∧ key.size = 32 ∧ (context.map (·.size)).getD 0 ≤ 255 then
    let Rb := signature.extract 0 32
    let S := toNatLE (signature.extract 32 64)
    match decode Rb, if rule.strictKey then decode key else decodeLenient key with
    | some R, some A =>
      if L ≤ S then false
      else if rule.refuseSmallOrder && (isSmallOrder A || isSmallOrder R) then false
      else
        let k := toNatLE (sha512 (dom2 context isHashed ++ Rb ++ key ++ preHash isHashed message))
        let k := if rule.reduceK then k % L else k
        if rule.cofactored then mul 8 (mul S B) == mul 8 R + mul 8 (mul k A) else mul S B == R + mul k A
    | _, _ => false
  else false

end Ed25519

end Crypto
