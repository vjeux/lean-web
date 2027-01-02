import NodeHost.Openssl.Pairs
import NodeHost.Openssl.Parameters

/-!
# The curve of a key

A key has a curve by its name or by its numbers, and says how the curve and its points are to be written down. What somebody says of it with parameters is in EVP_PKEY-EC(7), and what OpenSSL does with that in `EC_GROUP_new_from_params`, `ec_group_explicit_to_named`
and `EC_GROUP_set_generator` of [`crypto/ec/ec_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ec_lib.c).
-/

namespace NodeHost.Openssl.Groups

open Node.Cpp
open Crypto.Ec (Domain Point BaseField)
open Crypto.Number (len)
open Curves (ofCurves)

/-- `EC_R_…` of `openssl/ecerr.h` -/
def invalidField : Nat := 103
def invalidOrder : Nat := 122
def unsupportedField : Nat := 131
def invalidCurve : Nat := 141
def fieldTooLarge : Nat := 143
def wrongParameters : Nat := 145
def unknownCofactor : Nat := 164
def invalidA : Nat := 168
def invalidB : Nat := 169
def invalidCofactor : Nat := 171
def invalidP : Nat := 172
def invalidGenerator : Nat := 173
def invalidSeed : Nat := 175

/-- A curve by its place. One without an identifier is written down by its numbers from the beginning (`ec_group_new_from_data`). -/
def byPlace (place : Nat) : Option EcGroup := (Curves.all[place]?).map fun (own, domain) => { place := some place, domain, isNamed := (identifier? own.nid).isSome }

/-- The place of the curve of an object, and of one with a name, which NIST's own names come before (`ossl_ec_curve_name2nid` in
[`crypto/evp/ec_support.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/ec_support.c)). -/
def placeOf (nid : Nat) : Option Nat := Curves.all.findIdx? (·.1.nid == nid)
def placeNamed (name : String) : Option Nat := match Curves.all.find? (·.1.nist == some name) with
  | some (own, _) => placeOf own.nid
  | none => Curves.all.findIdx? (key ·.1.name == key name)

/-- The number of the curve's object, and 0 for a curve without a name; and the name that a key says. -/
def number (own : EcGroup) : Nat := ((own.place.bind (Curves.all[·]?)).map (·.1.nid)).getD 0
def name? (own : EcGroup) : Option String := (own.place.bind (Curves.all[·]?)).map (·.1.name)
/-- `NID_sm2` -/
def sm2 : Nat := 1172

/-- Whether two are the same curve, as `EC_GROUP_cmp(3)` says it: a cofactor counts only when both have one. -/
def isSame (a b : EcGroup) : Bool :=
  if number a ≠ 0 && number b ≠ 0 then number a = number b
  else
    let (p, q) := (a.domain, b.domain)
    p.field = q.field && p.a = q.a && p.b = q.b && p.gx = q.gx && p.gy = q.gy && p.n = q.n && (p.h = 0 || q.h = 0 || p.h = q.h)

/-! ## The names of what belongs to a curve: [`crypto/ec/ec_backend.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ec_backend.c) -/

def forms : List (String × UInt32) := [("uncompressed", 4), ("compressed", 2), ("hybrid", 6)]
def encodings : List (String × Bool) := [("explicit", false), ("named_curve", true)]
def checks : List (String × Nat) := [("default", 0), ("named", 1), ("named-nist", 2)]

def find? {α : Type} (all : List (String × α)) (name : String) : Option α := (all.find? (key ·.1 == key name)).map (·.2)
/-- The word of a parameter that is a text. -/
def wordOf (own : Parameter) : Option String := if own.kind == typeOfText then own.data.map fun bytes => .ofList (bytes.toList.map fun b => Char.ofNat b.toNat) else none

/-! ## A curve by its numbers -/

/-- The cofactor when nobody says one: from Hasse's bound, and 0 when the order is too small to know it (`ec_guess_cofactor`). -/
def guessCofactor (field : BaseField) (n : Nat) : Nat :=
  let (bits, q) := match field with
    | .prime p => (len p, p)
    | .binary m _ => (m + 1, 2 ^ m)
  if len n ≤ (bits + 1) / 2 + 3 then 0 else (n / 2 + q + 1) / n

/-- A curve by its numbers, and the one with a name that has the same ones, which still is written down by its numbers. -/
def ofNumbers (domain : Domain) : EcGroup :=
  let isIt (own : Domain) := own.field = domain.field && own.a = domain.a && own.b = domain.b && own.gx = domain.gx && own.gy = domain.gy && own.n = domain.n
  let guessed := guessCofactor domain.field domain.n
  match Curves.all.findIdx? fun (_, own) => isIt own && (guessed = 0 || own.h = guessed) with
  | some place => { place, domain := { ((Curves.all[place]?).map (·.2)).getD domain with seed := domain.seed.bind fun _ => ((Curves.all[place]?).bind (·.2.seed)) }, isNamed := false, wasExplicit := true }
  | none => { place := none, domain, isNamed := false, wasExplicit := true }

/-- What parameters say of a curve that has a name or stays as it is: how its points and the curve itself are written, and its seed (`ossl_ec_group_set_params`). -/
def withWords (own : EcGroup) (words : List Parameter) : M (Option EcGroup) := do
  let mut own := own
  if let some word := named words "point-format" then
    let some form := (wordOf word).bind (find? forms) | return ← Curves.refuse Curves.invalidForm none
    own := { own with form }
  if let some word := named words "encoding" then
    let some isNamed := (wordOf word).bind (find? encodings) | return ← Curves.refuse Curves.invalidForm none
    own := { own with isNamed }
  if let some word := named words "seed" then
    let some seed := if word.kind == typeOfOctets then word.data else none | return ← Curves.refuse invalidSeed none
    own := { own with domain := { own.domain with seed := if seed.isEmpty then none else some seed } }
  return some own

/-- The octets of a point of the curve to come, and the curve with everything that is known of it. -/
def ofWords (words : List Parameter) : M (Option EcGroup) := do
  if let some word := named words "group" then
    let some name := wordOf word
      | if word.kind != typeOfText then raise ofLibrary otherType
        return none
    let some own := (placeNamed name).bind byPlace | return ← Curves.refuse invalidCurve none
    let some own ← withWords own words | return none
    let some word := named words "decoded-from-explicit" | return some own
    let some n ← word.asSigned | return ← Curves.refuse wrongParameters none
    return some { own with wasExplicit := n > 0 }
  let some field := (named words "field-type").bind wordOf | return ← Curves.refuse invalidField none
  let isPrime := key field = "prime-field"
  if !isPrime && key field ≠ "characteristic-two-field" then return ← Curves.refuse unsupportedField none
  let some a ← big "a" | return ← Curves.refuse invalidA none
  let some b ← big "b" | return ← Curves.refuse invalidB none
  let some p ← big "p" | return ← Curves.refuse invalidP none
  if isPrime && p = 0 then return ← Curves.refuse invalidP none
  -- `OPENSSL_ECC_MAX_FIELD_BITS`
  if isPrime && len p > 661 then return ← Curves.refuse fieldTooLarge none
  let wrongField (errors : List (Nat × Nat)) : M (Option EcGroup) := do
    for (part, reason) in errors do raise part reason
    Curves.refuse (common 16) none  -- `ERR_R_EC_LIB`
  -- An even number has no inverse modulo a power of 2 (`BN_MONT_CTX_set`), and a binary field has a polynomial of three or five terms (`ossl_ec_GF2m_simple_group_set_curve`).
  if isPrime && p % 2 = 0 then return ← wrongField [(Numbers.ofNumbers, 108), (ofCurves, common 3)]
  if isPrime && len p ≤ 2 then return ← wrongField [(ofCurves, invalidField)]
  if !isPrime && ((List.range (len p)).filter p.testBit).length ∉ [3, 5] then return ← wrongField [(ofCurves, unsupportedField)]
  let field : BaseField := if isPrime then .prime p else .binary (len p - 1) p
  if field.bits > 661 then return ← wrongField [(ofCurves, fieldTooLarge)]
  let seed ← match named words "seed" with
    | none => pure none
    | some word =>
      if word.kind != typeOfOctets then return ← Curves.refuse invalidSeed none
      pure (word.data.bind fun own => if own.isEmpty then none else some own)
  let some bytes := (named words "generator").bind fun word => if word.kind == typeOfOctets && word.size > 0 then word.data else none
    | return ← Curves.refuse invalidGenerator none
  let domain : Domain := { field, a := field.ofNat a, b := field.ofNat b, gx := 0, gy := 0, n := 0, h := 0, seed }
  let some (own, true) ← Curves.pointIn domain bytes | return ← Curves.refuse invalidGenerator none
  let some n ← big "order" | return ← Curves.refuse invalidOrder none
  if n = 0 || len n > field.bits + 1 then return ← Curves.refuse invalidOrder none
  let h ← match named words "cofactor" with
    | none => pure 0
    | some word =>
      let some h ← word.asBig | return ← Curves.refuse invalidCofactor none
      pure h
  let .affine gx gy := own
    -- The library looks for a curve with these numbers, finds no coordinates, and asks for the curve with the number -1 then (`ec_group_explicit_to_named`).
    | raise ofCurves Curves.atInfinity
      let _ ← Curves.ofName (-1)
      return ← Curves.refuse 174 none  -- `EC_R_INVALID_NAMED_GROUP_CONVERSION`
  let found := ofNumbers { domain with gx, gy, n, h := if h = 0 then guessCofactor field n else h }
  let found := { found with form := UInt32.ofNat (((bytes[0]?).map (·.toNat)).getD 0 / 2 * 2) }
  if found.place.isSome then return some { found with form := 4 }
  if let some word := named words "encoding" then
    let some false := (wordOf word).bind (find? encodings) | return ← Curves.refuse Curves.invalidEncoding none
  return some found
where
  big (name : String) : M (Option Nat) := match named words name with
    | some word => word.asBig
    | none => do
      raise ofLibrary (fatal 258)  -- `ERR_R_PASSED_NULL_PARAMETER`
      return none

/-- How many bytes ECDSA's two numbers have at most in DER (`ECDSA_size(3)`). -/
def signatureSize (n : Nat) : Nat := (Pairs.write n n).size

end NodeHost.Openssl.Groups
