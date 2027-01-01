import Crypto.Jose.CoseKeys
import Crypto.Jose.Tokens

/-!
# What JOSE, COSE, CBOR and JSON refuse, and where their limits are

The texts' own examples are in the suite `crypto/printed`. Here is what they don't have: a case on each side of every limit, and what nobody may take. What asks for a curve takes Lean's interpreter too long, and the compiled program
says whether it holds (`Crypto.Test.Held`).
-/

namespace Crypto.Test.Jose

open Crypto.Jose Crypto.Pkix Crypto.Encoding

/-- Whether each of some cases is as it should be. A list, and no chain of `&&`, which takes the compiler more memory with each of them. -/
def every (own : List Bool) : Bool := own.all id

/-! ## JSON and CBOR -/

/-- spec 063 FR9, FR15: texts that are JSON and texts that are none (see ECMA-404, 5 to 9). A value can have 256 others around it. -/
def json_cases : Bool :=
  let is (text : String) (own : Json) : Bool := Json.read text == some own
  let refuses (text : String) : Bool := (Json.read text).isNone
  let nested (n : Nat) : String := String.ofList (List.replicate n '[' ++ List.replicate n ']')
  every [is " [ ] " (.array []), is "{\"a\":[true,false,null],\"a\":{}}" (.object [("a", .array [.bool true, .bool false, .null]), ("a", .object [])]), is "-0" (.number 0 0), is "1.50e+3" (.number 150 1), is "2E-2" (.number 2 (-2)),
    is "\"\\uD834\\uDD1E\\n\\/\"" (.string (String.ofList [Char.ofNat 0x1D11E, '\n', '/'])), is (nested 1) (.array []), (Json.read (nested 257)).isSome,
    ["", "01", "-", "1.", ".5", "+1", "1e", "0x1", "[1,]", "[1 2]", "[", "{\"a\":1,}", "{a:1}", "{\"a\" 1}", "{\"a\":1", "tru", "nullx", "1 2", "\"a", "\"\t\"", "\"\\x41\"", "\"\\u12\"", "\"\\uDEAD\"", "\"\\uD834x\"", "\"\\uD834\\u0041\"", "'a'",
      nested 258].all refuses]
#guard json_cases

/-- spec 063 FR9: what a thumbprint is made of, for members of any kind: the names in order, in the objects of an object as well, and "1.024e3" "MUST be represented as "1024"" (RFC 7638, 3.3). -/
def canonical_cases : Bool :=
  let canonical (text : String) : Option String := (Json.read text).map (·.sorted.write)
  every [canonical "{ \"b\": 1.024e3, \"a\": [{\"d\": 10, \"c\": \"\\\"\"}], \"B\": -5.0 }" == some "{\"B\":-5,\"a\":[{\"c\":\"\\\"\",\"d\":10}],\"b\":1024}", canonical "0.10" == some "1e-1"]
#guard canonical_cases

/-- spec 063 FR9, FR15: data items that are valid and those that aren't (RFC 8949, 3, 3.1, 3.2.3 and 5.6.1; erratum 8589), what an encoder has no octets for (RFC 8949, 3.3), and the form of CTAP2. An item can have 256 others around it. -/
def cbor_cases : Bool :=
  let takes (own : List UInt8) : Bool := (Cbor.decode ⟨own.toArray⟩).isSome
  let writes (own : Cbor.Item) (octets : List UInt8) : Bool := Cbor.encode own == some ⟨octets.toArray⟩
  every [
    -- A map with the keys 0 and 0.0, and then with 0.0 and -0.0, also in an array; and with two values that are no numbers, which differ in their sign.
    takes [0xA2, 0x00, 0x01, 0xF9, 0x00, 0x00, 0x02], !takes [0xA2, 0xF9, 0x00, 0x00, 0x01, 0xF9, 0x80, 0x00, 0x02], !takes [0xA2, 0x81, 0xF9, 0x00, 0x00, 0x01, 0x81, 0xF9, 0x80, 0x00, 0x02],
    takes [0xA2, 0xF9, 0x7E, 0x00, 0x01, 0xF9, 0xFE, 0x00, 0x02], !takes [0xA2, 0xF9, 0x7E, 0x00, 0x01, 0xFB, 0x7F, 0xF8, 0, 0, 0, 0, 0, 0, 0x02], !takes [0xA2, 0x01, 0x01, 0x18, 0x01, 0x02],
    -- Texts that are no UTF-8, one of them only in its pieces.
    !takes [0x62, 0xC0, 0xAE], takes [0x62, 0xC3, 0xBC], !takes [0x7F, 0x61, 0xC3, 0x61, 0xBC, 0xFF], takes [0x7F, 0x62, 0xC3, 0xBC, 0x60, 0xFF],
    takes (List.replicate 256 0x81 ++ [0x00]), !takes (List.replicate 257 0x81 ++ [0x00]),
    writes (.integer (2 ^ 64 - 1)) [0x1B, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF], (Cbor.encode (.integer (2 ^ 64))).isNone, writes (.integer (-2 ^ 64)) [0x3B, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF],
    (Cbor.encode (.integer (-2 ^ 64 - 1))).isNone, writes (.simple 23) [0xF7], (Cbor.encode (.simple 24)).isNone, (Cbor.encode (.array [.simple 31])).isNone, writes (.simple 32) [0xF8, 0x20], writes (.simple 255) [0xF8, 0xFF],
    (Cbor.encode (.simple 256)).isNone, (Cbor.encode (.tagged (2 ^ 64) (.simple 22))).isNone, writes (.tagged 32 (.simple 22)) [0xD8, 0x20, 0xF6],
    -- CTAP2: the major type first, no tag, and no more than four levels.
    Cbor.isCtapCanonical ⟨#[0xA2, 0x18, 0x20, 0x00, 0x20, 0x00]⟩, !Cbor.isCtapCanonical ⟨#[0xA2, 0x20, 0x00, 0x18, 0x20, 0x00]⟩, Cbor.isCtapCanonical ⟨#[0x81, 0x81, 0x81, 0x81, 0x00]⟩, !Cbor.isCtapCanonical ⟨#[0x81, 0x81, 0x81, 0x81, 0x80]⟩,
    !Cbor.isCtapCanonical ⟨#[0xC1, 0x00]⟩, !Cbor.isCtapCanonical ⟨#[0x18, 0x01]⟩]
#guard cbor_cases

/-! ## Keys -/

def object (members : List (String × String)) : Json := .object (members.map fun (name, value) => (name, .string value))
def takesKey (own : Json) (rule : KeyRule := {}) : Bool := (WebKey.of own rule).toBool

/-- A key for codes with so many octets. -/
def secret (size : Nat := 32) (more : List (String × Json) := []) : Json := .object ([("kty", .string "oct"), ("k", .string (base64urlOf (zeros size)))] ++ more)

/-- spec 063 FR9, FR15: what a JSON Web Key can say besides, and how strictly its octets are read: no pads, no other characters, no bits behind the last octet (RFC 7515, 2); every name once (RFC 7517, 4); and operations that are there once and fit the
use (RFC 7517, 4.3). -/
def web_key_cases : Bool :=
  let text (own : String) : Json := object [("kty", "oct"), ("k", own)]
  let operations (all : List String) : List (String × Json) := [("key_ops", .array (all.map .string))]
  let allows (more : List (String × Json)) (operation : KeyOperation) : Option Bool := ((WebKey.of (secret 32 more)).toOption).map (·.allows operation)
  every [takesKey (text "AAE"), takesKey (text ""), ["AAE=", "AA\nE", "A+E", "A/E", "AAF", "A"].all (fun own => !takesKey (text own)), takesKey (text "AAF") { base64 := { takesBits := true } },
    !takesKey (object [("k", "AAE")]), !takesKey (object [("kty", "OCT"), ("k", "AAE")]), !takesKey (object [("kty", "oct")]), !takesKey (object [("kty", "oct"), ("k", "AAE"), ("k", "AAE")]), !takesKey (.array []),
    !takesKey (.object [("kty", .string "oct"), ("k", .number 1 0)]), takesKey (object [("kty", "oct"), ("k", "AAE"), ("something", "else")]),
    takesKey (secret 32 (operations ["sign", "verify", "another"])), !takesKey (secret 32 (operations ["sign", "sign"])), !takesKey (secret 32 [("key_ops", .string "sign")]), !takesKey (secret 32 [("use", .null)]),
    takesKey (secret 32 (("use", .string "sig") :: operations ["verify"])), !takesKey (secret 32 (("use", .string "sig") :: operations ["encrypt"])), !takesKey (secret 32 (("use", .string "enc") :: operations ["sign"])),
    allows [] .sign == some true, allows (operations ["verify"]) .sign == some false, allows (operations ["verify"]) .verify == some true, allows [("use", .string "enc")] .verify == some false, allows [("use", .string "sig")] .verify == some true,
    takesKey (secret 32 [("x5u", .string "https://example.com/a")]), !takesKey (secret 32 [("x5u", .string "a")]), !takesKey (secret 32 [("x5c", .array [])]), !takesKey (secret 32 [("ext", .string "true")]), takesKey (secret 32 [("ext", .bool true)]),
    !takesKey (secret 32 [("x5t", .string (base64urlOf (zeros 19)))]), takesKey (secret 32 [("x5t", .string (base64urlOf (zeros 20)))])]
#guard web_key_cases

/-- The key of P-256 whose private number is 1. -/
def one : ByteArray := ofNatBE 32 1
def p256 : EcParameters := .named [1, 2, 840, 10045, 3, 1, 7]
def coordinate (is : Ec.Domain → Nat) (size : Nat := 32) : ByteArray := (p256.domain?.map fun domain => ofNatBE size (is domain)).getD .empty
def curveKey (x : ByteArray := coordinate (·.gx)) (y : ByteArray := coordinate (·.gy)) (more : List (String × String) := []) (curve : String := "P-256") : Json :=
  object ([("kty", "EC"), ("crv", curve), ("x", base64urlOf x), ("y", base64urlOf y)] ++ more)
def private_ (d : ByteArray := one) : List (String × String) := [("d", base64urlOf d)]

/-- spec 063 FR9, FR15: keys of curves and of RSA. "The length of this octet string MUST be the full size of a coordinate" (RFC 7518, 6.2.1.2), a point has to be on its curve and the private number has to be its own; the numbers of an RSA key have the
fewest octets (RFC 7518, 2), its primes give the modulus, and its exponents fit them (RFC 8017, 3.2). -/
def web_key_numbers (_ : Unit) : Bool :=
  let y' := coordinate fun domain => domain.field.order - domain.gy
  every [takesKey (curveKey), takesKey (curveKey (y := y')), !takesKey (curveKey (coordinate (·.gx) 33)), !takesKey (curveKey (y := coordinate (·.gy) 33)), !takesKey (curveKey (y := coordinate (·.gx))), !takesKey (curveKey (curve := "P-384")),
    !takesKey (curveKey (curve := "p-256")), !takesKey (object [("kty", "EC"), ("crv", "P-256"), ("x", base64urlOf (coordinate (·.gx)))]), takesKey (curveKey (more := private_)), !takesKey (curveKey (y := y') (more := private_)),
    !takesKey (curveKey (more := private_ (ofNatBE 31 1))), !takesKey (curveKey (more := private_ (zeros 32))), !takesKey (curveKey (more := private_ (ofNatBE 32 2))),
    !takesKey (curveKey (more := private_ (coordinate fun domain => domain.n + 1))), takesKey (curveKey (more := private_ (coordinate fun domain => domain.n - 1)) (y := y')),
    -- The primes 11 and 17, and then 5 behind them.
    rsa 187 7 23 [("p", 11), ("q", 17), ("dp", 3), ("dq", 7), ("qi", 2)], !rsa 189 7 23 [("p", 11), ("q", 17), ("dp", 3), ("dq", 7), ("qi", 2)], !rsa 187 7 23 [("p", 11), ("q", 17), ("dp", 3), ("dq", 7), ("qi", 3)],
    !rsa 187 7 23 [("p", 11), ("q", 17), ("dp", 4), ("dq", 7), ("qi", 2)], !rsa 187 7 24 [("p", 11), ("q", 17), ("dp", 3), ("dq", 7), ("qi", 2)], !rsa 187 7 23 [("p", 11), ("q", 17), ("dp", 3), ("dq", 7)], rsa 187 7 23 [], !rsa 187 7 187 [],
    !rsa 187 8 23 [], !rsa 188 7 23 [], !rsa 187 1 23 [], !rsa 187 187 23 [],
    rsa 935 7 23 [("p", 11), ("q", 17), ("dp", 3), ("dq", 7), ("qi", 2)] [[("r", 5), ("d", 3), ("t", 3)]], !rsa 935 7 23 [("p", 11), ("q", 17), ("dp", 3), ("dq", 7), ("qi", 2)] [[("r", 5), ("d", 3), ("t", 2)]],
    !rsa 935 7 23 [] [[("r", 5), ("d", 3), ("t", 3)]], !takesKey (rsaKey 187 7 23 [("p", 11), ("q", 17), ("dp", 3), ("dq", 7), ("qi", 2)] (some [])),
    !takesKey (object [("kty", "RSA"), ("n", base64urlOf ⟨#[0, 187]⟩), ("e", "Bw")]), takesKey (object [("kty", "RSA"), ("n", base64urlOf ⟨#[0, 187]⟩), ("e", "Bw")]) { takesLeadingZeros := true }, takesKey (object [("kty", "RSA"), ("n", "uw"), ("e", "Bw")]),
    !takesKey (object [("kty", "RSA"), ("n", "uw"), ("e", "Bw"), ("p", "Cw")])]
where
  rsaKey (n e d : Nat) (more : List (String × Nat)) (others : Option (List (List (String × Nat)))) : Json :=
    let members (all : List (String × Nat)) : List (String × Json) := all.map fun (name, n) => (name, numberMember n)
    .object ([("kty", .string "RSA")] ++ members ([("n", n), ("e", e), ("d", d)] ++ more) ++ (others.map fun all => ("oth", .array (all.map fun one => .object (members one)))).toList)
  rsa (n e d : Nat) (more : List (String × Nat)) (others : List (List (String × Nat)) := []) : Bool := takesKey (rsaKey n e d more (if others.isEmpty then none else some others))

/-- spec 063 FR9, FR7: keys of the three hybrid mechanisms, which JSON Web Keys alone have: each is read and written back, and so is its public half; and one with an octet more or fewer, without its "alg", with another name or another seed is none (RFC 9964, 3
and 7.3). No form of ASN.1 has an identifier for them. -/
def hybrid_keys_cases (_ : Unit) : Bool := Hybrid.named.length == 3 && Hybrid.named.all fun (label, own) => (do
  let seed := ofNatBE 32 (2 ^ 255 + 7)
  let half ← own.kem.publicOf seed
  let key (pub : ByteArray) (priv : Option ByteArray) (alg : List (String × String) := [("alg", label)]) : Json :=
    object ([("kty", "AKP")] ++ alg ++ [("pub", base64urlOf pub)] ++ (priv.map fun priv => ("priv", base64urlOf priv)).toList)
  let both ← (WebKey.of (key half (some seed))).toOption
  let isSame := match both.material with
    | .privateKey (.hybridKem one priv) (.hybridKem two pub) => one == label && two == label && priv == seed && pub == half
    | _ => false
  let inAsn1 := match both.material with
    | .privateKey priv pub => priv.info.toOption.isSome || pub.info.toOption.isSome
    | _ => true
  return every [isSame, both.write == some (key half (some seed)), takesKey (key half none), !inAsn1, both.material.thumbprintInput == (WebKey.of (key half none)).toOption.bind (·.material.thumbprintInput),
    !takesKey (key (half.push 0) none), !takesKey (key (half.extract 1 half.size) none), !takesKey (key half (some (seed.push 0))), !takesKey (key half (some (seed.extract 0 31))), !takesKey (key half (some (zeros 32))),
    !takesKey (key half none []), !takesKey (key half none [("alg", "MLKEM768")])]).getD false

/-- spec 063 FR9, FR15: keys of COSE. A point can have a bit for its y (RFC 9053, 7.1.1), which no credential of Web Authentication can have (see Web Authentication Level 3, 5.8.5); a private key needs no point; and a key is used with its own algorithm and for
its own operations alone (RFC 9052, 7.1). The octets of the last case are those of an authenticator (see Web Authentication Level 3, 6.5.1.1). -/
def cose_key_cases (_ : Unit) : Bool :=
  let of (own : List (Int × Cbor.Item)) : Option CoseKey := (CoseKey.of (.map (own.map fun (label, value) => (.integer label, value)))).toOption
  let (x, y) := (Cbor.Item.bytes (coordinate (·.gx)), Cbor.Item.bytes (coordinate (·.gy)))
  let point : List (Int × Cbor.Item) := [(1, .integer 2), (-1, .integer 1), (-2, x), (-3, y)]
  let isOdd := (coordinate (·.gy)).data.back?.any (· % 2 = 1)
  let bit (own : Bool) : List (Int × Cbor.Item) := [(1, .integer 2), (-1, .integer 1), (-2, x), (-3, .simple (if own then 21 else 20))]
  let same (a b : Option CoseKey) : Bool := ((a.bind (·.material.members)) == (b.bind (·.material.members))) && a.isSome
  every [(of point).isSome, same (of (bit isOdd)) (of point), (of (bit isOdd)).any (·.isCompressed), (of (bit !isOdd)).isSome, !same (of (bit !isOdd)) (of point),
    (of (point.take 3)).isNone, same ((of ((point.take 2) ++ [(-4, .bytes one)])).map fun own => { own with material := (own.material.public?.map Material.publicKey).getD own.material }) (of point), (of (point ++ [(-4, .bytes (ofNatBE 32 2))])).isNone,
    (of ((1, .integer 1) :: point.drop 1)).isNone, (of (point.take 1 ++ [(-1, .integer 6)] ++ point.drop 2)).isNone, (of (point.drop 1)).isNone, (of (point ++ point.take 1)).isNone, (of (point ++ [(4, .array [])])).isNone,
    (of (point ++ [(3, .integer (-7))])).any (fun own => own.isForCredentials && own.allows (-7) 2 && !own.allows (-35) 2), (of (bit isOdd ++ [(3, .integer (-7))])).any (!·.isForCredentials), (of (point ++ [(3, .integer (-35))])).any (!·.isForCredentials),
    (of (point ++ [(3, .integer (-257))])).any (!·.isForCredentials), (of (point ++ [(3, .integer (-7)), (2, .bytes one)])).any (!·.isForCredentials), (of (point ++ [(3, .integer (-7)), (-4, .bytes one)])).any (!·.isForCredentials),
    (of (point ++ [(3, .text "ES256")])).any (fun own => !own.isForCredentials && !own.allows (-7) 2), (CoseKey.of (.map [(.integer 1, .integer 4), (.integer (-1), .bytes .empty), (.bytes one, .simple 22)])).toOption.isNone,
    (CoseKey.of (.map [(.integer 1, .integer 4), (.integer (-1), .bytes .empty), (.text "a", .simple 22)])).toOption.isSome,
    (of point).any (!·.isForCredentials), (of (point ++ [(4, .array [.integer 2])])).any (fun own => own.allows (-7) 2 && !own.allows (-7) 1), (of (point ++ [(4, .array [.text "verify"])])).any (·.allows (-7) 2),
    (of [(1, .integer 3), (-1, .bytes ⟨#[187]⟩), (-2, .bytes ⟨#[7]⟩)]).isSome, (of [(1, .integer 3), (-1, .bytes ⟨#[0, 187]⟩), (-2, .bytes ⟨#[7]⟩)]).isNone, (of [(1, .integer 3), (-1, .bytes ⟨#[187]⟩), (-2, .bytes ⟨#[7]⟩), (-3, .bytes ⟨#[23]⟩)]).isNone,
    (of [(1, .integer 1), (-1, .integer 6), (-2, .bytes (zeros 31))]).isNone, (of [(1, .integer 4)]).isNone, (of [(1, .integer 4), (-1, .bytes .empty)]).isSome, (of [(1, .integer 9)]).isNone,
    writeCoseKey (.ec .any p256 (ofNatBE 1 4 ++ coordinate (·.gx) ++ coordinate (·.gy))) (some (-7))
      == some (⟨#[0xA5, 0x01, 0x02, 0x03, 0x26, 0x20, 0x01, 0x21, 0x58, 0x20]⟩ ++ coordinate (·.gx) ++ ⟨#[0x22, 0x58, 0x20]⟩ ++ coordinate (·.gy))]

/-! ## Signatures and tokens -/

/-- spec 063 FR13: a media type is read without its case but for the values of its parameters, and "application/" stands before one without a slash (RFC 7515, 4.1.9). -/
def media_type_cases : Bool :=
  let of (own : String) : Option String := mediaTypeOf (object [("typ", own)]) "typ"
  every [of "JWT" == some "application/jwt", of "Text/Plain;Charset=UTF-8; X=\"A;B=C\\\"D\";Y=z" == some "text/plain;charset=UTF-8; x=\"A;B=C\\\"D\";y=z", of "example;part=\"1/2\"" == some "example;part=\"1/2\""]
#guard media_type_cases

def keyOf (own : Json) : List WebKey := (WebKey.of own).toOption.toList
/-- A signature over two octets as its text, with a header in JSON. -/
def signed (header : String) (key : Json) (random : ByteArray := .empty) (unprotected : List (String × Json) := []) (isJson : Bool := false) : Option String := do
  let own ← Jws.of ⟨#[1, 2]⟩ [{ written := header, unprotected, key := (keyOf key).head?, random }]
  if isJson then (·.write) <$> own.writeJson true else own.writeCompact
def takes (own : String) (keys : List Json) (rule : SignatureChecks := {}) (isJson : Bool := false) : Bool :=
  match if isJson then Jws.readJson own else Jws.readCompact own with
  | .ok own => (own.check (keys.flatMap keyOf) rule).toBool
  | .error _ => false

/-- A code under the key of 32 zeros for a header and the payload of two octets. -/
def code (header : String) : String := base64urlOf (hmac .sha256 (zeros 32) s!"{base64urlOf header.toUTF8}.AQI".toUTF8)
def raw (header payload signature : String) : String := s!"{base64urlOf header.toUTF8}.{payload}.{signature}"
def hs256 : String := "{\"alg\":\"HS256\"}"
def withMember (name value : String) : Json := secret 32 [(name, .string value)]

/-- spec 063 FR13, FR15: which codes are taken (RFC 7518, 3.2 and 3.6; RFC 7517, 4.2 to 4.5). A key as long as the digest is enough and one octet less is not; nothing is taken that nothing secures, unless somebody asks for it; and a key that is for something
else, or another one, makes and checks nothing. -/
def code_cases : Bool :=
  let ok (header : String) (key : Json := secret) (rule : SignatureChecks := {}) : Bool := (signed header key).any (takes · [key] rule)
  let own := raw hs256 "AQI" (code hs256)
  let named := "{\"alg\":\"HS256\",\"kid\":\"a\"}"
  let forKey (keys : List Json) : Bool := takes (raw named "AQI" (code named)) keys
  every [ok hs256, signed hs256 secret == some own, (signed hs256 (secret 31)).isNone, !takes own [secret 31], ok "{\"alg\":\"HS384\"}" (secret 48), (signed "{\"alg\":\"HS384\"}" (secret 47)).isNone, !takes own [object [("kty", "oct"), ("k", base64urlOf (ofNatBE 32 1))]], !takes own [],
    -- HMAC fills its key up with zeros, so that 33 of them are the same key (see RFC 2104, 2).
    takes own [secret 33],
    !ok hs256 (rule := { accepts := (· != "HS256") }),
    -- What nothing secures, and a signature that has one all the same.
    !takes (raw "{\"alg\":\"none\"}" "AQI" "") [], takes (raw "{\"alg\":\"none\"}" "AQI" "") [] { takesUnsecured := true }, !takes (raw "{\"alg\":\"none\"}" "AQI" "AA") [] { takesUnsecured := true }, !takes (raw hs256 "AQI" "") [secret] { takesUnsecured := true },
    -- Two periods, and base64url without anything else.
    !takes (own ++ ".") [secret], !takes (own ++ "=") [secret], !takes (raw hs256 "AQJ" (code hs256)) [secret], !takes (raw hs256 "AQM" (code hs256)) [secret],
    -- What a key says of itself.
    ok hs256 (withMember "alg" "HS256"), (signed hs256 (withMember "alg" "HS384")).isNone, !takes own [withMember "alg" "HS384"], !takes own [withMember "use" "enc"], takes own [secret 32 [("key_ops", .array [.string "verify"])]],
    !takes own [secret 32 [("key_ops", .array [.string "sign"])]], (signed hs256 (secret 32 [("key_ops", .array [.string "verify"])])).isNone,
    -- Of several keys those with the name of the header, and the others are not tried.
    forKey [withMember "kid" "b", withMember "kid" "a"], !forKey [withMember "kid" "b"], forKey [secret]]
#guard code_cases

/-- spec 063 FR13, FR15: which headers are taken (RFC 7515, 4, 4.1.1, 4.1.11 and 10.12): an object with every name once, and an algorithm that somebody knows by exactly this name. A critical parameter has to be known, protected, there, and none of the
text's own. -/
def header_cases : Bool :=
  let forged (header : String) (rule : SignatureChecks := {}) : Bool := takes (raw header "AQI" (code header)) [secret] rule
  let knowsB : SignatureChecks := { understands := (· == "b") }
  every [forged hs256, forged " { \"alg\" : \"HS256\" } ", !forged "{\"alg\":\"hs256\"}", !forged "{}", !forged "{\"alg\":1}", !forged "[]", !forged "{\"alg\":\"HS256\",\"alg\":\"HS256\"}", !forged "{\"alg\":\"HS256\",\"kid\":1}", !forged s!"\{\"alg\":\"HS256\",\"x5t\":\"{base64urlOf (zeros 19)}\"}", forged s!"\{\"alg\":\"HS256\",\"x5t\":\"{base64urlOf (zeros 20)}\"}",
    !forged s!"\{\"alg\":\"HS256\",\"x5t#S256\":\"{base64urlOf (zeros 20)}\"}", !forged s!"\{\"alg\":\"HS256\",\"x5t\":\"{base64urlOf (zeros 20)}=\"}", !forged "{\"alg\":\"HS256\"}x",
    !forged "{\"alg\":\"HS256\",\"crit\":[\"b\"],\"b\":1}", forged "{\"alg\":\"HS256\",\"crit\":[\"b\"],\"b\":1}" knowsB, !forged "{\"alg\":\"HS256\",\"crit\":[\"b\"]}" knowsB,
    !forged "{\"alg\":\"HS256\",\"crit\":[]}", !forged "{\"alg\":\"HS256\",\"crit\":\"b\",\"b\":1}" knowsB, !forged "{\"alg\":\"HS256\",\"crit\":[\"alg\"]}" { understands := fun _ => true }, !forged "{\"alg\":\"HS256\",\"crit\":[\"b\",\"b\"],\"b\":1}" knowsB,
    (signed hs256 secret (unprotected := [("crit", .array [.string "b"]), ("b", .null)]) (isJson := true)).isNone, (signed "{\"alg\":\"HS256\",\"crit\":[\"kid\"],\"kid\":\"a\"}" secret).isNone]
#guard header_cases

/-- spec 063 FR13, FR15: the serialization in JSON (RFC 7515, 7.2.1 and 7.2.2): several signatures or one in the object itself and never both, and no name in both headers. -/
def json_serialization_cases : Bool :=
  let json (members : List (String × Json)) : String := (Json.object members).write
  let (protected_, signature) : (String × Json) × (String × Json) := (("protected", .string (base64urlOf hs256.toUTF8)), ("signature", .string (code hs256)))
  let payload : String × Json := ("payload", .string "AQI")
  let ok (members : List (String × Json)) : Bool := takes (json members) [secret] {} true
  every [ok [payload, protected_, signature], ok [payload, ("signatures", .array [.object [protected_, signature], .object [("header", object [("alg", "none")]), ("signature", .string "AA")]])],
    !ok [payload, protected_, signature, ("header", object [("alg", "HS256")])], !ok [payload, protected_, signature, ("header", .object [])], ok [payload, protected_, signature, ("header", object [("kid", "a")])], ok [payload, protected_, signature, ("else", .null)],
    !ok [payload, ("signatures", .array [])], !ok [payload, signature, ("signatures", .array [.object [protected_, signature]])], !ok [payload, signature], !ok [protected_, signature], !ok [payload, protected_, signature, payload],
    (signed hs256 secret (unprotected := [("kid", .string "a")])).isNone, (signed "" secret (unprotected := [("alg", .string "HS256")]) (isJson := true)).any (takes · [secret] {} true)]
#guard json_serialization_cases

/-- spec 063 FR13, FR15: signatures with a curve: "If it is not a 64-octet sequence, the validation has failed" (RFC 7518, 3.4), and a public key is no key for codes, so that nobody can make a code with what everybody knows. -/
def curve_signature_cases (_ : Unit) : Bool :=
  let (own, half) := (curveKey (more := private_), curveKey)
  let text := (signed "{\"alg\":\"ES256\"}" own one).getD ""
  let octets := (octetsOf ((text.splitOn ".")[2]?.getD "")).getD .empty
  let having (own : ByteArray) : String := ".".intercalate ((text.splitOn ".").take 2 ++ [base64urlOf own])
  let confused := s!"{base64urlOf hs256.toUTF8}.AQI"
  every [octets.size = 64, takes text [half], takes text [own], !takes (having (octets.extract 0 63)) [half], !takes (having (octets.push 0)) [half], !takes (having (zeros 64)) [half], (signed "{\"alg\":\"ES256\"}" half one).isNone, (signed "{\"alg\":\"ES384\"}" own one).isNone,
    !takes s!"{confused}.{base64urlOf (hmac .sha256 half.write.toUTF8 confused.toUTF8)}" [half], (signed "{\"alg\":\"ES256\"}" own (zeros 32)).isNone]

/-- spec 063 FR13, FR15: the claims of a token, each with the type that it has to have, and when and for whom it is one: until the second before "exp", from the second of "nbf" on (RFC 7519, 4.1.4 and 4.1.5), and for who is in "aud" (RFC 7519, 4.1.3). -/
def claims_cases : Bool :=
  let of (claims : String) : Option Claims := ((Json.read claims).map claimsOf).bind (·.toOption)
  let at_ (claims : String) (now : Nat) (audience : Option String := none) (leeway : Nat := 0) : Bool := (of claims).any fun own => (own.wrong? now audience leeway).isNone
  every [(of "{\"iss\":\"joe\",\"sub\":\"http://example.com\",\"aud\":[\"a\",\"b\"],\"exp\":1.5,\"jti\":\"a:b c\",\"x\":null}").isSome, ["[]", "{\"iss\":1}", "{\"iss\":\"a:b c\"}", "{\"sub\":\":a\"}", "{\"aud\":1}", "{\"aud\":[1]}", "{\"aud\":\"1:a\"}", "{\"exp\":\"5\"}", "{\"nbf\":null}",
      "{\"iat\":true}", "{\"jti\":1}", "{\"x\":1,\"x\":1}"].all (fun own => (of own).isNone),
    at_ "{\"exp\":5}" 4, !at_ "{\"exp\":5}" 5, at_ "{\"exp\":5.5}" 5, !at_ "{\"exp\":4.5}" 5, at_ "{\"exp\":5}" 6 (leeway := 2), !at_ "{\"exp\":5}" 7 (leeway := 2), !at_ "{\"exp\":-1}" 0, at_ "{\"exp\":1e1000}" (10 ^ 30), !at_ "{\"exp\":1e-1000}" 1,
    at_ "{\"nbf\":5}" 5, !at_ "{\"nbf\":5}" 4, !at_ "{\"nbf\":5.5}" 5, at_ "{\"nbf\":5}" 3 (leeway := 2), !at_ "{\"nbf\":5}" 2 (leeway := 2), at_ "{\"iat\":9}" 1,
    at_ "{\"aud\":\"a\"}" 0 (some "a"), !at_ "{\"aud\":\"a\"}" 0 (some "A"), at_ "{\"aud\":[\"a\",\"b\"]}" 0 (some "b"), !at_ "{\"aud\":\"a\"}" 0, at_ "{}" 0 (some "a"), !at_ "{\"aud\":[]}" 0 (some "a")]
#guard claims_cases

/-- spec 063 FR13, FR15: tokens in one another, at most as deep as somebody says, with every signature checked (RFC 7519, 7.2, steps 8 to 10); and what is no token. -/
def token_cases : Bool :=
  let token := (Token.write "{ \"exp\": 5 }" hs256 (keyOf secret).head?).getD ""
  let around := (Token.writeAround token [("alg", .string "HS256")] (keyOf secret).head?).getD ""
  let read (own : String) (depth : Nat := 8) : Option Token := (Token.read own (keyOf secret) {} depth).toOption
  every [(read token).any (·.signed.length = 1), (read around).any (fun own => own.signed.length = 2 && own.claims.expires == some (5, 0)), (read around 1).isSome, (read around 0).isNone, !(Token.read around []).toBool,
    (Token.write "[1]" hs256 (keyOf secret).head?).isNone, (read "a.b.c.d.e").isNone, (read "").isNone, (read (token ++ " ")).isNone]
#guard token_cases

end Crypto.Test.Jose
