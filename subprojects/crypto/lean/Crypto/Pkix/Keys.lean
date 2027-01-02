import Crypto.Curve.Gen.Brainpool
import Crypto.Curve.Gen.OpenSsl
import Crypto.Curve.Gen.Sec2
import Crypto.Dsa.Dsa
import Crypto.HashBased.SlhDsa
import Crypto.Lattice.MlDsa
import Crypto.Lattice.MlKem
import Crypto.Number.Groups
import Crypto.Pkix.Certificate
import Crypto.Rsa.Schemes

/-!
# Public keys, as certificates have them

What a SubjectPublicKeyInfo (RFC 5280, 4.1.2.7) says for each algorithm: RSA's by RFC 3279, 2.3.1 and RFC 4055, DSA's and Diffie-Hellman's by RFC 3279, 2.3.2 and 2.3.3, those of curves by RFC 5480 (and
the parameters that RFC 3279, 2.3.5 and SEC 1, C.2 write out), RFC 8410's four, ML-DSA's by RFC 9881, SLH-DSA's by RFC 9909, and ML-KEM's by RFC 9935. The identifiers stand here as
numbers.
-/

namespace Crypto.Pkix

open Crypto.Asn1 Crypto.Ber

/-- The modules of the texts about algorithms. -/
def algorithmModules : Thunk Spec := .mk fun _ => specOf ["PKIX1Algorithms88", "PKIX1-PSS-OAEP-Algorithms", "PKIX1Explicit88", "SEC1-v1-9"]

/-- What some octets are as a type of one of these modules. -/
def readIn (module type : String) (own : ByteArray) (rules : Rules := .distinguished) : Result Val := do
  read? algorithmModules.get rules (← algorithmModules.get.type? module type) own

/-- An AlgorithmIdentifier from its octets (RFC 5280, 4.1.1.2). -/
def AlgorithmIdentifier.read (own : ByteArray) (rules : Rules := .distinguished) : Result AlgorithmIdentifier := do
  algorithmOf (← readIn "PKIX1Explicit88" "AlgorithmIdentifier" own rules)

/-- Whether parameters are left out. -/
def noParameters (own : AlgorithmIdentifier) (rule : String) : Result Unit :=
  if own.parameters.isNone then .ok () else .error ⟨rule, "the parameters have to be absent"⟩

/-! ## Hash functions by their identifiers -/

/-- The hash functions that algorithms name, by their identifiers (RFC 3279, 2.2.1; RFC 4055, 2.1; RFC 8017, B.1), and NIST's for SHA-3: those of a DigestInfo. MD2's, `id-md2`, is not here, as `pkcs1Algorithms` says. -/
def digests : List Rsa.DigestAlgorithm := [.md5, .sha1, .sha224, .sha256, .sha384, .sha512, .sha512_224, .sha512_256, .sha3_224, .sha3_256, .sha3_384, .sha3_512]

/-- Those that RSASSA-PSS, RSAES-OAEP and MGF1 can have: "It MUST be one of the algorithm identifiers listed in Section 2.1" (RFC 4055, 3.1 and 4.1), to which RFC 8017, A.2.1 adds the last two. [RFC 4055: 2.2/6, 7; 3/8, 9; 3.1/11, 20; 4/4, 5; 4.1/12; 8/36] -/
def maskedDigests : List Rsa.DigestAlgorithm := [.sha1, .sha224, .sha256, .sha384, .sha512, .sha512_224, .sha512_256]

/-- The hash function that an AlgorithmIdentifier names, one of some: "All implementations MUST accept both NULL and absent parameters as legal and equivalent encodings" (RFC 4055, 2.1), which is about the SHA functions.
"The parameters field associated with id-md2 and id-md5 in a value of type AlgorithmIdentifier shall have a value of type NULL" (RFC 8017, B.1). -/
def digestOf (own : AlgorithmIdentifier) (among : List Rsa.DigestAlgorithm := digests) : Result Rsa.DigestAlgorithm :=
  match among.find? (·.oid == own.algorithm) with
  | none => .error ⟨"RFC 4055, 2.1", "this is no hash function for that"⟩
  | some digest =>
    -- [RFC 4055: 6/23]
    if own.parameters.any (· != nullParameters) then .error ⟨"RFC 4055, 2.1", "a hash function has no parameters but NULL"⟩
    else if own.parameters.isNone && digest.oid == Rsa.DigestAlgorithm.md5.oid then .error ⟨"RFC 8017, B.1", "MD5 is without the parameters NULL"⟩
    else .ok digest

/-! ## RSA -/

/-- The parameters of RSASSA-PSS (RFC 4055, 3.1), with the hash function of its mask generation function, MGF1: "Implementations MUST support MGF1." The defaults are SHA-1, MGF1 with SHA-1, a salt of
20 octets and 1 for the trailer field, "which represents the trailer field with hexadecimal value 0xBC". -/
structure PssParameters where
  hash : Rsa.DigestAlgorithm := .sha1
  /-- [RFC 4055: 3.1/16] -/
  maskHash : Rsa.DigestAlgorithm := .sha1
  saltLength : Nat := 20

/-- The parameters of RSAES-OAEP (RFC 4055, 4.1), with the label that `pSourceFunc` gives: "The default value for P is an empty string." -/
structure OaepParameters where
  hash : Rsa.DigestAlgorithm := .sha1
  /-- [RFC 4055: 4.1/17] -/
  maskHash : Rsa.DigestAlgorithm := .sha1
  /-- [RFC 4055: 4.1/29] -/
  label : ByteArray := .empty

def idMgf1 : List Nat := [1, 2, 840, 113549, 1, 1, 8]
def idPSpecified : List Nat := [1, 2, 840, 113549, 1, 1, 9]

/-- "The parameters field associated with id-mgf1 MUST have a hashAlgorithm value which identifies the hash function being used with MGF1" (RFC 4055, 2.2). -/
def maskHashOf (own : AlgorithmIdentifier) : Result Rsa.DigestAlgorithm := do
  if own.algorithm != idMgf1 then throw ⟨"RFC 4055, 3.1", "this is no mask generation function that is here"⟩
  -- [RFC 4055: 6/16]
  let some parameters := own.parameters | throw ⟨"RFC 4055, 2.2", "MGF1 needs its hash function"⟩
  -- [RFC 4055: 2.2/6; 3.1/20; 4.1/21; 6/16]
  digestOf (← AlgorithmIdentifier.read parameters) maskedDigests

/-- An AlgorithmIdentifier inside of parameters. Those of a default are a value of their type, which has no octets yet. -/
def nestedAlgorithm (own : Val) : Result AlgorithmIdentifier := do
  let parameters ← optional own "parameters" fun
    | .open_ scope type own => do write algorithmModules.get .distinguished (← form algorithmModules.get algorithmModules.get.fuel scope type) own
    | own => encoded own
  return { algorithm := ← arcs (← part own "algorithm"), parameters }

/-- "When RSASSA-PSS is used in an AlgorithmIdentifier, the parameters MUST employ the RSASSA-PSS-params syntax" (RFC 4055, 3.1). A field that is absent has its default, and one that says the default is
the same: "implementations MUST accept both the default value encoding (i.e., an absent field) and mfg1SHA1Identifier to be explicitly present in the encoding", and "Implementations that perform
signature validation MUST recognize both a present trailerField field with value 1 and an absent trailerField field". DER leaves out what is the default (X.690, 11.5), so that takes BER's reader. -/
def pssParametersOf (own : ByteArray) : Result PssParameters := do
  let value ← readIn "PKIX1-PSS-OAEP-Algorithms" "RSASSA-PSS-params" own .basic
  -- [RFC 4055: 3.1/32]
  if (← integer (← part value "trailerField")) != 1 then throw ⟨"RFC 4055, 3.1", "the trailer field has to be 1"⟩
  -- [RFC 4055: 3.1/11, 13]
  return { hash := ← digestOf (← nestedAlgorithm (← part value "hashAlgorithm")) maskedDigests, maskHash := ← maskHashOf (← nestedAlgorithm (← part value "maskGenAlgorithm"))
           saltLength := ← natural (← part value "saltLength") }

/-- "When id-RSAES-OAEP is used in an AlgorithmIdentifier, the parameters MUST employ the RSAES-OAEP-params syntax", and "Compliant implementations MUST NOT use any value other than id-pSpecified for
pSourceFunc" (RFC 4055, 4.1). -/
def oaepParametersOf (own : ByteArray) : Result OaepParameters := do
  let value ← readIn "PKIX1-PSS-OAEP-Algorithms" "RSAES-OAEP-params" own .basic
  -- [RFC 4055: 4.1/27, 32]
  let source ← nestedAlgorithm (← part value "pSourceFunc")
  -- [RFC 4055: 4.1/27]
  if source.algorithm != idPSpecified then throw ⟨"RFC 4055, 4.1", "the source of the label has to be id-pSpecified"⟩
  -- [RFC 4055: 6/12]
  let some written := source.parameters | throw ⟨"RFC 4055, 4.1", "the label is not there"⟩
  -- [RFC 4055: 4.1/27, 30, 33; 6/12]
  let label ← octets (← readIn "PKIX1Algorithms88" "FieldElement" written)
  -- [RFC 4055: 4.1/12, 14, 25]
  return { hash := ← digestOf (← nestedAlgorithm (← part value "hashFunc")) maskedDigests, maskHash := ← maskHashOf (← nestedAlgorithm (← part value "maskGenFunc")), label }

/-- What an RSA key is for: anything (`rsaEncryption`), or RSASSA-PSS or RSAES-OAEP alone, with or without parameters (RFC 4055, 1.2). -/
inductive RsaUse where
  | any
  | pss (own : Option PssParameters)
  | oaep (own : Option OaepParameters)

/-! ## Curves -/

/-- What a key of a curve is for: "the algorithms that can be used with the subject public key are unrestricted", or it is "restricted to the Elliptic Curve Diffie-Hellman algorithm" or to
"Elliptic Curve Menezes-Qu-Vanstone" (RFC 5480, 2.1). -/
inductive EcUse where
  | any | dh | mqv
deriving DecidableEq, Repr

/-- The parameters of a curve's key: its name, the parameters themselves, whose cofactor can be left out, or those of whoever has issued the certificate (RFC 3279, 2.3.5; SEC 1, C.2). For certificates RFC 5480 allows only the
first: "implicitCurve and specifiedCurve MUST NOT be used in PKIX" (see RFC 5480, 2.1.1), which `Crypto.Pkix.Profile` asks. -/
inductive EcParameters where
  /-- [SEC 1: C.2/8; RFC 3279: 2.3.5/17] -/
  | named (id : List Nat)
  /-- [SEC 1: C.2/7; RFC 3279: 2.3.5/17] -/
  | written (own : Ec.Domain) (hasCofactor : Bool := true)
  /-- [SEC 1: C.2/9; RFC 3279: 2.3.5/17] -/
  | inherited
deriving DecidableEq

def EcParameters.isNamed : EcParameters → Bool
  | .named _ => true
  | _ => false

/-- The curves with a name, by their identifiers: those of SEC 2, A.2 and of RFC 5639, 4.1 as these texts print them, and then the others that OpenSSL has a name for, among them ANSI X9.62's (RFC 3279, 3), the first edition
of SEC 2, WTLS's and SM2's (GB/T 32918.5), each from its list. -/
def namedCurves : List (List Nat × Ec.Domain) :=
  let sec (n : Nat) : List Nat := [1, 3, 132, 0, n]
  let bsi (n : Nat) : List Nat := [1, 3, 36, 3, 3, 2, 8, 1, 1, n]
  let own (all : List Ec.Printed) (names : List (List Nat × String)) := names.filterMap fun (id, name) => (all.find? (·.name == name)).map fun one => (id, one.domain)
  let printed := own Ec.Sec2.curves [(sec 31, "secp192k1"), ([1, 2, 840, 10045, 3, 1, 1], "secp192r1"), (sec 32, "secp224k1"), (sec 33, "secp224r1"), (sec 10, "secp256k1"),
      ([1, 2, 840, 10045, 3, 1, 7], "secp256r1"), (sec 34, "secp384r1"), (sec 35, "secp521r1"), (sec 1, "sect163k1"), (sec 2, "sect163r1"), (sec 15, "sect163r2"), (sec 26, "sect233k1"),
      (sec 27, "sect233r1"), (sec 3, "sect239k1"), (sec 16, "sect283k1"), (sec 17, "sect283r1"), (sec 36, "sect409k1"), (sec 37, "sect409r1"), (sec 38, "sect571k1"), (sec 39, "sect571r1")]
    ++ own Ec.Brainpool.curves [(bsi 1, "brainpoolP160r1"), (bsi 2, "brainpoolP160t1"), (bsi 3, "brainpoolP192r1"), (bsi 4, "brainpoolP192t1"), (bsi 5, "brainpoolP224r1"), (bsi 6, "brainpoolP224t1"),
      (bsi 7, "brainpoolP256r1"), (bsi 8, "brainpoolP256t1"), (bsi 9, "brainpoolP320r1"), (bsi 10, "brainpoolP320t1"), (bsi 11, "brainpoolP384r1"), (bsi 12, "brainpoolP384t1"),
      (bsi 13, "brainpoolP512r1"), (bsi 14, "brainpoolP512t1")]
  printed ++ (Ec.OpenSsl.identifiers.filterMap fun (name, id) => if (printed.lookup id).isSome then none else (Ec.OpenSsl.curves.lookup name).map (id, ·))

/-- The curve that the parameters of a key say, if it is here. -/
def EcParameters.domain? : EcParameters → Option Ec.Domain
  | .named id => namedCurves.lookup id
  | .written own _ => some own
  | .inherited => none

/-- The field that a FieldID identifies (RFC 3279, 2.3.5; SEC 1, C.1): "The fieldType contains an object identifier value that uniquely identifies the type contained in the parameters", a prime, or a
field of characteristic 2 with a trinomial or a pentanomial. One with a normal basis is not read: no element of a key is written in it by a program that is known. [SEC 1: C.2/21] -/
def fieldOf (own : Val) : Result Ec.BaseField := do
  -- [RFC 3279: 2.3.5/51]
  let type ← arcs (← part own "fieldType")
  -- [RFC 3279: 2.3.5/51]
  let parameters ← inside <$> part own "parameters"
  -- [RFC 3279: 2.3.5/35, 53]
  if type = [1, 2, 840, 10045, 1, 1] then return .prime (← natural parameters)
  -- [RFC 3279: 2.3.5/53]
  if type != [1, 2, 840, 10045, 1, 2] then throw ⟨"RFC 3279, 2.3.5", "this is no type of field"⟩
  let (m, basis) := (← natural (← part parameters "m"), ← arcs (← part parameters "basis"))
  let inner ← inside <$> part parameters "parameters"
  -- [RFC 3279: 2.3.5/62, 65]
  let middle ← if basis = [1, 2, 840, 10045, 1, 2, 3, 2] then do pure [← natural inner]
    -- [RFC 3279: 2.3.5/62, 65]
    else if basis = [1, 2, 840, 10045, 1, 2, 3, 3] then do pure [← natural (← part inner "k3"), ← natural (← part inner "k2"), ← natural (← part inner "k1")]
    -- [RFC 3279: 2.3.5/62, 65]
    else if basis = [1, 2, 840, 10045, 1, 2, 3, 1] then throw ⟨"spec 063 FR18", "unsupported: a field whose elements are written in a normal basis"⟩
    else throw ⟨"RFC 3279, 2.3.5", "this is no kind of basis"⟩
  if middle.any (fun k => k = 0 || m ≤ k) || !middle.Pairwise (· > ·) then throw ⟨"RFC 3279, 2.3.5", "these are no middle terms of a polynomial of this degree"⟩
  -- [RFC 3279: 2.3.5/35]
  return .binary m (BinaryPolynomial.ofExponents (m :: middle ++ [0]))

/-- Parameters that are written out (RFC 3279, 2.3.5; SEC 1, C.2): the field, the coefficients a and b by "the octet string representation of a field element", the base point, its order, and "the
integer h = #E(Fq)/n", which can be left out and then follows from the others. "If version is ecdpVer2, then the curve and the base point shall be generated verifiably at random, and curve.seed shall
be present. If version is ecdpVer3, […] curve.seed shall be present" (SEC 1, C.2). -/
def writtenDomain (own : Val) : Result Ec.Domain := do
  -- [SEC 1: C.2/22; RFC 3279: 2.3.5/37]
  let curve ← part own "curve"
  -- [SEC 1: C.2/21; RFC 3279: 2.3.5/34]
  let field ← fieldOf (← part own "fieldID")
  let element (name : String) : Result Nat := do
    -- [SEC 1: C.1/45]
    let some n := field.decode (← octets (← part curve name)) | throw ⟨"RFC 3279, 2.3.5", s!"`{name}` is no element of the field"⟩
    return n
  -- [SEC 1: C.2/32; RFC 3279: 2.3.5/37]
  let seed ← optional curve "seed" bits
  -- [RFC 3279: 2.3.5/32]
  let version ← integer (← part own "version")
  -- [SEC 1: C.2/16; RFC 3279: 2.3.5/33]
  if version < 1 || 3 < version then throw ⟨"SEC 1, C.2", "these parameters are of no version that the text has"⟩
  -- [SEC 1: C.2/20; RFC 3279: 2.3.5/33]
  if version != 1 && seed.isNone then throw ⟨"SEC 1, C.2", "the curve needs its seed"⟩
  -- [SEC 1: C.2/24; RFC 3279: 2.3.5/40]
  let n ← natural (← part own "order")
  if n = 0 then throw ⟨"RFC 3279, 2.3.5", "the base point has the order 0"⟩
  -- [SEC 1: C.2/25; RFC 3279: 2.3.5/42]
  let h ← optional own "cofactor" natural
  -- [SEC 1: C.2/25; RFC 3279: 2.3.5/37]
  let bare : Ec.Domain := { field, a := ← element "a", b := ← element "b", gx := 0, gy := 0, n, h := h.getD (Ec.Domain.cofactorOf field.order n), seed := seed.map bytesOfBits }
  -- [SEC 1: C.2/23, 37; RFC 3279: 2.3.5/28, 38, 39]
  let some (.affine gx gy) := bare.decode (← octets (← part own "base")) true | throw ⟨"RFC 3279, 2.3.5", "the base point is no point of the curve"⟩
  return { bare with gx, gy }

/-- Parameters that are written out, with whether the cofactor is there. -/
def writtenParameters (own : Val) : Result EcParameters := return .written (← writtenDomain own) (own.component? "cofactor").isSome

/-- The parameters of a key of a curve. "implictlyCA […] is the ASN.1 value NULL" (RFC 3279, 2.3.5). [SEC 1: C.3/39] -/
def ecParametersOf (own : ByteArray) (rules : Rules := .distinguished) : Result EcParameters :=
  -- [RFC 3279: 2.3.5/21]
  if own[0]? = some 0x30 then do writtenParameters (← readIn "SEC1-v1-9" "SpecifiedECDomain" own rules)
  else do match ← readIn "PKIX1Algorithms88" "EcpkParameters" own rules with
    -- [RFC 3279: 2.3.5/20]
    | .choice "namedCurve" id => return .named (← arcs id)
    | _ => return .inherited

/-! ## All of them -/

/-- The parameters of a key for Diffie-Hellman (RFC 3279, 2.3.3): p, the generator g, "the prime factor of p-1" q, and "optionally" j with "p=jq+1", and the seed and the counter that p came from, which
are there together. -/
structure DhParameters where
  -- [RFC 3279: 2.3.3/9]
  (p g q : Nat)
  /-- [RFC 3279: 2.3.3/11] -/
  j : Option Nat := none
  /-- [RFC 3279: 2.3.3/12 to 14] -/
  validation : Option (List Bool × Nat) := none
deriving DecidableEq

/-- A public key as its SubjectPublicKeyInfo says what it is and what it is for. -/
inductive PublicKey where
  | rsa (use : RsaUse) (key : Rsa.PublicKey)
  /-- Without parameters "the certificate issuer's DSA parameters apply to the subject's DSA key" (RFC 3279, 2.3.2). -/
  | dsa (domain : Option Dsa.Domain) (y : Nat)
  | dh (own : DhParameters) (y : Nat)
  /-- For Diffie-Hellman as PKCS #3 has it, whose parameters do not say the order of the group. -/
  | dhKeyAgreement (own : Group.Pkcs3) (y : Nat)
  /-- A point by its octets, for only who has the curve knows whether they are one. -/
  | ec (use : EcUse) (curve : EcParameters) (point : ByteArray)
  | x25519 (own : ByteArray)
  | x448 (own : ByteArray)
  | ed25519 (own : ByteArray)
  | ed448 (own : ByteArray)
  | mlDsa (set : MlDsa.Params) (own : ByteArray)
  | slhDsa (set : SlhDsa.Params) (own : ByteArray)
  | mlKem (set : MlKem.Params) (own : ByteArray)
  /-- For a hybrid mechanism by its label (`Hybrid.named`). No text has an identifier for one, so that only JSON Web Keys have such keys. -/
  | hybridKem (label : String) (own : ByteArray)

/-- [RFC 3370: 3.2/4; 7/10] -/
def rsaEncryption : List Nat := [1, 2, 840, 113549, 1, 1, 1]
def idRsaesOaep : List Nat := [1, 2, 840, 113549, 1, 1, 7]
def idRsassaPss : List Nat := [1, 2, 840, 113549, 1, 1, 10]
/-- [RFC 3370: 3.1/4; 7/8] -/
def idDsa : List Nat := [1, 2, 840, 10040, 4, 1]
/-- [RFC 3370: 4.1.1/8; 4.1.2/8; 7/13] -/
def dhPublicNumber : List Nat := [1, 2, 840, 10046, 2, 1]

/-- "The object identifier dhKeyAgreement identifies the Diffie-Hellman key agreement method defined in Sections 7 and 8" (PKCS #3, 9), behind that of pkcs-3, which "identifies this standard" (PKCS #3, 9). -/
def idDhKeyAgreement : List Nat := [1, 2, 840, 113549, 1, 3, 1]
def idEcPublicKey : List Nat := [1, 2, 840, 10045, 2, 1]
def idEcDh : List Nat := [1, 3, 132, 1, 12]
def idEcMqv : List Nat := [1, 3, 132, 1, 13]
def idX25519 : List Nat := [1, 3, 101, 110]
def idX448 : List Nat := [1, 3, 101, 111]
def idEd25519 : List Nat := [1, 3, 101, 112]
def idEd448 : List Nat := [1, 3, 101, 113]

/-- The parameter sets of ML-DSA by their identifiers (RFC 9881, 2). -/
def mlDsaSets : List (List Nat × MlDsa.Params) :=
  [([2, 16, 840, 1, 101, 3, 4, 3, 17], MlDsa.mlDsa44), ([2, 16, 840, 1, 101, 3, 4, 3, 18], MlDsa.mlDsa65), ([2, 16, 840, 1, 101, 3, 4, 3, 19], MlDsa.mlDsa87)]

/-- Those of ML-KEM (RFC 9935, 3). -/
def mlKemSets : List (List Nat × MlKem.Params) :=
  [([2, 16, 840, 1, 101, 3, 4, 4, 1], MlKem.mlKem512), ([2, 16, 840, 1, 101, 3, 4, 4, 2], MlKem.mlKem768), ([2, 16, 840, 1, 101, 3, 4, 4, 3], MlKem.mlKem1024)]

/-- Those of SLH-DSA, 20 to 31 (RFC 9909, 3). HashSLH-DSA is left out (spec 063 DEC-3), so that its identifiers are those of nothing that is here. -/
def slhDsaSets : List (List Nat × SlhDsa.Params) :=
  let sets (family : SlhDsa.Family) : List SlhDsa.Params := open SlhDsa in
    [small128 family, fast128 family, small192 family, fast192 family, small256 family, fast256 family]
  (sets .sha2 ++ sets .shake).mapIdx fun i set => ([2, 16, 840, 1, 101, 3, 4, 3, 20 + i], set)

/-- The octets of a key that is no value of ASN.1: a string of bits that is made of whole octets, of the length that its algorithm says. -/
def octetsOfKey (own : List Bool) (length : Nat) (rule : String) : Result ByteArray :=
  if own.length = 8 * length then .ok (bytesOfBits own) else .error ⟨rule, s!"the key has {own.length} bits instead of {8 * length}"⟩

/-- A key that is an INTEGER or a sequence of them, in the string of bits. -/
def insideOfKey (own : List Bool) (type : String) (rule : String) : Result Val :=
  if own.length % 8 = 0 then readIn "PKIX1Algorithms88" type (bytesOfBits own) else .error ⟨rule, "the key is not made of whole octets"⟩

/-- The type DHParameter, which PKCS #3 prints without a module. -/
def pkcs3Module : Thunk Spec := .mk fun _ => Spec.of (ofPieces "pkcs3").toList

/-- The parameters in an AlgorithmIdentifier of PKCS #3: "The parameters field of that type, which has the algorithm-specific syntax ANY DEFINED BY algorithm, would have ASN.1 type DHParameter for this algorithm" (PKCS #3, 9). -/
def pkcs3Of (own : AlgorithmIdentifier) (rules : Rules := .distinguished) : Result Group.Pkcs3 := do
  let some own := own.parameters | throw ⟨"PKCS #3, 9", "the key has no parameters"⟩
  let value ← read? pkcs3Module.get rules (← pkcs3Module.get.type? "Pieces" "DHParameter") own
  return { p := ← natural (← part value "prime"), g := ← natural (← part value "base"), l := ← optional value "privateValueLength" natural }

/-- DomainParameters: "p identifies the prime p defining the Galois field", g "the generator of the multiplicative subgroup" of order q (erratum 4036) and q "the prime factor of p-1", with j and what they came from where these are there (RFC 3279, 2.3.3). -/
def dhParametersOf (own : ByteArray) (rules : Rules := .distinguished) : Result DhParameters := do
  let value ← readIn "PKIX1Algorithms88" "DomainParameters" own rules
  -- [RFC 3370: 7/31]
  let validation ← optional value "validationParms" fun own => do return (← bits (← part own "seed"), ← natural (← part own "pgenCounter"))
  -- [RFC 3370: 7/30]
  return { p := ← natural (← part value "p"), g := ← natural (← part value "g"), q := ← natural (← part value "q"), j := ← optional value "j" natural, validation }

/-- What a SubjectPublicKeyInfo says: `none` for an algorithm that is not here, and an error for one whose parameters or key are not what its text asks for. -/
def publicKeyOf (own : SubjectPublicKeyInfo) : Option (Result PublicKey) :=
  let id := own.algorithm.algorithm
  let parameters := own.algorithm.parameters
  let rsa (use : RsaUse) : Result PublicKey := do
    -- "The RSA public key MUST be encoded using the ASN.1 type RSAPublicKey" (RFC 3279, 2.3.1; RFC 4055, 1.2).
    -- [RFC 3370: 3.2/6; RFC 3279: 2.3.1/8; RFC 4055: 1.2/15]
    let value ← insideOfKey own.key "RSAPublicKey" "RFC 3279, 2.3.1"
    -- [RFC 3370: 3.2/6, 8; 7/24; RFC 3279: 2.3.1/8]
    return .rsa use ⟨← natural (← part value "modulus"), ← natural (← part value "publicExponent")⟩
  let ec (use : EcUse) : Result PublicKey := do
    -- "If the elliptic curve domain parameters are not present, then clients MUST reject the certificate" (RFC 5480, 2.1.1).
    let some parameters := parameters | throw ⟨"RFC 5480, 2.1.1", "the key has no parameters"⟩
    if own.key.length % 8 != 0 then throw ⟨"RFC 5480, 2.2", "the key is not made of whole octets"⟩
    -- [SEC 1: C.3/42; RFC 3279: 2.3.5/75]
    let (curve, point) := (← ecParametersOf parameters, bytesOfBits own.key)
    -- "The first octet of the OCTET STRING indicates whether the key is compressed or uncompressed. The uncompressed form is indicated by 0x04 and the compressed form is indicated by either 0x02 or
    -- 0x03 […]. The public key MUST be rejected if any other value is included in the first octet" (RFC 5480, 2.2).
    -- [RFC 3279: 2.3.5/30, 77]
    if !(point[0]?).any (fun first => first = 2 || first = 3 || first = 4) then throw ⟨"RFC 5480, 2.2", "the first octet is not 02, 03 or 04"⟩
    if let some domain := curve.domain? then if (domain.decode point).isNone then throw ⟨"RFC 5480, 2.2", "this is no point of the curve"⟩
    -- [SEC 1: C.3/41]
    return .ec use curve point
  -- [RFC 3279: 2.3/6; 2.3.1/1; RFC 4055: 1.2/6]
  if id = rsaEncryption then some do
    -- "The parameters field MUST have ASN.1 type NULL for this algorithm identifier" (RFC 3279, 2.3.1). A key without the field is read, and `wrongKey` says that it has none.
    -- [RFC 3370: 3.2/5; RFC 4055: 1.2/6; 6/8]
    if parameters.any (· != nullParameters) then throw ⟨"RFC 3279, 2.3.1", "the parameters have to be NULL"⟩
    rsa .any
  -- [RFC 4055: 1.2/9; 3.1/2; 6/14]
  else if id = idRsassaPss then some do rsa (.pss (← parameters.mapM pssParametersOf))
  -- [RFC 4055: 1.2/11; 4.1/2; 6/10]
  else if id = idRsaesOaep then some do rsa (.oaep (← parameters.mapM oaepParametersOf))
  -- [RFC 3279: 2.3/6]
  else if id = idDsa then some do
    -- "The DSA public key MUST be ASN.1 DER encoded as an INTEGER" (RFC 3279, 2.3.2).
    -- [RFC 3370: 3.1/9, 11; 7/23]
    let y ← natural (← insideOfKey own.key "DSAPublicKey" "RFC 3279, 2.3.2")
    match parameters with
    -- [RFC 3279: 2.3.2/4, 6]
    | none => return .dsa none y
    | some own =>
      -- "When omitted, the parameters component MUST be omitted entirely" (RFC 3279, 2.3.2).
      -- [RFC 3370: 3.1/6; RFC 3279: 2.3.2/4]
      let value ← readIn "PKIX1Algorithms88" "Dss-Parms" own
      -- [RFC 3370: 3.1/6, 8; 7/29]
      return .dsa (some ⟨← natural (← part value "p"), ← natural (← part value "q"), ← natural (← part value "g")⟩) y
  -- [RFC 3279: 2.3/6]
  else if id = dhPublicNumber then some do
    let some parameters := parameters | throw ⟨"RFC 3279, 2.3.3", "the key has no parameters"⟩
    -- [RFC 3370: 7/25; RFC 3279: 2.3.3/4, 15]
    return .dh (← dhParametersOf parameters) (← natural (← insideOfKey own.key "DHPublicKey" "RFC 3279, 2.3.3"))
  else if id = idDhKeyAgreement then some do
    -- PKCS #3 says nothing of a SubjectPublicKeyInfo. The public value is an INTEGER, as RFC 3279, 2.3.3 has it, and so does every program.
    return .dhKeyAgreement (← pkcs3Of own.algorithm) (← natural (← insideOfKey own.key "DHPublicKey" "RFC 3279, 2.3.3"))
  -- [RFC 3279: 2.3/6; 2.3.5/9]
  else if id = idEcPublicKey then some (ec .any)
  else if id = idEcDh then some (ec .dh)
  else if id = idEcMqv then some (ec .mqv)
  -- "For all of the OIDs, the parameters MUST be absent" (RFC 8410, 3), and "subjectPublicKey contains the byte stream of the public key" (RFC 8410, 4).
  else if id = idX25519 then some do noParameters own.algorithm "RFC 8410, 3"; return .x25519 (← octetsOfKey own.key 32 "RFC 8410, 4")
  else if id = idX448 then some do noParameters own.algorithm "RFC 8410, 3"; return .x448 (← octetsOfKey own.key 56 "RFC 8410, 4")
  else if id = idEd25519 then some do noParameters own.algorithm "RFC 8410, 3"; return .ed25519 (← octetsOfKey own.key 32 "RFC 8410, 4")
  else if id = idEd448 then some do noParameters own.algorithm "RFC 8410, 3"; return .ed448 (← octetsOfKey own.key 57 "RFC 8410, 4")
  else if let some set := mlDsaSets.lookup id then some do noParameters own.algorithm "RFC 9881, 2"; return .mlDsa set (← octetsOfKey own.key set.publicKeySize "RFC 9881, 4")
  else if let some set := mlKemSets.lookup id then some do noParameters own.algorithm "RFC 9935, 3"; return .mlKem set (← octetsOfKey own.key set.sizes.1 "RFC 9935, 4")
  else if let some set := slhDsaSets.lookup id then some do noParameters own.algorithm "RFC 9909, 5"; return .slhDsa set (← octetsOfKey own.key (2 * set.n) "RFC 9909, 5")
  else none

/-- The key and the parameters with which something is encrypted for a certificate by RSAES-OAEP. "[T]he certificate user MUST only use the certified RSA public key for RSAES-OAEP operations, and, if RSAES-OAEP-params is present, the
certificate user MUST perform those operations using the one-way hash function and mask generation function identified" there (RFC 4055, 1.2); where the key says nothing, they are `wanted`, or the default ones, which those who use a key
without parameters, or one of `rsaEncryption`, "SHOULD use" (RFC 4055, 4). `none` for a key that is for something else, or for other parameters than the ones that somebody wants. -/
def PublicKey.forOaep? (own : PublicKey) (wanted : Option OaepParameters := none) : Option (Rsa.PublicKey × OaepParameters) :=
  match own with
  -- [RFC 4055: 1.2/27]
  | .rsa (.oaep (some of)) key => if wanted.all fun own => own.hash.oid == of.hash.oid && own.maskHash.oid == of.maskHash.oid then some (key, wanted.getD of) else none
  -- [RFC 4055: 4/7, 8]
  | .rsa (.oaep none) key | .rsa .any key => some (key, wanted.getD {})
  | _ => none

/-- An identifier of a key that is made from it, by the first of the two "common methods", "the 160-bit SHA-1 hash of the value of the BIT STRING subjectPublicKey (excluding the tag, length, and number of unused bits)", or with
`isShort` by the second, "a four-bit type field with the value 0100 followed by the least significant 60 bits" of that hash (RFC 5280, 4.2.1.2). Who reads a certificate takes any identifier. -/
def SubjectPublicKeyInfo.identifier (own : SubjectPublicKeyInfo) (isShort : Bool := false) : ByteArray :=
  let hash := Hash.sha1.digest (bytesOfBits own.key)
  if isShort then ofNatBE 8 (4 * 2 ^ 60 + toNatBE hash % 2 ^ 60) else hash

/-- A public key from the octets of a SubjectPublicKeyInfo (RFC 5280, 4.1.2.7). -/
def publicKeyOfInfo (own : ByteArray) (rules : Rules := .distinguished) : Result PublicKey := do
  let info ← keyInfoOf (← readAs "SubjectPublicKeyInfo" own rules)
  (publicKeyOf info).getD (throw ⟨"spec 063 FR18", s!"unsupported: a key of the algorithm {info.algorithm.algorithm}"⟩)

/-- The curve of a key and its point, where the curve is here and the key is one of its points but the one at infinity. -/
def PublicKey.point? : PublicKey → Option (Ec.Domain × Ec.Point)
  -- [RFC 3279: 2.3.5/49]
  | .ec _ curve point => do
    let domain ← curve.domain?
    match domain.decode point with
    | some .infinity | none => none
    | some own => some (domain, own)
  -- [RFC 3279: 2.3.5/49]
  | _ => none

end Crypto.Pkix
