import Crypto.Curve.General
import Node.Cpp.Memory
import NodeHost.Openssl.CodeState

/-!
# What a key has, and what an operation with one on its way keeps

An `EVP_PKEY` has a kind, by its place among those of the provider (`NodeHost.Gen.keys`), and the numbers or octets that belong to it: `rsa_st`, `dh_st`, `dsa_st`, `ec_key_st`, `ecx_key_st`, `ml_dsa_key_st`, `ml_kem_key_st` and `slh_dsa_key_st`
([`include/crypto/evp.h`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/include/crypto/evp.h)). An `EVP_PKEY_CTX` has an operation that somebody has begun, with what its algorithm keeps of it.
`NodeHost.Openssl.Keys`, `NodeHost.Openssl.KeyMaking`, `NodeHost.Openssl.Signing`, `NodeHost.Openssl.Agreeing` and `NodeHost.Openssl.KeyContexts` say what happens to them, from the files that they name.
-/

namespace NodeHost.Openssl

open Node.Cpp (Ptr)

/-! ## Digests -/

/-- What a digest of the provider keeps of a message (`algctx` of an `EVP_MD_CTX`). -/
structure HashState where
  /-- The pieces of the message, the last one first. -/
  pieces : List ByteArray := []
  /-- How many bytes come out. Of a function that gives as many as somebody asks for, nothing as long as nobody has. -/
  length : Option Nat := none
deriving Inhabited

def HashState.message (own : HashState) : ByteArray := own.pieces.foldr (fun piece all => all ++ piece) .empty

/-- A digest on its way: an `EVP_MD_CTX`, whose fields are in [`crypto/evp/evp_local.h`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/evp_local.h). -/
structure Hashing where
  /-- What `EVP_DigestInit_ex` was given last (`reqdigest`). -/
  given : Ptr := .null
  /-- The digest that it came to, by its place among those of the provider (`digest`). -/
  digest : Option Nat := none
  /-- What that one keeps. There is none when a beginning has failed on the way. -/
  state : Option HashState := none
  /-- `EVP_MD_CTX_FLAG_FINALISED` -/
  hasEnded : Bool := false
  /-- The context of a key, when it is for a signature (`pctx`). It belongs to this one, and who has begun a signature gets its place. -/
  signing : Ptr := .null
deriving Inhabited

/-! ## Keys -/

/-- What signatures with an RSASSA-PSS key are restricted to (`rsa_pss_params_30_st`): the numbers of two digests, which are zero for one that no such signature can have, and the least length of a salt. -/
structure PssLimits where
  digest : Nat
  maskDigest : Nat
  saltLength : Int
deriving BEq, Inhabited

/-- A key for RSA (`rsa_st`). Without a modulus it is one that nobody has given any numbers yet. -/
structure RsaKey where
  /-- Whether it is for RSASSA-PSS only. -/
  isPss : Bool := false
  limits : Option PssLimits := none
  (n e d : Option Nat := none)
  /-- The factors, from the third on the last one first, which is the order that the library gives them. -/
  factors : List Nat := []
  /-- The exponents and coefficients of all factors, or none at all. -/
  exponents : List Nat := []
  coefficients : List Nat := []
deriving Inhabited

/-- The numbers that keys for Diffie–Hellman or DSA have in common, and how they came about (`ffc_params_st`). -/
structure FfcDomain where
  (p q g j : Option Nat := none)
  seed : Option ByteArray := none
  index : Int := -1
  counter : Int := -1
  h : Int := 0
  digest : Option String := none
  properties : Option String := none
  /-- Which checks of them are to be made, and whether by FIPS 186-2. -/
  checksPrimes : Bool := true
  checksGenerator : Bool := true
  isOlder : Bool := false
  /-- The place of the group with a name that they are (`NodeHost.Gen.groups`), and how many bits its private keys have. -/
  group : Option Nat := none
  keyLength : Nat := 0
deriving Inhabited

/-- A key for Diffie–Hellman or DSA (`dh_st`, `dsa_st`). -/
structure FfcKey where
  domain : FfcDomain := {}
  (publicKey privateKey : Option Nat := none)
  /-- How many bits a new private key gets, when somebody has said it. Nobody looks whether it is above zero. -/
  length : Int := 0
deriving Inhabited

/-- The curve of a key (`ec_group_st`): one with a name, or its numbers. -/
structure EcGroup where
  /-- Its place among the curves with a name. -/
  place : Option Nat
  domain : Crypto.Ec.Domain
  /-- How its points are written: 2 is compressed, 4 uncompressed, 6 hybrid. -/
  form : UInt32 := 4
  /-- Whether it is written down by its name, and not by its numbers. -/
  isNamed : Bool := true
  /-- Whether it has come as numbers. -/
  wasExplicit : Bool := false

/-- A key on a curve (`ec_key_st`). -/
structure EcKey where
  group : Option EcGroup := none
  publicKey : Option Crypto.Ec.Point := none
  privateKey : Option Nat := none
  form : UInt32 := 4
  /-- Whether a private key is written down without the public one (`EC_PKEY_NO_PUBKEY`). -/
  isAlone : Bool := false
  /-- Whether ECDH multiplies with the cofactor (`EC_FLAG_COFACTOR_ECDH`). -/
  usesCofactor : Bool := false
  /-- How the curve is checked: 0 for its numbers, 1 for a name, 2 for a name of NIST's (`EC_FLAG_CHECK_NAMED_GROUP`, `EC_FLAG_CHECK_NAMED_GROUP_NIST`). -/
  check : Nat := 0
deriving Inhabited

/-- A key that is octets: for X25519 and X448, Ed25519 and Ed448, ML-DSA, ML-KEM, SLH-DSA. -/
structure RawKey where
  (publicKey privateKey seed : Option ByteArray := none)
deriving Inhabited

inductive KeyData where
  | rsa (own : RsaKey)
  | ffc (own : FfcKey)
  | ec (own : EcKey)
  | raw (own : RawKey)
deriving Inhabited

/-- An `EVP_PKEY`. -/
structure Key where
  /-- Its kind, by its place among those of the provider. One that `EVP_PKEY_new(3)` has made has none. -/
  kind : Option Nat := none
  data : KeyData := .raw {}
  /-- What it said of its bits and its size when it came about. -/
  bits : Int := 0
  size : Int := 0
deriving Inhabited

/-! ## Operations -/

/-- What a key or a domain is to be made with: `rsa_gen_ctx`, `dh_gen_ctx`, `dsa_gen_ctx`, `ec_gen_ctx`, `ecx_gen_ctx`, `ml_dsa_gen_ctx`, `ml_kem_gen_ctx` and `slh_dsa_gen_ctx` of the provider. Each kind looks at its own part. -/
structure Making where
  /-- Which parts of a key are asked for. -/
  selection : Nat
  bits : Nat := 2048
  primes : Nat := 2
  exponent : Nat := 65537
  limits : Option PssLimits := none
  /-- How many bits the order has, by which way numbers are made, and what somebody wants of them. -/
  orderBits : Nat := 224
  way : Nat := 0
  generator : Int := 2
  index : Int := -1
  counter : Int := -1
  h : Int := 0
  keyLength : Int := 0
  digest : Option String := none
  properties : Option String := none
  seed : Option ByteArray := none
  /-- The number of a group with a name. -/
  group : Nat := 0
  /-- The numbers that the key before this one has. -/
  domain : Option FfcDomain := none
  curve : Option EcGroup := none
  curveName : Option String := none
  /-- How a curve is written, its points, how it is checked, and its numbers, when somebody has said them. -/
  encoding : Option String := none
  form : Option String := none
  check : Option String := none
  numbers : List (String × Nat) := []
  base : Option ByteArray := none
  curveSeed : Option ByteArray := none
  field : Option String := none
  usesCofactor : Int := 0
  /-- What a key for DHKEM is derived from. -/
  material : Option ByteArray := none
deriving Inhabited

/-- A signature by RSA (`PROV_RSA_CTX` of the signatures). Digests are places among those of the provider. -/
structure RsaSigning where
  key : Option RsaKey := none
  /-- The number of the operation, `EVP_PKEY_OP_…`. -/
  operation : Nat := 0
  properties : Option String := none
  digest : Option Nat := none
  digestName : String := ""
  maskDigest : Option Nat := none
  maskName : String := ""
  isMaskGiven : Bool := false
  padding : Int := 1
  saltLength : Int := -4
  leastSalt : Int := -1
  /-- What may come next: another digest, more of a message, its end, and all at once. -/
  takesDigest : Bool := true
  takesMore : Bool := false
  takesEnd : Bool := false
  takesWhole : Bool := false
  message : Option Hashing := none
  signature : Option ByteArray := none
deriving Inhabited

/-- A signature by DSA, ECDSA or SM2 (`PROV_DSA_CTX`, `PROV_ECDSA_CTX`, `PROV_SM2_CTX`). -/
structure DigestSigning where
  key : Option KeyData := none
  operation : Nat := 0
  properties : Option String := none
  digest : Option Nat := none
  digestName : String := ""
  digestSize : Nat := 0
  /-- How the secret number comes about: with 1 from the message (RFC 6979), with every other one by chance. -/
  nonceType : Nat := 0
  library : Option Nat := none
  takesDigest : Bool := true
  message : Option Hashing := none
  /-- For SM2 the name of who signs, and whether it still has to come in front of the message. -/
  identity : ByteArray := .empty
  needsIdentity : Bool := false
deriving Inhabited

/-- A signature by Ed25519 or Ed448, ML-DSA or SLH-DSA (`PROV_EDDSA_CTX`, `PROV_ML_DSA_CTX`, `PROV_SLH_DSA_CTX`). -/
structure PureSigning where
  key : Option RawKey := none
  /-- Which one of RFC 8032's instances it is: 1 Ed25519, 2 Ed25519ctx, 3 Ed25519ph, 4 Ed448, 5 Ed448ph. -/
  variant : Nat := 0
  isPreset : Bool := false
  /-- Whether who calls has hashed the message. -/
  isHashed : Bool := false
  context : ByteArray := .empty
  /-- What stands for a random number. -/
  entropy : Option ByteArray := none
  isDeterministic : Int := 0
  /-- Whether the message is encoded as the standard's own interface does it, and whether it is μ of ML-DSA already. -/
  encodes : Int := 1
  isMu : Int := 0
deriving Inhabited

inductive SignatureState where
  | rsa (own : RsaSigning)
  | dsa (own : DigestSigning)
  | ecdsa (own : DigestSigning)
  | sm2 (own : DigestSigning)
  | pure (own : PureSigning)
deriving Inhabited

/-- An agreement by Diffie–Hellman, ECDH, X25519 or X448 (`PROV_DH_CTX`, `PROV_ECDH_CTX`, `PROV_ECX_CTX`). -/
structure ExchangeState where
  own : Option KeyData := none
  peer : Option KeyData := none
  /-- Whether the secret keeps its zeros in front. -/
  pads : Bool := false
  /-- Whether ECDH multiplies with the cofactor: 0, 1, or -1 for what the key says. -/
  cofactor : Int := -1
deriving Inhabited

/-- A cipher with a public key: RSA's (`PROV_RSA_CTX` of the ciphers), or SM2's, of which there is only the key. -/
structure EncryptionState where
  key : Option KeyData := none
  padding : Int := 1
  digest : Option Nat := none
  maskDigest : Option Nat := none
  label : ByteArray := .empty
  /-- Whether a wrong padding gives another text and no error. -/
  isSilent : Bool := true
deriving Inhabited

/-- A secret that goes to who has a key: RSASVE, DHKEM or ML-KEM (`PROV_RSA_CTX` of the encapsulations, `PROV_EC_CTX`, `PROV_ECX_CTX`, `PROV_ML_KEM_CTX`). -/
structure EncapsulationState where
  key : Option KeyData := none
  /-- Whether somebody has named DHKEM or RSASVE. -/
  material : Option ByteArray := none
deriving Inhabited

inductive OperationState where
  | none
  | making (own : Making)
  | signature (algorithm : Nat) (own : SignatureState)
  | exchange (algorithm : Nat) (own : ExchangeState)
  | encryption (algorithm : Nat) (own : EncryptionState)
  | encapsulation (algorithm : Nat) (own : EncapsulationState)
deriving Inhabited

/-- An `EVP_PKEY_CTX`. -/
structure KeyContext where
  /-- The kind of its key, or of the one that it makes. -/
  kind : Option Nat := none
  library : Option Nat := none
  properties : Option String := none
  /-- Its key and the one of the other side, in which it has a share, and null without one. -/
  key : Ptr := .null
  peer : Ptr := .null
  /-- The number of the operation that somebody has begun, `EVP_PKEY_OP_…`, or 0. -/
  operation : Nat := 0
  state : OperationState := .none
deriving Inhabited

end NodeHost.Openssl
