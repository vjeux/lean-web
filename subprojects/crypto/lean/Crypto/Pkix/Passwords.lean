import Crypto.Cms.Ciphers
import Crypto.Kdf.Pbkdf2
import Crypto.Kdf.Scrypt
import Crypto.Pkix.Formats

/-!
# Encryption with a password

PBES2 and PBMAC1 (RFC 8018, 6.2 and 7.1) with their parameters (RFC 8018, A.2, A.4 and A.5), and private keys that are encrypted so (RFC 5958, 3). A password is a string of octets: "a password is considered to be an octet string of arbitrary length whose
interpretation as a text string is unspecified" (RFC 8018, 3).
-/

namespace Crypto.Pkix

open Crypto.Asn1 Crypto.Ber
open Crypto.Cms (ContentCipher contentCipherOf lacks)

/-- [RFC 3370: 4.4.1/4; 7/21] -/
def idPbkdf2 : List Nat := [1, 2, 840, 113549, 1, 5, 12]
def idPbes2 : List Nat := [1, 2, 840, 113549, 1, 5, 13]
def idPbmac1 : List Nat := [1, 2, 840, 113549, 1, 5, 14]

/-- "The object identifier id-scrypt identifies the scrypt key derivation function." (RFC 7914, 7) -/
def idScrypt : List Nat := [1, 3, 6, 1, 4, 1, 11591, 4, 11]

/-- "The object identifier id-hmacWithSHA1 identifies the HMAC-SHA-1" functions (RFC 8018, B.1.1), and it is the default of PBKDF2. [RFC 3211: A/9] -/
def idHmacWithSha1 : List Nat := [1, 2, 840, 113549, 2, 7]

/-- The pseudorandom functions of PBKDF2, which are the codes of PBMAC1 too: HMAC with each of these hash functions by its identifier (RFC 8018, B.1.1, B.1.2, B.3.1 and B.3.2). -/
def hmacs : List (List Nat × Hash) :=
  let id (n : Nat) : List Nat := [1, 2, 840, 113549, 2, n]
  [(idHmacWithSha1, .sha1), (id 8, .sha224), (id 9, .sha256), (id 10, .sha384), (id 11, .sha512), (id 12, .sha512_224), (id 13, .sha512_256)]

/-- PBKDF2-params (RFC 8018, A.2). -/
structure Pbkdf2Parameters where
  /-- "[S]alt specifies the salt value or the source of the salt value", and here the value. -/
  salt : ByteArray
  /-- "[I]terationCount specifies the iteration count", from 1 on. -/
  iterations : Nat
  /-- "[K]eyLength, an optional field, is the length in octets of the derived key." -/
  length : Option Nat := none
  /-- "[P]rf identifies the underlying pseudorandom function": HMAC with SHA-1 where nothing stands. -/
  prf : List Nat := idHmacWithSha1
deriving DecidableEq

/-- The hash function of an HMAC that an AlgorithmIdentifier names: "It shall be an algorithm ID with an OID in the set PBKDF2-PRFs" (RFC 8018, A.2), and "The parameters field associated with this OID in an AlgorithmIdentifier shall have type NULL" (RFC 8018, B.1.1; so
B.1.2). -/
def hmacOf (own : AlgorithmIdentifier) : Result Hash := do
  let some hash := hmacs.lookup own.algorithm | throw ⟨"RFC 8018, B.1", "this is no pseudorandom function that is here"⟩
  if own.parameters != some nullParameters then throw ⟨"RFC 8018, B.1.1", "the parameters have to be NULL"⟩
  return hash

/-- An AlgorithmIdentifier of PKCS #5's own notation, whose parameters are a value of a type that its table may know. -/
def passwordAlgorithm (own : Val) : Result AlgorithmIdentifier := do
  let parameters ← optional own "parameters" fun
    | .open_ scope type own => do write passwordModule.get .distinguished (← form passwordModule.get passwordModule.get.fuel scope type) own
    | own => encoded own
  return { algorithm := ← arcs (← part own "algorithm"), parameters }

/-- "The parameters field associated with this OID in an AlgorithmIdentifier shall have type PBKDF2-params" (RFC 8018, A.2). "It shall either be an octet string or an algorithm ID with an OID in the set PBKDF2-SaltSources, which is reserved for future versions of
PKCS #5", so that a salt is one that is written here. -/
def pbkdf2Of (own : AlgorithmIdentifier) (rules : Rules := .distinguished) (renamed : AlgorithmIdentifier → AlgorithmIdentifier := id) : Result Pbkdf2Parameters := do
  if own.algorithm != idPbkdf2 then throw ⟨"RFC 8018, A.4", "the key derivation function has to be PBKDF2"⟩
  let some parameters := own.parameters | throw ⟨"RFC 8018, A.2", "PBKDF2 needs its parameters"⟩
  -- [RFC 3370: 4.4.1/5]
  let value ← readPassword "PBKDF2-params" parameters rules
  let salt ← match ← part value "salt" with
    -- [RFC 3370: 4.4.1/7]
    | .choice "specified" salt => octets salt
    | _ => throw ⟨"RFC 8018, A.2", "there is no source of salts"⟩
  let prf := renamed (← passwordAlgorithm (← part value "prf"))
  let _ ← hmacOf prf
  -- [RFC 3370: 4.4.1/6; 7/38]
  return { salt, iterations := ← natural (← part value "iterationCount"), length := ← optional value "keyLength" natural, prf := prf.algorithm }

/-- The derived key: "DK = KDF (P, S, c, dkLen)" (RFC 8018, 6.2.1, step 3; 6.2.2, step 4), whose length has to be that of the scheme also where the parameters have one. -/
def Pbkdf2Parameters.derive (own : Pbkdf2Parameters) (password : ByteArray) (length : Nat) : Result ByteArray := do
  if own.length.any (· != length) then throw ⟨"RFC 8018, A.2", "the key has another length than its scheme needs"⟩
  let some hash := hmacs.lookup own.prf | throw ⟨"RFC 8018, B.1", "this is no pseudorandom function that is here"⟩
  -- [RFC 3211: 3/3, 7, 8, 11, 12, 23, 24]
  let some key := Pbkdf2.derive hash password own.salt own.iterations length | throw ⟨"RFC 8018, 5.2", "there is no key with this iteration count"⟩
  return key

/-- scrypt-params (RFC 7914, 7): "salt specifies the salt value. It shall be an octet string", "costParameter specifies the CPU/Memory cost parameter N", "blockSize specifies the block size parameter r",
"parallelizationParameter specifies the parallelization parameter" and "keyLength, an optional field, is the length in octets of the derived key". -/
structure ScryptParameters where
  salt : ByteArray
  cost : Nat
  blockSize : Nat
  parallelism : Nat
  length : Option Nat := none
deriving DecidableEq

/-- "The parameters field associated with this OID in an AlgorithmIdentifier shall have type scrypt-params" (RFC 7914, 7). -/
def scryptOf (own : AlgorithmIdentifier) (rules : Rules := .distinguished) : Result ScryptParameters := do
  let some parameters := own.parameters | throw ⟨"RFC 7914, 7", "scrypt needs its parameters"⟩
  let value ← read? passwordModule.get rules (← passwordModule.get.type? "Module-scrypt-0" "Scrypt-params") parameters
  let one (name : String) := do natural (← part value name)
  return { salt := ← octets (← part value "salt"), cost := ← one "costParameter", blockSize := ← one "blockSize", parallelism := ← one "parallelizationParameter", length := ← optional value "keyLength" natural }

def ScryptParameters.identifier (own : ScryptParameters) : Result AlgorithmIdentifier := do
  let value := Val.components ([("salt", .octets own.salt), ("costParameter", number own.cost), ("blockSize", number own.blockSize), ("parallelizationParameter", number own.parallelism)] ++
    (own.length.map fun n => ("keyLength", number n)).toList)
  return { algorithm := idScrypt, parameters := some (← writeAs passwordModule.get "Module-scrypt-0" "Scrypt-params" value) }

/-- The key derivation functions of PBES2: PBKDF2, and scrypt, which "can be used" there "[t]o be usable in PKCS#8 [RFC5208] and Asymmetric Key Packages [RFC5958]" (RFC 7914, 7). -/
inductive Derivation where
  | pbkdf2 (own : Pbkdf2Parameters)
  | scrypt (own : ScryptParameters)
deriving DecidableEq

/-- The key length that the parameters name. -/
def Derivation.length? : Derivation → Option Nat
  | .pbkdf2 own => own.length
  | .scrypt own => own.length

def derivationOf (own : AlgorithmIdentifier) (rules : Rules := .distinguished) : Result Derivation :=
  if own.algorithm == idScrypt then .scrypt <$> scryptOf own rules else .pbkdf2 <$> pbkdf2Of own rules

@[inherit_doc Pbkdf2Parameters.derive] def Derivation.derive (own : Derivation) (password : ByteArray) (length : Nat) : Result ByteArray := do
  match own with
  | .pbkdf2 own => own.derive password length
  | .scrypt own =>
    if own.length.any (· != length) then throw ⟨"RFC 7914, 7", "the key has another length than its scheme needs"⟩
    let some key := Scrypt.derive password own.salt own.cost own.blockSize own.parallelism length | throw ⟨"RFC 7914, 2", "there is no key with these parameters"⟩
    return key

/-- PBES2-params (RFC 8018, A.4): the key's derivation, and the cipher with the initialization vector for CBC mode, of 16 octets or, for DES, Triple DES and RC2, of 8 (RFC 8018, B.2.1 to B.2.3 and B.2.5). -/
structure Pbes2Parameters where
  derivation : Derivation
  cipher : ContentCipher
deriving DecidableEq

/-- What PBES2's parameters say: "It shall be an algorithm ID with an OID in the set PBES2-KDFs, which for this version of PKCS #5 shall consist of id-PBKDF2", to which RFC 7914, 7.1 adds scrypt, and "an OID in the set
PBES2-Encs, whose definition is left to the application" (RFC 8018, A.4): all that encrypt a message of CMS but RC4, which has no blocks. "The parameters field associated with this OID in an AlgorithmIdentifier shall have type OCTET STRING (SIZE(16)),
specifying the initialization vector for CBC mode" (RFC 8018, B.2.5), and "(SIZE(8))" for DES-CBC-Pad and DES-EDE3-CBC-Pad (RFC 8018, B.2.1 and B.2.2); RC2's are an RC2-CBC-Parameter (RFC 8018, B.2.3). -/
def pbes2Of (own : AlgorithmIdentifier) (rules : Rules := .distinguished) : Result Pbes2Parameters := do
  if own.algorithm != idPbes2 then throw ⟨"spec 063 FR18", s!"unsupported: the encryption {".".intercalate (own.algorithm.map toString)}"⟩
  let some parameters := own.parameters | throw ⟨"RFC 8018, A.4", "PBES2 needs its parameters"⟩
  let value ← readPassword "PBES2-params" parameters rules
  let scheme ← passwordAlgorithm (← part value "encryptionScheme")
  let cipher ← contentCipherOf scheme rules
  if cipher = .rc4 then lacks "cipher" scheme.algorithm
  return { derivation := ← derivationOf (← passwordAlgorithm (← part value "keyDerivationFunc")) rules, cipher }

/-- "Obtain the key length in octets, dkLen, for the derived key for the underlying encryption scheme" (RFC 8018, 6.2.2, step 3): RC2's is the one that the derivation names, for the cipher takes any. -/
def Pbes2Parameters.keyLength? (own : Pbes2Parameters) : Option Nat := own.cipher.keyLength?.or own.derivation.length?

/-- PBES2's decryption (RFC 8018, 6.2.2): the key from the password, the salt and the iteration count, and the message under it. "If the decryption function outputs "decryption error", then output "decryption error" and stop." -/
def Pbes2Parameters.decrypt (own : Pbes2Parameters) (password ciphertext : ByteArray) : Option ByteArray := do
  own.cipher.decrypt (← (own.derivation.derive password (← own.keyLength?)).toOption) ciphertext

/-- PBES2's encryption (RFC 8018, 6.2.1) with a salt and an initialization vector that somebody has drawn, which are in the parameters. -/
def Pbes2Parameters.encrypt (own : Pbes2Parameters) (password message : ByteArray) : Option ByteArray := do
  own.cipher.encrypt (← (own.derivation.derive password (← own.keyLength?)).toOption) message

/-- PBMAC1 (RFC 8018, 7.1.1): the code of a message, by HMAC under a key from a password. "It shall be an algorithm ID with an OID in the set PBMAC1-MACs" (RFC 8018, A.5); HMAC takes a key of any length, so that the parameters have to say one. -/
def pbmac1 (own : AlgorithmIdentifier) (password message : ByteArray) (rules : Rules := .distinguished) : Result ByteArray := do
  if own.algorithm != idPbmac1 then throw ⟨"RFC 8018, A.5", "this is not PBMAC1"⟩
  let some parameters := own.parameters | throw ⟨"RFC 8018, A.5", "PBMAC1 needs its parameters"⟩
  let value ← readPassword "PBMAC1-params" parameters rules
  let hash ← hmacOf (← passwordAlgorithm (← part value "messageAuthScheme"))
  let derivation ← pbkdf2Of (← passwordAlgorithm (← part value "keyDerivationFunc")) rules
  let some length := derivation.length | throw ⟨"RFC 8018, 7.1.1", "nothing says how long the key is"⟩
  return hmac hash (← derivation.derive password length) message

/-- Whether a code is that of a message (RFC 8018, 7.1.2): "If the message authentication code verifies, output "correct"; else output "incorrect"." -/
def pbmac1Verifies (own : AlgorithmIdentifier) (password message code : ByteArray) (rules : Rules := .distinguished) : Bool :=
  (pbmac1 own password message rules).toOption.any (· == code)

/-! ## Writing -/

/-- "The object identifier id-PBKDF2 identifies the PBKDF2 key derivation function (Section 5.2)" (RFC 8018, A.2), with its parameters. DER leaves the function out where it is the default (X.690, 11.5). -/
def Pbkdf2Parameters.identifier (own : Pbkdf2Parameters) : Result AlgorithmIdentifier := do
  let prf := if own.prf = idHmacWithSha1 then [] else [("prf", Val.components [("algorithm", .arcs own.prf), ("parameters", .encoded nullParameters)])]
  let value := Val.components ([("salt", .choice "specified" (.octets own.salt)), ("iterationCount", number own.iterations)] ++ (own.length.map fun n => ("keyLength", number n)).toList ++ prf)
  return { algorithm := idPbkdf2, parameters := some (← writePassword "PBKDF2-params" value) }

@[inherit_doc Pbkdf2Parameters.identifier] def Derivation.identifier : Derivation → Result AlgorithmIdentifier
  | .pbkdf2 own => own.identifier
  | .scrypt own => own.identifier

/-- "The object identifier id-PBES2 identifies the PBES2 encryption scheme (Section 6.2)" (RFC 8018, A.4), with its parameters: "The salt S, the iteration count c, the key length dkLen, and identifiers for the key derivation function and the underlying
encryption scheme may be conveyed to the party performing decryption in an AlgorithmIdentifier value" (RFC 8018, 6.2.1). -/
def Pbes2Parameters.identifier (own : Pbes2Parameters) : Result AlgorithmIdentifier := do
  let cipher ← own.cipher.identifier
  let derivation ← own.derivation.identifier
  let value := Val.components [("keyDerivationFunc", algorithmValue derivation), ("encryptionScheme", algorithmValue cipher)]
  return { algorithm := idPbes2, parameters := some (← writePassword "PBES2-params" value) }

/-- "The object identifier id-PBMAC1 identifies the PBMAC1 message authentication scheme (Section 7.1)" (RFC 8018, A.5), with PBKDF2, whose parameters say how long the key is, and the HMAC with one of these functions. -/
def pbmac1Identifier (derivation : Pbkdf2Parameters) (hmac : List Nat) : Result AlgorithmIdentifier := do
  let value := Val.components [("keyDerivationFunc", algorithmValue (← derivation.identifier)), ("messageAuthScheme", algorithmValue { algorithm := hmac, parameters := some nullParameters })]
  return { algorithm := idPbmac1, parameters := some (← writePassword "PBMAC1-params" value) }

/-! ## Private keys -/

/-- A private key in PKCS #8 under a password, as an EncryptedPrivateKeyInfo: "The private-key information is encoded, yielding an octet string", and that "is encrypted with the secret key to give an octet string, the result of the encryption process"
(RFC 5958, 3). "Generators SHOULD use DER" (RFC 5958, 3). -/
def PrivateKey.encrypted (own : PrivateKey) (parameters : Pbes2Parameters) (password : ByteArray) : Result ByteArray := do
  let some data := parameters.encrypt password (← own.toDer) | throw ⟨"RFC 8018, 6.2.1", "there is no key with these parameters"⟩
  EncryptedPrivateKeyInfo.write { algorithm := ← parameters.identifier, data }

/-- A private key that is encrypted with a password: "The result of step 1 is encrypted with the secret key", where step 1 is its PrivateKeyInfo (RFC 5958, 3). What doesn't decrypt is no key. -/
def privateKeyOfEncrypted (own password : ByteArray) (rules : Rules := .distinguished) : Result PrivateKey := do
  let info ← EncryptedPrivateKeyInfo.read own rules
  let some plain := (← pbes2Of info.algorithm rules).decrypt password info.data | throw ⟨"RFC 8018, 6.2.2", "decryption error"⟩
  privateKeyOfInfo plain rules

end Crypto.Pkix
