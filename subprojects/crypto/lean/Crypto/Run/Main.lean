import Crypto.Run.Advanced
import Crypto.Run.Asn1
import Crypto.Run.Certificates
import Crypto.Run.Ciphers
import Crypto.Run.Cms
import Crypto.Run.Ocsp
import Crypto.Run.Codes
import Crypto.Run.Curves
import Crypto.Run.Digests
import Crypto.Run.Groups
import Crypto.Run.HashBased
import Crypto.Run.Hpke
import Crypto.Run.Jose
import Crypto.Run.Keys
import Crypto.Run.Lattice
import Crypto.Run.Modes
import Crypto.Run.Steps
import Crypto.Run.Tsp
import Crypto.Run.Modules
import Crypto.Run.Parameters
import Crypto.Run.Pkcs12
import Crypto.Run.Primes
import Crypto.Run.Rsa
import Crypto.Test.Held

/-!
# The runner of the suites

It answers each JSON request with a JSON object (spec 063 FR6).
-/

namespace Crypto.Run

open Protocol (Json)

/-- Whether the test with this `name` holds; without one, the names of all tests that there are. -/
def heldOf (r : Json) : Answer := do
  if (r.field? "name").isNone then return .obj [("names", .arr (Test.held.map (Json.str ·.1)))]
  match Test.held.lookup (← Request.string r "name") with
  | some holds => return .obj [("holds", .bool (holds ()))]
  | none => return failed "no test has this name"

/-- What there is to ask for. -/
def operations : List (String × (Json → Answer)) := [
  ("digest", digest), ("digest chain", digestChain), ("xof", xof), ("xof chain", xofChain), ("hmac", mac),
  ("hmac verify", macVerify), ("hkdf", hkdf), ("hkdf steps", hkdfSteps), ("hkdf extract", hkdfExtract), ("hkdf expand", hkdfExpand), ("poly1305", poly1305), ("pbkdf2", pbkdf2),
  ("aes", aesBlocks), ("aes chain", aesChain), ("aes-cbc", aesCbc), ("aes-ctr", aesCtr), ("aes-gcm", aesGcm),
  ("block cipher", blockMode), ("wide cipher", wideMode), ("xts", xtsMode), ("siv", sivMode), ("gcm-siv", gcmSivMode), ("triple des wrap", tripleDesWrap), ("aead", namedAead), ("key use", keyUse),
  ("cmac", cmac), ("cmac verify", cmacVerify), ("cipher chain", modeChain), ("cshake", cshake), ("cshake chain", cshakeChain), ("kmac", kmac),
  ("turboshake", turboShake), ("kangaroo", kangaroo), ("blake2", blake2), ("siphash", sipHash), ("scrypt", scrypt),
  ("argon2", argon2), ("content coding", contentCoding), ("steps", steps), ("rc4", rc4), ("web push", webPush),
  ("aes-kw", aesWrap), ("chacha20", chacha20), ("chacha20-poly1305", chacha20Poly1305),
  ("ec public key", ecPublicKey), ("ec check", ecCheck), ("ec decode", ecDecode), ("ecdh", ecdh), ("ecdsa sign", ecdsaSign),
  ("ecdsa sign deterministic", ecdsaSignDeterministic), ("ecdsa verify", ecdsaVerify), ("x25519", x25519),
  ("x25519 public key", x25519PublicKey), ("x25519 check", x25519Check),
  ("x448", x448), ("x448 public key", x448PublicKey), ("x448 check", x448Check),
  ("ed25519 public key", ed25519PublicKey), ("ed25519 sign", ed25519Sign), ("ed25519 verify", ed25519Verify),
  ("ed25519 check", ed25519Check), ("rsa oaep decrypt", rsaOaepDecrypt), ("rsa oaep encrypt", rsaOaepEncrypt),
  ("rsa pkcs1 decrypt", rsaPkcs1Decrypt), ("rsa pkcs1 sign", rsaPkcs1Sign), ("rsa pkcs1 verify", rsaPkcs1Verify),
  ("rsa pss sign", rsaPssSign), ("rsa pss verify", rsaPssVerify), ("rsa key", rsaKey), ("ml-kem key pair", kemKeyPair),
  ("ml-kem encapsulate", kemEncapsulate), ("ml-kem decapsulate", kemDecapsulate), ("ml-kem check", kemCheck),
  ("ml-dsa key pair", dsaKeyPair), ("ml-dsa sign", dsaSign), ("ml-dsa verify", dsaVerify), ("ml-dsa representative", dsaMu), ("bits of bytes", latticeBits), ("montgomery", montgomery), ("held", heldOf),
  ("certificate path", certificatePath), ("certificate departures", certificateDepartures), ("certificates in octets", certificatesFrom), ("key verify", keyVerify), ("key encrypt", keyEncrypt), ("signature by dsa", dsaSignature), ("list departures", listDepartures)] ++ ofJose ++ ofKeys ++ ofSlhDsa ++ ofAllCurves ++ ofGroups ++ ofPrimes ++ ofParameters ++ ofEncapsulation ++ ofMessages ++ ofAttributes ++ ofResponders ++ ofPkcs12 ++ ofTsp ++ ofMoreRsa ++ Notation.operations ++ Notation.ofModules

/-- The answer to a request: an operation that is not there is `unsupported` by its name (spec 063 FR18). -/
def answer (request : Json) : Answer := do
  let op ← Request.string request "op"
  match operations.find? (·.1 == op) with
  | some (_, run) => run request
  | none => return Protocol.unsupported op

end Crypto.Run

def main : IO UInt32 := Protocol.serve fun request => (Crypto.Run.answer request).map pure
