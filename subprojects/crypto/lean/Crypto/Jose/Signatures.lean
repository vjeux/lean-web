import Crypto.Jose.Keys
import Crypto.Pkix.Search

/-!
# JSON Web Signature (RFC 7515)

A payload with one signature or several, in the compact serialization (7.1) or as JSON (7.2), whose headers say how each was made. Reading one, checking it with keys that somebody gives, and making one are apart: which keys are
trusted, and which of several signatures have to be right, is for whoever asks: "it is an application decision which of the JWS Signature values must successfully validate for the JWS to be accepted" (RFC 7515, 5.2).
-/

namespace Crypto.Jose

open Crypto.Asn1 (Result Fault)
open Crypto.Pkix Crypto.Encoding

/-- One signature with its two headers. -/
structure Signed where
  /-- BASE64URL(UTF8(JWS Protected Header)) as it was written, for that is what was signed: the empty string where there is none (RFC 7515, 5.1, step 4). -/
  encodedHeader : String := ""
  protectedHeader : List (String × Json) := []
  unprotected : List (String × Json) := []
  signature : ByteArray
deriving Inhabited

/-- "the members of the JOSE Header are the union of the members of the JWS Protected Header and the JWS Unprotected Header values that are present" (RFC 7515, 3.2 and 7.2.1). -/
def Signed.header (own : Signed) : Json := .object (own.protectedHeader ++ own.unprotected)

/-- A JWS: its payload, as it was written and as octets, with its signatures. -/
structure Jws where
  encodedPayload : String
  payload : ByteArray
  signatures : List Signed

/-- The members of an object. -/
def membersOf (own : Json) : Option (List (String × Json)) := match own with
  | .object all => some all
  | _ => none

/-- The header of an encoded one: "Base64url-decode the encoded representation of the JWS Protected Header, following the restriction that no line breaks, whitespace, or other additional characters have been used. […] Verify
that the resulting octet sequence is a UTF-8-encoded representation of a completely valid JSON object" (RFC 7515, 5.2, steps 2 and 3). -/
def headerOf (written : String) : Result (List (String × Json)) := match (octetsOf written).bind Json.readOctets |>.bind membersOf with
  | some all => .ok all
  | none => .error ⟨"RFC 7515, 5.2", "the protected header is no object of JSON in base64url"⟩

/-- The parameters whose value is a string (RFC 7515, 4.1.1, 4.1.2, 4.1.4, 4.1.5 and 4.1.7 to 4.1.10). -/
def stringParameters : List String := ["alg", "jku", "kid", "x5u", "x5t", "x5t#S256", "typ", "cty"]

/-- Whether a parameter that RFC 7515 defines has a value of another type: "[Verify] that the values of those parameters are also understood and supported" (RFC 7515, 5.2, step 5). "jwk" is an object (4.1.3) and "x5c" an array (4.1.6), and `wrongCritical?`
looks at "crit". -/
def _root_.Crypto.Encoding.Json.hasWrongType (own : Json) : Bool := match own with
  | .object all => all.any fun (name, value) => match value with
    | .string _ => name == "jwk" || name == "x5c"
    | .object _ => stringParameters.contains name || name == "x5c"
    | .array _ => stringParameters.contains name || name == "jwk"
    | _ => stringParameters.contains name || name == "jwk" || name == "x5c"
  | _ => false

/-- What the headers of a signature have to be by themselves: "During this step, verify that the resulting JOSE Header does not contain duplicate Header Parameter names. When using the JWS JSON Serialization, this restriction
includes that the same Header Parameter name also MUST NOT occur in distinct JSON object values that together comprise the JOSE Header" (RFC 7515, 5.2, step 4). "The "alg" value […] MUST be present" (4.1.1), and "crit" "MUST occur only
within the JWS Protected Header" (4.1.11). "x5t" and "x5t#S256" are digests of 20 and 32 octets in base64url (4.1.7 and 4.1.8). -/
def Signed.wrong? (own : Signed) : Option Fault :=
  if !own.header.hasOneOfEach then some ⟨"RFC 7515, 4", "a parameter is there twice"⟩
  else if (own.header.text? "alg").isNone then some ⟨"RFC 7515, 4.1.1", "the header has no \"alg\""⟩
  else if own.header.hasWrongType then some ⟨"RFC 7515, 5.2", "a parameter has another type than its definition says"⟩
  else if ([("x5t", 20), ("x5t#S256", 32)] : List (String × Nat)).any fun (name, size) => (own.header.text? name).any fun written => !(octetsOf written).any (·.size = size) then
    some ⟨"RFC 7515, 4.1.7", "the digest of a certificate is none"⟩
  else if own.unprotected.any (·.1 == "crit") then some ⟨"RFC 7515, 4.1.11", "\"crit\" is not protected"⟩
  else none

/-- "In the JWS Compact Serialization, a JWS is represented as the concatenation: BASE64URL(UTF8(JWS Protected Header)) || '.' || BASE64URL(JWS Payload) || '.' || BASE64URL(JWS Signature)" (RFC 7515, 7.1), "resulting in
exactly two delimiting period characters being used" (5.2, step 1). -/
def Jws.readCompact (own : String) : Result Jws := do
  let [header, written, signature] := own.splitOn "." | throw ⟨"RFC 7515, 5.2", "there are not two periods"⟩
  let protectedHeader ← headerOf header
  let some payload := octetsOf written | throw ⟨"RFC 7515, 5.2", "the payload is no base64url"⟩
  let some signature := octetsOf signature | throw ⟨"RFC 7515, 5.2", "the signature is no base64url"⟩
  let one : Signed := { encodedHeader := header, protectedHeader, signature }
  if let some why := one.wrong? then throw why
  return { encodedPayload := written, payload, signatures := [one] }

/-- One signature of the JSON serialization: "At least one of the "protected" and "header" members MUST be present for each signature/MAC computation" (RFC 7515, 7.2.1), and "signature" has to be there. Without a
protected header "protected" "MUST be absent", so that an empty one is none. -/
def signedOf (own : Json) : Result Signed := do
  let written ← stringAt own "protected" "RFC 7515, 7.2.1"
  let protectedHeader ← match written with
    | none => pure []
    | some written => headerOf written
  let unprotected ← match own.get? "header" with
    | none => pure []
    | some (.object all) => pure all
    | some _ => throw ⟨"RFC 7515, 7.2.1", "\"header\" is no object"⟩
  if written.isNone && (own.get? "header").isNone then throw ⟨"RFC 7515, 7.2.1", "a signature has no header"⟩
  -- An empty header is none, and "otherwise, it MUST be absent" is said of both.
  if written.isSome && protectedHeader.isEmpty || (own.get? "header").isSome && unprotected.isEmpty then throw ⟨"RFC 7515, 7.2.1", "a header is there and empty"⟩
  let some signature := (own.text? "signature").bind (octetsOf ·) | throw ⟨"RFC 7515, 7.2.1", "there is no signature in base64url"⟩
  let one : Signed := { encodedHeader := written.getD "", protectedHeader, unprotected, signature }
  if let some why := one.wrong? then throw why
  return one

/-- "The JWS JSON Serialization represents digitally signed or MACed content as a JSON object" (RFC 7515, 7.2): the general syntax with an array "signatures", or the flattened one, where "The "signatures" member MUST NOT be present"
(7.2.2). "Additional members can be present in both the JSON objects defined above; if not understood by implementations encountering them, they MUST be ignored." -/
def Jws.readJson (own : String) : Result Jws := do
  let some own := Json.read own | throw ⟨"RFC 7515, 7.2", "this is no JSON"⟩
  if (membersOf own).isNone then throw ⟨"RFC 7515, 7.2", "this is no object"⟩
  if !own.hasOneOfEach then throw ⟨"RFC 7515, 10.12", "a member is there twice"⟩
  let some written := own.text? "payload" | throw ⟨"RFC 7515, 7.2.1", "there is no payload"⟩
  let some payload := octetsOf written | throw ⟨"RFC 7515, 7.2.1", "the payload is no base64url"⟩
  let signatures ← match own.get? "signatures" with
    | none => do pure [← signedOf own]
    | some (.array []) => throw ⟨"RFC 7515, 7.2.1", "there is no signature"⟩
    | some (.array all) =>
      if ["protected", "header", "signature"].any fun name => (own.get? name).isSome then throw ⟨"RFC 7515, 7.2.2", "the two syntaxes are mixed"⟩
      all.mapM fun one => if one.hasOneOfEach then signedOf one else throw ⟨"RFC 7515, 10.12", "a member is there twice"⟩
    | some _ => throw ⟨"RFC 7515, 7.2.1", "\"signatures\" is no array"⟩
  return { encodedPayload := written, payload, signatures }

/-- "The input to the digital signature or MAC computation. Its value is ASCII(BASE64URL(UTF8(JWS Protected Header)) || '.' || BASE64URL(JWS Payload))" (RFC 7515, 2). -/
def signingInput (encodedHeader encodedPayload : String) : ByteArray := (encodedHeader ++ "." ++ encodedPayload).toUTF8

/-! ## Checking a signature -/

/-- The parameters that RFC 7515, 4.1 defines, which nobody may list as critical. -/
def ownParameters : List String := ["alg", "jku", "jwk", "kid", "x5u", "x5c", "x5t", "x5t#S256", "typ", "cty", "crit"]

/-- What whoever checks a signature goes by. -/
structure SignatureChecks where
  /-- "it is an application decision which algorithms may be used in a given context. Even if a JWS can be successfully validated, unless the algorithm(s) used in the JWS are acceptable to the application, it SHOULD consider the JWS to
  be invalid" (RFC 7515, 5.2). -/
  accepts : String → Bool := fun _ => true
  /-- "Implementations MUST NOT accept Unsecured JWSs by default" (RFC 7518, 3.6). -/
  takesUnsecured : Bool := false
  /-- The parameters that the application itself understands and that "crit" may name. -/
  understands : String → Bool := fun _ => false

/-- What is wrong with "crit": "If any of the listed extension Header Parameters are not understood and supported by the recipient, then the JWS is invalid. Producers MUST NOT include Header Parameter names defined by this
specification or [JWA] for use with JWS, duplicate names, or names that do not occur as Header Parameter names within the JOSE Header in the "crit" list. Producers MUST NOT use the empty list", and recipients "MAY consider the JWS to be
invalid" for those (RFC 7515, 4.1.11), which this one does. -/
def wrongCritical? (own : Signed) (understands : String → Bool) : Option Fault := match own.header.get? "crit" with
  | none => none
  | some (.array all) => match all.mapM Json.text with
    | none | some [] => some ⟨"RFC 7515, 4.1.11", "\"crit\" is no list of names"⟩
    | some names =>
      if names.any (ownParameters.contains ·) || names.eraseDups.length != names.length || names.any fun name => (own.header.get? name).isNone then some ⟨"RFC 7515, 4.1.11", "\"crit\" has names that it can't have"⟩
      else (names.find? (!understands ·)).map fun name => ⟨"RFC 7515, 4.1.11", s!"the critical parameter {name} is not understood"⟩
  | some _ => some ⟨"RFC 7515, 4.1.11", "\"crit\" is no list of names"⟩

/-- Whether a signature is right by a key, with why it is not (RFC 7515, 5.2, steps 5 and 8): the algorithm is the one "accurately represented by the value of the "alg" (algorithm) Header Parameter", which has to be one that is
known, accepted, for this key by RFC 7518, 3.1, and that the key itself allows with its own "alg", "use" and "key_ops" (RFC 7517, 4.2 to 4.4). "Recipients MUST verify that the JWS Signature value is the empty octet sequence" for
"none", which has no key (RFC 7518, 3.6). -/
def Signed.check (own : Signed) (encodedPayload : String) (key : Option WebKey) (rule : SignatureChecks := {}) : Result Unit := do
  let some name := own.header.text? "alg" | throw ⟨"RFC 7515, 4.1.1", "the header has no \"alg\""⟩
  let some algorithm := ofName name | throw ⟨"RFC 7515, 4.1.1", s!"no algorithm is called {name}"⟩
  if !rule.accepts name then throw ⟨"RFC 7515, 5.2", s!"{name} is not accepted here"⟩
  if let some why := wrongCritical? own rule.understands then throw why
  match algorithm, key with
  | .none, _ =>
    if !rule.takesUnsecured then throw ⟨"RFC 7518, 3.6", "nothing secures this"⟩
    if own.signature.size != 0 then throw ⟨"RFC 7518, 3.6", "\"none\" has a signature"⟩
  | _, none => throw ⟨"RFC 7515, 6", "there is no key"⟩
  | _, some key =>
    if !key.canVerify name then throw ⟨"RFC 7517, 4.3", "the key is for another algorithm, or not for checking signatures"⟩
    if !algorithm.verifies key.material.verificationKey (signingInput own.encodedHeader encodedPayload) own.signature then throw ⟨"RFC 7515, 5.2", "the signature is another one"⟩

/-- Whether a key goes by a header: "When used with a JWK, the "kid" value is used to match a JWK "kid" parameter value" (RFC 7515, 4.1.4), and "x5t" and "x5t#S256" are digests of the certificate of the key (4.1.7 and 4.1.8). A
parameter that the key says nothing about excludes nobody. -/
def isFor (own : Signed) (key : WebKey) : Bool :=
  let digest (name : String) (given : Option ByteArray) (hash : Hash) : Bool := match (own.header.text? name).bind (octetsOf ·) with
    | none => true
    | some wanted => match given.orElse fun _ => key.certificates.head?.map (hash.digest ·.encoded) with
      | some one => one = wanted
      | none => true
  (match own.header.text? "kid", key.id with | some a, some b => a == b | _, _ => true) && digest "x5t" key.thumbprint .sha1 && digest "x5t#S256" key.thumbprint256 .sha256

/-- Whether a signature is right by one of some keys: "Attempt signature or MAC validation for a JWS […] with some or all of the collected and possibly filtered and/or ordered keys" (RFC 7515, D), those that go by the header.
"Validation of the signature or MAC fails when the algorithm used requires a key […] and the key used cannot be determined" (RFC 7515, 6). -/
def Signed.checkWith (own : Signed) (encodedPayload : String) (keys : List WebKey) (rule : SignatureChecks := {}) : Result Unit :=
  let tried := (keys.filter (isFor own)).map fun key => own.check encodedPayload (some key) rule
  if tried.any fun | .ok _ => true | .error _ => false then .ok () else tried.head?.getD (own.check encodedPayload none rule)

/-- What each signature of a JWS is by some keys: "return a result to the application indicating which of the validations succeeded and failed" (RFC 7515, 5.2, step 10). A JWS of which none is right is invalid, by the first one's reason:
"at least one JWS Signature value MUST successfully validate, or the JWS MUST be considered invalid" (RFC 7515, 5.2). Who needs more than one of them asks the results. -/
def Jws.check (own : Jws) (keys : List WebKey) (rule : SignatureChecks := {}) : Result (List (Result Unit)) :=
  let results := own.signatures.map (·.checkWith own.encodedPayload keys rule)
  if results.any fun | .ok _ => true | .error _ => false then .ok results
  else .error ((results.findSome? fun | .error why => some why | .ok _ => none).getD ⟨"RFC 7515, 5.2", "there is no signature"⟩)

/-! ## What a header says of its key -/

/-- The key and the certificates that a header brings itself, and where others are, which somebody else has to get: "jku", "jwk", "x5u" and "x5c" (RFC 7515, 4.1.2 to 4.1.6). None of them is trusted for being there: "These Header
Parameters MUST be integrity protected if the information that they convey is to be utilized in a trust decision" (6), and a chain of certificates has to be validated "according to RFC 5280" (4.1.6; `Crypto.Pkix.findPath`). -/
structure KeySource where
  keysAt : Option String := none
  key : Option WebKey := none
  certificatesAt : Option String := none
  certificates : List Pkix.Certificate := []
  isProtected : Bool := true

def Signed.keySource (own : Signed) : Result KeySource := do
  let key ← match own.header.get? "jwk" with
    | none => pure none
    | some value => do
      let key ← WebKey.of value
      -- "The "jwk" (JSON Web Key) Header Parameter is the public key that corresponds to the key used to digitally sign the JWS" (4.1.3).
      match key.material with
      | .publicKey _ => pure (some key)
      | _ => throw ⟨"RFC 7515, 4.1.3", "the key in the header is no public key"⟩
  return { keysAt := ← uriAt own.header "jku" "RFC 7515, 4.1.2", key, certificatesAt := ← uriAt own.header "x5u" "RFC 7515, 4.1.5", certificates := ← certificatesOf own.header
           isProtected := !own.unprotected.any fun (name, _) => ["jku", "jwk", "x5u", "x5c", "kid", "x5t", "x5t#S256"].contains name }

/-- The key of the certificates that a header brings, which are a path from one of some anchors: "The recipient MUST validate the certificate chain according to RFC 5280 [RFC5280] and consider the certificate or certificate chain to be invalid if any
validation failure occurs" (RFC 7515, 4.1.6). `inputs`, `rule` and `anchors` are those of `Crypto.Pkix.findPath`. -/
def KeySource.validated (own : KeySource) (inputs : Anchored → PathInputs) (rule : PathRule) (anchors : List Anchored) : Result PublicKey := match own.certificates with
  | [] => .error ⟨"RFC 7515, 4.1.6", "the header has no certificate"⟩
  | first :: others => do
    let _ ← findPath inputs rule anchors others first
    (publicKeyOf first.key).getD (.error ⟨"spec 063 FR18", "unsupported: the algorithm of the key"⟩)

/-- A media type with its type, its subtype and the names of its parameters in small letters: "all media type values, subtype values, and parameter names are case insensitive. However, parameter values are case sensitive unless otherwise specified" (RFC 7515, 4.1.9).
`inValue` is behind an equals sign, and `inQuotes` between quotation marks there, where a semicolon ends nothing. -/
def lowered : (inValue inQuotes : Bool) → List Char → List Char
  | _, _, [] => []
  | false, _, c :: more => c.toLower :: lowered (c = '=') false more
  | true, true, '\\' :: c :: more => '\\' :: c :: lowered true true more
  | true, inQuotes, '"' :: more => '"' :: lowered true (!inQuotes) more
  | true, false, ';' :: more => ';' :: lowered false false more
  | true, inQuotes, c :: more => c :: lowered true inQuotes more

/-- The media type that "typ" or "cty" says: "A recipient using the media type value MUST treat it as if "application/" were prepended to any "typ" value not containing a '/'" (RFC 7515, 4.1.9, and for "cty" 4.1.10). -/
def mediaTypeOf (own : Json) (name : String) : Option String := (own.text? name).map fun value =>
  String.ofList (lowered false false (if value.toList.contains '/' then value.toList else "application/".toList ++ value.toList))

/-! ## Making one -/

/-- A signature over a payload with the text of a protected header, or without one where that is empty, as somebody has written it (RFC 7515, 5.1): "whitespace is explicitly allowed in the representation and no canonicalization need be performed before
encoding" (RFC 7519, 7.1, step 3). The header names the algorithm, `random` is what the algorithm draws, and the key has to allow it: none is needed for "none" alone. The unprotected header has nothing that the protected one has, and "crit" is as
a producer may write it. -/
def signWritten (payload : ByteArray) (written : String) (unprotected : List (String × Json)) (key : Option WebKey) (random : ByteArray := .empty) : Option Signed := do
  let protectedHeader ← if written.isEmpty then some [] else (Json.read written).bind membersOf
  -- "If the JWS Protected Header is not present […], let this value be the empty string" (RFC 7515, 5.1, step 4).
  let encodedHeader := base64urlOf written.toUTF8
  let own : Signed := { encodedHeader, protectedHeader, unprotected, signature := .empty }
  guard (own.wrong?.isNone && (wrongCritical? own fun _ => true).isNone)
  let name ← own.header.text? "alg"
  let signature ← match ← ofName name with
    | .none => some .empty
    | algorithm => do
      let key ← key
      guard (key.canSign name)
      algorithm.sign (← key.material.signingKey?) (signingInput encodedHeader (base64urlOf payload)) random
  return { own with signature }

/-- What one signature is made with. -/
structure Signing where
  /-- The text of the protected header, empty for none. -/
  written : String := ""
  unprotected : List (String × Json) := []
  key : Option WebKey := none
  random : ByteArray := .empty

/-- A JWS over a payload with one signature or several: "If the JWS JSON Serialization is being used, repeat this process (steps 3-6) for each digital signature or MAC operation being performed" (RFC 7515, 5.1, step 7). -/
def Jws.of (payload : ByteArray) (all : List Signing) : Option Jws := do
  let signatures ← all.mapM fun one => signWritten payload one.written one.unprotected one.key one.random
  return { encodedPayload := base64urlOf payload, payload, signatures }

/-- The compact serialization, which has one signature and no unprotected header (RFC 7515, 7.1). -/
def Jws.writeCompact (own : Jws) : Option String := match own.signatures with
  | [one] => if one.unprotected.isEmpty then some (one.encodedHeader ++ "." ++ own.encodedPayload ++ "." ++ base64urlOf one.signature) else none
  | _ => none

/-- The JSON serialization, flattened or not (RFC 7515, 7.2.1 and 7.2.2): "The "protected" member MUST be present […] when the JWS Protected Header value is non-empty; otherwise, it MUST be absent", and so for "header". -/
def Jws.writeJson (own : Jws) (isFlat : Bool := false) : Option Json :=
  let members (one : Signed) : List (String × Json) := (if one.encodedHeader.isEmpty then [] else [("protected", .string one.encodedHeader)]) ++
    (if one.unprotected.isEmpty then [] else [("header", .object one.unprotected)]) ++ [("signature", .string (base64urlOf one.signature))]
  match isFlat, own.signatures with
  | true, [one] => some (.object (("payload", .string own.encodedPayload) :: members one))
  | true, _ | false, [] => none
  | false, all => some (.object [("payload", .string own.encodedPayload), ("signatures", .array (all.map fun one => .object (members one)))])

end Crypto.Jose
