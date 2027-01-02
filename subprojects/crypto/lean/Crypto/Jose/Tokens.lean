import Crypto.Jose.Signatures
import Crypto.Pkix.Profile

/-!
# JSON Web Tokens (RFC 7519)

Claims as an object of JSON, signed as a JWS in the compact serialization. A token that is encrypted is a JWE, which is out of scope (spec 063 DEC-3) and stops with that.
-/

namespace Crypto.Jose

open Crypto.Asn1 (Result Fault)
open Crypto.Encoding

/-- A NumericDate: "A JSON numeric value representing the number of seconds from 1970-01-01T00:00:00Z UTC until the specified UTC date/time, ignoring leap seconds" (RFC 7519, 2), whole or with a fraction: the digits and their power
of ten. -/
abbrev NumericDate := Int × Int

/-- The claims with a name of their own (RFC 7519, 4.1); the others stay in `all`: "all claims that are not understood by implementations MUST be ignored" (4). -/
structure Claims where
  issuer : Option String := none
  subject : Option String := none
  /-- "In the general case, the "aud" value is an array of case-sensitive strings […]. In the special case when the JWT has one audience, the "aud" value MAY be a single case-sensitive string" (4.1.3). -/
  audience : Option (List String) := none
  expires : Option NumericDate := none
  notBefore : Option NumericDate := none
  issuedAt : Option NumericDate := none
  id : Option String := none
  all : Json

/-- `StringOrURI`: "A JSON string value, with the additional requirement that while arbitrary string values MAY be used, any value containing a ":" character MUST be a URI" (RFC 7519, 2). A URI begins with its scheme (RFC 3986, 3), and
has only the characters that one can have. -/
def isStringOrUri (own : String) : Bool :=
  !own.toList.contains ':' || (Pkix.uriScheme? own).isSome && Pkix.hasUriCharacters own

/-- The claims of an object: "The Claim Names within a JWT Claims Set MUST be unique" (RFC 7519, 4), and each has the type that 4.1 says. -/
def claimsOf (own : Json) : Result Claims := do
  match own with
  | .object _ => pure ()
  | _ => throw ⟨"RFC 7519, 7.2", "the claims are no object"⟩
  if !own.hasOneOfEach then throw ⟨"RFC 7519, 4", "a claim is there twice"⟩
  let name (claim : String) (rule : String) : Result (Option String) := do
    let found ← stringAt own claim rule
    if found.any (!isStringOrUri ·) then throw ⟨rule, s!"\"{claim}\" has a colon and is no URI"⟩
    return found
  let date (claim : String) (rule : String) : Result (Option NumericDate) := match own.get? claim with
    | none => .ok none
    | some (.number mantissa exponent) => .ok (some (mantissa, exponent))
    | some _ => .error ⟨rule, s!"\"{claim}\" is no number"⟩
  let audience ← match own.get? "aud" with
    | none => pure none
    | some (.string one) => pure (some [one])
    | some (.array all) => match all.mapM Json.text with
      | some names => pure (some names)
      | none => throw ⟨"RFC 7519, 4.1.3", "an audience is no string"⟩
    | some _ => throw ⟨"RFC 7519, 4.1.3", "\"aud\" is neither a string nor an array"⟩
  if audience.any fun all => all.any (!isStringOrUri ·) then throw ⟨"RFC 7519, 4.1.3", "an audience has a colon and is no URI"⟩
  return { issuer := ← name "iss" "RFC 7519, 4.1.1", subject := ← name "sub" "RFC 7519, 4.1.2", audience, expires := ← date "exp" "RFC 7519, 4.1.4", notBefore := ← date "nbf" "RFC 7519, 4.1.5",
           issuedAt := ← date "iat" "RFC 7519, 4.1.6", id := ← stringAt own "jti" "RFC 7519, 4.1.7", all := own }

/-- What is wrong with claims at a time, in seconds from 1970, and for whom they are. "The processing of the "exp" claim requires that the current date/time MUST be before the expiration date/time listed", and of "nbf" that it "MUST be
after or equal to the not-before date/time" (RFC 7519, 4.1.4 and 4.1.5); "Implementers MAY provide for some small leeway, usually no more than a few minutes, to account for clock skew", which is `leeway`. "If the principal processing the
claim does not identify itself with a value in the "aud" claim when this claim is present, then the JWT MUST be rejected" (4.1.3): `audience` is who asks. -/
def Claims.wrong? (own : Claims) (now : Nat) (audience : Option String := none) (leeway : Nat := 0) : Option Fault :=
  if own.expires.any fun (m, e) => Json.compareNat m e (now - leeway) != .gt then some ⟨"RFC 7519, 4.1.4", "the token has expired"⟩
  else if own.notBefore.any fun (m, e) => Json.compareNat m e (now + leeway) == .gt then some ⟨"RFC 7519, 4.1.5", "the token is not valid yet"⟩
  else if own.audience.any fun all => !audience.any fun one => all.contains one then some ⟨"RFC 7519, 4.1.3", "the token is for somebody else"⟩
  else none

/-- A token with its signatures: more than one where "nested signing" was done, the outermost first. -/
structure Token where
  signed : List (Signed × Jws)
  claims : Claims

/-- A token by the steps of RFC 7519, 7.2, with every signature checked by some keys. "Determine whether the JWT is a JWS or a JWE": a compact JWE has five parts, and is not here. "If the JOSE Header contains a "cty" (content type) value
of "JWT", then the Message is a JWT that was the subject of nested signing or encryption operations", where the same steps are done again, at most `depth` times. -/
def Token.read (own : String) (keys : List WebKey) (rule : SignatureChecks := {}) (depth : Nat := 8) : Result Token := do
  if (own.splitOn ".").length = 5 then throw ⟨"RFC 7519, 7.2", "unsupported: the token is encrypted"⟩
  let jws ← Jws.readCompact own
  let some one := jws.signatures.head? | throw ⟨"RFC 7519, 7.2", "there is no signature"⟩
  one.checkWith jws.encodedPayload keys rule
  -- "In the case that nested signing or encryption is employed, this Header Parameter MUST be present; in this case, the value MUST be "JWT"" (5.2), and "media type names are not case sensitive".
  if mediaTypeOf one.header "cty" == some "application/jwt" then
    match depth, String.fromUTF8? jws.payload with
    | 0, _ => throw ⟨"RFC 7519, 7.2", "the token is nested deeper than this program goes"⟩
    | _, none => throw ⟨"RFC 7519, 7.2", "the token inside is no text"⟩
    | depth + 1, some inside => let inside ← Token.read inside keys rule depth; return { inside with signed := (one, jws) :: inside.signed }
  else
    let some claims := Json.readOctets jws.payload | throw ⟨"RFC 7519, 7.2", "the claims are no JSON in UTF-8"⟩
    return { signed := [(one, jws)], claims := ← claimsOf claims }

/-- A message as a JWS in the compact serialization, with a header that somebody has written. -/
def signMessage (payload : ByteArray) (header : String) (key : Option WebKey) (random : ByteArray) : Option String := do
  (← Jws.of payload [{ written := header, key, random }]).writeCompact

/-- A token of some claims, whose text and that of the header are as somebody has written them (RFC 7519, 7.1): "Let the Message be the octets of the UTF-8 representation of the JWT Claims Set", and "create a JWS using the Message as the JWS Payload". Claims
that are none make no token. -/
def Token.write (claims header : String) (key : Option WebKey) (random : ByteArray := .empty) : Option String := do
  guard ((Json.read claims).any fun own => (claimsOf own).toBool)
  signMessage claims.toUTF8 header key random

/-- A token around another one: "If a nested signing or encryption operation will be performed, let the Message be the JWS or JWE, and return to Step 3, using a "cty" (content type) value of "JWT" in the new JOSE Header created in that step" (RFC 7519, 7.1). -/
def Token.writeAround (inside : String) (header : List (String × Json)) (key : Option WebKey) (random : ByteArray := .empty) : Option String :=
  signMessage inside.toUTF8 (Json.object (header.filter (·.1 != "cty") ++ [("cty", .string "JWT")])).write key random

end Crypto.Jose
