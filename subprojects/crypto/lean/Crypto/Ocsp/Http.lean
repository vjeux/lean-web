import Crypto.Encoding.Base
import Crypto.Ocsp.Accept

/-!
# OCSP over HTTP

How a request and a response go over HTTP (RFC 6960, A; RFC 9919, 6 and 7.2): the method, the address and the fields. Sending them is for whoever has a network.
-/

namespace Crypto.Ocsp

open Crypto.Asn1 Crypto.Ber
open Crypto.Pkix hiding Content

/-- A request as HTTP has it: a GET without anything behind its fields, or a POST. -/
structure HttpRequest where
  isPost : Bool
  address : String
  fields : List (String × String) := []
  body : ByteArray := .empty
deriving DecidableEq

/-- "Clients MUST properly URL-encode the base64-encoded OCSPRequest according to [RFC3986]" (RFC 9919, 6): of the characters of base64, `+`, `/` and `=` aren't ones that an address has for itself. -/
def percentEncoded (own : String) : String := String.join (own.toList.map fun
  | '+' => "%2B"
  | '/' => "%2F"
  | '=' => "%3D"
  | other => other.toString)

/-- The address with a request in it: "GET {url}/{url-encoding of base-64 encoding of the DER encoding of the OCSPRequest}" (RFC 6960, A.1). One slash is between them, also where the address ends with one. -/
def addressOf (url : String) (request : ByteArray) : String :=
  (if url.endsWith "/" then url else url ++ "/") ++ percentEncoded (Encoding.base64.encode request)

/-- "When sending requests that are less than or equal to 255 bytes in total (after encoding), including the scheme and delimiters (http://), server name, and base64-encoded OCSPRequest structure, clients MUST use the GET method (to enable OCSP response caching). OCSP requests larger than 255 bytes SHOULD be submitted using the
POST method" (RFC 9919, 6), whose "Content-Type header has the value "application/ocsp-request", while the body of the message is the binary value of the DER encoding of the OCSPRequest" (RFC 6960, A.1). "OCSP clients MUST NOT include a no-cache HTTP header field in OCSP request messages, unless the client encounters an expired response, which may be a result of an intermediate proxy caching stale data. In this situation, clients SHOULD resend the request specifying that proxies should be bypassed" (RFC 9919, 7.2), which is `gotStale`. -/
def httpRequest (url : String) (request : ByteArray) (gotStale : Bool := false) : HttpRequest :=
  let address := addressOf url request
  let fields := if gotStale then [("Cache-Control", "no-cache")] else []
  if address.utf8ByteSize ≤ 255 then { isPost := false, address, fields } else { isPost := true, address := url, fields := ("Content-Type", "application/ocsp-request") :: fields, body := request }

/-- What is asked by a GET: what stands behind the address of the responder, decoded. An address that says it in another way is no request. -/
def requestIn (url address : String) : Option ByteArray := do
  let url := if url.endsWith "/" then url else url ++ "/"
  guard (address.startsWith url)
  Encoding.base64.decode (← plain (address.toList.drop url.length))
where
  plain : List Char → Option String
    | '%' :: '2' :: 'B' :: rest | '%' :: '2' :: 'b' :: rest => ("+" ++ ·) <$> plain rest
    | '%' :: '2' :: 'F' :: rest | '%' :: '2' :: 'f' :: rest => ("/" ++ ·) <$> plain rest
    | '%' :: '3' :: 'D' :: rest | '%' :: '3' :: 'd' :: rest => ("=" ++ ·) <$> plain rest
    | '%' :: _ => none
    | own :: rest => (own.toString ++ ·) <$> plain rest
    | [] => some ""

/-- "[S]uch responders are in the authority information access extension of a certificate": "Clients MUST support the AIA extension […] and MUST recognize the id-ad-ocsp access method" (RFC 9919, 4.1; RFC 6960, 3.1). -/
def respondersOf (own : Pkix.Certificate) : List String := ((own.authorityInfoAccess.getD []).filter (·.method = accessMethod 1)).filterMap fun one => match one.location with
  | .uri own => some own
  | _ => none

/-- A moment as HTTP writes it: `Sun, 06 Nov 1994 08:49:37 GMT` (RFC 9110, 5.6.7). January 1, 1970 was a Thursday. -/
def httpDate (own : Moment) : String :=
  let text := (timeValue.momentText own).toList
  let part (from_ count : Nat) : String := String.ofList ((text.drop from_).take count)
  let days := ["Thu", "Fri", "Sat", "Sun", "Mon", "Tue", "Wed"]
  let months := ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
  let month := ((part 4 2).toNat?.getD 1) - 1
  s!"{days[((own / 86400) % 7).toNat]!}, {part 6 2} {months[month]!} {part 0 4} {part 8 2}:{part 10 2}:{part 12 2} GMT"

/-- The fields of a response (RFC 6960, A.2), and for one that caches may keep those of RFC 9919, 6 and 7.2: when its status was known, until when it is fresh, "the ASCII HEX representation of the SHA-256 hash of the OCSPResponse structure" as its tag, and how long it may be used from now on, a time "later than thisUpdate
but earlier than nextUpdate". An error and a response without `nextUpdate` have none of them: "OCSP responders SHOULD include one or more of these HTTP header fields in non-authoritative OCSP responses", of those that forbid to keep them. -/
def httpFields (response : ByteArray) (now : Moment) : List (String × String) :=
  let common := [("Content-Type", "application/ocsp-response"), ("Content-Length", toString response.size), ("Date", httpDate now)]
  let times : Option (Moment × Moment) := match Response.read response with
    | .ok (.basic own) => do
      let first ← own.responses.head?
      let next ← (own.responses.mapM fun (one : SingleResponse) => one.nextUpdate).bind fun all => all.min?
      return (first.thisUpdate, next)
    | _ => none
  common ++ match times with
    | none => [("Cache-Control", "no-store")]
    | some (this, next) =>
      let tag := String.join ((Hash.sha256.digest response).toList.map fun one => String.ofList [Nat.digitChar (one.toNat / 16), Nat.digitChar (one.toNat % 16)])
      [("Last-Modified", httpDate this), ("ETag", s!"\"{tag}\""), ("Expires", httpDate next), ("Cache-Control", s!"max-age={(next - now).toNat},public,no-transform,must-revalidate")]

end Crypto.Ocsp
