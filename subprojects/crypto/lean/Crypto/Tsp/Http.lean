import Crypto.Ocsp.Http
import Crypto.Tsp.Message

/-!
# Time stamps over HTTP

What somebody sends to an authority and takes from it: "a means for conveying ASN.1-encoded messages for the protocol exchanges described in Section 2 and Appendix D via the HyperText Transfer Protocol" (RFC 3161, 3.4). Nothing here opens a connection.
-/

namespace Crypto.Tsp

open Crypto.Asn1 Crypto.Ber Crypto.Pkix

/-- The types of the two messages: "Content-Type: application/timestamp-query" and "Content-Type: application/timestamp-reply" (RFC 3161, 3.4). [RFC 3161: 3.4/3] -/
def queryType : String := "application/timestamp-query"
@[inherit_doc queryType] def replyType : String := "application/timestamp-reply" -- [RFC 3161: 3.4/5]

/-- A request for a stamp: "the ASN.1 DER-encoded Time-Stamp Request message" as the body (RFC 3161, 3.4), which only a POST has. -/
def post (url : String) (request : Request) : Result Ocsp.HttpRequest := do
  return { isPost := true, address := url, fields := [("Content-Type", queryType)], body := ← request.write }

/-- What an authority answers: "the server MUST respond with either a valid response" of the type that erratum 1879 has for it "or with an HTTP error" (RFC 3161, 3.4). Parameters behind the type say nothing, and its letters are in either case (RFC 9110, 8.3.1). -/
def reply (status : Nat) (contentType : Option String) (body : ByteArray) : Result Response := do
  if status / 100 ≠ 2 then throw ⟨"RFC 3161, 3.4", s!"the server answers with the error {status}"⟩
  let type := ((contentType.getD "").splitOn ";").head?.getD ""
  if lower type.trimAscii.toString ≠ replyType then throw ⟨"RFC 3161, 3.4", "the answer is of another type"⟩
  -- [RFC 3161: 3.4/6]
  Response.read body

/-- Where a certificate says that its authority answers: "the OID id-ad-timestamping", and "[t]he value of the accessLocation field defines the transport (e.g., HTTP) used to access the TSA" (RFC 3161, D). [RFC 3161: D/5, 6, 9] -/
def authoritiesOf (own : Pkix.Certificate) : List GeneralName := (((own.pick fun | .subjectInfoAccess all => some all | _ => none).getD []).filter (·.method = accessMethod 3)).map (·.location)

end Crypto.Tsp
