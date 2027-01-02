import Crypto.Cms.Message
import Crypto.Pkix.Evidence

/-!
# What a message of CMS brings to judge certificates by

"The intent is to provide information sufficient to determine whether the certificates and attribute certificates carried elsewhere in the CMS-protected content have been revoked" (RFC 5940, 1): lists, and in their place beside these responses of OCSP, or a request and a response of SCVP.
-/

namespace Crypto.Cms

open Crypto.Asn1 Crypto.Ber
open Crypto.Pkix hiding Attribute Content attributeOf

/-- `id-ri` with a number, "under which the revocation information formats are defined", where "[n]umbers 1 and 3 were assigned to CRL and Delta CRL", which a message has without such a number (RFC 5940, 2). [RFC 5940: 2/6 to 10; 3/2; 4/11] -/
def idRi (n : Nat) : List Nat := [1, 3, 6, 1, 5, 5, 7, 16, n]
@[inherit_doc idRi] def idRiOcspResponse : List Nat := idRi 2
@[inherit_doc idRi] def idRiScvp : List Nat := idRi 4

/-- The module of RFC 5940, A.1 with those that it imports from: "Appendix A.1 takes precedence in case of conflict" (RFC 5940, A), and both modules there are read and say the same. [RFC 5940: 4/13; A/1, 3; A.1/1 to 13] -/
def scvpModules : Thunk Spec := .mk fun _ => specByNames ["CMS-Other-RIs-2009-88", "CryptographicMessageSyntax2004", "AttributeCertificateVersion1", "PKIXAttributeCertificate", "PKIX1Explicit88", "PKIX1Implicit88"]

/-- The types of SCVP, from the module of RFC 5912, 11 with those that it imports from. -/
def scvpTypes : Thunk Spec := .mk fun _ =>
  specOf ["SCVP-2009", "PKIX-CommonTypes-2009", "AlgorithmInformation-2009", "PKIX1Explicit-2009", "PKIX1Implicit-2009", "PKIX-X400Address-2009", "PKIXAttributeCertificate-2009", "OCSP-2009", "CryptographicMessageSyntax-2009", "PKIXAlgs-2009", "PKIX1-PSS-OAEP-Algorithms-2009", "AttributeCertificateVersion1-2009"]

/-- A response of OCSP in a message, or another one that is its basic response by itself (see EN 319 122-1, 5.4.2.1): "otherRevInfo MUST carry the OCSP response using the OCSPResponse type", and "[t]he responseStatus field MUST be successful and the responseBytes field MUST be present" (RFC 5940, 3). [RFC 5940: 3/3, 4; EN 319 122-1: 4.8.2/4; 5.4.2.1/1] -/
def ocspInMessage (format : List Nat) (own : ByteArray) : Result Ocsp.BasicResponse := do
  if format = Ocsp.idBasic then return ← Ocsp.BasicResponse.read own .basic
  match ← Ocsp.Response.read own .basic with
  | .basic own => return own
  | .error _ => throw ⟨"RFC 5940, 3", "the response in the message isn't successful"⟩
  | .other type _ => lacks "response" type

/-- SCVPReqRes: "request contains the SCVP request", and "response contains the SCVP response" (RFC 5940, 4), each a message of its own. [RFC 5940: 4/14, 15, 18] -/
structure ScvpExchange where
  request : Option ByteArray
  response : SignedData

/-- `id-ct-scvp-certValRequest` and `id-ct-scvp-certValResponse` (RFC 5912, 11). -/
def idScvpRequest : List Nat := [1, 2, 840, 113549, 1, 9, 16, 1, 10]
@[inherit_doc idScvpRequest] def idScvpResponse : List Nat := [1, 2, 840, 113549, 1, 9, 16, 1, 11]

/-- Whether a message has a request of SCVP: "the unprotected request, authenticated request, or the signed request" (RFC 5940, 4). [RFC 5940: 4/15, 16] -/
def checkScvpRequest (own : ByteArray) : Result Unit := do
  let content : Option ByteArray := match ← Message.read own with
    | .other type content => if type = idScvpRequest then some content else none
    | .signed own => if own.content.type = idScvpRequest then own.content.content else none
    | .authenticated own => if own.content.type = idScvpRequest then own.content.content else none
    | _ => none
  let some content := content | throw ⟨"RFC 5940, 4", "the message has no request of SCVP"⟩
  let _ ← read? scvpTypes.get .basic (← scvpTypes.get.type? "SCVP-2009" "CVRequest") content

/-- A request and a response of SCVP from a message (RFC 5940, 4): "SCVP responses sent to a third party MUST be signed by the SCVP server so that the third party can validate them", so that the response "MUST contain the signed response" and others "MUST NOT be included"; "the responseStatus MUST be okay"; and the request stands beside it "if the response does not
include the requestRef fullRequest field", for "the SCVP request MUST always be included with the response". What a server says of a certificate is another protocol's, which isn't here. [RFC 5940: 4/5, 7, 8, 12, 17, 19 to 21] -/
def ScvpExchange.read (own : ByteArray) : Result ScvpExchange := do
  let value ← read? scvpModules.get .basic (← scvpModules.get.type? "CMS-Other-RIs-2009-88" "SCVPReqRes") own
  let info (one : Val) : Result ByteArray := writeType "ContentInfo" one
  let request ← optional value "request" info
  request.forM checkScvpRequest
  let .signed response ← Message.read (← info (← part value "response")) | throw ⟨"RFC 5940, 4", "the response of SCVP isn't signed"⟩
  if response.content.type ≠ idScvpResponse || response.signers.isEmpty then throw ⟨"RFC 5940, 4", "the message has no signed response of SCVP"⟩
  let some content := response.content.content | throw ⟨"RFC 5940, 4", "the response of SCVP isn't there"⟩
  let inside ← read? scvpTypes.get .basic (← scvpTypes.get.type? "SCVP-2009" "CVResponse") content
  let .enumerated "okay" ← part (← part inside "responseStatus") "statusCode" | throw ⟨"RFC 5940, 4", "the response of SCVP isn't okay"⟩
  let hasRequest := match inside.component? "requestRef" with | some (.choice "fullRequest" _) => true | _ => false
  if request.isNone && !hasRequest then throw ⟨"RFC 5940, 4", "the request of SCVP is nowhere"⟩
  return { request, response }

/-- What a message can have besides lists (RFC 5652, 10.2.1): a response of OCSP, an exchange of SCVP, or another format by its identifier, for "any other revocation information format can be supported" (RFC 5940, 1). -/
inductive OtherInformation where
  | response (own : Ocsp.BasicResponse)
  | exchange (own : ScvpExchange)
  | other (format : List Nat)

/-- OtherRevocationInfoFormat: what `otherRevInfo` is, `otherRevInfoFormat` says (RFC 5940, 2 to 4). [RFC 5940: 1/4, 5; 2/2 to 4; 3/1; 4/10; EN 319 122-1: 5.4.2.2/1, 2] -/
def OtherInformation.read (own : ByteArray) : Result OtherInformation := do
  let value ← readType "OtherRevocationInfoFormat" own
  let format ← arcs (← part value "otherRevInfoFormat")
  let inside ← encoded (← part value "otherRevInfo")
  if format = idRiOcspResponse || format = Ocsp.idBasic then return .response (← ocspInMessage format inside)
  else if format = idRiScvp then return .exchange (← ScvpExchange.read inside)
  else return .other format

/-- All of it, where each is as its text has it. -/
def Material.otherInformation (own : Material) : Result (List OtherInformation) := ((own.lists.getD []).filter (!·.1)).mapM fun (_, one) => OtherInformation.read one

/-- A response of OCSP for a message: "the otherRevInfoFormat is set to id-ri-ocsp-response" (RFC 5940, 3). "The other CHOICE MUST be used to convey OCSP responses" (RFC 5940, 2). [RFC 5940: 2/5; 3/1, 3, 4; EN 319 122-1: 5.4.2.1/2; 5.4.2.2/3] -/
def ocspForMessage (own : Ocsp.Response) : Result (Bool × ByteArray) := do
  let .basic _ := own | throw ⟨"RFC 5940, 3", "the response isn't successful"⟩
  return (false, ← writeType "OtherRevocationInfoFormat" (.components [("otherRevInfoFormat", .arcs idRiOcspResponse), ("otherRevInfo", .encoded (← own.write))]))

end Crypto.Cms

namespace Crypto.Pkix

open Crypto.Asn1

/-- What somebody judges by, with all that a message brings in front: "There may be more revocation status information than necessary or there may be less revocation status information than necessary" (RFC 5940, 1), and so of certificates (RFC 5652, 5.1). What can't be read of it says nothing, and the rest counts. [RFC 5940: 1/1 to 3] -/
def Evidence.withMaterial (own : Evidence) (material : Cms.Material) : Evidence :=
  let lists := material.lists.getD []
  { own with
    certificates := ((material.certificates.getD []).filterMap fun (kind, one) => if kind = .certificate then (Certificate.read one).toOption else none) ++ own.certificates
    attributeCertificates := ((material.certificates.getD []).filterMap fun (kind, one) => if kind = .attributeV1 || kind = .attributeV2 then some one else none) ++ own.attributeCertificates
    lists := (lists.filterMap fun (isList, one) => if isList then (RevocationList.read one).toOption else none) ++ own.lists
    responses := (lists.filterMap fun (isList, one) => if isList then none else match Cms.OtherInformation.read one with | .ok (.response own) => some own | _ => none) ++ own.responses }

end Crypto.Pkix
