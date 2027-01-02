import Crypto.Pkix.Certificate

/-!
# Certificates where their issuer keeps them

What stands at a place that `id-ad-caIssuers` or `id-ad-caRepository` names (RFC 5280, 4.2.2.1, 4.2.2.2 and 5.2.7): one certificate, or a message of CMS that has nothing but certificates. Getting it from there is for whoever asks.
-/

namespace Crypto.Pkix

open Crypto.Asn1 Crypto.Ber

/-- The module of CMS (RFC 5652, 12.1) with those that it imports from, by their names: that of RFC 3281, B names an older edition of PKIX's modules. -/
def messages : Thunk Spec := .mk fun _ => specByNames ["CryptographicMessageSyntax2004", "AttributeCertificateVersion1", "PKIXAttributeCertificate", "PKIX1Explicit88", "PKIX1Implicit88"]

/-- `id-signedData` (RFC 5652, 5.1). -/
def idSignedData : List Nat := [1, 2, 840, 113549, 1, 7, 2]

/-- The certificates in a message of signed data, which can be there without anybody's signature. The message can be of BER, and each certificate is the octets of its DER, over which its signature is. Attribute certificates and those of other
formats are left out. -/
def certificatesOfMessage (own : ByteArray) : Result (List Certificate) := do
  let info ← read? messages.get .basic (← messages.get.type? "CryptographicMessageSyntax2004" "ContentInfo") own
  if (← arcs (← part info "contentType")) != idSignedData then throw ⟨"RFC 5652, 5.1", "the message has no signed data"⟩
  let signed ← read? messages.get .basic (← messages.get.type? "CryptographicMessageSyntax2004" "SignedData") (← encoded (← part info "content"))
  let type ← messages.get.type? "PKIX1Explicit88" "Certificate"
  let all ← optional signed "certificates" (each fun | .choice "certificate" one => some <$> write messages.get .distinguished type one | _ => return none)
  ((all.getD []).filterMap id).mapM fun one => Certificate.read one

/-- The certificates in some octets: "Conforming applications that support HTTP or FTP for accessing certificates MUST be able to accept individual DER encoded certificates and SHOULD be able to accept "certs-only" CMS messages" (RFC 5280,
4.2.2.1, 4.2.2.2 and 5.2.7). The octets themselves say which of the two they are, for the type of a file or of an answer is only "a hint to the content". -/
def certificatesIn (own : ByteArray) : Result (List Certificate) :=
  match Certificate.read own with
  | .ok one => .ok [one]
  | .error why => (certificatesOfMessage own).mapError fun _ => why

end Crypto.Pkix
