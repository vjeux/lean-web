/-!
# What RFC 9919 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc9919

/-- (RFC 9919, 3.1.1) -/
def section_3_1_1.part1 : String := "   OCSPRequest     ::=     SEQUENCE {
      tbsRequest                  TBSRequest,
      optionalSignature   [0]     EXPLICIT Signature OPTIONAL }"

/-- (RFC 9919, 3.1.1) -/
def section_3_1_1.part2 : String := "   TBSRequest      ::=     SEQUENCE {
      version             [0]     EXPLICIT Version DEFAULT v1,
      requestorName       [1]     EXPLICIT GeneralName OPTIONAL,
      requestList                 SEQUENCE OF Request,
      requestExtensions   [2]     EXPLICIT Extensions OPTIONAL }"

/-- (RFC 9919, 3.1.1) -/
def section_3_1_1.part3 : String := "   Request         ::=     SEQUENCE {
      reqCert                     CertID,
      singleRequestExtensions     [0] EXPLICIT Extensions OPTIONAL }"

/-- (RFC 9919, 3.1.1) -/
def section_3_1_1.part4 : String := "   CertID          ::=     SEQUENCE {
      hashAlgorithm       AlgorithmIdentifier,
      issuerNameHash      OCTET STRING, -- Hash of issuer's DN
      issuerKeyHash       OCTET STRING, -- Hash of issuer's public key
      serialNumber        CertificateSerialNumber }"

/-- All of it. -/
def section_3_1_1 : String := "\n\n".intercalate ([section_3_1_1.part1, section_3_1_1.part2, section_3_1_1.part3, section_3_1_1.part4])

/-- (RFC 9919, 3.2.1) -/
def section_3_2_1.part1 : String := "   OCSPResponse ::= SEQUENCE {
      responseStatus         OCSPResponseStatus,
      responseBytes          [0] EXPLICIT ResponseBytes OPTIONAL }"

/-- (RFC 9919, 3.2.1) -/
def section_3_2_1.part2 : String := "   ResponseBytes ::=       SEQUENCE {
      responseType   OBJECT IDENTIFIER,
      response       OCTET STRING }"

/-- All of it. -/
def section_3_2_1 : String := "\n\n".intercalate ([section_3_2_1.part1, section_3_2_1.part2])

/-- (RFC 9919, 3.2.1) -/
def section_3_2_1'1.part1 : String := "   BasicOCSPResponse       ::= SEQUENCE {
      tbsResponseData      ResponseData,
      signatureAlgorithm   AlgorithmIdentifier,
      signature            BIT STRING,
      certs            [0] EXPLICIT SEQUENCE OF Certificate OPTIONAL }"

/-- (RFC 9919, 3.2.1) -/
def section_3_2_1'1.part2 : String := "   ResponseData ::= SEQUENCE {
      version              [0] EXPLICIT Version DEFAULT v1,
      responderID              ResponderID,
      producedAt               GeneralizedTime,
      responses                SEQUENCE OF SingleResponse,
      responseExtensions   [1] EXPLICIT Extensions OPTIONAL }"

/-- (RFC 9919, 3.2.1) -/
def section_3_2_1'1.part3 : String := "   SingleResponse ::= SEQUENCE {
      certID                       CertID,
      certStatus                   CertStatus,
      thisUpdate                   GeneralizedTime,
      nextUpdate         [0]       EXPLICIT GeneralizedTime OPTIONAL,
      singleExtensions   [1]       EXPLICIT Extensions OPTIONAL }"

/-- All of it. -/
def section_3_2_1'1 : String := "\n\n".intercalate ([section_3_2_1'1.part1, section_3_2_1'1.part2, section_3_2_1'1.part3])

end Crypto.Pieces.Rfc9919
