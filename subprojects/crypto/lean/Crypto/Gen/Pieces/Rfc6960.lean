/-!
# What RFC 6960 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc6960

/-- (RFC 6960, 4.1.1) -/
def section_4_1_1.part1 : String := "   OCSPRequest     ::=     SEQUENCE {
       tbsRequest                  TBSRequest,
       optionalSignature   [0]     EXPLICIT Signature OPTIONAL }"

/-- (RFC 6960, 4.1.1) -/
def section_4_1_1.part2 : String := "   TBSRequest      ::=     SEQUENCE {
       version             [0]     EXPLICIT Version DEFAULT v1,
       requestorName       [1]     EXPLICIT GeneralName OPTIONAL,
       requestList                 SEQUENCE OF Request,
       requestExtensions   [2]     EXPLICIT Extensions OPTIONAL }"

/-- (RFC 6960, 4.1.1) -/
def section_4_1_1.part3 : String := "   Signature       ::=     SEQUENCE {
       signatureAlgorithm      AlgorithmIdentifier,
       signature               BIT STRING,
       certs               [0] EXPLICIT SEQUENCE OF Certificate
   OPTIONAL}"

/-- (RFC 6960, 4.1.1) -/
def section_4_1_1.part4 : String := "   Version         ::=             INTEGER  {  v1(0) }"

/-- (RFC 6960, 4.1.1) -/
def section_4_1_1.part5 : String := "   Request         ::=     SEQUENCE {
       reqCert                     CertID,
       singleRequestExtensions     [0] EXPLICIT Extensions OPTIONAL }"

/-- (RFC 6960, 4.1.1) -/
def section_4_1_1.part6 : String := "   CertID          ::=     SEQUENCE {
       hashAlgorithm       AlgorithmIdentifier,
       issuerNameHash      OCTET STRING, -- Hash of issuer's DN
       issuerKeyHash       OCTET STRING, -- Hash of issuer's public key
       serialNumber        CertificateSerialNumber }"

/-- All of it. -/
def section_4_1_1 : String := "\n\n".intercalate ([section_4_1_1.part1, section_4_1_1.part2, section_4_1_1.part3, section_4_1_1.part4, section_4_1_1.part5, section_4_1_1.part6])

/-- (RFC 6960, 4.2.1, erratum 6167) -/
def section_4_2_1.part1 : String := "   OCSPResponse ::= SEQUENCE {
      responseStatus         OCSPResponseStatus,
      responseBytes          [0] EXPLICIT ResponseBytes OPTIONAL }"

/-- (RFC 6960, 4.2.1, erratum 6167) -/
def section_4_2_1.part2 : String := "   OCSPResponseStatus ::= ENUMERATED {
       successful            (0),  -- Response has valid confirmations
       malformedRequest      (1),  -- Illegal confirmation request
       internalError         (2),  -- Internal error in issuer
       tryLater              (3),  -- Try again later
                                   -- (4) is not used
       sigRequired           (5),  -- Must sign the request
       unauthorized          (6)   -- Request unauthorized
   }"

/-- All of it. -/
def section_4_2_1 : String := "\n\n".intercalate ([section_4_2_1.part1, section_4_2_1.part2])

/-- (RFC 6960, 4.2.1, erratum 6167) -/
def section_4_2_1'1 : String := "   ResponseBytes ::=       SEQUENCE {
       responseType   OBJECT IDENTIFIER,
       response       OCTET STRING }"

/-- (RFC 6960, 4.2.1, erratum 6167) -/
def section_4_2_1'2 : String := "   id-pkix-ocsp           OBJECT IDENTIFIER ::= { id-ad-ocsp }
   id-pkix-ocsp-basic     OBJECT IDENTIFIER ::= { id-pkix-ocsp 1 }"

/-- (RFC 6960, 4.2.1, erratum 6167) -/
def section_4_2_1'3 : String := "   BasicOCSPResponse       ::= SEQUENCE {
      tbsResponseData      ResponseData,
      signatureAlgorithm   AlgorithmIdentifier,
      signature            BIT STRING,
      certs            [0] EXPLICIT SEQUENCE OF Certificate OPTIONAL }"

/-- (RFC 6960, 4.2.1, erratum 6167) -/
def section_4_2_1'4.part1 : String := "   ResponseData ::= SEQUENCE {
      version              [0] EXPLICIT Version DEFAULT v1,
      responderID              ResponderID,
      producedAt               GeneralizedTime,
      responses                SEQUENCE OF SingleResponse,
      responseExtensions   [1] EXPLICIT Extensions OPTIONAL }"

/-- (RFC 6960, 4.2.1, erratum 6167) -/
def section_4_2_1'4.part2 : String := "   ResponderID ::= CHOICE {
      byName               [1] Name,
      byKey                [2] KeyHash }"

/-- (RFC 6960, 4.2.1, erratum 6167) -/
def section_4_2_1'4.part3 : String := "   KeyHash ::= OCTET STRING -- SHA-1 hash of responder's public key
   --(excluding the tag and length fields)--"

/-- (RFC 6960, 4.2.1, erratum 6167) -/
def section_4_2_1'4.part4 : String := "   SingleResponse ::= SEQUENCE {
      certID                       CertID,
      certStatus                   CertStatus,
      thisUpdate                   GeneralizedTime,
      nextUpdate         [0]       EXPLICIT GeneralizedTime OPTIONAL,
      singleExtensions   [1]       EXPLICIT Extensions OPTIONAL }"

/-- (RFC 6960, 4.2.1, erratum 6167) -/
def section_4_2_1'4.part5 : String := "   CertStatus ::= CHOICE {
       good        [0]     IMPLICIT NULL,
       revoked     [1]     IMPLICIT RevokedInfo,
       unknown     [2]     IMPLICIT UnknownInfo }"

/-- (RFC 6960, 4.2.1, erratum 6167) -/
def section_4_2_1'4.part6 : String := "   RevokedInfo ::= SEQUENCE {
       revocationTime              GeneralizedTime,
       revocationReason    [0]     EXPLICIT CRLReason OPTIONAL }"

/-- (RFC 6960, 4.2.1, erratum 6167) -/
def section_4_2_1'4.part7 : String := "   UnknownInfo ::= NULL"

/-- All of it. -/
def section_4_2_1'4 : String := "\n\n".intercalate ([section_4_2_1'4.part1, section_4_2_1'4.part2, section_4_2_1'4.part3, section_4_2_1'4.part4, section_4_2_1'4.part5, section_4_2_1'4.part6, section_4_2_1'4.part7])

/-- (RFC 6960, 4.2.2.2) -/
def section_4_2_2_2 : String := "   id-kp-OCSPSigning OBJECT IDENTIFIER ::= {id-kp 9}"

/-- (RFC 6960, 4.2.2.2.1) -/
def section_4_2_2_2_1 : String := "     id-pkix-ocsp-nocheck OBJECT IDENTIFIER ::= { id-pkix-ocsp 5 }"

/-- (RFC 6960, 4.4.1) -/
def section_4_4_1.part1 : String := "     id-pkix-ocsp           OBJECT IDENTIFIER ::= { id-ad-ocsp }
     id-pkix-ocsp-nonce     OBJECT IDENTIFIER ::= { id-pkix-ocsp 2 }"

/-- (RFC 6960, 4.4.1) -/
def section_4_4_1.part2 : String := "     Nonce ::= OCTET STRING"

/-- All of it. -/
def section_4_4_1 : String := "\n\n".intercalate ([section_4_4_1.part1, section_4_4_1.part2])

/-- (RFC 6960, 4.4.2) -/
def section_4_4_2.part1 : String := "     id-pkix-ocsp-crl       OBJECT IDENTIFIER ::= { id-pkix-ocsp 3 }"

/-- (RFC 6960, 4.4.2) -/
def section_4_4_2.part2 : String := "     CrlID ::= SEQUENCE {
        crlUrl               [0]     EXPLICIT IA5String OPTIONAL,
        crlNum               [1]     EXPLICIT INTEGER OPTIONAL,
        crlTime              [2]     EXPLICIT GeneralizedTime OPTIONAL }"

/-- All of it. -/
def section_4_4_2 : String := "\n\n".intercalate ([section_4_4_2.part1, section_4_4_2.part2])

/-- (RFC 6960, 4.4.3) -/
def section_4_4_3.part1 : String := "     id-pkix-ocsp-response  OBJECT IDENTIFIER ::= { id-pkix-ocsp 4 }"

/-- (RFC 6960, 4.4.3) -/
def section_4_4_3.part2 : String := "     AcceptableResponses ::= SEQUENCE OF OBJECT IDENTIFIER"

/-- All of it. -/
def section_4_4_3 : String := "\n\n".intercalate ([section_4_4_3.part1, section_4_4_3.part2])

/-- (RFC 6960, 4.4.4) -/
def section_4_4_4.part1 : String := "     id-pkix-ocsp-archive-cutoff OBJECT IDENTIFIER ::= {id-pkix-ocsp 6}"

/-- (RFC 6960, 4.4.4) -/
def section_4_4_4.part2 : String := "     ArchiveCutoff ::= GeneralizedTime"

/-- All of it. -/
def section_4_4_4 : String := "\n\n".intercalate ([section_4_4_4.part1, section_4_4_4.part2])

/-- (RFC 6960, 4.4.6) -/
def section_4_4_6.part1 : String := "     id-pkix-ocsp-service-locator OBJECT IDENTIFIER ::= {id-pkix-ocsp 7}"

/-- (RFC 6960, 4.4.6) -/
def section_4_4_6.part2 : String := "     ServiceLocator ::= SEQUENCE {
         issuer    Name,
         locator   AuthorityInfoAccessSyntax OPTIONAL }"

/-- All of it. -/
def section_4_4_6 : String := "\n\n".intercalate ([section_4_4_6.part1, section_4_4_6.part2])

/-- (RFC 6960, 4.4.7.1) -/
def section_4_4_7_1.part1 : String := "     id-pkix-ocsp-pref-sig-algs OBJECT IDENTIFIER ::= { id-pkix-ocsp 8 }"

/-- (RFC 6960, 4.4.7.1) -/
def section_4_4_7_1.part2 : String := "     PreferredSignatureAlgorithms ::= SEQUENCE OF
                                      PreferredSignatureAlgorithm"

/-- (RFC 6960, 4.4.7.1) -/
def section_4_4_7_1.part3 : String := "     PreferredSignatureAlgorithm ::= SEQUENCE {
        sigIdentifier        AlgorithmIdentifier,
        pubKeyAlgIdentifier  SMIMECapability OPTIONAL
        }"

/-- All of it. -/
def section_4_4_7_1 : String := "\n\n".intercalate ([section_4_4_7_1.part1, section_4_4_7_1.part2, section_4_4_7_1.part3])

/-- (RFC 6960, 4.4.8) -/
def section_4_4_8 : String := "     id-pkix-ocsp-extended-revoke OBJECT IDENTIFIER ::= {id-pkix-ocsp 9}"

end Crypto.Pieces.Rfc6960
