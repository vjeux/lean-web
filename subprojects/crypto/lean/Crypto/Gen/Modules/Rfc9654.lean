/-!
# The modules of RFC 9654

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc9654

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part1 : String := "   OCSP-2024-88
         { iso(1) identified-organization(3) dod(6) internet(1)
           security(5) mechanisms(5) pkix(7) id-mod(0)
           id-mod-ocsp-2024-88(111) }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part2 : String := "   DEFINITIONS EXPLICIT TAGS ::=
   BEGIN"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part3 : String := "   IMPORTS
       AuthorityInfoAccessSyntax, CRLReason, GeneralName
       FROM PKIX1Implicit88 -- From [RFC5280]
       { iso(1) identified-organization(3) dod(6)
         internet(1) security(5) mechanisms(5) pkix(7)
         id-mod(0) id-pkix1-implicit(19) }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part4 : String := "       Name, CertificateSerialNumber, Extensions,
       id-kp, id-ad-ocsp, Certificate, AlgorithmIdentifier
       FROM PKIX1Explicit88 -- From [RFC5280]
       { iso(1) identified-organization(3) dod(6)
         internet(1) security(5) mechanisms(5) pkix(7)
         id-mod(0) id-pkix1-explicit(18) } ;"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part5 : String := "   OCSPRequest ::= SEQUENCE {
      tbsRequest              TBSRequest,
      optionalSignature   [0] EXPLICIT Signature OPTIONAL }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part6 : String := "   TBSRequest ::= SEQUENCE {
      version             [0] EXPLICIT Version DEFAULT v1,
      requestorName       [1] EXPLICIT GeneralName OPTIONAL,
      requestList             SEQUENCE OF Request,
      requestExtensions   [2] EXPLICIT Extensions OPTIONAL }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part7 : String := "   Signature ::= SEQUENCE {
      signatureAlgorithm      AlgorithmIdentifier,
      signature               BIT STRING,
      certs               [0] EXPLICIT SEQUENCE OF
                              Certificate OPTIONAL }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part8 : String := "   Version ::= INTEGER { v1(0) }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part9 : String := "   Nonce ::= OCTET STRING (SIZE(1..128))"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part10 : String := "   Request ::= SEQUENCE {
      reqCert                     CertID,
      singleRequestExtensions [0] EXPLICIT
                                  Extensions OPTIONAL }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part11 : String := "   CertID ::= SEQUENCE {
      hashAlgorithm   AlgorithmIdentifier,
      issuerNameHash  OCTET STRING, -- Hash of issuer's DN
      issuerKeyHash   OCTET STRING, -- Hash of issuer's public key
      serialNumber    CertificateSerialNumber }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part12 : String := "   OCSPResponse ::= SEQUENCE {
      responseStatus     OCSPResponseStatus,
      responseBytes  [0] EXPLICIT ResponseBytes OPTIONAL }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part13 : String := "   OCSPResponseStatus ::= ENUMERATED {
      successful       (0),  -- Response has valid confirmations
      malformedRequest (1),  -- Illegal confirmation request
      internalError    (2),  -- Internal error in issuer
      tryLater         (3),  -- Try again later
                             -- (4) is not used
      sigRequired      (5),  -- Must sign the request
      unauthorized     (6)   -- Request unauthorized
   }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part14 : String := "   ResponseBytes ::= SEQUENCE {
      responseType            OBJECT IDENTIFIER,
      response                OCTET STRING }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part15 : String := "   BasicOCSPResponse ::= SEQUENCE {
     tbsResponseData          ResponseData,
     signatureAlgorithm       AlgorithmIdentifier,
     signature                BIT STRING,
     certs                [0] EXPLICIT SEQUENCE OF
                              Certificate OPTIONAL }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part16 : String := "   ResponseData ::= SEQUENCE {
      version             [0] EXPLICIT Version DEFAULT v1,
      responderID             ResponderID,
      producedAt              GeneralizedTime,"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part17 : String := "                              -- The format for GeneralizedTime is
                              -- as specified in Section 4.1.2.5.2
                              -- [RFC5280]
      responses               SEQUENCE OF SingleResponse,
      responseExtensions  [1] EXPLICIT Extensions OPTIONAL }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part18 : String := "   ResponderID ::= CHOICE {
      byName              [1] Name,
      byKey               [2] KeyHash }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part19 : String := "   KeyHash ::= OCTET STRING
               -- SHA-1 hash of responder's public key (i.e., the
               -- SHA-1 hash of the value of the BIT STRING
               -- subjectPublicKey [excluding the tag, length, and
               -- number of unused bits] in the responder's
               -- certificate)"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part20 : String := "   SingleResponse ::= SEQUENCE {
      certID                  CertID,
      certStatus              CertStatus,
      thisUpdate              GeneralizedTime,
      nextUpdate          [0] EXPLICIT GeneralizedTime OPTIONAL,
      singleExtensions    [1] EXPLICIT Extensions OPTIONAL }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part21 : String := "   CertStatus ::= CHOICE {
      good                [0] IMPLICIT NULL,
      revoked             [1] IMPLICIT RevokedInfo,
      unknown             [2] IMPLICIT UnknownInfo }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part22 : String := "   RevokedInfo ::= SEQUENCE {
      revocationTime        GeneralizedTime,
      revocationReason  [0] EXPLICIT CRLReason OPTIONAL }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part23 : String := "   UnknownInfo ::= NULL"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part24 : String := "   ArchiveCutoff ::= GeneralizedTime"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part25 : String := "   AcceptableResponses ::= SEQUENCE OF OBJECT IDENTIFIER"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part26 : String := "   ServiceLocator ::= SEQUENCE {
      issuer       Name,
      locator      AuthorityInfoAccessSyntax }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part27 : String := "   CrlID ::= SEQUENCE {
       crlUrl     [0] EXPLICIT IA5String OPTIONAL,
       crlNum     [1] EXPLICIT INTEGER OPTIONAL,
       crlTime    [2] EXPLICIT GeneralizedTime OPTIONAL }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part28 : String := "   PreferredSignatureAlgorithms ::= SEQUENCE OF
                                    PreferredSignatureAlgorithm"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part29 : String := "   PreferredSignatureAlgorithm ::= SEQUENCE {
      sigIdentifier   AlgorithmIdentifier,
      certIdentifier  AlgorithmIdentifier OPTIONAL }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part30 : String := "   -- Object Identifiers"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part31 : String := "   id-kp-OCSPSigning            OBJECT IDENTIFIER ::= { id-kp 9 }
   id-pkix-ocsp                 OBJECT IDENTIFIER ::= { id-ad-ocsp }
   id-pkix-ocsp-basic           OBJECT IDENTIFIER ::= { id-pkix-ocsp 1 }
   id-pkix-ocsp-nonce           OBJECT IDENTIFIER ::= { id-pkix-ocsp 2 }
   id-pkix-ocsp-crl             OBJECT IDENTIFIER ::= { id-pkix-ocsp 3 }
   id-pkix-ocsp-response        OBJECT IDENTIFIER ::= { id-pkix-ocsp 4 }
   id-pkix-ocsp-nocheck         OBJECT IDENTIFIER ::= { id-pkix-ocsp 5 }
   id-pkix-ocsp-archive-cutoff  OBJECT IDENTIFIER ::= { id-pkix-ocsp 6 }
   id-pkix-ocsp-service-locator OBJECT IDENTIFIER ::= { id-pkix-ocsp 7 }
   id-pkix-ocsp-pref-sig-algs   OBJECT IDENTIFIER ::= { id-pkix-ocsp 8 }
   id-pkix-ocsp-extended-revoke OBJECT IDENTIFIER ::= { id-pkix-ocsp 9 }"

/-- (RFC 9654, A.1) -/
def OCSP_2024_88.part32 : String := "   END"

/-- All of it. -/
def OCSP_2024_88 : String := "\n\n".intercalate ([OCSP_2024_88.part1, OCSP_2024_88.part2, OCSP_2024_88.part3, OCSP_2024_88.part4, OCSP_2024_88.part5, OCSP_2024_88.part6, OCSP_2024_88.part7, OCSP_2024_88.part8, OCSP_2024_88.part9, OCSP_2024_88.part10, OCSP_2024_88.part11, OCSP_2024_88.part12, OCSP_2024_88.part13, OCSP_2024_88.part14, OCSP_2024_88.part15, OCSP_2024_88.part16, OCSP_2024_88.part17, OCSP_2024_88.part18, OCSP_2024_88.part19, OCSP_2024_88.part20, OCSP_2024_88.part21, OCSP_2024_88.part22, OCSP_2024_88.part23, OCSP_2024_88.part24, OCSP_2024_88.part25, OCSP_2024_88.part26, OCSP_2024_88.part27, OCSP_2024_88.part28, OCSP_2024_88.part29, OCSP_2024_88.part30, OCSP_2024_88.part31, OCSP_2024_88.part32])

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part1 : String := "   OCSP-2024-08
        { iso(1) identified-organization(3) dod(6) internet(1)
          security(5) mechanisms(5) pkix(7) id-mod(0)
          id-mod-ocsp-2024-08(112) }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part2 : String := "   DEFINITIONS EXPLICIT TAGS ::=
   BEGIN"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part3 : String := "   IMPORTS
       Extensions{}, EXTENSION
       FROM PKIX-CommonTypes-2009 -- From [RFC5912]
       { iso(1) identified-organization(3) dod(6)
         internet(1) security(5) mechanisms(5) pkix(7)
         id-mod(0) id-mod-pkixCommon-02(57) }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part4 : String := "       AlgorithmIdentifier{}, DIGEST-ALGORITHM,
       SIGNATURE-ALGORITHM, PUBLIC-KEY
       FROM AlgorithmInformation-2009 -- From [RFC5912]
       { iso(1) identified-organization(3) dod(6)
         internet(1) security(5) mechanisms(5) pkix(7)
         id-mod(0) id-mod-algorithmInformation-02(58) }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part5 : String := "       AuthorityInfoAccessSyntax, GeneralName,
       CrlEntryExtensions, CRLReason
       FROM PKIX1Implicit-2009 -- From [RFC5912]
       { iso(1) identified-organization(3) dod(6)
         internet(1) security(5) mechanisms(5) pkix(7)
         id-mod(0) id-mod-pkix1-implicit-02(59) }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part6 : String := "       Name, Certificate, CertificateSerialNumber,
       id-kp, id-ad-ocsp
       FROM PKIX1Explicit-2009 -- From [RFC5912]
       { iso(1) identified-organization(3) dod(6)
         internet(1) security(5) mechanisms(5) pkix(7)
         id-mod(0) id-mod-pkix1-explicit-02(51) }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part7 : String := "       sa-dsaWithSHA1, sa-rsaWithMD2,
       sa-rsaWithMD5, sa-rsaWithSHA1
       FROM PKIXAlgs-2009 -- From [RFC5912]
       { iso(1) identified-organization(3) dod(6)
       internet(1) security(5) mechanisms(5) pkix(7)
       id-mod(0) id-mod-pkix1-algorithms2008-02(56) } ;"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part8 : String := "   OCSPRequest ::= SEQUENCE {
      tbsRequest             TBSRequest,
      optionalSignature  [0] EXPLICIT Signature OPTIONAL }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part9 : String := "   TBSRequest ::= SEQUENCE {
      version            [0] EXPLICIT Version DEFAULT v1,
      requestorName      [1] EXPLICIT GeneralName OPTIONAL,
      requestList             SEQUENCE OF Request,
      requestExtensions  [2] EXPLICIT Extensions
                             {{ re-ocsp-nonce | re-ocsp-response |
                             re-ocsp-preferred-signature-algorithms,
                             ... }} OPTIONAL }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part10 : String := "   Signature ::= SEQUENCE {
      signatureAlgorithm   AlgorithmIdentifier
                               { SIGNATURE-ALGORITHM, {...}},
      signature            BIT STRING,
      certs            [0] EXPLICIT SEQUENCE OF
                           Certificate OPTIONAL }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part11 : String := "   Version ::= INTEGER  {  v1(0) }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part12 : String := "   Nonce ::= OCTET STRING (SIZE(1..128))"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part13 : String := "   Request ::= SEQUENCE {
      reqCert                      CertID,
      singleRequestExtensions  [0] EXPLICIT Extensions
                                   {{ re-ocsp-service-locator,
                                   ... }} OPTIONAL }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part14 : String := "   CertID ::= SEQUENCE {
      hashAlgorithm   AlgorithmIdentifier
                          { DIGEST-ALGORITHM, {...}},
      issuerNameHash  OCTET STRING, -- Hash of issuer's DN
      issuerKeyHash   OCTET STRING, -- Hash of issuer's public key
      serialNumber    CertificateSerialNumber }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part15 : String := "   OCSPResponse ::= SEQUENCE {
     responseStatus       OCSPResponseStatus,
     responseBytes    [0] EXPLICIT ResponseBytes OPTIONAL }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part16 : String := "   OCSPResponseStatus ::= ENUMERATED {
      successful        (0), -- Response has valid confirmations
      malformedRequest  (1), -- Illegal confirmation request
      internalError     (2), -- Internal error in issuer
      tryLater          (3), -- Try again later
                             -- (4) is not used
      sigRequired       (5), -- Must sign the request
      unauthorized      (6)  -- Request unauthorized
   }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part17 : String := "   RESPONSE ::= TYPE-IDENTIFIER"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part18 : String := "   ResponseSet RESPONSE ::= { basicResponse, ... }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part19 : String := "   ResponseBytes ::= SEQUENCE {
      responseType  RESPONSE.&id ({ResponseSet}),
      response      OCTET STRING (CONTAINING RESPONSE.
                        &Type({ResponseSet}{@responseType}))}"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part20 : String := "   basicResponse RESPONSE ::=
      { BasicOCSPResponse IDENTIFIED BY id-pkix-ocsp-basic }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part21 : String := "   BasicOCSPResponse ::= SEQUENCE {
     tbsResponseData      ResponseData,
     signatureAlgorithm   AlgorithmIdentifier
                              { SIGNATURE-ALGORITHM,
                                  { sa-dsaWithSHA1 |
                                    sa-rsaWithSHA1 |
                                    sa-rsaWithMD5  |
                                    sa-rsaWithMD2,
                                    ... }},
     signature            BIT STRING,
     certs            [0] EXPLICIT SEQUENCE OF
                          Certificate OPTIONAL }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part22 : String := "   ResponseData ::= SEQUENCE {
     version             [0] EXPLICIT Version DEFAULT v1,
     responderID             ResponderID,
     producedAt              GeneralizedTime,
     responses               SEQUENCE OF SingleResponse,
     responseExtensions  [1] EXPLICIT Extensions
                                 {{ re-ocsp-nonce |
                                    re-ocsp-extended-revoke,
                                    ... }} OPTIONAL }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part23 : String := "   ResponderID ::= CHOICE {
     byName   [1] Name,
     byKey    [2] KeyHash }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part24 : String := "   KeyHash ::= OCTET STRING
               -- SHA-1 hash of responder's public key
               -- (excluding the tag and length and number
               -- of unused bits)"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part25 : String := "   SingleResponse ::= SEQUENCE {
     certID                CertID,
     certStatus            CertStatus,
     thisUpdate            GeneralizedTime,
     nextUpdate        [0] EXPLICIT GeneralizedTime OPTIONAL,
     singleExtensions  [1] EXPLICIT Extensions
                           {{ re-ocsp-crl |
                              re-ocsp-archive-cutoff |
                              CrlEntryExtensions,
                              ... }} OPTIONAL }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part26 : String := "   CertStatus ::= CHOICE {
      good     [0] IMPLICIT NULL,
      revoked  [1] IMPLICIT RevokedInfo,
      unknown  [2] IMPLICIT UnknownInfo }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part27 : String := "   RevokedInfo ::= SEQUENCE {
      revocationTime        GeneralizedTime,
      revocationReason  [0] EXPLICIT CRLReason OPTIONAL }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part28 : String := "   UnknownInfo ::= NULL"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part29 : String := "   ArchiveCutoff ::= GeneralizedTime"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part30 : String := "   AcceptableResponses ::= SEQUENCE OF RESPONSE.&id({ResponseSet})"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part31 : String := "   ServiceLocator ::= SEQUENCE {
      issuer    Name,
      locator   AuthorityInfoAccessSyntax }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part32 : String := "   CrlID ::= SEQUENCE {
      crlUrl   [0] EXPLICIT IA5String OPTIONAL,
      crlNum   [1] EXPLICIT INTEGER OPTIONAL,
      crlTime  [2] EXPLICIT GeneralizedTime OPTIONAL }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part33 : String := "   PreferredSignatureAlgorithms ::= SEQUENCE OF
                                    PreferredSignatureAlgorithm"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part34 : String := "   PreferredSignatureAlgorithm ::= SEQUENCE {
      sigIdentifier  AlgorithmIdentifier
                         { SIGNATURE-ALGORITHM, {...} },
      certIdentifier AlgorithmIdentifier {PUBLIC-KEY, {...}}
                         OPTIONAL }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part35 : String := "   -- Certificate Extensions"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part36 : String := "   ext-ocsp-nocheck EXTENSION ::= {
       SYNTAX NULL IDENTIFIED BY id-pkix-ocsp-nocheck }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part37 : String := "   -- Request Extensions"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part38 : String := "   re-ocsp-nonce EXTENSION ::= {
       SYNTAX Nonce IDENTIFIED BY id-pkix-ocsp-nonce }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part39 : String := "   re-ocsp-response EXTENSION ::= {
       SYNTAX AcceptableResponses IDENTIFIED BY
       id-pkix-ocsp-response }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part40 : String := "   re-ocsp-service-locator EXTENSION ::= {
       SYNTAX ServiceLocator IDENTIFIED BY
       id-pkix-ocsp-service-locator }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part41 : String := "   re-ocsp-preferred-signature-algorithms EXTENSION ::= {
       SYNTAX PreferredSignatureAlgorithms IDENTIFIED BY
       id-pkix-ocsp-pref-sig-algs  }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part42 : String := "   -- Response Extensions"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part43 : String := "   re-ocsp-crl EXTENSION ::= {
       SYNTAX CrlID IDENTIFIED BY id-pkix-ocsp-crl }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part44 : String := "   re-ocsp-archive-cutoff EXTENSION ::= {
       SYNTAX ArchiveCutoff IDENTIFIED BY
       id-pkix-ocsp-archive-cutoff }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part45 : String := "   re-ocsp-extended-revoke EXTENSION ::= {
       SYNTAX NULL IDENTIFIED BY id-pkix-ocsp-extended-revoke }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part46 : String := "   -- Object Identifiers"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part47 : String := "   id-kp-OCSPSigning            OBJECT IDENTIFIER ::= { id-kp 9 }
   id-pkix-ocsp                 OBJECT IDENTIFIER ::= id-ad-ocsp
   id-pkix-ocsp-basic           OBJECT IDENTIFIER ::= { id-pkix-ocsp 1 }
   id-pkix-ocsp-nonce           OBJECT IDENTIFIER ::= { id-pkix-ocsp 2 }
   id-pkix-ocsp-crl             OBJECT IDENTIFIER ::= { id-pkix-ocsp 3 }
   id-pkix-ocsp-response        OBJECT IDENTIFIER ::= { id-pkix-ocsp 4 }
   id-pkix-ocsp-nocheck         OBJECT IDENTIFIER ::= { id-pkix-ocsp 5 }
   id-pkix-ocsp-archive-cutoff  OBJECT IDENTIFIER ::= { id-pkix-ocsp 6 }
   id-pkix-ocsp-service-locator OBJECT IDENTIFIER ::= { id-pkix-ocsp 7 }
   id-pkix-ocsp-pref-sig-algs   OBJECT IDENTIFIER ::= { id-pkix-ocsp 8 }
   id-pkix-ocsp-extended-revoke OBJECT IDENTIFIER ::= { id-pkix-ocsp 9 }"

/-- (RFC 9654, A.2) -/
def OCSP_2024_08.part48 : String := "   END"

/-- All of it. -/
def OCSP_2024_08 : String := "\n\n".intercalate ([OCSP_2024_08.part1, OCSP_2024_08.part2, OCSP_2024_08.part3, OCSP_2024_08.part4, OCSP_2024_08.part5, OCSP_2024_08.part6, OCSP_2024_08.part7, OCSP_2024_08.part8, OCSP_2024_08.part9, OCSP_2024_08.part10, OCSP_2024_08.part11, OCSP_2024_08.part12, OCSP_2024_08.part13, OCSP_2024_08.part14, OCSP_2024_08.part15, OCSP_2024_08.part16, OCSP_2024_08.part17, OCSP_2024_08.part18, OCSP_2024_08.part19, OCSP_2024_08.part20, OCSP_2024_08.part21, OCSP_2024_08.part22, OCSP_2024_08.part23, OCSP_2024_08.part24, OCSP_2024_08.part25, OCSP_2024_08.part26, OCSP_2024_08.part27, OCSP_2024_08.part28, OCSP_2024_08.part29, OCSP_2024_08.part30, OCSP_2024_08.part31, OCSP_2024_08.part32, OCSP_2024_08.part33, OCSP_2024_08.part34, OCSP_2024_08.part35, OCSP_2024_08.part36, OCSP_2024_08.part37, OCSP_2024_08.part38, OCSP_2024_08.part39, OCSP_2024_08.part40, OCSP_2024_08.part41, OCSP_2024_08.part42, OCSP_2024_08.part43, OCSP_2024_08.part44, OCSP_2024_08.part45, OCSP_2024_08.part46, OCSP_2024_08.part47, OCSP_2024_08.part48])

end Crypto.Modules.Rfc9654
