/-!
# The modules of RFC 5035

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc5035

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part1 : String := "ExtendedSecurityServices-2006
      { iso(1) member-body(2) us(840) rsadsi(113549)
        pkcs(1) pkcs-9(9) smime(16) modules(0) id-mod-ess-2006(30) }
DEFINITIONS IMPLICIT TAGS ::=
BEGIN
IMPORTS
-- Cryptographic Message Syntax (CMS) [RFC3852]
    ContentType, IssuerAndSerialNumber, SubjectKeyIdentifier
       FROM CryptographicMessageSyntax2004 { iso(1) member-body(2)
                us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16)
                modules(0) cms-2004(24)}
-- PKIX Certificate and CRL Profile, Section A.1 Explicity Tagged Module
--  1988 Syntax             [RFC3280]
    AlgorithmIdentifier, CertificateSerialNumber
       FROM PKIX1Explicit88 { iso(1) identified-organization(3) dod(6)
                internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
                id-pkix1-explicit(18) }"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part2 : String := "-- PKIX Certificate and CRL Profile, Sec A.2 Implicitly Tagged Module,
--  1988 Syntax             [RFC3280]
    PolicyInformation, GeneralNames
          FROM PKIX1Implicit88 {iso(1) identified-organization(3) dod(6)
                internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
                id-pkix1-implicit(19)};"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part3 : String := "-- Extended Security Services
-- The construct \"SEQUENCE SIZE (1..MAX) OF\" appears in several ASN.1
-- constructs in this module.  A valid ASN.1 SEQUENCE can have zero or
-- more entries.  The SIZE (1..MAX) construct constrains the SEQUENCE to
-- have at least one entry.  MAX indicates the upper bound is
-- unspecified.  Implementations are free to choose an upper bound that
-- suits their environment."

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part4 : String := "-- UTF8String ::= [UNIVERSAL 12] IMPLICIT OCTET STRING"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part5 : String := "-- The contents are formatted as described in [UTF8]"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part6 : String := "-- Section 2.7"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part7 : String := "ReceiptRequest ::= SEQUENCE {
  signedContentIdentifier ContentIdentifier,
  receiptsFrom ReceiptsFrom,
  receiptsTo SEQUENCE SIZE (1..ub-receiptsTo) OF GeneralNames
}
ub-receiptsTo INTEGER ::= 16"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part8 : String := "id-aa-receiptRequest OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) id-aa(2) 1}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part9 : String := "ContentIdentifier ::= OCTET STRING"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part10 : String := "id-aa-contentIdentifier OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) id-aa(2) 7}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part11 : String := "ReceiptsFrom ::= CHOICE {
 allOrFirstTier [0] AllOrFirstTier, -- formerly \"allOrNone [0]AllOrNone\"
 receiptList [1] SEQUENCE OF GeneralNames
}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part12 : String := "AllOrFirstTier ::= INTEGER { -- Formerly AllOrNone
 allReceipts (0),
 firstTierRecipients (1)
}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part13 : String := "-- Section 2.8"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part14 : String := "Receipt ::= SEQUENCE {
  version ESSVersion,
  contentType ContentType,
  signedContentIdentifier ContentIdentifier,
  originatorSignatureValue OCTET STRING
}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part15 : String := "id-ct-receipt OBJECT IDENTIFIER ::= { iso(1) member-body(2) us(840)
   rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) id-ct(1) 1}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part16 : String := "ESSVersion ::= INTEGER  { v1(1) }"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part17 : String := "-- Section 2.9"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part18 : String := "ContentHints ::= SEQUENCE {
  contentDescription UTF8String (SIZE (1..MAX)) OPTIONAL,
  contentType ContentType
}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part19 : String := "id-aa-contentHint OBJECT IDENTIFIER ::= { iso(1) member-body(2) us(840)
    rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) id-aa(2) 4}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part20 : String := "-- Section 2.10"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part21 : String := "MsgSigDigest ::= OCTET STRING
id-aa-msgSigDigest OBJECT IDENTIFIER ::= { iso(1) member-body(2)
   us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) id-aa(2) 5}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part22 : String := "-- Section 2.11"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part23 : String := "ContentReference ::= SEQUENCE {
  contentType ContentType,
  signedContentIdentifier ContentIdentifier,
  originatorSignatureValue OCTET STRING
}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part24 : String := "id-aa-contentReference   OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) id-aa(2) 10 }"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part25 : String := "-- Section 3.2"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part26 : String := "ESSSecurityLabel ::= SET {
  security-policy-identifier SecurityPolicyIdentifier,
  security-classification SecurityClassification OPTIONAL,
  privacy-mark ESSPrivacyMark OPTIONAL,
  security-categories SecurityCategories OPTIONAL
}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part27 : String := "id-aa-securityLabel OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) id-aa(2) 2}
SecurityPolicyIdentifier ::= OBJECT IDENTIFIER"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part28 : String := "SecurityClassification ::= INTEGER {
  unmarked (0),
  unclassified (1),
  restricted (2),
  confidential (3),
  secret (4),
  top-secret (5)
}(0..ub-integer-options)"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part29 : String := "ub-integer-options INTEGER ::= 256"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part30 : String := "ESSPrivacyMark ::= CHOICE {
    pString      PrintableString (SIZE (1..ub-privacy-mark-length)),
    utf8String   UTF8String (SIZE (1..MAX))
}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part31 : String := "ub-privacy-mark-length INTEGER ::= 128"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part32 : String := "SecurityCategories ::= SET SIZE (1..ub-security-categories) OF
        SecurityCategory"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part33 : String := "ub-security-categories INTEGER ::= 64"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part34 : String := "SecurityCategory ::= SEQUENCE {
  type  [0] OBJECT IDENTIFIER,
  value [1] ANY DEFINED BY type
}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part35 : String := "--Note: The aforementioned SecurityCategory syntax produces identical
--hex encodings as the following SecurityCategory syntax that is
--documented in the X.411 specification:
--
--SecurityCategory ::= SEQUENCE {"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part36 : String := "--     type  [0]  SECURITY-CATEGORY,
--     value [1]  ANY DEFINED BY type }
--
--SECURITY-CATEGORY MACRO ::=
--BEGIN
--TYPE NOTATION ::= type | empty
--VALUE NOTATION ::= value (VALUE OBJECT IDENTIFIER)
--END"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part37 : String := "-- Section 3.4"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part38 : String := "EquivalentLabels ::= SEQUENCE OF ESSSecurityLabel"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part39 : String := "id-aa-equivalentLabels OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) id-aa(2) 9}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part40 : String := "-- Section 4.4"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part41 : String := "MLExpansionHistory ::= SEQUENCE
      SIZE (1..ub-ml-expansion-history) OF MLData"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part42 : String := "id-aa-mlExpandHistory OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) id-aa(2) 3 }"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part43 : String := "ub-ml-expansion-history INTEGER ::= 64  MLData ::= SEQUENCE {
  mailListIdentifier EntityIdentifier,
  expansionTime GeneralizedTime,
  mlReceiptPolicy MLReceiptPolicy OPTIONAL
}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part44 : String := "EntityIdentifier ::= CHOICE {
  issuerAndSerialNumber IssuerAndSerialNumber,
  subjectKeyIdentifier SubjectKeyIdentifier
}
MLReceiptPolicy ::= CHOICE {
  none [0] NULL,
  insteadOf [1] SEQUENCE SIZE (1..MAX) OF GeneralNames,
  inAdditionTo [2] SEQUENCE SIZE (1..MAX) OF GeneralNames
}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part45 : String := "-- Section 5.4"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part46 : String := "SigningCertificate ::=  SEQUENCE {
    certs        SEQUENCE OF ESSCertID,
    policies     SEQUENCE OF PolicyInformation OPTIONAL
}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part47 : String := "id-aa-signingCertificate OBJECT IDENTIFIER ::= { iso(1)
    member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
    smime(16) id-aa(2) 12 }"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part48 : String := "SigningCertificateV2 ::=  SEQUENCE {
    certs        SEQUENCE OF ESSCertIDv2,
    policies     SEQUENCE OF PolicyInformation OPTIONAL
}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part49 : String := "id-aa-signingCertificateV2 OBJECT IDENTIFIER ::= { iso(1)
    member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
    smime(16) id-aa(2) 47 }"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part50 : String := "id-sha256  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
    country(16) us(840) organization(1) gov(101)
    csor(3) nistalgorithm(4) hashalgs(2) 1 }"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part51 : String := "ESSCertIDv2 ::= SEQUENCE {
     hashAlgorithm           AlgorithmIdentifier
            DEFAULT {algorithm id-sha256},
     certHash                Hash,
     issuerSerial            IssuerSerial OPTIONAL
}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part52 : String := "ESSCertID ::=  SEQUENCE {
     certHash                 Hash,
     issuerSerial             IssuerSerial OPTIONAL
}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part53 : String := "Hash ::= OCTET STRING  IssuerSerial ::= SEQUENCE {
     issuer                   GeneralNames,
     serialNumber             CertificateSerialNumber
}"

/-- (RFC 5035, appendix A) -/
def ExtendedSecurityServices_2006.part54 : String := "END"

/-- All of it. -/
def ExtendedSecurityServices_2006 : String := "\n\n".intercalate ([ExtendedSecurityServices_2006.part1, ExtendedSecurityServices_2006.part2, ExtendedSecurityServices_2006.part3, ExtendedSecurityServices_2006.part4, ExtendedSecurityServices_2006.part5, ExtendedSecurityServices_2006.part6, ExtendedSecurityServices_2006.part7, ExtendedSecurityServices_2006.part8, ExtendedSecurityServices_2006.part9, ExtendedSecurityServices_2006.part10, ExtendedSecurityServices_2006.part11, ExtendedSecurityServices_2006.part12, ExtendedSecurityServices_2006.part13, ExtendedSecurityServices_2006.part14, ExtendedSecurityServices_2006.part15, ExtendedSecurityServices_2006.part16, ExtendedSecurityServices_2006.part17, ExtendedSecurityServices_2006.part18, ExtendedSecurityServices_2006.part19, ExtendedSecurityServices_2006.part20, ExtendedSecurityServices_2006.part21, ExtendedSecurityServices_2006.part22, ExtendedSecurityServices_2006.part23, ExtendedSecurityServices_2006.part24, ExtendedSecurityServices_2006.part25, ExtendedSecurityServices_2006.part26, ExtendedSecurityServices_2006.part27, ExtendedSecurityServices_2006.part28, ExtendedSecurityServices_2006.part29, ExtendedSecurityServices_2006.part30, ExtendedSecurityServices_2006.part31, ExtendedSecurityServices_2006.part32, ExtendedSecurityServices_2006.part33, ExtendedSecurityServices_2006.part34, ExtendedSecurityServices_2006.part35, ExtendedSecurityServices_2006.part36, ExtendedSecurityServices_2006.part37, ExtendedSecurityServices_2006.part38, ExtendedSecurityServices_2006.part39, ExtendedSecurityServices_2006.part40, ExtendedSecurityServices_2006.part41, ExtendedSecurityServices_2006.part42, ExtendedSecurityServices_2006.part43, ExtendedSecurityServices_2006.part44, ExtendedSecurityServices_2006.part45, ExtendedSecurityServices_2006.part46, ExtendedSecurityServices_2006.part47, ExtendedSecurityServices_2006.part48, ExtendedSecurityServices_2006.part49, ExtendedSecurityServices_2006.part50] ++
  [ExtendedSecurityServices_2006.part51, ExtendedSecurityServices_2006.part52, ExtendedSecurityServices_2006.part53, ExtendedSecurityServices_2006.part54])

end Crypto.Modules.Rfc5035
