/-!
# What RFC 5035 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc5035

/-- (see RFC 5035, 3) -/
def section_3 : String := "       id-aa-signingCertificateV2 OBJECT IDENTIFIER ::= { iso(1)
           member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
           smime(16) id-aa(2) 47 }"

/-- (see RFC 5035, 3) -/
def section_3'1 : String := "       SigningCertificateV2 ::=  SEQUENCE {
           certs        SEQUENCE OF ESSCertIDv2,
           policies     SEQUENCE OF PolicyInformation OPTIONAL
       }"

/-- (see RFC 5035, 4) -/
def section_4.part1 : String := "        ESSCertIDv2 ::=  SEQUENCE {
            hashAlgorithm           AlgorithmIdentifier
                   DEFAULT {algorithm id-sha256},
            certHash                 Hash,
            issuerSerial             IssuerSerial OPTIONAL
        }"

/-- (see RFC 5035, 4) -/
def section_4.part2 : String := "        Hash ::= OCTET STRING"

/-- (see RFC 5035, 4) -/
def section_4.part3 : String := "        IssuerSerial ::= SEQUENCE {
            issuer                   GeneralNames,
            serialNumber             CertificateSerialNumber
       }"

/-- All of it. -/
def section_4 : String := "\n\n".intercalate ([section_4.part1, section_4.part2, section_4.part3])

/-- (see RFC 5035, 5) -/
def section_5.part1 : String := "       SigningCertificate ::=  SEQUENCE {
           certs        SEQUENCE OF ESSCertID,
           policies     SEQUENCE OF PolicyInformation OPTIONAL
       }"

/-- (see RFC 5035, 5) -/
def section_5.part2 : String := "       id-aa-signingCertificate OBJECT IDENTIFIER ::= { iso(1)
           member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
           smime(16) id-aa(2) 12 }"

/-- All of it. -/
def section_5 : String := "\n\n".intercalate ([section_5.part1, section_5.part2])

/-- (see RFC 5035, 6) -/
def section_6 : String := "       ESSCertID ::=  SEQUENCE {
            certHash                 Hash,
            issuerSerial             IssuerSerial OPTIONAL
       }"

end Crypto.Pieces.Rfc5035
