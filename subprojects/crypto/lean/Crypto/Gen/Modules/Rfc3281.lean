/-!
# The modules of RFC 3281

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc3281

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part1 : String := "   PKIXAttributeCertificate {iso(1) identified-organization(3) dod(6)
                internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
                id-mod-attribute-cert(12)}"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part2 : String := "      DEFINITIONS IMPLICIT TAGS ::="

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part3 : String := "      BEGIN"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part4 : String := "      -- EXPORTS ALL --"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part5 : String := "      IMPORTS"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part6 : String := "            -- IMPORTed module OIDs MAY change if [PKIXPROF] changes
            -- PKIX Certificate Extensions
               Attribute, AlgorithmIdentifier, CertificateSerialNumber,
               Extensions, UniqueIdentifier,
               id-pkix, id-pe, id-kp, id-ad, id-at
               FROM PKIX1Explicit88 {iso(1) identified-organization(3)
                        dod(6) internet(1) security(5) mechanisms(5)
                        pkix(7) id-mod(0) id-pkix1-explicit-88(1)}"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part7 : String := "               GeneralName, GeneralNames, id-ce
               FROM PKIX1Implicit88 {iso(1) identified-organization(3)
                        dod(6) internet(1) security(5) mechanisms(5)
                        pkix(7) id-mod(0) id-pkix1-implicit-88(2)} ;"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part8 : String := "      id-pe-ac-auditIdentity       OBJECT IDENTIFIER ::= { id-pe 4 }
      id-pe-aaControls             OBJECT IDENTIFIER ::= { id-pe 6 }
      id-pe-ac-proxying            OBJECT IDENTIFIER ::= { id-pe 10 }
      id-ce-targetInformation      OBJECT IDENTIFIER ::= { id-ce 55 }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part9 : String := "      id-aca                       OBJECT IDENTIFIER ::= { id-pkix 10 }
      id-aca-authenticationInfo    OBJECT IDENTIFIER ::= { id-aca 1 }
      id-aca-accessIdentity        OBJECT IDENTIFIER ::= { id-aca 2 }
      id-aca-chargingIdentity      OBJECT IDENTIFIER ::= { id-aca 3 }
      id-aca-group                 OBJECT IDENTIFIER ::= { id-aca 4 }
      -- { id-aca 5 } is reserved
      id-aca-encAttrs              OBJECT IDENTIFIER ::= { id-aca 6 }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part10 : String := "      id-at-role                   OBJECT IDENTIFIER ::= { id-at 72}
      id-at-clearance              OBJECT IDENTIFIER ::=
                  { joint-iso-ccitt(2) ds(5) module(1)
                    selected-attribute-types(5) clearance (55) }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part11 : String := "             -- Uncomment this if using a 1988 level ASN.1 compiler
             -- UTF8String ::= [UNIVERSAL 12] IMPLICIT OCTET STRING"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part12 : String := "             AttributeCertificate ::= SEQUENCE {
                   acinfo               AttributeCertificateInfo,
                   signatureAlgorithm   AlgorithmIdentifier,
                   signatureValue       BIT STRING
             }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part13 : String := "             AttributeCertificateInfo ::= SEQUENCE {
                version        AttCertVersion,  -- version is v2,
                holder         Holder,
                issuer         AttCertIssuer,
                signature      AlgorithmIdentifier,
                serialNumber   CertificateSerialNumber,
                attrCertValidityPeriod   AttCertValidityPeriod,
                attributes     SEQUENCE OF Attribute,
                issuerUniqueID UniqueIdentifier OPTIONAL,
                extensions     Extensions     OPTIONAL
             }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part14 : String := "             AttCertVersion ::= INTEGER { v2(1) }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part15 : String := "             Holder ::= SEQUENCE {
                   baseCertificateID   [0] IssuerSerial OPTIONAL,"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part16 : String := "                             -- the issuer and serial number of
                             -- the holder's Public Key Certificate
                   entityName          [1] GeneralNames OPTIONAL,"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part17 : String := "                             -- the name of the claimant or role
                   objectDigestInfo    [2] ObjectDigestInfo OPTIONAL"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part18 : String := "                             -- used to directly authenticate the
                             -- holder, for example, an executable
             }
             ObjectDigestInfo    ::= SEQUENCE {
                   digestedObjectType  ENUMERATED {
                        publicKey            (0),
                        publicKeyCert        (1),
                        otherObjectTypes     (2) },"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part19 : String := "                                -- otherObjectTypes MUST NOT
                                -- MUST NOT be used in this profile
                   otherObjectTypeID   OBJECT IDENTIFIER  OPTIONAL,
                   digestAlgorithm     AlgorithmIdentifier,
                   objectDigest        BIT STRING
             }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part20 : String := "             AttCertIssuer ::= CHOICE {
                   v1Form   GeneralNames,  -- MUST NOT be used in this
                                           -- profile
                   v2Form   [0] V2Form     -- v2 only
             }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part21 : String := "             V2Form ::= SEQUENCE {
                   issuerName            GeneralNames  OPTIONAL,
                   baseCertificateID     [0] IssuerSerial  OPTIONAL,
                   objectDigestInfo      [1] ObjectDigestInfo  OPTIONAL
                      -- issuerName MUST be present in this profile
                      -- baseCertificateID and objectDigestInfo MUST
                      -- NOT be present in this profile
             }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part22 : String := "             IssuerSerial  ::=  SEQUENCE {
                   issuer         GeneralNames,
                   serial         CertificateSerialNumber,
                   issuerUID      UniqueIdentifier OPTIONAL
             }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part23 : String := "             AttCertValidityPeriod  ::= SEQUENCE {
                   notBeforeTime  GeneralizedTime,
                   notAfterTime   GeneralizedTime
             }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part24 : String := "             Targets ::= SEQUENCE OF Target"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part25 : String := "             Target  ::= CHOICE {
                   targetName     [0] GeneralName,
                   targetGroup    [1] GeneralName,
                   targetCert     [2] TargetCert
             }
             TargetCert  ::= SEQUENCE {
                   targetCertificate  IssuerSerial,
                   targetName         GeneralName OPTIONAL,
                   certDigestInfo     ObjectDigestInfo OPTIONAL
             }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part26 : String := "             IetfAttrSyntax ::= SEQUENCE {
                  policyAuthority[0] GeneralNames    OPTIONAL,
                  values         SEQUENCE OF CHOICE {
                                 octets    OCTET STRING,
                                 oid       OBJECT IDENTIFIER,
                                 string    UTF8String
                 }
             }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part27 : String := "             SvceAuthInfo ::=    SEQUENCE {
                   service       GeneralName,
                   ident         GeneralName,
                   authInfo      OCTET STRING OPTIONAL
             }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part28 : String := "             RoleSyntax ::= SEQUENCE {
                   roleAuthority  [0] GeneralNames OPTIONAL,
                   roleName       [1] GeneralName
             }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part29 : String := "             Clearance  ::=  SEQUENCE {
                   policyId       OBJECT IDENTIFIER,
                   classList      ClassList DEFAULT {unclassified},
                   securityCategories
                                  SET OF SecurityCategory  OPTIONAL
             }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part30 : String := "             ClassList  ::=  BIT STRING {
                   unmarked       (0),
                   unclassified   (1),
                   restricted     (2),
                   confidential   (3),
                   secret         (4),
                   topSecret      (5)
             }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part31 : String := "             SecurityCategory ::= SEQUENCE {
                   type      [0]  OBJECT IDENTIFIER,
                   value     [1] EXPLICIT  ANY DEFINED BY type
             }
             AAControls ::= SEQUENCE {
                   pathLenConstraint INTEGER (0..MAX) OPTIONAL,
                   permittedAttrs    [0] AttrSpec OPTIONAL,
                   excludedAttrs     [1] AttrSpec OPTIONAL,
                   permitUnSpecified BOOLEAN DEFAULT TRUE
             }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part32 : String := "             AttrSpec::= SEQUENCE OF OBJECT IDENTIFIER"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part33 : String := "             ACClearAttrs ::= SEQUENCE {
                   acIssuer          GeneralName,
                   acSerial          INTEGER,
                   attrs             SEQUENCE OF Attribute
             }"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part34 : String := "             ProxyInfo ::= SEQUENCE OF Targets"

/-- (RFC 3281, appendix B, erratum 302, erratum 303, erratum 1479) -/
def PKIXAttributeCertificate.part35 : String := "      END"

/-- All of it. -/
def PKIXAttributeCertificate : String := "\n\n".intercalate ([PKIXAttributeCertificate.part1, PKIXAttributeCertificate.part2, PKIXAttributeCertificate.part3, PKIXAttributeCertificate.part4, PKIXAttributeCertificate.part5, PKIXAttributeCertificate.part6, PKIXAttributeCertificate.part7, PKIXAttributeCertificate.part8, PKIXAttributeCertificate.part9, PKIXAttributeCertificate.part10, PKIXAttributeCertificate.part11, PKIXAttributeCertificate.part12, PKIXAttributeCertificate.part13, PKIXAttributeCertificate.part14, PKIXAttributeCertificate.part15, PKIXAttributeCertificate.part16, PKIXAttributeCertificate.part17, PKIXAttributeCertificate.part18, PKIXAttributeCertificate.part19, PKIXAttributeCertificate.part20, PKIXAttributeCertificate.part21, PKIXAttributeCertificate.part22, PKIXAttributeCertificate.part23, PKIXAttributeCertificate.part24, PKIXAttributeCertificate.part25, PKIXAttributeCertificate.part26, PKIXAttributeCertificate.part27, PKIXAttributeCertificate.part28, PKIXAttributeCertificate.part29, PKIXAttributeCertificate.part30, PKIXAttributeCertificate.part31, PKIXAttributeCertificate.part32, PKIXAttributeCertificate.part33, PKIXAttributeCertificate.part34, PKIXAttributeCertificate.part35])

end Crypto.Modules.Rfc3281
