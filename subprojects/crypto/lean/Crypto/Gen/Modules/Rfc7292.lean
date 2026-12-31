/-!
# The modules of RFC 7292

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc7292

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part1 : String := " PKCS-12 {
     iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-12(12)
     modules(0) pkcs-12(1)}"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part2 : String := " -- PKCS #12 v1.1 ASN.1 Module
 -- Revised October 27, 2012"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part3 : String := " -- This module has been checked for conformance with the ASN.1 standard
 -- by the OSS ASN.1 Tools"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part4 : String := " DEFINITIONS IMPLICIT TAGS ::="

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part5 : String := " BEGIN"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part6 : String := " -- EXPORTS ALL
 -- All types and values defined in this module are exported for use
 -- in other ASN.1 modules."

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part7 : String := " IMPORTS"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part8 : String := " informationFramework
     FROM UsefulDefinitions {joint-iso-itu-t(2) ds(5) module(1)
                             usefulDefinitions(0) 3}"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part9 : String := " ATTRIBUTE
     FROM InformationFramework informationFramework"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part10 : String := " ContentInfo, DigestInfo
     FROM PKCS-7 {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
                  pkcs-7(7) modules(0) pkcs-7(1)}"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part11 : String := " PrivateKeyInfo, EncryptedPrivateKeyInfo
     FROM PKCS-8 {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
                  pkcs-8(8) modules(1) pkcs-8(1)}"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part12 : String := " pkcs-9, friendlyName, localKeyId, certTypes, crlTypes
     FROM PKCS-9 {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
                  pkcs-9(9) modules(0) pkcs-9(1)};"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part13 : String := " -- ============================
 -- Object identifiers
 -- ============================"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part14 : String := " rsadsi  OBJECT IDENTIFIER ::= {iso(1) member-body(2) us(840)
                                rsadsi(113549)}
 pkcs    OBJECT IDENTIFIER ::= {rsadsi pkcs(1)}
 pkcs-12 OBJECT IDENTIFIER ::= {pkcs 12}
 pkcs-12PbeIds OBJECT IDENTIFIER ::= {pkcs-12 1}
 pbeWithSHAAnd128BitRC4          OBJECT IDENTIFIER ::= {pkcs-12PbeIds 1}
 pbeWithSHAAnd40BitRC4           OBJECT IDENTIFIER ::= {pkcs-12PbeIds 2}
 pbeWithSHAAnd3-KeyTripleDES-CBC OBJECT IDENTIFIER ::= {pkcs-12PbeIds 3}
 pbeWithSHAAnd2-KeyTripleDES-CBC OBJECT IDENTIFIER ::= {pkcs-12PbeIds 4}
 pbeWithSHAAnd128BitRC2-CBC      OBJECT IDENTIFIER ::= {pkcs-12PbeIds 5}
 pbewithSHAAnd40BitRC2-CBC       OBJECT IDENTIFIER ::= {pkcs-12PbeIds 6}"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part15 : String := " bagtypes OBJECT IDENTIFIER ::= {pkcs-12 10 1}"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part16 : String := " -- ============================
 -- The PFX PDU
 -- ============================"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part17 : String := " PFX ::= SEQUENCE {
     version    INTEGER {v3(3)}(v3,...),
     authSafe   ContentInfo,
     macData    MacData OPTIONAL
 }"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part18 : String := " MacData ::= SEQUENCE {
     mac        DigestInfo,
     macSalt    OCTET STRING,
     iterations INTEGER DEFAULT 1
     -- Note: The default is for historical reasons and its use is
     -- deprecated.
 }
 AuthenticatedSafe ::= SEQUENCE OF ContentInfo
     -- Data if unencrypted
     -- EncryptedData if password-encrypted
     -- EnvelopedData if public key-encrypted"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part19 : String := " SafeContents ::= SEQUENCE OF SafeBag"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part20 : String := " SafeBag ::= SEQUENCE {
     bagId         BAG-TYPE.&id ({PKCS12BagSet}),
     bagValue      [0] EXPLICIT BAG-TYPE.&Type({PKCS12BagSet}{@bagId}),
     bagAttributes SET OF PKCS12Attribute OPTIONAL
 }"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part21 : String := " -- ============================
 -- Bag types
 -- ============================"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part22 : String := " keyBag BAG-TYPE ::=
     {KeyBag              IDENTIFIED BY {bagtypes 1}}
 pkcs8ShroudedKeyBag BAG-TYPE ::=
     {PKCS8ShroudedKeyBag IDENTIFIED BY {bagtypes 2}}
 certBag BAG-TYPE ::=
     {CertBag             IDENTIFIED BY {bagtypes 3}}
 crlBag BAG-TYPE ::=
     {CRLBag              IDENTIFIED BY {bagtypes 4}}
 secretBag BAG-TYPE ::=
     {SecretBag           IDENTIFIED BY {bagtypes 5}}
 safeContentsBag BAG-TYPE ::=
     {SafeContents        IDENTIFIED BY {bagtypes 6}}"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part23 : String := " PKCS12BagSet BAG-TYPE ::= {
     keyBag |
     pkcs8ShroudedKeyBag |
     certBag |
     crlBag |
     secretBag |
     safeContentsBag,
     ... -- For future extensions
 }"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part24 : String := " BAG-TYPE ::= TYPE-IDENTIFIER"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part25 : String := " -- KeyBag
 KeyBag ::= PrivateKeyInfo"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part26 : String := " -- Shrouded KeyBag
 PKCS8ShroudedKeyBag ::= EncryptedPrivateKeyInfo"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part27 : String := " -- CertBag
 CertBag ::= SEQUENCE {
     certId    BAG-TYPE.&id   ({CertTypes}),
     certValue [0] EXPLICIT BAG-TYPE.&Type ({CertTypes}{@certId})
 }"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part28 : String := " x509Certificate BAG-TYPE ::=
     {OCTET STRING IDENTIFIED BY {certTypes 1}}
     -- DER-encoded X.509 certificate stored in OCTET STRING
 sdsiCertificate BAG-TYPE ::=
     {IA5String IDENTIFIED BY {certTypes 2}}
     -- Base64-encoded SDSI certificate stored in IA5String"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part29 : String := " CertTypes BAG-TYPE ::= {
     x509Certificate |
     sdsiCertificate,
     ... -- For future extensions
 }"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part30 : String := " -- CRLBag
 CRLBag ::= SEQUENCE {
     crlId     BAG-TYPE.&id ({CRLTypes}),
     crlValue [0] EXPLICIT BAG-TYPE.&Type ({CRLTypes}{@crlId})
 }"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part31 : String := " x509CRL BAG-TYPE ::=
     {OCTET STRING IDENTIFIED BY {crlTypes 1}}
     -- DER-encoded X.509 CRL stored in OCTET STRING"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part32 : String := " CRLTypes BAG-TYPE ::= {
     x509CRL,
     ... -- For future extensions
 }"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part33 : String := " -- Secret Bag
 SecretBag ::= SEQUENCE {
     secretTypeId  BAG-TYPE.&id ({SecretTypes}),
     secretValue   [0] EXPLICIT BAG-TYPE.&Type ({SecretTypes}
                                                {@secretTypeId})
 }"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part34 : String := " SecretTypes BAG-TYPE ::= {
     ... -- For future extensions
 }"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part35 : String := " -- ============================
 -- Attributes
 -- ============================
 PKCS12Attribute ::= SEQUENCE {
     attrId      ATTRIBUTE.&id ({PKCS12AttrSet}),
     attrValues  SET OF ATTRIBUTE.&Type ({PKCS12AttrSet}{@attrId})
 } -- This type is compatible with the X.500 type 'Attribute'"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part36 : String := " PKCS12AttrSet ATTRIBUTE ::= {
     friendlyName |
     localKeyId,
     ... -- Other attributes are allowed
 }"

/-- (RFC 7292, appendix D, erratum 7257) -/
def PKCS_12.part37 : String := " END"

/-- All of it. -/
def PKCS_12 : String := "\n\n".intercalate ([PKCS_12.part1, PKCS_12.part2, PKCS_12.part3, PKCS_12.part4, PKCS_12.part5, PKCS_12.part6, PKCS_12.part7, PKCS_12.part8, PKCS_12.part9, PKCS_12.part10, PKCS_12.part11, PKCS_12.part12, PKCS_12.part13, PKCS_12.part14, PKCS_12.part15, PKCS_12.part16, PKCS_12.part17, PKCS_12.part18, PKCS_12.part19, PKCS_12.part20, PKCS_12.part21, PKCS_12.part22, PKCS_12.part23, PKCS_12.part24, PKCS_12.part25, PKCS_12.part26, PKCS_12.part27, PKCS_12.part28, PKCS_12.part29, PKCS_12.part30, PKCS_12.part31, PKCS_12.part32, PKCS_12.part33, PKCS_12.part34, PKCS_12.part35, PKCS_12.part36, PKCS_12.part37])

end Crypto.Modules.Rfc7292
