/-!
# What RFC 7292 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc7292

/-- (RFC 7292, 4) -/
def section_4.part1 : String := "   PFX ::= SEQUENCE {
       version     INTEGER {v3(3)}(v3,...),
       authSafe    ContentInfo,
       macData     MacData OPTIONAL
   }"

/-- (RFC 7292, 4) -/
def section_4.part2 : String := "   MacData ::= SEQUENCE {
       mac         DigestInfo,
       macSalt     OCTET STRING,
       iterations  INTEGER DEFAULT 1
       -- Note: The default is for historical reasons and its
       --       use is deprecated.
   }"

/-- All of it. -/
def section_4 : String := "\n\n".intercalate ([section_4.part1, section_4.part2])

/-- (RFC 7292, 4.1) -/
def section_4_1 : String := "   AuthenticatedSafe ::= SEQUENCE OF ContentInfo
       -- Data if unencrypted
       -- EncryptedData if password-encrypted
       -- EnvelopedData if public key-encrypted"

/-- (RFC 7292, 4.2) -/
def section_4_2.part1 : String := " SafeContents ::= SEQUENCE OF SafeBag"

/-- (RFC 7292, 4.2) -/
def section_4_2.part2 : String := " SafeBag ::= SEQUENCE {
     bagId          BAG-TYPE.&id ({PKCS12BagSet}),
     bagValue       [0] EXPLICIT BAG-TYPE.&Type({PKCS12BagSet}{@bagId}),
     bagAttributes  SET OF PKCS12Attribute OPTIONAL
 }"

/-- (RFC 7292, 4.2) -/
def section_4_2.part3 : String := " PKCS12Attribute ::= SEQUENCE {
     attrId      ATTRIBUTE.&id ({PKCS12AttrSet}),
     attrValues  SET OF ATTRIBUTE.&Type ({PKCS12AttrSet}{@attrId})
 } -- This type is compatible with the X.500 type 'Attribute'"

/-- (RFC 7292, 4.2) -/
def section_4_2.part4 : String := " PKCS12AttrSet ATTRIBUTE ::= {
     friendlyName | -- from PKCS #9 [23]
     localKeyId,    -- from PKCS #9
     ... -- Other attributes are allowed
 }"

/-- All of it. -/
def section_4_2 : String := "\n\n".intercalate ([section_4_2.part1, section_4_2.part2, section_4_2.part3, section_4_2.part4])

/-- (RFC 7292, 4.2) -/
def section_4_2'1.part1 : String := "   bagtypes OBJECT IDENTIFIER ::= {pkcs-12 10 1}"

/-- (RFC 7292, 4.2) -/
def section_4_2'1.part2 : String := "   BAG-TYPE ::= TYPE-IDENTIFIER"

/-- (RFC 7292, 4.2) -/
def section_4_2'1.part3 : String := "   keyBag BAG-TYPE ::=
       {KeyBag IDENTIFIED BY {bagtypes 1}}
   pkcs8ShroudedKeyBag BAG-TYPE ::=
       {PKCS8ShroudedKeyBag IDENTIFIED BY {bagtypes 2}}
   certBag BAG-TYPE ::=
       {CertBag IDENTIFIED BY {bagtypes 3}}
   crlBag BAG-TYPE ::=
       {CRLBag IDENTIFIED BY {bagtypes 4}}
   secretBag BAG-TYPE ::=
       {SecretBag IDENTIFIED BY {bagtypes 5}}
   safeContentsBag BAG-TYPE ::=
       {SafeContents IDENTIFIED BY {bagtypes 6}}"

/-- (RFC 7292, 4.2) -/
def section_4_2'1.part4 : String := "   PKCS12BagSet BAG-TYPE ::= {
       keyBag |
       pkcs8ShroudedKeyBag |
       certBag |
       crlBag |
       secretBag |
       safeContentsBag,
       ... -- For future extensions
   }"

/-- All of it. -/
def section_4_2'1 : String := "\n\n".intercalate ([section_4_2'1.part1, section_4_2'1.part2, section_4_2'1.part3, section_4_2'1.part4])

/-- (RFC 7292, 4.2.1) -/
def section_4_2_1 : String := "   KeyBag ::= PrivateKeyInfo"

/-- (RFC 7292, 4.2.2) -/
def section_4_2_2 : String := "   PKCS8ShroudedKeyBag ::= EncryptedPrivateKeyInfo"

/-- (RFC 7292, 4.2.3) -/
def section_4_2_3.part1 : String := "   CertBag ::= SEQUENCE {
       certId      BAG-TYPE.&id   ({CertTypes}),
       certValue   [0] EXPLICIT BAG-TYPE.&Type ({CertTypes}{@certId})
   }"

/-- (RFC 7292, 4.2.3) -/
def section_4_2_3.part2 : String := "   x509Certificate BAG-TYPE ::=
       {OCTET STRING IDENTIFIED BY {certTypes 1}}
       -- DER-encoded X.509 certificate stored in OCTET STRING
   sdsiCertificate BAG-TYPE ::=
       {IA5String IDENTIFIED BY {certTypes 2}}
       -- Base64-encoded SDSI certificate stored in IA5String"

/-- (RFC 7292, 4.2.3) -/
def section_4_2_3.part3 : String := "   CertTypes BAG-TYPE ::= {
       x509Certificate |
       sdsiCertificate,
       ... -- For future extensions
   }"

/-- All of it. -/
def section_4_2_3 : String := "\n\n".intercalate ([section_4_2_3.part1, section_4_2_3.part2, section_4_2_3.part3])

/-- (RFC 7292, 4.2.4) -/
def section_4_2_4.part1 : String := "   CRLBag ::= SEQUENCE {
       crlId      BAG-TYPE.&id  ({CRLTypes}),
       crlValue  [0] EXPLICIT BAG-TYPE.&Type ({CRLTypes}{@crlId})
   }"

/-- (RFC 7292, 4.2.4) -/
def section_4_2_4.part2 : String := "   x509CRL BAG-TYPE ::=
       {OCTET STRING IDENTIFIED BY {crlTypes 1}}
       -- DER-encoded X.509 CRL stored in OCTET STRING"

/-- (RFC 7292, 4.2.4) -/
def section_4_2_4.part3 : String := "   CRLTypes BAG-TYPE ::= {
       x509CRL,
       ... -- For future extensions
   }"

/-- All of it. -/
def section_4_2_4 : String := "\n\n".intercalate ([section_4_2_4.part1, section_4_2_4.part2, section_4_2_4.part3])

/-- (RFC 7292, 4.2.5) -/
def section_4_2_5.part1 : String := "   SecretBag ::= SEQUENCE {
       secretTypeId   BAG-TYPE.&id ({SecretTypes}),
       secretValue    [0] EXPLICIT BAG-TYPE.&Type ({SecretTypes}
                          {@secretTypeId})
   }"

/-- (RFC 7292, 4.2.5) -/
def section_4_2_5.part2 : String := "   SecretTypes BAG-TYPE ::= {
       ... -- For future extensions
   }"

/-- All of it. -/
def section_4_2_5 : String := "\n\n".intercalate ([section_4_2_5.part1, section_4_2_5.part2])

/-- (RFC 7292, appendix C, erratum 5795) -/
def section_C : String := "pkcs-12PbeIds                    OBJECT IDENTIFIER ::= {pkcs-12 1}
pbeWithSHAAnd128BitRC4           OBJECT IDENTIFIER ::= {pkcs-12PbeIds 1}
pbeWithSHAAnd40BitRC4            OBJECT IDENTIFIER ::= {pkcs-12PbeIds 2}
pbeWithSHAAnd3-KeyTripleDES-CBC  OBJECT IDENTIFIER ::= {pkcs-12PbeIds 3}
pbeWithSHAAnd2-KeyTripleDES-CBC  OBJECT IDENTIFIER ::= {pkcs-12PbeIds 4}
pbeWithSHAAnd128BitRC2-CBC       OBJECT IDENTIFIER ::= {pkcs-12PbeIds 5}
pbewithSHAAnd40BitRC2-CBC        OBJECT IDENTIFIER ::= {pkcs-12PbeIds 6}"

/-- (RFC 7292, appendix C, erratum 5795) -/
def section_C'1 : String := "   Pkcs-12PbeParams ::= SEQUENCE {
       salt        OCTET STRING,
       iterations  INTEGER
   }"

end Crypto.Pieces.Rfc7292
