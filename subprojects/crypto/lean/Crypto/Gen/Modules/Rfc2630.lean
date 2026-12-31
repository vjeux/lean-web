/-!
# The modules of RFC 2630

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc2630

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part1 : String := "CryptographicMessageSyntax
    { iso(1) member-body(2) us(840) rsadsi(113549)
      pkcs(1) pkcs-9(9) smime(16) modules(0) cms(1) }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part2 : String := "DEFINITIONS IMPLICIT TAGS ::=
BEGIN"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part3 : String := "-- EXPORTS All
-- The types and values defined in this module are exported for use in
-- the other ASN.1 modules.  Other applications may use them for their
-- own purposes."

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part4 : String := "IMPORTS"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part5 : String := "  -- Directory Information Framework (X.501)
        Name
           FROM InformationFramework { joint-iso-itu-t ds(5) modules(1)
                informationFramework(1) 3 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part6 : String := "  -- Directory Authentication Framework (X.509)
        AlgorithmIdentifier, AttributeCertificate, Certificate,
        CertificateList, CertificateSerialNumber
           FROM AuthenticationFramework { joint-iso-itu-t ds(5)
                module(1) authenticationFramework(7) 3 } ;"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part7 : String := "-- Cryptographic Message Syntax"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part8 : String := "ContentInfo ::= SEQUENCE {
  contentType ContentType,
  content [0] EXPLICIT ANY DEFINED BY contentType }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part9 : String := "ContentType ::= OBJECT IDENTIFIER"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part10 : String := "SignedData ::= SEQUENCE {
  version CMSVersion,
  digestAlgorithms DigestAlgorithmIdentifiers,
  encapContentInfo EncapsulatedContentInfo,
  certificates [0] IMPLICIT CertificateSet OPTIONAL,
  crls [1] IMPLICIT CertificateRevocationLists OPTIONAL,
  signerInfos SignerInfos }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part11 : String := "DigestAlgorithmIdentifiers ::= SET OF DigestAlgorithmIdentifier"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part12 : String := "SignerInfos ::= SET OF SignerInfo
EncapsulatedContentInfo ::= SEQUENCE {
  eContentType ContentType,
  eContent [0] EXPLICIT OCTET STRING OPTIONAL }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part13 : String := "SignerInfo ::= SEQUENCE {
  version CMSVersion,
  sid SignerIdentifier,
  digestAlgorithm DigestAlgorithmIdentifier,
  signedAttrs [0] IMPLICIT SignedAttributes OPTIONAL,
  signatureAlgorithm SignatureAlgorithmIdentifier,
  signature SignatureValue,
  unsignedAttrs [1] IMPLICIT UnsignedAttributes OPTIONAL }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part14 : String := "SignerIdentifier ::= CHOICE {
  issuerAndSerialNumber IssuerAndSerialNumber,
  subjectKeyIdentifier [0] SubjectKeyIdentifier }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part15 : String := "SignedAttributes ::= SET SIZE (1..MAX) OF Attribute"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part16 : String := "UnsignedAttributes ::= SET SIZE (1..MAX) OF Attribute"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part17 : String := "Attribute ::= SEQUENCE {
  attrType OBJECT IDENTIFIER,
  attrValues SET OF AttributeValue }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part18 : String := "AttributeValue ::= ANY"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part19 : String := "SignatureValue ::= OCTET STRING"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part20 : String := "EnvelopedData ::= SEQUENCE {
  version CMSVersion,
  originatorInfo [0] IMPLICIT OriginatorInfo OPTIONAL,
  recipientInfos RecipientInfos,
  encryptedContentInfo EncryptedContentInfo,
  unprotectedAttrs [1] IMPLICIT UnprotectedAttributes OPTIONAL }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part21 : String := "OriginatorInfo ::= SEQUENCE {
  certs [0] IMPLICIT CertificateSet OPTIONAL,
  crls [1] IMPLICIT CertificateRevocationLists OPTIONAL }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part22 : String := "RecipientInfos ::= SET OF RecipientInfo"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part23 : String := "EncryptedContentInfo ::= SEQUENCE {
  contentType ContentType,
  contentEncryptionAlgorithm ContentEncryptionAlgorithmIdentifier,
  encryptedContent [0] IMPLICIT EncryptedContent OPTIONAL }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part24 : String := "EncryptedContent ::= OCTET STRING
UnprotectedAttributes ::= SET SIZE (1..MAX) OF Attribute"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part25 : String := "RecipientInfo ::= CHOICE {
  ktri KeyTransRecipientInfo,
  kari [1] KeyAgreeRecipientInfo,
  kekri [2] KEKRecipientInfo }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part26 : String := "EncryptedKey ::= OCTET STRING"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part27 : String := "KeyTransRecipientInfo ::= SEQUENCE {
  version CMSVersion,  -- always set to 0 or 2
  rid RecipientIdentifier,
  keyEncryptionAlgorithm KeyEncryptionAlgorithmIdentifier,
  encryptedKey EncryptedKey }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part28 : String := "RecipientIdentifier ::= CHOICE {
  issuerAndSerialNumber IssuerAndSerialNumber,
  subjectKeyIdentifier [0] SubjectKeyIdentifier }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part29 : String := "KeyAgreeRecipientInfo ::= SEQUENCE {
  version CMSVersion,  -- always set to 3
  originator [0] EXPLICIT OriginatorIdentifierOrKey,
  ukm [1] EXPLICIT UserKeyingMaterial OPTIONAL,
  keyEncryptionAlgorithm KeyEncryptionAlgorithmIdentifier,
  recipientEncryptedKeys RecipientEncryptedKeys }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part30 : String := "OriginatorIdentifierOrKey ::= CHOICE {
  issuerAndSerialNumber IssuerAndSerialNumber,
  subjectKeyIdentifier [0] SubjectKeyIdentifier,
  originatorKey [1] OriginatorPublicKey }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part31 : String := "OriginatorPublicKey ::= SEQUENCE {
  algorithm AlgorithmIdentifier,
  publicKey BIT STRING }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part32 : String := "RecipientEncryptedKeys ::= SEQUENCE OF RecipientEncryptedKey"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part33 : String := "RecipientEncryptedKey ::= SEQUENCE {
  rid KeyAgreeRecipientIdentifier,
  encryptedKey EncryptedKey }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part34 : String := "KeyAgreeRecipientIdentifier ::= CHOICE {
  issuerAndSerialNumber IssuerAndSerialNumber,
  rKeyId [0] IMPLICIT RecipientKeyIdentifier }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part35 : String := "RecipientKeyIdentifier ::= SEQUENCE {
  subjectKeyIdentifier SubjectKeyIdentifier,
  date GeneralizedTime OPTIONAL,
  other OtherKeyAttribute OPTIONAL }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part36 : String := "SubjectKeyIdentifier ::= OCTET STRING"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part37 : String := "KEKRecipientInfo ::= SEQUENCE {
  version CMSVersion,  -- always set to 4
  kekid KEKIdentifier,
  keyEncryptionAlgorithm KeyEncryptionAlgorithmIdentifier,
  encryptedKey EncryptedKey }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part38 : String := "KEKIdentifier ::= SEQUENCE {
  keyIdentifier OCTET STRING,
  date GeneralizedTime OPTIONAL,
  other OtherKeyAttribute OPTIONAL }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part39 : String := "DigestedData ::= SEQUENCE {
  version CMSVersion,
  digestAlgorithm DigestAlgorithmIdentifier,
  encapContentInfo EncapsulatedContentInfo,
  digest Digest }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part40 : String := "Digest ::= OCTET STRING"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part41 : String := "EncryptedData ::= SEQUENCE {
  version CMSVersion,
  encryptedContentInfo EncryptedContentInfo,
  unprotectedAttrs [1] IMPLICIT UnprotectedAttributes OPTIONAL }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part42 : String := "AuthenticatedData ::= SEQUENCE {
  version CMSVersion,
  originatorInfo [0] IMPLICIT OriginatorInfo OPTIONAL,
  recipientInfos RecipientInfos,
  macAlgorithm MessageAuthenticationCodeAlgorithm,
  digestAlgorithm [1] DigestAlgorithmIdentifier OPTIONAL,
  encapContentInfo EncapsulatedContentInfo,
  authenticatedAttributes [2] IMPLICIT AuthAttributes OPTIONAL,
  mac MessageAuthenticationCode,
  unauthenticatedAttributes [3] IMPLICIT UnauthAttributes OPTIONAL }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part43 : String := "AuthAttributes ::= SET SIZE (1..MAX) OF Attribute"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part44 : String := "UnauthAttributes ::= SET SIZE (1..MAX) OF Attribute"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part45 : String := "MessageAuthenticationCode ::= OCTET STRING
DigestAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part46 : String := "SignatureAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part47 : String := "KeyEncryptionAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part48 : String := "ContentEncryptionAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part49 : String := "MessageAuthenticationCodeAlgorithm ::= AlgorithmIdentifier"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part50 : String := "CertificateRevocationLists ::= SET OF CertificateList"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part51 : String := "CertificateChoices ::= CHOICE {
  certificate Certificate,  -- See X.509
  extendedCertificate [0] IMPLICIT ExtendedCertificate,  -- Obsolete
  attrCert [1] IMPLICIT AttributeCertificate }  -- See X.509 & X9.57"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part52 : String := "CertificateSet ::= SET OF CertificateChoices"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part53 : String := "IssuerAndSerialNumber ::= SEQUENCE {
  issuer Name,
  serialNumber CertificateSerialNumber }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part54 : String := "CMSVersion ::= INTEGER  { v0(0), v1(1), v2(2), v3(3), v4(4) }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part55 : String := "UserKeyingMaterial ::= OCTET STRING"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part56 : String := "OtherKeyAttribute ::= SEQUENCE {
  keyAttrId OBJECT IDENTIFIER,
  keyAttr ANY DEFINED BY keyAttrId OPTIONAL }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part57 : String := "-- CMS Attributes"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part58 : String := "MessageDigest ::= OCTET STRING"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part59 : String := "SigningTime  ::= Time"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part60 : String := "Time ::= CHOICE {
  utcTime UTCTime,
  generalTime GeneralizedTime }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part61 : String := "Countersignature ::= SignerInfo"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part62 : String := "-- Algorithm Identifiers"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part63 : String := "sha-1 OBJECT IDENTIFIER ::= { iso(1) identified-organization(3)
    oiw(14) secsig(3) algorithm(2) 26 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part64 : String := "md5 OBJECT IDENTIFIER ::= { iso(1) member-body(2) us(840)
    rsadsi(113549) digestAlgorithm(2) 5 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part65 : String := "id-dsa-with-sha1 OBJECT IDENTIFIER ::=  { iso(1) member-body(2)
    us(840) x9-57 (10040) x9cm(4) 3 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part66 : String := "rsaEncryption OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs-1(1) 1 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part67 : String := "dh-public-number OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) ansi-x942(10046) number-type(2) 1 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part68 : String := "id-alg-ESDH OBJECT IDENTIFIER ::= { iso(1) member-body(2) us(840)
    rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) alg(3) 5 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part69 : String := "id-alg-CMS3DESwrap OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) alg(3) 6 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part70 : String := "id-alg-CMSRC2wrap OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) alg(3) 7 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part71 : String := "des-ede3-cbc OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) encryptionAlgorithm(3) 7 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part72 : String := "rc2-cbc OBJECT IDENTIFIER ::= { iso(1) member-body(2) us(840)
    rsadsi(113549) encryptionAlgorithm(3) 2 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part73 : String := "hMAC-SHA1 OBJECT IDENTIFIER ::= { iso(1) identified-organization(3)
    dod(6) internet(1) security(5) mechanisms(5) 8 1 2 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part74 : String := "-- Algorithm Parameters"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part75 : String := "KeyWrapAlgorithm ::= AlgorithmIdentifier"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part76 : String := "RC2wrapParameter ::= RC2ParameterVersion"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part77 : String := "RC2ParameterVersion ::= INTEGER"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part78 : String := "CBCParameter ::= IV"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part79 : String := "IV ::= OCTET STRING  -- exactly 8 octets
RC2CBCParameter ::= SEQUENCE {
  rc2ParameterVersion INTEGER,
  iv OCTET STRING  }  -- exactly 8 octets"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part80 : String := "-- Content Type Object Identifiers"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part81 : String := "id-ct-contentInfo OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16)
    ct(1) 6 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part82 : String := "id-data OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs7(7) 1 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part83 : String := "id-signedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs7(7) 2 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part84 : String := "id-envelopedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs7(7) 3 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part85 : String := "id-digestedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs7(7) 5 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part86 : String := "id-encryptedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs7(7) 6 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part87 : String := "id-ct-authData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16)
    ct(1) 2 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part88 : String := "-- Attribute Object Identifiers"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part89 : String := "id-contentType OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs9(9) 3 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part90 : String := "id-messageDigest OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs9(9) 4 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part91 : String := "id-signingTime OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs9(9) 5 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part92 : String := "id-countersignature OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs9(9) 6 }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part93 : String := "-- Obsolete Extended Certificate syntax from PKCS#6"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part94 : String := "ExtendedCertificate ::= SEQUENCE {
  extendedCertificateInfo ExtendedCertificateInfo,
  signatureAlgorithm SignatureAlgorithmIdentifier,
  signature Signature }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part95 : String := "ExtendedCertificateInfo ::= SEQUENCE {
  version CMSVersion,
  certificate Certificate,
  attributes UnauthAttributes }"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part96 : String := "Signature ::= BIT STRING"

/-- (see RFC 2630, appendix A) -/
def CryptographicMessageSyntax.part97 : String := "END"

/-- All of it. -/
def CryptographicMessageSyntax : String := "\n\n".intercalate ([CryptographicMessageSyntax.part1, CryptographicMessageSyntax.part2, CryptographicMessageSyntax.part3, CryptographicMessageSyntax.part4, CryptographicMessageSyntax.part5, CryptographicMessageSyntax.part6, CryptographicMessageSyntax.part7, CryptographicMessageSyntax.part8, CryptographicMessageSyntax.part9, CryptographicMessageSyntax.part10, CryptographicMessageSyntax.part11, CryptographicMessageSyntax.part12, CryptographicMessageSyntax.part13, CryptographicMessageSyntax.part14, CryptographicMessageSyntax.part15, CryptographicMessageSyntax.part16, CryptographicMessageSyntax.part17, CryptographicMessageSyntax.part18, CryptographicMessageSyntax.part19, CryptographicMessageSyntax.part20, CryptographicMessageSyntax.part21, CryptographicMessageSyntax.part22, CryptographicMessageSyntax.part23, CryptographicMessageSyntax.part24, CryptographicMessageSyntax.part25, CryptographicMessageSyntax.part26, CryptographicMessageSyntax.part27, CryptographicMessageSyntax.part28, CryptographicMessageSyntax.part29, CryptographicMessageSyntax.part30, CryptographicMessageSyntax.part31, CryptographicMessageSyntax.part32, CryptographicMessageSyntax.part33, CryptographicMessageSyntax.part34, CryptographicMessageSyntax.part35, CryptographicMessageSyntax.part36, CryptographicMessageSyntax.part37, CryptographicMessageSyntax.part38, CryptographicMessageSyntax.part39, CryptographicMessageSyntax.part40, CryptographicMessageSyntax.part41, CryptographicMessageSyntax.part42, CryptographicMessageSyntax.part43, CryptographicMessageSyntax.part44, CryptographicMessageSyntax.part45, CryptographicMessageSyntax.part46, CryptographicMessageSyntax.part47, CryptographicMessageSyntax.part48, CryptographicMessageSyntax.part49, CryptographicMessageSyntax.part50] ++
  [CryptographicMessageSyntax.part51, CryptographicMessageSyntax.part52, CryptographicMessageSyntax.part53, CryptographicMessageSyntax.part54, CryptographicMessageSyntax.part55, CryptographicMessageSyntax.part56, CryptographicMessageSyntax.part57, CryptographicMessageSyntax.part58, CryptographicMessageSyntax.part59, CryptographicMessageSyntax.part60, CryptographicMessageSyntax.part61, CryptographicMessageSyntax.part62, CryptographicMessageSyntax.part63, CryptographicMessageSyntax.part64, CryptographicMessageSyntax.part65, CryptographicMessageSyntax.part66, CryptographicMessageSyntax.part67, CryptographicMessageSyntax.part68, CryptographicMessageSyntax.part69, CryptographicMessageSyntax.part70, CryptographicMessageSyntax.part71, CryptographicMessageSyntax.part72, CryptographicMessageSyntax.part73, CryptographicMessageSyntax.part74, CryptographicMessageSyntax.part75, CryptographicMessageSyntax.part76, CryptographicMessageSyntax.part77, CryptographicMessageSyntax.part78, CryptographicMessageSyntax.part79, CryptographicMessageSyntax.part80, CryptographicMessageSyntax.part81, CryptographicMessageSyntax.part82, CryptographicMessageSyntax.part83, CryptographicMessageSyntax.part84, CryptographicMessageSyntax.part85, CryptographicMessageSyntax.part86, CryptographicMessageSyntax.part87, CryptographicMessageSyntax.part88, CryptographicMessageSyntax.part89, CryptographicMessageSyntax.part90, CryptographicMessageSyntax.part91, CryptographicMessageSyntax.part92, CryptographicMessageSyntax.part93, CryptographicMessageSyntax.part94, CryptographicMessageSyntax.part95, CryptographicMessageSyntax.part96, CryptographicMessageSyntax.part97])

end Crypto.Modules.Rfc2630
