/-!
# The modules of RFC 5652

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc5652

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part1 : String := "   CryptographicMessageSyntax2004
     { iso(1) member-body(2) us(840) rsadsi(113549)
       pkcs(1) pkcs-9(9) smime(16) modules(0) cms-2004(24) }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::=
   BEGIN"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part3 : String := "   -- EXPORTS All
   -- The types and values defined in this module are exported for use
   -- in the other ASN.1 modules.  Other applications may use them for
   -- their own purposes."

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part4 : String := "   IMPORTS"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part5 : String := "     -- Imports from RFC 5280 [PROFILE], Appendix A.1
           AlgorithmIdentifier, Certificate, CertificateList,
           CertificateSerialNumber, Name
              FROM PKIX1Explicit88
                   { iso(1) identified-organization(3) dod(6)
                     internet(1) security(5) mechanisms(5) pkix(7)
                     mod(0) pkix1-explicit(18) }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part6 : String := "     -- Imports from RFC 3281 [ACPROFILE], Appendix B
           AttributeCertificate
              FROM PKIXAttributeCertificate
                   { iso(1) identified-organization(3) dod(6)
                     internet(1) security(5) mechanisms(5) pkix(7)
                     mod(0) attribute-cert(12) }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part7 : String := "     -- Imports from Appendix B of this document
           AttributeCertificateV1
              FROM AttributeCertificateVersion1
                   { iso(1) member-body(2) us(840) rsadsi(113549)
                     pkcs(1) pkcs-9(9) smime(16) modules(0)
                     v1AttrCert(15) } ;"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part8 : String := "   -- Cryptographic Message Syntax"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part9 : String := "   ContentInfo ::= SEQUENCE {
     contentType ContentType,
     content [0] EXPLICIT ANY DEFINED BY contentType }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part10 : String := "   ContentType ::= OBJECT IDENTIFIER
   SignedData ::= SEQUENCE {
     version CMSVersion,
     digestAlgorithms DigestAlgorithmIdentifiers,
     encapContentInfo EncapsulatedContentInfo,
     certificates [0] IMPLICIT CertificateSet OPTIONAL,
     crls [1] IMPLICIT RevocationInfoChoices OPTIONAL,
     signerInfos SignerInfos }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part11 : String := "   DigestAlgorithmIdentifiers ::= SET OF DigestAlgorithmIdentifier"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part12 : String := "   SignerInfos ::= SET OF SignerInfo"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part13 : String := "   EncapsulatedContentInfo ::= SEQUENCE {
     eContentType ContentType,
     eContent [0] EXPLICIT OCTET STRING OPTIONAL }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part14 : String := "   SignerInfo ::= SEQUENCE {
     version CMSVersion,
     sid SignerIdentifier,
     digestAlgorithm DigestAlgorithmIdentifier,
     signedAttrs [0] IMPLICIT SignedAttributes OPTIONAL,
     signatureAlgorithm SignatureAlgorithmIdentifier,
     signature SignatureValue,
     unsignedAttrs [1] IMPLICIT UnsignedAttributes OPTIONAL }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part15 : String := "   SignerIdentifier ::= CHOICE {
     issuerAndSerialNumber IssuerAndSerialNumber,
     subjectKeyIdentifier [0] SubjectKeyIdentifier }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part16 : String := "   SignedAttributes ::= SET SIZE (1..MAX) OF Attribute"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part17 : String := "   UnsignedAttributes ::= SET SIZE (1..MAX) OF Attribute"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part18 : String := "   Attribute ::= SEQUENCE {
     attrType OBJECT IDENTIFIER,
     attrValues SET OF AttributeValue }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part19 : String := "   AttributeValue ::= ANY"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part20 : String := "   SignatureValue ::= OCTET STRING"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part21 : String := "   EnvelopedData ::= SEQUENCE {
     version CMSVersion,
     originatorInfo [0] IMPLICIT OriginatorInfo OPTIONAL,
     recipientInfos RecipientInfos,
     encryptedContentInfo EncryptedContentInfo,
     unprotectedAttrs [1] IMPLICIT UnprotectedAttributes OPTIONAL }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part22 : String := "   OriginatorInfo ::= SEQUENCE {
     certs [0] IMPLICIT CertificateSet OPTIONAL,
     crls [1] IMPLICIT RevocationInfoChoices OPTIONAL }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part23 : String := "   RecipientInfos ::= SET SIZE (1..MAX) OF RecipientInfo"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part24 : String := "   EncryptedContentInfo ::= SEQUENCE {
     contentType ContentType,
     contentEncryptionAlgorithm ContentEncryptionAlgorithmIdentifier,
     encryptedContent [0] IMPLICIT EncryptedContent OPTIONAL }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part25 : String := "   EncryptedContent ::= OCTET STRING"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part26 : String := "   UnprotectedAttributes ::= SET SIZE (1..MAX) OF Attribute"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part27 : String := "   RecipientInfo ::= CHOICE {
     ktri KeyTransRecipientInfo,
     kari [1] KeyAgreeRecipientInfo,
     kekri [2] KEKRecipientInfo,
     pwri [3] PasswordRecipientInfo,
     ori [4] OtherRecipientInfo }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part28 : String := "   EncryptedKey ::= OCTET STRING"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part29 : String := "   KeyTransRecipientInfo ::= SEQUENCE {
     version CMSVersion,  -- always set to 0 or 2
     rid RecipientIdentifier,
     keyEncryptionAlgorithm KeyEncryptionAlgorithmIdentifier,
     encryptedKey EncryptedKey }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part30 : String := "   RecipientIdentifier ::= CHOICE {
     issuerAndSerialNumber IssuerAndSerialNumber,
     subjectKeyIdentifier [0] SubjectKeyIdentifier }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part31 : String := "   KeyAgreeRecipientInfo ::= SEQUENCE {
     version CMSVersion,  -- always set to 3
     originator [0] EXPLICIT OriginatorIdentifierOrKey,
     ukm [1] EXPLICIT UserKeyingMaterial OPTIONAL,
     keyEncryptionAlgorithm KeyEncryptionAlgorithmIdentifier,
     recipientEncryptedKeys RecipientEncryptedKeys }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part32 : String := "   OriginatorIdentifierOrKey ::= CHOICE {
     issuerAndSerialNumber IssuerAndSerialNumber,
     subjectKeyIdentifier [0] SubjectKeyIdentifier,
     originatorKey [1] OriginatorPublicKey }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part33 : String := "   OriginatorPublicKey ::= SEQUENCE {
     algorithm AlgorithmIdentifier,
     publicKey BIT STRING }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part34 : String := "   RecipientEncryptedKeys ::= SEQUENCE OF RecipientEncryptedKey"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part35 : String := "   RecipientEncryptedKey ::= SEQUENCE {
     rid KeyAgreeRecipientIdentifier,
     encryptedKey EncryptedKey }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part36 : String := "   KeyAgreeRecipientIdentifier ::= CHOICE {
     issuerAndSerialNumber IssuerAndSerialNumber,
     rKeyId [0] IMPLICIT RecipientKeyIdentifier }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part37 : String := "   RecipientKeyIdentifier ::= SEQUENCE {
     subjectKeyIdentifier SubjectKeyIdentifier,
     date GeneralizedTime OPTIONAL,
     other OtherKeyAttribute OPTIONAL }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part38 : String := "   SubjectKeyIdentifier ::= OCTET STRING"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part39 : String := "   KEKRecipientInfo ::= SEQUENCE {
     version CMSVersion,  -- always set to 4
     kekid KEKIdentifier,
     keyEncryptionAlgorithm KeyEncryptionAlgorithmIdentifier,
     encryptedKey EncryptedKey }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part40 : String := "   KEKIdentifier ::= SEQUENCE {
     keyIdentifier OCTET STRING,
     date GeneralizedTime OPTIONAL,
     other OtherKeyAttribute OPTIONAL }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part41 : String := "   PasswordRecipientInfo ::= SEQUENCE {
     version CMSVersion,   -- always set to 0
     keyDerivationAlgorithm [0] KeyDerivationAlgorithmIdentifier
                                OPTIONAL,
     keyEncryptionAlgorithm KeyEncryptionAlgorithmIdentifier,
     encryptedKey EncryptedKey }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part42 : String := "   OtherRecipientInfo ::= SEQUENCE {
     oriType OBJECT IDENTIFIER,
     oriValue ANY DEFINED BY oriType }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part43 : String := "   DigestedData ::= SEQUENCE {
     version CMSVersion,
     digestAlgorithm DigestAlgorithmIdentifier,
     encapContentInfo EncapsulatedContentInfo,
     digest Digest }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part44 : String := "   Digest ::= OCTET STRING"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part45 : String := "   EncryptedData ::= SEQUENCE {
     version CMSVersion,
     encryptedContentInfo EncryptedContentInfo,
     unprotectedAttrs [1] IMPLICIT UnprotectedAttributes OPTIONAL }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part46 : String := "   AuthenticatedData ::= SEQUENCE {
     version CMSVersion,
     originatorInfo [0] IMPLICIT OriginatorInfo OPTIONAL,
     recipientInfos RecipientInfos,
     macAlgorithm MessageAuthenticationCodeAlgorithm,
     digestAlgorithm [1] DigestAlgorithmIdentifier OPTIONAL,
     encapContentInfo EncapsulatedContentInfo,
     authAttrs [2] IMPLICIT AuthAttributes OPTIONAL,
     mac MessageAuthenticationCode,
     unauthAttrs [3] IMPLICIT UnauthAttributes OPTIONAL }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part47 : String := "   AuthAttributes ::= SET SIZE (1..MAX) OF Attribute"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part48 : String := "   UnauthAttributes ::= SET SIZE (1..MAX) OF Attribute"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part49 : String := "   MessageAuthenticationCode ::= OCTET STRING"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part50 : String := "   DigestAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part51 : String := "   SignatureAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part52 : String := "   KeyEncryptionAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part53 : String := "   ContentEncryptionAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part54 : String := "   MessageAuthenticationCodeAlgorithm ::= AlgorithmIdentifier"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part55 : String := "   KeyDerivationAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part56 : String := "   RevocationInfoChoices ::= SET OF RevocationInfoChoice"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part57 : String := "   RevocationInfoChoice ::= CHOICE {
     crl CertificateList,
     other [1] IMPLICIT OtherRevocationInfoFormat }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part58 : String := "   OtherRevocationInfoFormat ::= SEQUENCE {
     otherRevInfoFormat OBJECT IDENTIFIER,
     otherRevInfo ANY DEFINED BY otherRevInfoFormat }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part59 : String := "   CertificateChoices ::= CHOICE {
     certificate Certificate,
     extendedCertificate [0] IMPLICIT ExtendedCertificate,  -- Obsolete
     v1AttrCert [1] IMPLICIT AttributeCertificateV1,        -- Obsolete
     v2AttrCert [2] IMPLICIT AttributeCertificateV2,
     other [3] IMPLICIT OtherCertificateFormat }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part60 : String := "   AttributeCertificateV2 ::= AttributeCertificate"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part61 : String := "   OtherCertificateFormat ::= SEQUENCE {
     otherCertFormat OBJECT IDENTIFIER,
     otherCert ANY DEFINED BY otherCertFormat }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part62 : String := "   CertificateSet ::= SET OF CertificateChoices"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part63 : String := "   IssuerAndSerialNumber ::= SEQUENCE {
     issuer Name,
     serialNumber CertificateSerialNumber }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part64 : String := "   CMSVersion ::= INTEGER  { v0(0), v1(1), v2(2), v3(3), v4(4), v5(5) }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part65 : String := "   UserKeyingMaterial ::= OCTET STRING"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part66 : String := "   OtherKeyAttribute ::= SEQUENCE {
     keyAttrId OBJECT IDENTIFIER,
     keyAttr ANY DEFINED BY keyAttrId OPTIONAL }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part67 : String := "   -- Content Type Object Identifiers"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part68 : String := "   id-ct-contentInfo OBJECT IDENTIFIER ::= { iso(1) member-body(2)
       us(840) rsadsi(113549) pkcs(1) pkcs9(9) smime(16) ct(1) 6 }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part69 : String := "   id-data OBJECT IDENTIFIER ::= { iso(1) member-body(2)
       us(840) rsadsi(113549) pkcs(1) pkcs7(7) 1 }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part70 : String := "   id-signedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
       us(840) rsadsi(113549) pkcs(1) pkcs7(7) 2 }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part71 : String := "   id-envelopedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
       us(840) rsadsi(113549) pkcs(1) pkcs7(7) 3 }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part72 : String := "   id-digestedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
       us(840) rsadsi(113549) pkcs(1) pkcs7(7) 5 }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part73 : String := "   id-encryptedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
       us(840) rsadsi(113549) pkcs(1) pkcs7(7) 6 }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part74 : String := "   id-ct-authData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
       us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) ct(1) 2 }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part75 : String := "   -- The CMS Attributes"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part76 : String := "   MessageDigest ::= OCTET STRING"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part77 : String := "   SigningTime  ::= Time"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part78 : String := "   Time ::= CHOICE {
     utcTime UTCTime,
     generalTime GeneralizedTime }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part79 : String := "   Countersignature ::= SignerInfo"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part80 : String := "   -- Attribute Object Identifiers"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part81 : String := "   id-contentType OBJECT IDENTIFIER ::= { iso(1) member-body(2)
       us(840) rsadsi(113549) pkcs(1) pkcs9(9) 3 }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part82 : String := "   id-messageDigest OBJECT IDENTIFIER ::= { iso(1) member-body(2)
       us(840) rsadsi(113549) pkcs(1) pkcs9(9) 4 }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part83 : String := "   id-signingTime OBJECT IDENTIFIER ::= { iso(1) member-body(2)
       us(840) rsadsi(113549) pkcs(1) pkcs9(9) 5 }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part84 : String := "   id-countersignature OBJECT IDENTIFIER ::= { iso(1) member-body(2)
       us(840) rsadsi(113549) pkcs(1) pkcs9(9) 6 }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part85 : String := "   -- Obsolete Extended Certificate syntax from PKCS #6"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part86 : String := "   ExtendedCertificateOrCertificate ::= CHOICE {
     certificate Certificate,
     extendedCertificate [0] IMPLICIT ExtendedCertificate }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part87 : String := "   ExtendedCertificate ::= SEQUENCE {
     extendedCertificateInfo ExtendedCertificateInfo,
     signatureAlgorithm SignatureAlgorithmIdentifier,
     signature Signature }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part88 : String := "   ExtendedCertificateInfo ::= SEQUENCE {
     version CMSVersion,
     certificate Certificate,
     attributes UnauthAttributes }"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part89 : String := "   Signature ::= BIT STRING"

/-- (RFC 5652, 12.1) -/
def CryptographicMessageSyntax2004.part90 : String := "   END"

/-- All of it. -/
def CryptographicMessageSyntax2004 : String := "\n\n".intercalate ([CryptographicMessageSyntax2004.part1, CryptographicMessageSyntax2004.part2, CryptographicMessageSyntax2004.part3, CryptographicMessageSyntax2004.part4, CryptographicMessageSyntax2004.part5, CryptographicMessageSyntax2004.part6, CryptographicMessageSyntax2004.part7, CryptographicMessageSyntax2004.part8, CryptographicMessageSyntax2004.part9, CryptographicMessageSyntax2004.part10, CryptographicMessageSyntax2004.part11, CryptographicMessageSyntax2004.part12, CryptographicMessageSyntax2004.part13, CryptographicMessageSyntax2004.part14, CryptographicMessageSyntax2004.part15, CryptographicMessageSyntax2004.part16, CryptographicMessageSyntax2004.part17, CryptographicMessageSyntax2004.part18, CryptographicMessageSyntax2004.part19, CryptographicMessageSyntax2004.part20, CryptographicMessageSyntax2004.part21, CryptographicMessageSyntax2004.part22, CryptographicMessageSyntax2004.part23, CryptographicMessageSyntax2004.part24, CryptographicMessageSyntax2004.part25, CryptographicMessageSyntax2004.part26, CryptographicMessageSyntax2004.part27, CryptographicMessageSyntax2004.part28, CryptographicMessageSyntax2004.part29, CryptographicMessageSyntax2004.part30, CryptographicMessageSyntax2004.part31, CryptographicMessageSyntax2004.part32, CryptographicMessageSyntax2004.part33, CryptographicMessageSyntax2004.part34, CryptographicMessageSyntax2004.part35, CryptographicMessageSyntax2004.part36, CryptographicMessageSyntax2004.part37, CryptographicMessageSyntax2004.part38, CryptographicMessageSyntax2004.part39, CryptographicMessageSyntax2004.part40, CryptographicMessageSyntax2004.part41, CryptographicMessageSyntax2004.part42, CryptographicMessageSyntax2004.part43, CryptographicMessageSyntax2004.part44, CryptographicMessageSyntax2004.part45, CryptographicMessageSyntax2004.part46, CryptographicMessageSyntax2004.part47, CryptographicMessageSyntax2004.part48, CryptographicMessageSyntax2004.part49, CryptographicMessageSyntax2004.part50] ++
  [CryptographicMessageSyntax2004.part51, CryptographicMessageSyntax2004.part52, CryptographicMessageSyntax2004.part53, CryptographicMessageSyntax2004.part54, CryptographicMessageSyntax2004.part55, CryptographicMessageSyntax2004.part56, CryptographicMessageSyntax2004.part57, CryptographicMessageSyntax2004.part58, CryptographicMessageSyntax2004.part59, CryptographicMessageSyntax2004.part60, CryptographicMessageSyntax2004.part61, CryptographicMessageSyntax2004.part62, CryptographicMessageSyntax2004.part63, CryptographicMessageSyntax2004.part64, CryptographicMessageSyntax2004.part65, CryptographicMessageSyntax2004.part66, CryptographicMessageSyntax2004.part67, CryptographicMessageSyntax2004.part68, CryptographicMessageSyntax2004.part69, CryptographicMessageSyntax2004.part70, CryptographicMessageSyntax2004.part71, CryptographicMessageSyntax2004.part72, CryptographicMessageSyntax2004.part73, CryptographicMessageSyntax2004.part74, CryptographicMessageSyntax2004.part75, CryptographicMessageSyntax2004.part76, CryptographicMessageSyntax2004.part77, CryptographicMessageSyntax2004.part78, CryptographicMessageSyntax2004.part79, CryptographicMessageSyntax2004.part80, CryptographicMessageSyntax2004.part81, CryptographicMessageSyntax2004.part82, CryptographicMessageSyntax2004.part83, CryptographicMessageSyntax2004.part84, CryptographicMessageSyntax2004.part85, CryptographicMessageSyntax2004.part86, CryptographicMessageSyntax2004.part87, CryptographicMessageSyntax2004.part88, CryptographicMessageSyntax2004.part89, CryptographicMessageSyntax2004.part90])

/-- (RFC 5652, 12.2) -/
def AttributeCertificateVersion1.part1 : String := "   AttributeCertificateVersion1
       { iso(1) member-body(2) us(840) rsadsi(113549)
         pkcs(1) pkcs-9(9) smime(16) modules(0) v1AttrCert(15) }"

/-- (RFC 5652, 12.2) -/
def AttributeCertificateVersion1.part2 : String := "   DEFINITIONS EXPLICIT TAGS ::=
   BEGIN"

/-- (RFC 5652, 12.2) -/
def AttributeCertificateVersion1.part3 : String := "   -- EXPORTS All"

/-- (RFC 5652, 12.2) -/
def AttributeCertificateVersion1.part4 : String := "   IMPORTS"

/-- (RFC 5652, 12.2) -/
def AttributeCertificateVersion1.part5 : String := "     -- Imports from RFC 5280 [PROFILE], Appendix A.1
           AlgorithmIdentifier, Attribute, CertificateSerialNumber,
           Extensions, UniqueIdentifier
              FROM PKIX1Explicit88
                   { iso(1) identified-organization(3) dod(6)
                     internet(1) security(5) mechanisms(5) pkix(7)
                     mod(0) pkix1-explicit(18) }"

/-- (RFC 5652, 12.2) -/
def AttributeCertificateVersion1.part6 : String := "     -- Imports from RFC 5280 [PROFILE], Appendix A.2
           GeneralNames
              FROM PKIX1Implicit88
                   { iso(1) identified-organization(3) dod(6)
                     internet(1) security(5) mechanisms(5) pkix(7)
                     mod(0) pkix1-implicit(19) }"

/-- (RFC 5652, 12.2) -/
def AttributeCertificateVersion1.part7 : String := "     -- Imports from RFC 3281 [ACPROFILE], Appendix B
           AttCertValidityPeriod, IssuerSerial
              FROM PKIXAttributeCertificate
                   { iso(1) identified-organization(3) dod(6)
                     internet(1) security(5) mechanisms(5) pkix(7)
                     mod(0) attribute-cert(12) } ;"

/-- (RFC 5652, 12.2) -/
def AttributeCertificateVersion1.part8 : String := "   -- Definition extracted from X.509-1997 [X.509-97], but
   -- different type names are used to avoid collisions."

/-- (RFC 5652, 12.2) -/
def AttributeCertificateVersion1.part9 : String := "   AttributeCertificateV1 ::= SEQUENCE {
     acInfo AttributeCertificateInfoV1,
     signatureAlgorithm AlgorithmIdentifier,
     signature BIT STRING }"

/-- (RFC 5652, 12.2) -/
def AttributeCertificateVersion1.part10 : String := "   AttributeCertificateInfoV1 ::= SEQUENCE {
     version AttCertVersionV1 DEFAULT v1,
     subject CHOICE {
       baseCertificateID [0] IssuerSerial,"

/-- (RFC 5652, 12.2) -/
def AttributeCertificateVersion1.part11 : String := "         -- associated with a Public Key Certificate
       subjectName [1] GeneralNames },"

/-- (RFC 5652, 12.2) -/
def AttributeCertificateVersion1.part12 : String := "         -- associated with a name
     issuer GeneralNames,
     signature AlgorithmIdentifier,
     serialNumber CertificateSerialNumber,
     attCertValidityPeriod AttCertValidityPeriod,
     attributes SEQUENCE OF Attribute,
     issuerUniqueID UniqueIdentifier OPTIONAL,
     extensions Extensions OPTIONAL }"

/-- (RFC 5652, 12.2) -/
def AttributeCertificateVersion1.part13 : String := "   AttCertVersionV1 ::= INTEGER { v1(0) }"

/-- (RFC 5652, 12.2) -/
def AttributeCertificateVersion1.part14 : String := "   END"

/-- All of it. -/
def AttributeCertificateVersion1 : String := "\n\n".intercalate ([AttributeCertificateVersion1.part1, AttributeCertificateVersion1.part2, AttributeCertificateVersion1.part3, AttributeCertificateVersion1.part4, AttributeCertificateVersion1.part5, AttributeCertificateVersion1.part6, AttributeCertificateVersion1.part7, AttributeCertificateVersion1.part8, AttributeCertificateVersion1.part9, AttributeCertificateVersion1.part10, AttributeCertificateVersion1.part11, AttributeCertificateVersion1.part12, AttributeCertificateVersion1.part13, AttributeCertificateVersion1.part14])

end Crypto.Modules.Rfc5652
