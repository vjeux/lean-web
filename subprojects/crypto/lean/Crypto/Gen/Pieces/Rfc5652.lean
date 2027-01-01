/-!
# What RFC 5652 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc5652

/-- (RFC 5652, 3) -/
def section_3 : String := "      id-ct-contentInfo OBJECT IDENTIFIER ::= { iso(1) member-body(2)
         us(840) rsadsi(113549) pkcs(1) pkcs9(9) smime(16) ct(1) 6 }"

/-- (RFC 5652, 3) -/
def section_3'1.part1 : String := "      ContentInfo ::= SEQUENCE {
        contentType ContentType,
        content [0] EXPLICIT ANY DEFINED BY contentType }"

/-- (RFC 5652, 3) -/
def section_3'1.part2 : String := "      ContentType ::= OBJECT IDENTIFIER"

/-- All of it. -/
def section_3'1 : String := "\n\n".intercalate ([section_3'1.part1, section_3'1.part2])

/-- (RFC 5652, 4) -/
def section_4 : String := "      id-data OBJECT IDENTIFIER ::= { iso(1) member-body(2)
         us(840) rsadsi(113549) pkcs(1) pkcs7(7) 1 }"

/-- (RFC 5652, 5.1) -/
def section_5_1 : String := "      id-signedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
         us(840) rsadsi(113549) pkcs(1) pkcs7(7) 2 }"

/-- (RFC 5652, 5.1) -/
def section_5_1'1.part1 : String := "      SignedData ::= SEQUENCE {
        version CMSVersion,
        digestAlgorithms DigestAlgorithmIdentifiers,
        encapContentInfo EncapsulatedContentInfo,
        certificates [0] IMPLICIT CertificateSet OPTIONAL,
        crls [1] IMPLICIT RevocationInfoChoices OPTIONAL,
        signerInfos SignerInfos }"

/-- (RFC 5652, 5.1) -/
def section_5_1'1.part2 : String := "      DigestAlgorithmIdentifiers ::= SET OF DigestAlgorithmIdentifier"

/-- (RFC 5652, 5.1) -/
def section_5_1'1.part3 : String := "      SignerInfos ::= SET OF SignerInfo"

/-- All of it. -/
def section_5_1'1 : String := "\n\n".intercalate ([section_5_1'1.part1, section_5_1'1.part2, section_5_1'1.part3])

/-- (RFC 5652, 5.2) -/
def section_5_2.part1 : String := "      EncapsulatedContentInfo ::= SEQUENCE {
        eContentType ContentType,
        eContent [0] EXPLICIT OCTET STRING OPTIONAL }"

/-- (RFC 5652, 5.2) -/
def section_5_2.part2 : String := "      ContentType ::= OBJECT IDENTIFIER"

/-- All of it. -/
def section_5_2 : String := "\n\n".intercalate ([section_5_2.part1, section_5_2.part2])

/-- (RFC 5652, 5.3) -/
def section_5_3.part1 : String := "      SignerInfo ::= SEQUENCE {
        version CMSVersion,
        sid SignerIdentifier,
        digestAlgorithm DigestAlgorithmIdentifier,
        signedAttrs [0] IMPLICIT SignedAttributes OPTIONAL,
        signatureAlgorithm SignatureAlgorithmIdentifier,
        signature SignatureValue,
        unsignedAttrs [1] IMPLICIT UnsignedAttributes OPTIONAL }"

/-- (RFC 5652, 5.3) -/
def section_5_3.part2 : String := "      SignerIdentifier ::= CHOICE {
        issuerAndSerialNumber IssuerAndSerialNumber,
        subjectKeyIdentifier [0] SubjectKeyIdentifier }"

/-- (RFC 5652, 5.3) -/
def section_5_3.part3 : String := "      SignedAttributes ::= SET SIZE (1..MAX) OF Attribute"

/-- (RFC 5652, 5.3) -/
def section_5_3.part4 : String := "      UnsignedAttributes ::= SET SIZE (1..MAX) OF Attribute"

/-- (RFC 5652, 5.3) -/
def section_5_3.part5 : String := "      Attribute ::= SEQUENCE {
        attrType OBJECT IDENTIFIER,
        attrValues SET OF AttributeValue }"

/-- (RFC 5652, 5.3) -/
def section_5_3.part6 : String := "      AttributeValue ::= ANY"

/-- (RFC 5652, 5.3) -/
def section_5_3.part7 : String := "      SignatureValue ::= OCTET STRING"

/-- All of it. -/
def section_5_3 : String := "\n\n".intercalate ([section_5_3.part1, section_5_3.part2, section_5_3.part3, section_5_3.part4, section_5_3.part5, section_5_3.part6, section_5_3.part7])

/-- (RFC 5652, 6.1) -/
def section_6_1 : String := "      id-envelopedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
          us(840) rsadsi(113549) pkcs(1) pkcs7(7) 3 }"

/-- (RFC 5652, 6.1) -/
def section_6_1'1.part1 : String := "      EnvelopedData ::= SEQUENCE {
        version CMSVersion,
        originatorInfo [0] IMPLICIT OriginatorInfo OPTIONAL,
        recipientInfos RecipientInfos,
        encryptedContentInfo EncryptedContentInfo,
        unprotectedAttrs [1] IMPLICIT UnprotectedAttributes OPTIONAL }"

/-- (RFC 5652, 6.1) -/
def section_6_1'1.part2 : String := "      OriginatorInfo ::= SEQUENCE {
        certs [0] IMPLICIT CertificateSet OPTIONAL,
        crls [1] IMPLICIT RevocationInfoChoices OPTIONAL }"

/-- (RFC 5652, 6.1) -/
def section_6_1'1.part3 : String := "      RecipientInfos ::= SET SIZE (1..MAX) OF RecipientInfo"

/-- (RFC 5652, 6.1) -/
def section_6_1'1.part4 : String := "      EncryptedContentInfo ::= SEQUENCE {
        contentType ContentType,
        contentEncryptionAlgorithm ContentEncryptionAlgorithmIdentifier,
        encryptedContent [0] IMPLICIT EncryptedContent OPTIONAL }"

/-- (RFC 5652, 6.1) -/
def section_6_1'1.part5 : String := "      EncryptedContent ::= OCTET STRING"

/-- (RFC 5652, 6.1) -/
def section_6_1'1.part6 : String := "      UnprotectedAttributes ::= SET SIZE (1..MAX) OF Attribute"

/-- All of it. -/
def section_6_1'1 : String := "\n\n".intercalate ([section_6_1'1.part1, section_6_1'1.part2, section_6_1'1.part3, section_6_1'1.part4, section_6_1'1.part5, section_6_1'1.part6])

/-- (RFC 5652, 6.2) -/
def section_6_2.part1 : String := "      RecipientInfo ::= CHOICE {
        ktri KeyTransRecipientInfo,
        kari [1] KeyAgreeRecipientInfo,
        kekri [2] KEKRecipientInfo,
        pwri [3] PasswordRecipientinfo,
        ori [4] OtherRecipientInfo }"

/-- (RFC 5652, 6.2) -/
def section_6_2.part2 : String := "      EncryptedKey ::= OCTET STRING"

/-- All of it. -/
def section_6_2 : String := "\n\n".intercalate ([section_6_2.part1, section_6_2.part2])

/-- (RFC 5652, 6.2.1) -/
def section_6_2_1.part1 : String := "      KeyTransRecipientInfo ::= SEQUENCE {
        version CMSVersion,  -- always set to 0 or 2
        rid RecipientIdentifier,
        keyEncryptionAlgorithm KeyEncryptionAlgorithmIdentifier,
        encryptedKey EncryptedKey }"

/-- (RFC 5652, 6.2.1) -/
def section_6_2_1.part2 : String := "      RecipientIdentifier ::= CHOICE {
        issuerAndSerialNumber IssuerAndSerialNumber,
        subjectKeyIdentifier [0] SubjectKeyIdentifier }"

/-- All of it. -/
def section_6_2_1 : String := "\n\n".intercalate ([section_6_2_1.part1, section_6_2_1.part2])

/-- (RFC 5652, 6.2.2) -/
def section_6_2_2.part1 : String := "      KeyAgreeRecipientInfo ::= SEQUENCE {
        version CMSVersion,  -- always set to 3
        originator [0] EXPLICIT OriginatorIdentifierOrKey,
        ukm [1] EXPLICIT UserKeyingMaterial OPTIONAL,
        keyEncryptionAlgorithm KeyEncryptionAlgorithmIdentifier,
        recipientEncryptedKeys RecipientEncryptedKeys }"

/-- (RFC 5652, 6.2.2) -/
def section_6_2_2.part2 : String := "      OriginatorIdentifierOrKey ::= CHOICE {
        issuerAndSerialNumber IssuerAndSerialNumber,
        subjectKeyIdentifier [0] SubjectKeyIdentifier,
        originatorKey [1] OriginatorPublicKey }"

/-- (RFC 5652, 6.2.2) -/
def section_6_2_2.part3 : String := "      OriginatorPublicKey ::= SEQUENCE {
        algorithm AlgorithmIdentifier,
        publicKey BIT STRING }"

/-- (RFC 5652, 6.2.2) -/
def section_6_2_2.part4 : String := "      RecipientEncryptedKeys ::= SEQUENCE OF RecipientEncryptedKey"

/-- (RFC 5652, 6.2.2) -/
def section_6_2_2.part5 : String := "      RecipientEncryptedKey ::= SEQUENCE {
        rid KeyAgreeRecipientIdentifier,
        encryptedKey EncryptedKey }"

/-- (RFC 5652, 6.2.2) -/
def section_6_2_2.part6 : String := "      KeyAgreeRecipientIdentifier ::= CHOICE {
        issuerAndSerialNumber IssuerAndSerialNumber,
        rKeyId [0] IMPLICIT RecipientKeyIdentifier }"

/-- (RFC 5652, 6.2.2) -/
def section_6_2_2.part7 : String := "      RecipientKeyIdentifier ::= SEQUENCE {
        subjectKeyIdentifier SubjectKeyIdentifier,
        date GeneralizedTime OPTIONAL,
        other OtherKeyAttribute OPTIONAL }"

/-- (RFC 5652, 6.2.2) -/
def section_6_2_2.part8 : String := "      SubjectKeyIdentifier ::= OCTET STRING"

/-- All of it. -/
def section_6_2_2 : String := "\n\n".intercalate ([section_6_2_2.part1, section_6_2_2.part2, section_6_2_2.part3, section_6_2_2.part4, section_6_2_2.part5, section_6_2_2.part6, section_6_2_2.part7, section_6_2_2.part8])

/-- (RFC 5652, 6.2.3) -/
def section_6_2_3.part1 : String := "      KEKRecipientInfo ::= SEQUENCE {
        version CMSVersion,  -- always set to 4
        kekid KEKIdentifier,
        keyEncryptionAlgorithm KeyEncryptionAlgorithmIdentifier,
        encryptedKey EncryptedKey }"

/-- (RFC 5652, 6.2.3) -/
def section_6_2_3.part2 : String := "      KEKIdentifier ::= SEQUENCE {
        keyIdentifier OCTET STRING,
        date GeneralizedTime OPTIONAL,
        other OtherKeyAttribute OPTIONAL }"

/-- All of it. -/
def section_6_2_3 : String := "\n\n".intercalate ([section_6_2_3.part1, section_6_2_3.part2])

/-- (RFC 5652, 6.2.4) -/
def section_6_2_4 : String := "      PasswordRecipientInfo ::= SEQUENCE {
        version CMSVersion,   -- Always set to 0
        keyDerivationAlgorithm [0] KeyDerivationAlgorithmIdentifier
                                     OPTIONAL,
        keyEncryptionAlgorithm KeyEncryptionAlgorithmIdentifier,
        encryptedKey EncryptedKey }"

/-- (RFC 5652, 6.2.5) -/
def section_6_2_5 : String := "      OtherRecipientInfo ::= SEQUENCE {
        oriType OBJECT IDENTIFIER,
        oriValue ANY DEFINED BY oriType }"

/-- (RFC 5652, 7) -/
def section_7 : String := "      id-digestedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
          us(840) rsadsi(113549) pkcs(1) pkcs7(7) 5 }"

/-- (RFC 5652, 7) -/
def section_7'1.part1 : String := "      DigestedData ::= SEQUENCE {
        version CMSVersion,
        digestAlgorithm DigestAlgorithmIdentifier,
        encapContentInfo EncapsulatedContentInfo,
        digest Digest }"

/-- (RFC 5652, 7) -/
def section_7'1.part2 : String := "      Digest ::= OCTET STRING"

/-- All of it. -/
def section_7'1 : String := "\n\n".intercalate ([section_7'1.part1, section_7'1.part2])

/-- (RFC 5652, 8) -/
def section_8 : String := "      id-encryptedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
          us(840) rsadsi(113549) pkcs(1) pkcs7(7) 6 }"

/-- (RFC 5652, 8) -/
def section_8'1 : String := "      EncryptedData ::= SEQUENCE {
        version CMSVersion,
        encryptedContentInfo EncryptedContentInfo,
        unprotectedAttrs [1] IMPLICIT UnprotectedAttributes OPTIONAL }"

/-- (RFC 5652, 9.1) -/
def section_9_1 : String := "      id-ct-authData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
         us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16)
         ct(1) 2 }"

/-- (RFC 5652, 9.1) -/
def section_9_1'1.part1 : String := "      AuthenticatedData ::= SEQUENCE {
        version CMSVersion,
        originatorInfo [0] IMPLICIT OriginatorInfo OPTIONAL,
        recipientInfos RecipientInfos,
        macAlgorithm MessageAuthenticationCodeAlgorithm,
        digestAlgorithm [1] DigestAlgorithmIdentifier OPTIONAL,
        encapContentInfo EncapsulatedContentInfo,
        authAttrs [2] IMPLICIT AuthAttributes OPTIONAL,
        mac MessageAuthenticationCode,
        unauthAttrs [3] IMPLICIT UnauthAttributes OPTIONAL }"

/-- (RFC 5652, 9.1) -/
def section_9_1'1.part2 : String := "      AuthAttributes ::= SET SIZE (1..MAX) OF Attribute"

/-- (RFC 5652, 9.1) -/
def section_9_1'1.part3 : String := "      UnauthAttributes ::= SET SIZE (1..MAX) OF Attribute"

/-- (RFC 5652, 9.1) -/
def section_9_1'1.part4 : String := "      MessageAuthenticationCode ::= OCTET STRING"

/-- All of it. -/
def section_9_1'1 : String := "\n\n".intercalate ([section_9_1'1.part1, section_9_1'1.part2, section_9_1'1.part3, section_9_1'1.part4])

/-- (RFC 5652, 10.1.1) -/
def section_10_1_1 : String := "      DigestAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (RFC 5652, 10.1.2) -/
def section_10_1_2 : String := "      SignatureAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (RFC 5652, 10.1.3) -/
def section_10_1_3 : String := "      KeyEncryptionAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (RFC 5652, 10.1.4) -/
def section_10_1_4 : String := "      ContentEncryptionAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (RFC 5652, 10.1.5) -/
def section_10_1_5 : String := "      MessageAuthenticationCodeAlgorithm ::= AlgorithmIdentifier"

/-- (RFC 5652, 10.1.6) -/
def section_10_1_6 : String := "      KeyDerivationAlgorithmIdentifier ::= AlgorithmIdentifier"

/-- (RFC 5652, 10.2.1) -/
def section_10_2_1.part1 : String := "      RevocationInfoChoices ::= SET OF RevocationInfoChoice"

/-- (RFC 5652, 10.2.1) -/
def section_10_2_1.part2 : String := "      RevocationInfoChoice ::= CHOICE {
        crl CertificateList,
        other [1] IMPLICIT OtherRevocationInfoFormat }"

/-- (RFC 5652, 10.2.1) -/
def section_10_2_1.part3 : String := "      OtherRevocationInfoFormat ::= SEQUENCE {
        otherRevInfoFormat OBJECT IDENTIFIER,
        otherRevInfo ANY DEFINED BY otherRevInfoFormat }"

/-- All of it. -/
def section_10_2_1 : String := "\n\n".intercalate ([section_10_2_1.part1, section_10_2_1.part2, section_10_2_1.part3])

/-- (RFC 5652, 10.2.2) -/
def section_10_2_2.part1 : String := "      CertificateChoices ::= CHOICE {
       certificate Certificate,
       extendedCertificate [0] IMPLICIT ExtendedCertificate, -- Obsolete
       v1AttrCert [1] IMPLICIT AttributeCertificateV1,       -- Obsolete
       v2AttrCert [2] IMPLICIT AttributeCertificateV2,
       other [3] IMPLICIT OtherCertificateFormat }"

/-- (RFC 5652, 10.2.2) -/
def section_10_2_2.part2 : String := "      OtherCertificateFormat ::= SEQUENCE {
        otherCertFormat OBJECT IDENTIFIER,
        otherCert ANY DEFINED BY otherCertFormat }"

/-- All of it. -/
def section_10_2_2 : String := "\n\n".intercalate ([section_10_2_2.part1, section_10_2_2.part2])

/-- (RFC 5652, 10.2.3) -/
def section_10_2_3 : String := "      CertificateSet ::= SET OF CertificateChoices"

/-- (RFC 5652, 10.2.4) -/
def section_10_2_4.part1 : String := "      IssuerAndSerialNumber ::= SEQUENCE {
        issuer Name,
        serialNumber CertificateSerialNumber }"

/-- (RFC 5652, 10.2.4) -/
def section_10_2_4.part2 : String := "      CertificateSerialNumber ::= INTEGER"

/-- All of it. -/
def section_10_2_4 : String := "\n\n".intercalate ([section_10_2_4.part1, section_10_2_4.part2])

/-- (RFC 5652, 10.2.5) -/
def section_10_2_5 : String := "      CMSVersion ::= INTEGER
                     { v0(0), v1(1), v2(2), v3(3), v4(4), v5(5) }"

/-- (RFC 5652, 10.2.6) -/
def section_10_2_6 : String := "      UserKeyingMaterial ::= OCTET STRING"

/-- (RFC 5652, 10.2.7) -/
def section_10_2_7 : String := "      OtherKeyAttribute ::= SEQUENCE {
        keyAttrId OBJECT IDENTIFIER,
        keyAttr ANY DEFINED BY keyAttrId OPTIONAL }"

/-- (RFC 5652, 11.1) -/
def section_11_1 : String := "      id-contentType OBJECT IDENTIFIER ::= { iso(1) member-body(2)
          us(840) rsadsi(113549) pkcs(1) pkcs9(9) 3 }"

/-- (RFC 5652, 11.1) -/
def section_11_1'1 : String := "      ContentType ::= OBJECT IDENTIFIER"

/-- (RFC 5652, 11.2) -/
def section_11_2 : String := "      id-messageDigest OBJECT IDENTIFIER ::= { iso(1) member-body(2)
          us(840) rsadsi(113549) pkcs(1) pkcs9(9) 4 }"

/-- (RFC 5652, 11.2) -/
def section_11_2'1 : String := "      MessageDigest ::= OCTET STRING"

/-- (RFC 5652, 11.3) -/
def section_11_3 : String := "      id-signingTime OBJECT IDENTIFIER ::= { iso(1) member-body(2)
          us(840) rsadsi(113549) pkcs(1) pkcs9(9) 5 }"

/-- (RFC 5652, 11.3) -/
def section_11_3'1.part1 : String := "      SigningTime ::= Time"

/-- (RFC 5652, 11.3) -/
def section_11_3'1.part2 : String := "      Time ::= CHOICE {
        utcTime UTCTime,
        generalizedTime GeneralizedTime }"

/-- All of it. -/
def section_11_3'1 : String := "\n\n".intercalate ([section_11_3'1.part1, section_11_3'1.part2])

/-- (RFC 5652, 11.4) -/
def section_11_4 : String := "      id-countersignature OBJECT IDENTIFIER ::= { iso(1) member-body(2)
          us(840) rsadsi(113549) pkcs(1) pkcs9(9) 6 }"

/-- (RFC 5652, 11.4) -/
def section_11_4'1 : String := "      Countersignature ::= SignerInfo"

end Crypto.Pieces.Rfc5652
