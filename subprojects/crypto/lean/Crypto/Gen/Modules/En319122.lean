import Crypto.Asn1.Lexical

/-!
# The modules of EN 319 122-1

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.En319122

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part1 : List Asn1.Item := [
  .name "ETSI-CAdES-ExplicitSyntax97", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")", .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")",
  .name "id-mod", .sign "(", .number "0", .sign ")", .name "cades-explicit97", .sign "(", .number "1", .sign ")", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part2 : List Asn1.Item := [
  .name "DEFINITIONS", .name "EXPLICIT", .name "TAGS", .sign "::=",
  .name "BEGIN"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part3 : List Asn1.Item := [
  .name "IMPORTS"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part4 : List Asn1.Item := [
  .name "ContentInfo", .sign ",", .name "ContentType", .sign ",", .name "id-data", .sign ",", .name "id-signedData", .sign ",", .name "SignedData", .sign ",", .name "EncapsulatedContentInfo", .sign ",",
  .name "SignerInfo", .sign ",", .name "id-contentType", .sign ",", .name "id-messageDigest", .sign ",", .name "MessageDigest", .sign ",", .name "id-signingTime", .sign ",", .name "SigningTime", .sign ",",
  .name "id-countersignature", .sign ",", .name "Countersignature", .sign ",", .name "RevocationInfoChoices", .sign ",", .name "Attribute",
  .name "FROM", .name "CryptographicMessageSyntax-2010",
  .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")", .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")",
  .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "modules", .sign "(", .number "0", .sign ")", .name "id-mod-cms-2009", .sign "(", .number "58", .sign ")", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part5 : List Asn1.Item := [
  .name "id-aa-signingCertificate", .sign ",", .name "SigningCertificate", .sign ",", .name "IssuerSerial", .sign ",", .name "id-aa-contentReference", .sign ",",
  .name "ContentReference", .sign ",", .name "id-aa-contentIdentifier", .sign ",", .name "ContentIdentifier", .sign ",", .name "id-aa-signingCertificateV2", .sign ",",
  .name "SigningCertificateV2",
  .name "FROM", .name "ExtendedSecurityServices-2009",
  .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")", .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")",
  .name "smime", .sign "(", .number "16", .sign ")", .name "modules", .sign "(", .number "0", .sign ")", .name "id-mod-ess-2006-02", .sign "(", .number "42", .sign ")", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part6 : List Asn1.Item := [
  .name "Certificate", .sign ",", .name "AlgorithmIdentifier", .sign ",", .name "CertificateList", .sign ",", .name "Name",
  .name "FROM", .name "PKIX1Explicit-2009",
  .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "identified-organization", .sign "(", .number "3", .sign ")", .name "dod", .sign "(", .number "6", .sign ")", .name "internet", .sign "(", .number "1", .sign ")", .name "security", .sign "(", .number "5", .sign ")", .name "mechanisms", .sign "(", .number "5", .sign ")",
  .name "pkix", .sign "(", .number "7", .sign ")", .name "id-mod", .sign "(", .number "0", .sign ")", .name "id-mod-pkix1-explicit-02", .sign "(", .number "51", .sign ")", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part7 : List Asn1.Item := [
  .name "GeneralNames", .sign ",", .name "GeneralName", .sign ",", .name "PolicyInformation",
  .name "FROM", .name "PKIX1Implicit-2009",
  .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "identified-organization", .sign "(", .number "3", .sign ")", .name "dod", .sign "(", .number "6", .sign ")", .name "internet", .sign "(", .number "1", .sign ")", .name "security", .sign "(", .number "5", .sign ")", .name "mechanisms", .sign "(", .number "5", .sign ")",
  .name "pkix", .sign "(", .number "7", .sign ")", .name "id-mod", .sign "(", .number "0", .sign ")", .name "id-mod-pkix1-implicit-02", .sign "(", .number "59", .sign ")", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part8 : List Asn1.Item := [
  .name "AttributeCertificate",
  .name "FROM", .name "PKIXAttributeCertificate-2009",
  .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "identified-organization", .sign "(", .number "3", .sign ")", .name "dod", .sign "(", .number "6", .sign ")", .name "internet", .sign "(", .number "1", .sign ")", .name "security", .sign "(", .number "5", .sign ")",
  .name "mechanisms", .sign "(", .number "5", .sign ")", .name "pkix", .sign "(", .number "7", .sign ")", .name "id-mod", .sign "(", .number "0", .sign ")", .name "id-mod-attribute-cert-02", .sign "(", .number "47", .sign ")", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part9 : List Asn1.Item := [
  .name "BasicOCSPResponse", .sign ",", .name "ResponderID",
  .name "FROM", .name "OCSP-2013-08",
  .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "identified-organization", .sign "(", .number "3", .sign ")", .name "dod", .sign "(", .number "6", .sign ")", .name "internet", .sign "(", .number "1", .sign ")", .name "security", .sign "(", .number "5", .sign ")",
  .name "mechanisms", .sign "(", .number "5", .sign ")", .name "pkix", .sign "(", .number "7", .sign ")", .name "id-mod", .sign "(", .number "0", .sign ")", .name "id-mod-ocsp-2013-08", .sign "(", .number "82", .sign ")", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part10 : List Asn1.Item := [
  .name "TimeStampToken",
  .name "FROM", .name "PKIXTSP"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part11 : List Asn1.Item := [
  .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "identified-organization", .sign "(", .number "3", .sign ")", .name "dod", .sign "(", .number "6", .sign ")", .name "internet", .sign "(", .number "1", .sign ")", .name "security", .sign "(", .number "5", .sign ")",
  .name "mechanisms", .sign "(", .number "5", .sign ")", .name "pkix", .sign "(", .number "7", .sign ")", .name "id-mod", .sign "(", .number "0", .sign ")", .name "id-mod-tsp", .sign "(", .number "13", .sign ")", .sign "}",
  .name "DirectoryString", .sign "{", .sign "}",
  .name "FROM", .name "SelectedAttributeTypes",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "selectedAttributeTypes", .sign "(", .number "5", .sign ")", .number "6", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part12 : List Asn1.Item := [
  .sign ";"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part13 : List Asn1.Item := [
  .name "id-etsi-es-attributes", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")", .name "etsi", .sign "(", .number "0", .sign ")",
  .name "electronic-signature-standard", .sign "(", .number "1733", .sign ")", .name "attributes", .sign "(", .number "2", .sign ")", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part14 : List Asn1.Item := [
  .name "id-etsi-cades-attributes", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")", .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")", .name "attributes", .sign "(", .number "1", .sign ")", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part15 : List Asn1.Item := [
  .name "id-etsi-cades-spq", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")", .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")", .name "id-spq", .sign "(", .number "2", .sign ")", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part16 : List Asn1.Item := [
  .name "id-etsi-cades-mod", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")", .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")", .name "id-mod", .sign "(", .number "0", .sign ")", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part17 : List Asn1.Item := [
  .name "id-aa-ets-commitmentType", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "16", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part18 : List Asn1.Item := [
  .name "CommitmentTypeIndication", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "commitmentTypeId", .name "CommitmentTypeIdentifier", .sign ",",
  .name "commitmentTypeQualifier", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "CommitmentTypeQualifier", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part19 : List Asn1.Item := [
  .name "CommitmentTypeIdentifier", .sign "::=", .name "OBJECT", .name "IDENTIFIER"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part20 : List Asn1.Item := [
  .name "CommitmentTypeQualifier", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "commitmentQualifierId", .name "COMMITMENT-QUALIFIER", .sign ".", .field "id", .sign ",",
  .name "qualifier", .name "COMMITMENT-QUALIFIER", .sign ".", .field "Qualifier", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part21 : List Asn1.Item := [
  .name "COMMITMENT-QUALIFIER", .sign "::=", .name "CLASS", .sign "{",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign ",",
  .field "Qualifier", .name "OPTIONAL", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "COMMITMENT-QUALIFIER-ID", .field "id",
  .sign "[", .name "COMMITMENT-TYPE", .field "Qualifier", .sign "]", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part22 : List Asn1.Item := [
  .name "id-aa-ets-mimeType", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")", .name "etsi", .sign "(", .number "0", .sign ")",
  .name "electronic-signature-standard", .sign "(", .number "1733", .sign ")", .name "attributes", .sign "(", .number "2", .sign ")", .number "1", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part23 : List Asn1.Item := [
  .name "MimeType", .sign "::=", .name "UTF8String"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part24 : List Asn1.Item := [
  .name "id-aa-ets-signerLocation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "17", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part25 : List Asn1.Item := [
  .name "SignerLocation", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "countryName", .sign "[", .number "0", .sign "]", .name "DirectoryString", .name "OPTIONAL", .sign ",",
  .name "localityName", .sign "[", .number "1", .sign "]", .name "DirectoryString", .name "OPTIONAL", .sign ",",
  .name "postalAddress", .sign "[", .number "2", .sign "]", .name "PostalAddress", .name "OPTIONAL",
  .sign "}",
  .name "PostalAddress", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .number "6", .sign ")", .name "OF", .name "DirectoryString"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part26 : List Asn1.Item := [
  .name "id-aa-ets-signerAttrV2", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")",
  .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")", .name "attributes", .sign "(", .number "1", .sign ")", .number "1", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part27 : List Asn1.Item := [
  .name "SignerAttributeV2", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "claimedAttributes", .sign "[", .number "0", .sign "]", .name "ClaimedAttributes", .name "OPTIONAL", .sign ",",
  .name "certifiedAttributesV2", .sign "[", .number "1", .sign "]", .name "CertifiedAttributesV2", .name "OPTIONAL", .sign ",",
  .name "signedAssertions", .sign "[", .number "2", .sign "]", .name "SignedAssertions", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part28 : List Asn1.Item := [
  .name "ClaimedAttributes", .sign "::=", .name "SEQUENCE", .name "OF", .name "Attribute"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part29 : List Asn1.Item := [
  .name "CertifiedAttributesV2", .sign "::=", .name "SEQUENCE", .name "OF", .name "CHOICE", .sign "{",
  .name "attributeCertificate", .sign "[", .number "0", .sign "]", .name "AttributeCertificate", .sign ",",
  .name "otherAttributeCertificate", .sign "[", .number "1", .sign "]", .name "OtherAttributeCertificate",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part30 : List Asn1.Item := [
  .name "OtherAttributeCertificate", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "otherAttributeCertID", .name "OTHER-ATTRIBUTE-CERT", .sign ".", .field "id", .sign ",",
  .name "otherAttributeCert", .name "OTHER-ATTRIBUTE-CERT", .sign ".", .field "OtherAttributeCert", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part31 : List Asn1.Item := [
  .name "OTHER-ATTRIBUTE-CERT", .sign "::=", .name "CLASS", .sign "{",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign ",",
  .field "OtherAttributeCert", .name "OPTIONAL", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "OTHER-ATTRIBUTE-CERT-ID", .field "id",
  .sign "[", .name "OTHER-ATTRIBUTE-CERT-TYPE", .field "OtherAttributeCert", .sign "]", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part32 : List Asn1.Item := [
  .name "SignedAssertions", .sign "::=", .name "SEQUENCE", .name "OF", .name "SignedAssertion"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part33 : List Asn1.Item := [
  .name "SignedAssertion", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "signedAssertionID", .name "SIGNED-ASSERTION", .sign ".", .field "id", .sign ",",
  .name "signedAssertion", .name "SIGNED-ASSERTION", .sign ".", .field "Assertion", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part34 : List Asn1.Item := [
  .name "SIGNED-ASSERTION", .sign "::=", .name "CLASS", .sign "{",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign ",",
  .field "Assertion", .name "OPTIONAL", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "SIGNED-ASSERTION-ID", .field "id",
  .sign "[", .name "SIGNED-ASSERTION-TYPE", .field "Assertion", .sign "]", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part35 : List Asn1.Item := [
  .name "id-aa-ets-claimedSAML", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")",
  .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")", .name "attributes", .sign "(", .number "1", .sign ")", .number "2", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part36 : List Asn1.Item := [
  .name "ClaimedSAMLAssertion", .sign "::=", .name "OCTET", .name "STRING"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part37 : List Asn1.Item := [
  .name "id-aa-ets-contentTimestamp", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "20", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part38 : List Asn1.Item := [
  .name "ContentTimestamp", .sign "::=", .name "TimeStampToken"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part39 : List Asn1.Item := [
  .name "id-aa-ets-sigPolicyId", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")", .name "us", .sign "(", .number "840", .sign ")",
  .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "15", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part40 : List Asn1.Item := [
  .name "SignaturePolicyIdentifier", .sign "::=", .name "CHOICE", .sign "{",
  .name "signaturePolicyId", .name "SignaturePolicyId", .sign ",",
  .name "signaturePolicyImplied", .name "SignaturePolicyImplied",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part41 : List Asn1.Item := [
  .name "SignaturePolicyId", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "sigPolicyId", .name "SigPolicyId", .sign ",",
  .name "sigPolicyHash", .name "SigPolicyHash", .sign ",",
  .name "sigPolicyQualifiers", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "SigPolicyQualifierInfo", .name "OPTIONAL"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part42 : List Asn1.Item := [
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part43 : List Asn1.Item := [
  .name "SignaturePolicyImplied", .sign "::=", .name "NULL"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part44 : List Asn1.Item := [
  .name "SigPolicyId", .sign "::=", .name "OBJECT", .name "IDENTIFIER"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part45 : List Asn1.Item := [
  .name "SigPolicyHash", .sign "::=", .name "OtherHashAlgAndValue"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part46 : List Asn1.Item := [
  .name "OtherHashAlgAndValue", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "hashAlgorithm", .name "AlgorithmIdentifier", .sign ",",
  .name "hashValue", .name "OtherHashValue", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part47 : List Asn1.Item := [
  .name "OtherHashValue", .sign "::=", .name "OCTET", .name "STRING"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part48 : List Asn1.Item := [
  .name "SigPolicyQualifierInfo", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "sigPolicyQualifierId", .name "SIG-POLICY-QUALIFIER", .sign ".", .field "id", .sign "(", .sign "{", .name "SupportedSigPolicyQualifiers", .sign "}", .sign ")", .sign ",",
  .name "qualifier", .name "SIG-POLICY-QUALIFIER", .sign ".", .field "Qualifier",
  .sign "(", .sign "{", .name "SupportedSigPolicyQualifiers", .sign "}", .sign "{", .sign "@", .name "sigPolicyQualifierId", .sign "}", .sign ")", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part49 : List Asn1.Item := [
  .name "SupportedSigPolicyQualifiers", .name "SIG-POLICY-QUALIFIER", .sign "::=", .sign "{", .name "noticeToUser", .sign "|",
  .name "pointerToSigPolSpec", .sign "|", .name "sigPolDocSpecification", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part50 : List Asn1.Item := [
  .name "SIG-POLICY-QUALIFIER", .sign "::=", .name "CLASS", .sign "{",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign ",",
  .field "Qualifier", .name "OPTIONAL", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "SIG-POLICY-QUALIFIER-ID", .field "id",
  .sign "[", .name "SIG-QUALIFIER-TYPE", .field "Qualifier", .sign "]", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part51 : List Asn1.Item := [
  .name "noticeToUser", .name "SIG-POLICY-QUALIFIER", .sign "::=", .sign "{",
  .name "SIG-POLICY-QUALIFIER-ID", .name "id-spq-ets-unotice", .name "SIG-QUALIFIER-TYPE", .name "SPUserNotice", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part52 : List Asn1.Item := [
  .name "pointerToSigPolSpec", .name "SIG-POLICY-QUALIFIER", .sign "::=", .sign "{",
  .name "SIG-POLICY-QUALIFIER-ID", .name "id-spq-ets-uri", .name "SIG-QUALIFIER-TYPE", .name "SPuri", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part53 : List Asn1.Item := [
  .name "sigPolDocSpecification", .name "SIG-POLICY-QUALIFIER", .sign "::=", .sign "{",
  .name "SIG-POLICY-QUALIFIER-ID", .name "id-spq-ets-docspec", .name "SIG-QUALIFIER-TYPE", .name "SPDocSpecification", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part54 : List Asn1.Item := [
  .name "id-spq-ets-uri", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")",
  .name "member-body", .sign "(", .number "2", .sign ")", .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs9", .sign "(", .number "9", .sign ")",
  .name "smime", .sign "(", .number "16", .sign ")", .name "id-spq", .sign "(", .number "5", .sign ")", .number "1", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part55 : List Asn1.Item := [
  .name "SPuri", .sign "::=", .name "IA5String"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part56 : List Asn1.Item := [
  .name "id-spq-ets-unotice", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")",
  .name "member-body", .sign "(", .number "2", .sign ")", .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs9", .sign "(", .number "9", .sign ")",
  .name "smime", .sign "(", .number "16", .sign ")", .name "id-spq", .sign "(", .number "5", .sign ")", .number "2", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part57 : List Asn1.Item := [
  .name "SPUserNotice", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "noticeRef", .name "NoticeReference", .name "OPTIONAL", .sign ",",
  .name "explicitText", .name "DisplayText", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part58 : List Asn1.Item := [
  .name "NoticeReference", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "organization", .name "DisplayText", .sign ",",
  .name "noticeNumbers", .name "SEQUENCE", .name "OF", .name "INTEGER",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part59 : List Asn1.Item := [
  .name "DisplayText", .sign "::=", .name "CHOICE", .sign "{",
  .name "visibleString", .name "VisibleString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .number "200", .sign ")", .sign ")", .sign ",",
  .name "bmpString", .name "BMPString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .number "200", .sign ")", .sign ")", .sign ",",
  .name "utf8String", .name "UTF8String", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .number "200", .sign ")", .sign ")",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part60 : List Asn1.Item := [
  .name "id-spq-ets-docspec", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")",
  .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")", .name "id-spq", .sign "(", .number "2", .sign ")", .number "1", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part61 : List Asn1.Item := [
  .name "SPDocSpecification", .sign "::=", .name "CHOICE", .sign "{",
  .name "oid", .name "OBJECT", .name "IDENTIFIER", .sign ",",
  .name "uri", .name "IA5String",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part62 : List Asn1.Item := [
  .name "id-aa-ets-sigPolicyStore", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")",
  .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")", .name "attributes", .sign "(", .number "1", .sign ")", .number "3", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part63 : List Asn1.Item := [
  .name "SignaturePolicyStore", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "spDocSpec", .name "SPDocSpecification", .sign ",",
  .name "spDocument", .name "SignaturePolicyDocument",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part64 : List Asn1.Item := [
  .name "SignaturePolicyDocument", .sign "::=", .name "CHOICE", .sign "{",
  .name "sigPolicyEncoded", .name "OCTET", .name "STRING", .sign ",",
  .name "sigPolicyLocalURI", .name "IA5String",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part65 : List Asn1.Item := [
  .name "id-aa-signatureTimeStampToken", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "14", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part66 : List Asn1.Item := [
  .name "SignatureTimeStampToken", .sign "::=", .name "TimeStampToken"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part67 : List Asn1.Item := [
  .name "id-aa-ATSHashIndex-v3", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")",
  .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")", .name "attributes", .sign "(", .number "1", .sign ")", .number "5", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part68 : List Asn1.Item := [
  .name "ATSHashIndexV3", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "hashIndAlgorithm", .name "AlgorithmIdentifier", .sign ",",
  .name "certificatesHashIndex", .name "SEQUENCE", .name "OF", .name "OCTET", .name "STRING", .sign ",",
  .name "crlsHashIndex", .name "SEQUENCE", .name "OF", .name "OCTET", .name "STRING", .sign ",",
  .name "unsignedAttrValuesHashIndex", .name "SEQUENCE", .name "OF", .name "OCTET", .name "STRING",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part69 : List Asn1.Item := [
  .name "id-aa-ets-archiveTimestampV3", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")",
  .name "etsi", .sign "(", .number "0", .sign ")", .name "electronic-signature-standard", .sign "(", .number "1733", .sign ")", .name "attributes", .sign "(", .number "2", .sign ")", .number "4", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part70 : List Asn1.Item := [
  .name "ArchiveTimeStampToken", .sign "::=", .name "TimeStampToken"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part71 : List Asn1.Item := [
  .name "id-aa-ets-certificateRefs", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "21", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part72 : List Asn1.Item := [
  .name "CompleteCertificateRefs", .sign "::=", .name "SEQUENCE", .name "OF", .name "OtherCertID"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part73 : List Asn1.Item := [
  .name "OtherCertID", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "otherCertHash", .name "OtherHash", .sign ",",
  .name "issuerSerial", .name "IssuerSerial", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part74 : List Asn1.Item := [
  .name "OtherHash", .sign "::=", .name "CHOICE", .sign "{",
  .name "sha1Hash", .name "OtherHashValue", .sign ",",
  .name "otherHash", .name "OtherHashAlgAndValue",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part75 : List Asn1.Item := [
  .name "id-aa-ets-certValues", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "23", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part76 : List Asn1.Item := [
  .name "CertificateValues", .sign "::=", .name "SEQUENCE", .name "OF", .name "Certificate"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part77 : List Asn1.Item := [
  .name "id-aa-ets-revocationRefs", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "22", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part78 : List Asn1.Item := [
  .name "CompleteRevocationRefs", .sign "::=", .name "SEQUENCE", .name "OF", .name "CrlOcspRef"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part79 : List Asn1.Item := [
  .name "CrlOcspRef", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "crlids", .sign "[", .number "0", .sign "]", .name "CRLListID", .name "OPTIONAL", .sign ",",
  .name "ocspids", .sign "[", .number "1", .sign "]", .name "OcspListID", .name "OPTIONAL", .sign ",",
  .name "otherRev", .sign "[", .number "2", .sign "]", .name "OtherRevRefs", .name "OPTIONAL",
  .sign "}",
  .name "CRLListID", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "crls", .name "SEQUENCE", .name "OF", .name "CrlValidatedID",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part80 : List Asn1.Item := [
  .name "CrlValidatedID", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "crlHash", .name "OtherHash", .sign ",",
  .name "crlIdentifier", .name "CrlIdentifier", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part81 : List Asn1.Item := [
  .name "CrlIdentifier", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "crlissuer", .name "Name", .sign ",",
  .name "crlIssuedTime", .name "UTCTime", .sign ",",
  .name "crlNumber", .name "INTEGER", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part82 : List Asn1.Item := [
  .name "OcspListID", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "ocspResponses", .name "SEQUENCE", .name "OF", .name "OcspResponsesID",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part83 : List Asn1.Item := [
  .name "OcspResponsesID", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "ocspIdentifier", .name "OcspIdentifier", .sign ",",
  .name "ocspRefHash", .name "OtherHash", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part84 : List Asn1.Item := [
  .name "OcspIdentifier", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "ocspResponderID", .name "ResponderID", .sign ",",
  .name "producedAt", .name "GeneralizedTime",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part85 : List Asn1.Item := [
  .name "OtherRevRefs", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "otherRevRefType", .name "OTHER-REVOCATION-REF", .sign ".", .field "id", .sign ",",
  .name "otherRevRefs", .name "SEQUENCE", .name "OF", .name "OTHER-REVOCATION-REF", .sign ".", .field "Type",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part86 : List Asn1.Item := [
  .name "OTHER-REVOCATION-REF", .sign "::=", .name "CLASS", .sign "{",
  .field "Type", .sign ",",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "WITH", .name "SYNTAX", .field "Type", .name "ID", .field "id", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part87 : List Asn1.Item := [
  .name "id-aa-ets-revocationValues", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "24", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part88 : List Asn1.Item := [
  .name "RevocationValues", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "crlVals", .sign "[", .number "0", .sign "]", .name "SEQUENCE", .name "OF", .name "CertificateList", .name "OPTIONAL", .sign ",",
  .name "ocspVals", .sign "[", .number "1", .sign "]", .name "SEQUENCE", .name "OF", .name "BasicOCSPResponse", .name "OPTIONAL", .sign ",",
  .name "otherRevVals", .sign "[", .number "2", .sign "]", .name "OtherRevVals", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part89 : List Asn1.Item := [
  .name "OtherRevVals", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "otherRevValType", .name "OTHER-REVOCATION-VAL", .sign ".", .field "id", .sign ",",
  .name "otherRevVals", .name "SEQUENCE", .name "OF", .name "OTHER-REVOCATION-REF", .sign ".", .field "Type",
  .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part90 : List Asn1.Item := [
  .name "OTHER-REVOCATION-VAL", .sign "::=", .name "CLASS", .sign "{",
  .field "Type", .sign ",",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "WITH", .name "SYNTAX", .field "Type", .name "ID", .field "id", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part91 : List Asn1.Item := [
  .name "id-aa-ets-attrCertificateRefs", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "44", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part92 : List Asn1.Item := [
  .name "AttributeCertificateRefs", .sign "::=", .name "SEQUENCE", .name "OF", .name "OtherCertID"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part93 : List Asn1.Item := [
  .name "id-aa-ets-attrRevocationRefs", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "45", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part94 : List Asn1.Item := [
  .name "AttributeRevocationRefs", .sign "::=", .name "SEQUENCE", .name "OF", .name "CrlOcspRef"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part95 : List Asn1.Item := [
  .name "id-aa-ets-certCRLTimestamp", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "26", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part96 : List Asn1.Item := [
  .name "TimestampedCertsCRLs", .sign "::=", .name "TimeStampToken"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part97 : List Asn1.Item := [
  .name "id-aa-ets-escTimeStamp", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "25", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part98 : List Asn1.Item := [
  .name "ESCTimeStampToken", .sign "::=", .name "TimeStampToken"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_ExplicitSyntax97.part99 : List Asn1.Item := [
  .name "END"]

/-- All of it. -/
def ETSI_CAdES_ExplicitSyntax97 : String := Asn1.textOf ([ETSI_CAdES_ExplicitSyntax97.part1, ETSI_CAdES_ExplicitSyntax97.part2, ETSI_CAdES_ExplicitSyntax97.part3, ETSI_CAdES_ExplicitSyntax97.part4, ETSI_CAdES_ExplicitSyntax97.part5, ETSI_CAdES_ExplicitSyntax97.part6, ETSI_CAdES_ExplicitSyntax97.part7, ETSI_CAdES_ExplicitSyntax97.part8, ETSI_CAdES_ExplicitSyntax97.part9, ETSI_CAdES_ExplicitSyntax97.part10, ETSI_CAdES_ExplicitSyntax97.part11, ETSI_CAdES_ExplicitSyntax97.part12, ETSI_CAdES_ExplicitSyntax97.part13, ETSI_CAdES_ExplicitSyntax97.part14, ETSI_CAdES_ExplicitSyntax97.part15, ETSI_CAdES_ExplicitSyntax97.part16, ETSI_CAdES_ExplicitSyntax97.part17, ETSI_CAdES_ExplicitSyntax97.part18, ETSI_CAdES_ExplicitSyntax97.part19, ETSI_CAdES_ExplicitSyntax97.part20, ETSI_CAdES_ExplicitSyntax97.part21, ETSI_CAdES_ExplicitSyntax97.part22, ETSI_CAdES_ExplicitSyntax97.part23, ETSI_CAdES_ExplicitSyntax97.part24, ETSI_CAdES_ExplicitSyntax97.part25, ETSI_CAdES_ExplicitSyntax97.part26, ETSI_CAdES_ExplicitSyntax97.part27, ETSI_CAdES_ExplicitSyntax97.part28, ETSI_CAdES_ExplicitSyntax97.part29, ETSI_CAdES_ExplicitSyntax97.part30, ETSI_CAdES_ExplicitSyntax97.part31, ETSI_CAdES_ExplicitSyntax97.part32, ETSI_CAdES_ExplicitSyntax97.part33, ETSI_CAdES_ExplicitSyntax97.part34, ETSI_CAdES_ExplicitSyntax97.part35, ETSI_CAdES_ExplicitSyntax97.part36, ETSI_CAdES_ExplicitSyntax97.part37, ETSI_CAdES_ExplicitSyntax97.part38, ETSI_CAdES_ExplicitSyntax97.part39, ETSI_CAdES_ExplicitSyntax97.part40, ETSI_CAdES_ExplicitSyntax97.part41, ETSI_CAdES_ExplicitSyntax97.part42, ETSI_CAdES_ExplicitSyntax97.part43, ETSI_CAdES_ExplicitSyntax97.part44, ETSI_CAdES_ExplicitSyntax97.part45, ETSI_CAdES_ExplicitSyntax97.part46, ETSI_CAdES_ExplicitSyntax97.part47, ETSI_CAdES_ExplicitSyntax97.part48, ETSI_CAdES_ExplicitSyntax97.part49, ETSI_CAdES_ExplicitSyntax97.part50] ++
  [ETSI_CAdES_ExplicitSyntax97.part51, ETSI_CAdES_ExplicitSyntax97.part52, ETSI_CAdES_ExplicitSyntax97.part53, ETSI_CAdES_ExplicitSyntax97.part54, ETSI_CAdES_ExplicitSyntax97.part55, ETSI_CAdES_ExplicitSyntax97.part56, ETSI_CAdES_ExplicitSyntax97.part57, ETSI_CAdES_ExplicitSyntax97.part58, ETSI_CAdES_ExplicitSyntax97.part59, ETSI_CAdES_ExplicitSyntax97.part60, ETSI_CAdES_ExplicitSyntax97.part61, ETSI_CAdES_ExplicitSyntax97.part62, ETSI_CAdES_ExplicitSyntax97.part63, ETSI_CAdES_ExplicitSyntax97.part64, ETSI_CAdES_ExplicitSyntax97.part65, ETSI_CAdES_ExplicitSyntax97.part66, ETSI_CAdES_ExplicitSyntax97.part67, ETSI_CAdES_ExplicitSyntax97.part68, ETSI_CAdES_ExplicitSyntax97.part69, ETSI_CAdES_ExplicitSyntax97.part70, ETSI_CAdES_ExplicitSyntax97.part71, ETSI_CAdES_ExplicitSyntax97.part72, ETSI_CAdES_ExplicitSyntax97.part73, ETSI_CAdES_ExplicitSyntax97.part74, ETSI_CAdES_ExplicitSyntax97.part75, ETSI_CAdES_ExplicitSyntax97.part76, ETSI_CAdES_ExplicitSyntax97.part77, ETSI_CAdES_ExplicitSyntax97.part78, ETSI_CAdES_ExplicitSyntax97.part79, ETSI_CAdES_ExplicitSyntax97.part80, ETSI_CAdES_ExplicitSyntax97.part81, ETSI_CAdES_ExplicitSyntax97.part82, ETSI_CAdES_ExplicitSyntax97.part83, ETSI_CAdES_ExplicitSyntax97.part84, ETSI_CAdES_ExplicitSyntax97.part85, ETSI_CAdES_ExplicitSyntax97.part86, ETSI_CAdES_ExplicitSyntax97.part87, ETSI_CAdES_ExplicitSyntax97.part88, ETSI_CAdES_ExplicitSyntax97.part89, ETSI_CAdES_ExplicitSyntax97.part90, ETSI_CAdES_ExplicitSyntax97.part91, ETSI_CAdES_ExplicitSyntax97.part92, ETSI_CAdES_ExplicitSyntax97.part93, ETSI_CAdES_ExplicitSyntax97.part94, ETSI_CAdES_ExplicitSyntax97.part95, ETSI_CAdES_ExplicitSyntax97.part96, ETSI_CAdES_ExplicitSyntax97.part97, ETSI_CAdES_ExplicitSyntax97.part98, ETSI_CAdES_ExplicitSyntax97.part99]).flatten

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_19122v121.part1 : List Asn1.Item := [
  .name "ETSI-CAdES-19122v121", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")", .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")",
  .name "id-mod", .sign "(", .number "0", .sign ")", .name "cades-19122v121", .sign "(", .number "2", .sign ")", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_19122v121.part2 : List Asn1.Item := [
  .name "DEFINITIONS", .name "EXPLICIT", .name "TAGS", .sign "::=",
  .name "BEGIN",
  .name "EXPORTS", .name "All", .sign ";"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_19122v121.part3 : List Asn1.Item := [
  .name "IMPORTS"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_19122v121.part4 : List Asn1.Item := [
  .name "id-aa-CMSAlgorithmProtection", .sign ",", .name "CMSAlgorithmProtection",
  .name "FROM", .name "CMSAlgorithmProtectionAttribute",
  .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")", .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "modules", .sign "(", .number "0", .sign ")",
  .name "id-mod-cms-algorithmProtect", .sign "(", .number "52", .sign ")", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_19122v121.part5 : List Asn1.Item := [
  .sign ";"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_19122v121.part6 : List Asn1.Item := [
  .name "id-etsi-cades-spq", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")", .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")", .name "signed-assertions", .sign "(", .number "3", .sign ")", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_19122v121.part7 : List Asn1.Item := [
  .name "id-ets-signedSAML", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")",
  .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")", .name "signed-assertions", .sign "(", .number "3", .sign ")", .number "0", .sign "}"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_19122v121.part8 : List Asn1.Item := [
  .name "SignedSAMLAssertion", .sign "::=", .name "OCTET", .name "STRING"]

/-- (EN 319 122-1, annex D) -/
def ETSI_CAdES_19122v121.part9 : List Asn1.Item := [
  .name "END"]

/-- All of it. -/
def ETSI_CAdES_19122v121 : String := Asn1.textOf ([ETSI_CAdES_19122v121.part1, ETSI_CAdES_19122v121.part2, ETSI_CAdES_19122v121.part3, ETSI_CAdES_19122v121.part4, ETSI_CAdES_19122v121.part5, ETSI_CAdES_19122v121.part6, ETSI_CAdES_19122v121.part7, ETSI_CAdES_19122v121.part8, ETSI_CAdES_19122v121.part9]).flatten

end Crypto.Modules.En319122
