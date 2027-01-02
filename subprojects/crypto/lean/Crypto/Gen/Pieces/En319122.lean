import Crypto.Asn1.Lexical

/-!
# What EN 319 122-1 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.En319122

/-- (EN 319 122-1, 5.2.3) -/
def section_5_2_3.part1 : List Asn1.Item := [
  .name "id-aa-ets-commitmentType", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "16", .sign "}"]

/-- (EN 319 122-1, 5.2.3) -/
def section_5_2_3.part2 : List Asn1.Item := [
  .name "CommitmentTypeIndication", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "commitmentTypeId", .name "CommitmentTypeIdentifier", .sign ",",
  .name "commitmentTypeQualifier", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "CommitmentTypeQualifier", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, 5.2.3) -/
def section_5_2_3.part3 : List Asn1.Item := [
  .name "CommitmentTypeIdentifier", .sign "::=", .name "OBJECT", .name "IDENTIFIER"]

/-- (EN 319 122-1, 5.2.3) -/
def section_5_2_3.part4 : List Asn1.Item := [
  .name "CommitmentTypeQualifier", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "commitmentQualifierId", .name "COMMITMENT-QUALIFIER", .sign ".", .field "id", .sign ",",
  .name "qualifier", .name "COMMITMENT-QUALIFIER", .sign ".", .field "Qualifier", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, 5.2.3) -/
def section_5_2_3.part5 : List Asn1.Item := [
  .name "COMMITMENT-QUALIFIER", .sign "::=", .name "CLASS", .sign "{",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign ",",
  .field "Qualifier", .name "OPTIONAL", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "COMMITMENT-QUALIFIER-ID", .field "id",
  .sign "[", .name "COMMITMENT-TYPE", .field "Qualifier", .sign "]", .sign "}"]

/-- All of it. -/
def section_5_2_3 : String := Asn1.textOf ([section_5_2_3.part1, section_5_2_3.part2, section_5_2_3.part3, section_5_2_3.part4, section_5_2_3.part5]).flatten

/-- (EN 319 122-1, 5.2.4.2) -/
def section_5_2_4_2.part1 : List Asn1.Item := [
  .name "id-aa-ets-mimeType", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")", .name "etsi", .sign "(", .number "0", .sign ")",
  .name "electronic-signature-standard", .sign "(", .number "1733", .sign ")", .name "attributes", .sign "(", .number "2", .sign ")", .number "1", .sign "}"]

/-- (EN 319 122-1, 5.2.4.2) -/
def section_5_2_4_2.part2 : List Asn1.Item := [
  .name "MimeType", .sign "::=", .name "UTF8String"]

/-- All of it. -/
def section_5_2_4_2 : String := Asn1.textOf ([section_5_2_4_2.part1, section_5_2_4_2.part2]).flatten

/-- (EN 319 122-1, 5.2.5) -/
def section_5_2_5.part1 : List Asn1.Item := [
  .name "id-aa-ets-signerLocation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "17", .sign "}"]

/-- (EN 319 122-1, 5.2.5) -/
def section_5_2_5.part2 : List Asn1.Item := [
  .name "SignerLocation", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "countryName", .sign "[", .number "0", .sign "]", .name "DirectoryString", .name "OPTIONAL", .sign ",",
  .name "localityName", .sign "[", .number "1", .sign "]", .name "DirectoryString", .name "OPTIONAL", .sign ",",
  .name "postalAddress", .sign "[", .number "2", .sign "]", .name "PostalAddress", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, 5.2.5) -/
def section_5_2_5.part3 : List Asn1.Item := [
  .name "PostalAddress", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .number "6", .sign ")", .name "OF", .name "DirectoryString"]

/-- All of it. -/
def section_5_2_5 : String := Asn1.textOf ([section_5_2_5.part1, section_5_2_5.part2, section_5_2_5.part3]).flatten

/-- (EN 319 122-1, 5.2.6.1) -/
def section_5_2_6_1.part1 : List Asn1.Item := [
  .name "id-aa-ets-signerAttrV2", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")",
  .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")", .name "attributes", .sign "(", .number "1", .sign ")", .number "1", .sign "}"]

/-- (EN 319 122-1, 5.2.6.1) -/
def section_5_2_6_1.part2 : List Asn1.Item := [
  .name "SignerAttributeV2", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "claimedAttributes", .sign "[", .number "0", .sign "]", .name "ClaimedAttributes", .name "OPTIONAL", .sign ",",
  .name "certifiedAttributesV2", .sign "[", .number "1", .sign "]", .name "CertifiedAttributesV2", .name "OPTIONAL", .sign ",",
  .name "signedAssertions", .sign "[", .number "2", .sign "]", .name "SignedAssertions", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, 5.2.6.1) -/
def section_5_2_6_1.part3 : List Asn1.Item := [
  .name "ClaimedAttributes", .sign "::=", .name "SEQUENCE", .name "OF", .name "Attribute"]

/-- (EN 319 122-1, 5.2.6.1) -/
def section_5_2_6_1.part4 : List Asn1.Item := [
  .name "CertifiedAttributesV2", .sign "::=", .name "SEQUENCE", .name "OF", .name "CHOICE", .sign "{",
  .name "attributeCertificate", .sign "[", .number "0", .sign "]", .name "AttributeCertificate", .sign ",",
  .name "otherAttributeCertificate", .sign "[", .number "1", .sign "]", .name "OtherAttributeCertificate",
  .sign "}"]

/-- (EN 319 122-1, 5.2.6.1) -/
def section_5_2_6_1.part5 : List Asn1.Item := [
  .name "OtherAttributeCertificate", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "otherAttributeCertID", .name "OTHER-ATTRIBUTE-CERT", .sign ".", .field "id", .sign ",",
  .name "otherAttributeCert", .name "OTHER-ATTRIBUTE-CERT", .sign ".", .field "OtherAttributeCert", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, 5.2.6.1) -/
def section_5_2_6_1.part6 : List Asn1.Item := [
  .name "OTHER-ATTRIBUTE-CERT", .sign "::=", .name "CLASS", .sign "{",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign ",",
  .field "OtherAttributeCert", .name "OPTIONAL", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "OTHER-ATTRIBUTE-CERT-ID", .field "id",
  .sign "[", .name "OTHER-ATTRIBUTE-CERT-TYPE", .field "OtherAttributeCert", .sign "]", .sign "}"]

/-- (EN 319 122-1, 5.2.6.1) -/
def section_5_2_6_1.part7 : List Asn1.Item := [
  .name "SignedAssertions", .sign "::=", .name "SEQUENCE", .name "OF", .name "SignedAssertion"]

/-- (EN 319 122-1, 5.2.6.1) -/
def section_5_2_6_1.part8 : List Asn1.Item := [
  .name "SignedAssertion", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "signedAssertionID", .name "SIGNED-ASSERTION", .sign ".", .field "id", .sign ",",
  .name "signedAssertion", .name "SIGNED-ASSERTION", .sign ".", .field "Assertion", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, 5.2.6.1) -/
def section_5_2_6_1.part9 : List Asn1.Item := [
  .name "SIGNED-ASSERTION", .sign "::=", .name "CLASS", .sign "{",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign ",",
  .field "Assertion", .name "OPTIONAL", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "SIGNED-ASSERTION-ID", .field "id",
  .sign "[", .name "SIGNED-ASSERTION-TYPE", .field "Assertion", .sign "]", .sign "}"]

/-- All of it. -/
def section_5_2_6_1 : String := Asn1.textOf ([section_5_2_6_1.part1, section_5_2_6_1.part2, section_5_2_6_1.part3, section_5_2_6_1.part4, section_5_2_6_1.part5, section_5_2_6_1.part6, section_5_2_6_1.part7, section_5_2_6_1.part8, section_5_2_6_1.part9]).flatten

/-- (EN 319 122-1, 5.2.6.2) -/
def section_5_2_6_2.part1 : List Asn1.Item := [
  .name "id-aa-ets-claimedSAML", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")",
  .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")", .name "attributes", .sign "(", .number "1", .sign ")", .number "2", .sign "}"]

/-- (EN 319 122-1, 5.2.6.2) -/
def section_5_2_6_2.part2 : List Asn1.Item := [
  .name "ClaimedSAMLAssertion", .sign "::=", .name "OCTET", .name "STRING"]

/-- All of it. -/
def section_5_2_6_2 : String := Asn1.textOf ([section_5_2_6_2.part1, section_5_2_6_2.part2]).flatten

/-- (EN 319 122-1, 5.2.6.3) -/
def section_5_2_6_3.part1 : List Asn1.Item := [
  .name "id-ets-signedSAML", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")",
  .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")", .name "additional", .sign "(", .number "3", .sign ")", .number "0", .sign "}"]

/-- (EN 319 122-1, 5.2.6.3) -/
def section_5_2_6_3.part2 : List Asn1.Item := [
  .name "SignedSAMLAssertion", .sign "::=", .name "OCTET", .name "STRING"]

/-- All of it. -/
def section_5_2_6_3 : String := Asn1.textOf ([section_5_2_6_3.part1, section_5_2_6_3.part2]).flatten

/-- (EN 319 122-1, 5.2.8) -/
def section_5_2_8.part1 : List Asn1.Item := [
  .name "id-aa-ets-contentTimestamp", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "20", .sign "}"]

/-- (EN 319 122-1, 5.2.8) -/
def section_5_2_8.part2 : List Asn1.Item := [
  .name "ContentTimestamp", .sign "::=", .name "TimeStampToken"]

/-- All of it. -/
def section_5_2_8 : String := Asn1.textOf ([section_5_2_8.part1, section_5_2_8.part2]).flatten

/-- (EN 319 122-1, 5.2.9.1) -/
def section_5_2_9_1.part1 : List Asn1.Item := [
  .name "id-aa-ets-sigPolicyId", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")", .name "us", .sign "(", .number "840", .sign ")",
  .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "15", .sign "}"]

/-- (EN 319 122-1, 5.2.9.1) -/
def section_5_2_9_1.part2 : List Asn1.Item := [
  .name "SignaturePolicyIdentifier", .sign "::=", .name "CHOICE", .sign "{",
  .name "signaturePolicyId", .name "SignaturePolicyId", .sign ",",
  .name "signaturePolicyImplied", .name "SignaturePolicyImplied",
  .sign "}"]

/-- (EN 319 122-1, 5.2.9.1) -/
def section_5_2_9_1.part3 : List Asn1.Item := [
  .name "SignaturePolicyId", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "sigPolicyId", .name "SigPolicyId", .sign ",",
  .name "sigPolicyHash", .name "SigPolicyHash", .sign ",",
  .name "sigPolicyQualifiers", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "SigPolicyQualifierInfo", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, 5.2.9.1) -/
def section_5_2_9_1.part4 : List Asn1.Item := [
  .name "SignaturePolicyImplied", .sign "::=", .name "NULL"]

/-- (EN 319 122-1, 5.2.9.1) -/
def section_5_2_9_1.part5 : List Asn1.Item := [
  .name "SigPolicyId", .sign "::=", .name "OBJECT", .name "IDENTIFIER"]

/-- (EN 319 122-1, 5.2.9.1) -/
def section_5_2_9_1.part6 : List Asn1.Item := [
  .name "SigPolicyHash", .sign "::=", .name "OtherHashAlgAndValue"]

/-- (EN 319 122-1, 5.2.9.1) -/
def section_5_2_9_1.part7 : List Asn1.Item := [
  .name "OtherHashAlgAndValue", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "hashAlgorithm", .name "AlgorithmIdentifier", .sign ",",
  .name "hashValue", .name "OtherHashValue", .sign "}"]

/-- (EN 319 122-1, 5.2.9.1) -/
def section_5_2_9_1.part8 : List Asn1.Item := [
  .name "OtherHashValue", .sign "::=", .name "OCTET", .name "STRING"]

/-- All of it. -/
def section_5_2_9_1 : String := Asn1.textOf ([section_5_2_9_1.part1, section_5_2_9_1.part2, section_5_2_9_1.part3, section_5_2_9_1.part4, section_5_2_9_1.part5, section_5_2_9_1.part6, section_5_2_9_1.part7, section_5_2_9_1.part8]).flatten

/-- (EN 319 122-1, 5.2.9.2) -/
def section_5_2_9_2.part1 : List Asn1.Item := [
  .name "SigPolicyQualifierInfo", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "sigPolicyQualifierId", .name "SIG-POLICY-QUALIFIER", .sign ".", .field "id", .sign "(", .sign "{", .name "SupportedSigPolicyQualifiers", .sign "}", .sign ")", .sign ",",
  .name "qualifier", .name "SIG-POLICY-QUALIFIER", .sign ".", .field "Qualifier",
  .sign "(", .sign "{", .name "SupportedSigPolicyQualifiers", .sign "}", .sign "{", .sign "@", .name "sigPolicyQualifierId", .sign "}", .sign ")", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, 5.2.9.2) -/
def section_5_2_9_2.part2 : List Asn1.Item := [
  .name "SupportedSigPolicyQualifiers", .name "SIG-POLICY-QUALIFIER", .sign "::=", .sign "{", .name "noticeToUser", .sign "|",
  .name "pointerToSigPolSpec", .sign "|", .name "sigPolDocSpecification", .sign "}"]

/-- (EN 319 122-1, 5.2.9.2) -/
def section_5_2_9_2.part3 : List Asn1.Item := [
  .name "SIG-POLICY-QUALIFIER", .sign "::=", .name "CLASS", .sign "{",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign ",",
  .field "Qualifier", .name "OPTIONAL", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "SIG-POLICY-QUALIFIER-ID", .field "id",
  .sign "[", .name "SIG-QUALIFIER-TYPE", .field "Qualifier", .sign "]", .sign "}"]

/-- (EN 319 122-1, 5.2.9.2) -/
def section_5_2_9_2.part4 : List Asn1.Item := [
  .name "noticeToUser", .name "SIG-POLICY-QUALIFIER", .sign "::=", .sign "{",
  .name "SIG-POLICY-QUALIFIER-ID", .name "id-spq-ets-unotice", .name "SIG-QUALIFIER-TYPE", .name "SPUserNotice", .sign "}"]

/-- (EN 319 122-1, 5.2.9.2) -/
def section_5_2_9_2.part5 : List Asn1.Item := [
  .name "pointerToSigPolSpec", .name "SIG-POLICY-QUALIFIER", .sign "::=", .sign "{",
  .name "SIG-POLICY-QUALIFIER-ID", .name "id-spq-ets-uri", .name "SIG-QUALIFIER-TYPE", .name "SPuri", .sign "}"]

/-- (EN 319 122-1, 5.2.9.2) -/
def section_5_2_9_2.part6 : List Asn1.Item := [
  .name "sigPolDocSpecification", .name "SIG-POLICY-QUALIFIER", .sign "::=", .sign "{",
  .name "SIG-POLICY-QUALIFIER-ID", .name "id-spq-ets-docspec", .name "SIG-QUALIFIER-TYPE", .name "SPDocSpecification", .sign "}"]

/-- All of it. -/
def section_5_2_9_2 : String := Asn1.textOf ([section_5_2_9_2.part1, section_5_2_9_2.part2, section_5_2_9_2.part3, section_5_2_9_2.part4, section_5_2_9_2.part5, section_5_2_9_2.part6]).flatten

/-- (EN 319 122-1, 5.2.9.2) -/
def section_5_2_9_2'1.part1 : List Asn1.Item := [
  .name "id-spq-ets-uri", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")",
  .name "member-body", .sign "(", .number "2", .sign ")", .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs9", .sign "(", .number "9", .sign ")",
  .name "smime", .sign "(", .number "16", .sign ")", .name "id-spq", .sign "(", .number "5", .sign ")", .number "1", .sign "}"]

/-- (EN 319 122-1, 5.2.9.2) -/
def section_5_2_9_2'1.part2 : List Asn1.Item := [
  .name "SPuri", .sign "::=", .name "IA5String"]

/-- (EN 319 122-1, 5.2.9.2) -/
def section_5_2_9_2'1.part3 : List Asn1.Item := [
  .name "id-spq-ets-unotice", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")",
  .name "member-body", .sign "(", .number "2", .sign ")", .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs9", .sign "(", .number "9", .sign ")",
  .name "smime", .sign "(", .number "16", .sign ")", .name "id-spq", .sign "(", .number "5", .sign ")", .number "2", .sign "}"]

/-- (EN 319 122-1, 5.2.9.2) -/
def section_5_2_9_2'1.part4 : List Asn1.Item := [
  .name "SPUserNotice", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "noticeRef", .name "NoticeReference", .name "OPTIONAL", .sign ",",
  .name "explicitText", .name "DisplayText", .name "OPTIONAL",
  .sign "}"]

/-- (EN 319 122-1, 5.2.9.2) -/
def section_5_2_9_2'1.part5 : List Asn1.Item := [
  .name "NoticeReference", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "organization", .name "DisplayText", .sign ",",
  .name "noticeNumbers", .name "SEQUENCE", .name "OF", .name "INTEGER",
  .sign "}"]

/-- (EN 319 122-1, 5.2.9.2) -/
def section_5_2_9_2'1.part6 : List Asn1.Item := [
  .name "DisplayText", .sign "::=", .name "CHOICE", .sign "{",
  .name "visibleString", .name "VisibleString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .number "200", .sign ")", .sign ")", .sign ",",
  .name "bmpString", .name "BMPString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .number "200", .sign ")", .sign ")", .sign ",",
  .name "utf8String", .name "UTF8String", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .number "200", .sign ")", .sign ")",
  .sign "}"]

/-- (EN 319 122-1, 5.2.9.2) -/
def section_5_2_9_2'1.part7 : List Asn1.Item := [
  .name "id-spq-ets-docspec", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")",
  .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")", .name "id-spq", .sign "(", .number "2", .sign ")", .number "1", .sign "}"]

/-- (EN 319 122-1, 5.2.9.2) -/
def section_5_2_9_2'1.part8 : List Asn1.Item := [
  .name "SPDocSpecification", .sign "::=", .name "CHOICE", .sign "{",
  .name "oid", .name "OBJECT", .name "IDENTIFIER", .sign ",",
  .name "uri", .name "IA5String",
  .sign "}"]

/-- All of it. -/
def section_5_2_9_2'1 : String := Asn1.textOf ([section_5_2_9_2'1.part1, section_5_2_9_2'1.part2, section_5_2_9_2'1.part3, section_5_2_9_2'1.part4, section_5_2_9_2'1.part5, section_5_2_9_2'1.part6, section_5_2_9_2'1.part7, section_5_2_9_2'1.part8]).flatten

/-- (EN 319 122-1, 5.2.10) -/
def section_5_2_10.part1 : List Asn1.Item := [
  .name "id-aa-ets-sigPolicyStore", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "identified-organization", .sign "(", .number "4", .sign ")",
  .name "etsi", .sign "(", .number "0", .sign ")", .name "cades", .sign "(", .number "19122", .sign ")", .name "attributes", .sign "(", .number "1", .sign ")", .number "3", .sign "}"]

/-- (EN 319 122-1, 5.2.10) -/
def section_5_2_10.part2 : List Asn1.Item := [
  .name "SignaturePolicyStore", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "spDocSpec", .name "SPDocSpecification", .sign ",",
  .name "spDocument", .name "SignaturePolicyDocument",
  .sign "}"]

/-- (EN 319 122-1, 5.2.10) -/
def section_5_2_10.part3 : List Asn1.Item := [
  .name "SignaturePolicyDocument", .sign "::=", .name "CHOICE", .sign "{",
  .name "sigPolicyEncoded", .name "OCTET", .name "STRING", .sign ",",
  .name "sigPolicyLocalURI", .name "IA5String",
  .sign "}"]

/-- All of it. -/
def section_5_2_10 : String := Asn1.textOf ([section_5_2_10.part1, section_5_2_10.part2, section_5_2_10.part3]).flatten

/-- (EN 319 122-1, 5.3) -/
def section_5_3.part1 : List Asn1.Item := [
  .name "id-aa-signatureTimeStampToken", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")",
  .name "us", .sign "(", .number "840", .sign ")", .name "rsadsi", .sign "(", .number "113549", .sign ")", .name "pkcs", .sign "(", .number "1", .sign ")", .name "pkcs-9", .sign "(", .number "9", .sign ")", .name "smime", .sign "(", .number "16", .sign ")", .name "id-aa", .sign "(", .number "2", .sign ")", .number "14", .sign "}"]

/-- (EN 319 122-1, 5.3) -/
def section_5_3.part2 : List Asn1.Item := [
  .name "SignatureTimeStampToken", .sign "::=", .name "TimeStampToken"]

/-- All of it. -/
def section_5_3 : String := Asn1.textOf ([section_5_3.part1, section_5_3.part2]).flatten

end Crypto.Pieces.En319122
