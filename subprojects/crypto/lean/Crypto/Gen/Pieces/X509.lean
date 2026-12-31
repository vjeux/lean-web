import Crypto.Asn1.Lexical

/-!
# What X.509 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.X509

/-- (X.509, 6.2.1) -/
def section_6_2_1.part1 : List Asn1.Item := [
  .name "SIGNATURE", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "algorithmIdentifier", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "signature", .name "BIT", .name "STRING", .sign ",",
  .sign "...", .sign "}"]

/-- All of it. -/
def section_6_2_1 : String := Asn1.textOf ([section_6_2_1.part1]).flatten

/-- (X.509, 6.2.1) -/
def section_6_2_1'1.part1 : List Asn1.Item := [
  .name "SIGNED", .sign "{", .name "ToBeSigned", .sign "}", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "toBeSigned", .name "ToBeSigned", .sign ",",
  .name "COMPONENTS", .name "OF", .name "SIGNATURE", .sign ",",
  .sign "...", .sign ",",
  .sign "[[", .number "4", .sign ":",
  .name "altAlgorithmIdentifier", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAltAlgorithms", .sign "}", .sign "}", .name "OPTIONAL", .sign ",",
  .name "altSignature", .name "BIT", .name "STRING", .name "OPTIONAL", .sign "]]",
  .sign "}", .sign "(", .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "altAlgorithmIdentifier", .name "PRESENT", .sign ",", .name "altSignature", .name "PRESENT", .sign "}", .sign "|",
  .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "altAlgorithmIdentifier", .name "ABSENT", .sign ",", .name "altSignature", .name "ABSENT", .sign "}", .sign ")", .sign "}"]

/-- All of it. -/
def section_6_2_1'1 : String := Asn1.textOf ([section_6_2_1'1.part1]).flatten

/-- (X.509, 6.2.1) -/
def section_6_2_1'2.part1 : List Asn1.Item := [
  .name "HASH", .sign "{", .name "ToBeHashed", .sign "}", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "algorithmIdentifier", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "hashValue", .name "BIT", .name "STRING", .sign "(", .name "CONSTRAINED", .name "BY", .sign "{",
  .name "ToBeHashed", .sign "}", .sign ")", .sign ",",
  .sign "...", .sign "}"]

/-- All of it. -/
def section_6_2_1'2 : String := Asn1.textOf ([section_6_2_1'2.part1]).flatten

/-- (X.509, 6.2.1) -/
def section_6_2_1'3.part1 : List Asn1.Item := [
  .name "ENCRYPTED", .sign "{", .name "ToBeEnciphered", .sign "}", .sign "::=", .name "BIT", .name "STRING", .sign "(", .name "CONSTRAINED", .name "BY", .sign "{",
  .name "ToBeEnciphered", .sign "}", .sign ")"]

/-- (X.509, 6.2.1) -/
def section_6_2_1'3.part2 : List Asn1.Item := [
  .name "ENCRYPTED-HASH", .sign "{", .name "ToBeSigned", .sign "}", .sign "::=", .name "BIT", .name "STRING", .sign "(", .name "CONSTRAINED", .name "BY", .sign "{",
  .name "ToBeSigned",
  .sign "}", .sign ")"]

/-- All of it. -/
def section_6_2_1'3 : String := Asn1.textOf ([section_6_2_1'3.part1, section_6_2_1'3.part2]).flatten

/-- (X.509, 6.2.2) -/
def section_6_2_2.part1 : List Asn1.Item := [
  .name "ALGORITHM", .sign "::=", .name "CLASS", .sign "{",
  .field "Type", .name "OPTIONAL", .sign ",",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .sign "[", .name "PARMS", .field "Type", .sign "]",
  .name "IDENTIFIED", .name "BY", .field "id", .sign "}"]

/-- All of it. -/
def section_6_2_2 : String := Asn1.textOf ([section_6_2_2.part1]).flatten

/-- (X.509, 6.2.2) -/
def section_6_2_2'1.part1 : List Asn1.Item := [
  .name "AlgorithmIdentifier", .sign "{", .name "ALGORITHM", .sign ":", .name "SupportedAlgorithms", .sign "}", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "algorithm", .name "ALGORITHM", .sign ".", .field "id", .sign "(", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign ")", .sign ",",
  .name "parameters", .name "ALGORITHM", .sign ".", .field "Type", .sign "(", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "{", .sign "@", .name "algorithm", .sign "}", .sign ")", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- All of it. -/
def section_6_2_2'1 : String := Asn1.textOf ([section_6_2_2'1.part1]).flatten

/-- (X.509, 6.2.2) -/
def section_6_2_2'2.part1 : List Asn1.Item := [
  .name "SupportedAlgorithms", .name "ALGORITHM", .sign "::=", .sign "{", .sign "...", .sign "}",
  .name "SupportedAltAlgorithms", .name "ALGORITHM", .sign "::=", .sign "{", .sign "...", .sign "}"]

/-- All of it. -/
def section_6_2_2'2 : String := Asn1.textOf ([section_6_2_2'2.part1]).flatten

/-- (X.509, 6.2.2) -/
def section_6_2_2'3.part1 : List Asn1.Item := [
  .name "FingerPrint", .sign "{", .name "ToBeFingerprinted", .sign "}", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "algorithmIdentifier", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "fingerprint", .name "BIT", .name "STRING", .sign ",",
  .sign "...", .sign "}"]

/-- All of it. -/
def section_6_2_2'3 : String := Asn1.textOf ([section_6_2_2'3.part1]).flatten

/-- (X.509, 6.2.2) -/
def section_6_2_2'4.part1 : List Asn1.Item := [
  .name "ecPublicKey", .name "ALGORITHM", .sign "::=", .sign "{",
  .name "PARMS", .name "SupportedCurves",
  .name "IDENTIFIED", .name "BY", .name "id-ecPublicKey", .sign "}"]

/-- (X.509, 6.2.2) -/
def section_6_2_2'4.part2 : List Asn1.Item := [
  .name "SupportedCurves", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "dummyCurv", .sign ",", .sign "...", .sign "}"]

/-- (X.509, 6.2.2) -/
def section_6_2_2'4.part3 : List Asn1.Item := [
  .name "dummyCurv", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .number "2", .number "5", .number "5", .sign "}"]

/-- All of it. -/
def section_6_2_2'4 : String := Asn1.textOf ([section_6_2_2'4.part1, section_6_2_2'4.part2, section_6_2_2'4.part3]).flatten

/-- (X.509, 7.2.1) -/
def section_7_2_1.part1 : List Asn1.Item := [
  .name "Certificate", .sign "::=", .name "SIGNED", .sign "{", .name "TBSCertificate", .sign "}"]

/-- (X.509, 7.2.1) -/
def section_7_2_1.part2 : List Asn1.Item := [
  .name "TBSCertificate", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "version", .sign "[", .number "0", .sign "]", .name "Version", .name "DEFAULT", .name "v1", .sign ",",
  .name "serialNumber", .name "CertificateSerialNumber", .sign ",",
  .name "signature", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "issuer", .name "Name", .sign ",",
  .name "validity", .name "Validity", .sign ",",
  .name "subject", .name "Name", .sign ",",
  .name "subjectPublicKeyInfo", .name "SubjectPublicKeyInfo", .sign ",",
  .name "issuerUniqueIdentifier", .sign "[", .number "1", .sign "]", .name "IMPLICIT", .name "UniqueIdentifier", .name "OPTIONAL", .sign ",",
  .sign "...", .sign ",",
  .sign "[[", .number "2", .sign ":",
  .name "subjectUniqueIdentifier", .sign "[", .number "2", .sign "]", .name "IMPLICIT", .name "UniqueIdentifier", .name "OPTIONAL", .sign "]]", .sign ",",
  .sign "[[", .number "3", .sign ":",
  .name "extensions", .sign "[", .number "3", .sign "]", .name "Extensions", .name "OPTIONAL", .sign "]]",
  .sign "}"]

/-- (X.509, 7.2.1) -/
def section_7_2_1.part3 : List Asn1.Item := [
  .name "Version", .sign "::=", .name "INTEGER", .sign "{", .name "v1", .sign "(", .number "0", .sign ")", .sign ",", .name "v2", .sign "(", .number "1", .sign ")", .sign ",", .name "v3", .sign "(", .number "2", .sign ")", .sign "}"]

/-- (X.509, 7.2.1) -/
def section_7_2_1.part4 : List Asn1.Item := [
  .name "CertificateSerialNumber", .sign "::=", .name "INTEGER"]

/-- (X.509, 7.2.1) -/
def section_7_2_1.part5 : List Asn1.Item := [
  .name "Validity", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "notBefore", .name "Time", .sign ",",
  .name "notAfter", .name "Time", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, 7.2.1) -/
def section_7_2_1.part6 : List Asn1.Item := [
  .name "SubjectPublicKeyInfo", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "algorithm", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "subjectPublicKey", .name "BIT", .name "STRING", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, 7.2.1) -/
def section_7_2_1.part7 : List Asn1.Item := [
  .name "Time", .sign "::=", .name "CHOICE", .sign "{",
  .name "utcTime", .name "UTCTime", .sign ",",
  .name "generalizedTime", .name "GeneralizedTime", .sign "}"]

/-- (X.509, 7.2.1) -/
def section_7_2_1.part8 : List Asn1.Item := [
  .name "Extensions", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "Extension"]

/-- (X.509, 7.2.1) -/
def section_7_2_1.part9 : List Asn1.Item := [
  .name "Extension", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "extnId", .name "EXTENSION", .sign ".", .field "id", .sign "(", .sign "{", .name "ExtensionSet", .sign "}", .sign ")", .sign ",",
  .name "critical", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .name "extnValue", .name "OCTET", .name "STRING",
  .sign "(", .name "CONTAINING", .name "EXTENSION", .sign ".", .field "ExtnType", .sign "(", .sign "{", .name "ExtensionSet", .sign "}", .sign "{", .sign "@", .name "extnId", .sign "}", .sign ")",
  .name "ENCODED", .name "BY", .name "der", .sign ")", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, 7.2.1) -/
def section_7_2_1.part10 : List Asn1.Item := [
  .name "der", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "ber-derived", .sign "(", .number "2", .sign ")", .name "distinguished-encoding", .sign "(", .number "1", .sign ")", .sign "}"]

/-- (X.509, 7.2.1) -/
def section_7_2_1.part11 : List Asn1.Item := [
  .name "ExtensionSet", .name "EXTENSION", .sign "::=", .sign "{", .sign "...", .sign "}"]

/-- All of it. -/
def section_7_2_1 : String := Asn1.textOf ([section_7_2_1.part1, section_7_2_1.part2, section_7_2_1.part3, section_7_2_1.part4, section_7_2_1.part5, section_7_2_1.part6, section_7_2_1.part7, section_7_2_1.part8, section_7_2_1.part9, section_7_2_1.part10, section_7_2_1.part11]).flatten

/-- (see X.509, 7.3) -/
def section_7_3.part1 : List Asn1.Item := [
  .name "EXTENSION", .sign "::=", .name "CLASS", .sign "{",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign ",",
  .field "ExtnType", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "SYNTAX", .field "ExtnType",
  .name "IDENTIFIED", .name "BY", .field "id", .sign "}"]

/-- All of it. -/
def section_7_3 : String := Asn1.textOf ([section_7_3.part1]).flatten

end Crypto.Pieces.X509
