import Crypto.Asn1.Lexical

/-!
# The modules of X.509

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.X509

/-- (X.509, annex A) -/
def AuthenticationFramework.part1 : List Asn1.Item := [
  .name "AuthenticationFramework",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "authenticationFramework", .sign "(", .number "7", .sign ")", .number "9", .sign "}",
  .name "DEFINITIONS", .sign "::=",
  .name "BEGIN"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part2 : List Asn1.Item := [
  .name "IMPORTS",
  .name "id-asx", .sign ",", .name "id-at", .sign ",", .name "id-ldx", .sign ",", .name "id-lsx", .sign ",", .name "id-mr", .sign ",", .name "id-nf", .sign ",", .name "id-oa", .sign ",", .name "id-oc", .sign ",", .name "id-sc",
  .name "FROM", .name "UsefulDefinitions",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "usefulDefinitions", .sign "(", .number "0", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part3 : List Asn1.Item := [
  .name "ATTRIBUTE", .sign ",", .name "Attribute", .sign "{", .sign "}", .sign ",", .name "DistinguishedName", .sign ",", .name "distinguishedNameMatch", .sign ",", .name "MATCHING-RULE", .sign ",", .name "Name", .sign ",",
  .name "NAME-FORM", .sign ",", .name "OBJECT-CLASS", .sign ",",
  .name "objectIdentifierMatch", .sign ",", .name "RelativeDistinguishedName", .sign ",", .name "SYNTAX-NAME", .sign ",", .name "top",
  .name "FROM", .name "InformationFramework",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "informationFramework", .sign "(", .number "1", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part4 : List Asn1.Item := [
  .name "bitStringMatch", .sign ",", .name "boolean", .sign ",", .name "booleanMatch", .sign ",", .name "caseExactMatch", .sign ",", .name "commonName", .sign ",",
  .name "directoryString", .sign ",", .name "generalizedTime", .sign ",",
  .name "generalizedTimeMatch", .sign ",", .name "generalizedTimeOrderingMatch", .sign ",", .name "integer", .sign ",", .name "integerMatch", .sign ",",
  .name "integerOrderingMatch", .sign ",", .name "octetString", .sign ",", .name "octetStringMatch", .sign ",",
  .name "UnboundedDirectoryString", .sign ",", .name "UniqueIdentifier", .sign ",", .name "uri",
  .name "FROM", .name "SelectedAttributeTypes",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "selectedAttributeTypes", .sign "(", .number "5", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part5 : List Asn1.Item := [
  .name "algorithmIdentifierMatch", .sign ",", .name "certificateExactMatch", .sign ",", .name "certificateListExactMatch", .sign ",",
  .name "certificatePairExactMatch", .sign ",", .name "CertificatePoliciesSyntax", .sign ",", .name "CertPolicyId", .sign ",", .name "GeneralNames", .sign ",",
  .name "KeyUsage", .sign ",", .name "pkiPathMatch", .sign ",", .name "policyMatch", .sign ",",
  .name "CertificateAssertion", .sign ",", .name "CertificateExactAssertion", .sign ",", .name "CertificateListAssertion", .sign ",",
  .name "CertificateListExactAssertion", .sign ",", .name "CertificatePairAssertion", .sign ",",
  .name "CertificatePairExactAssertion",
  .name "FROM", .name "CertificateExtensions",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "certificateExtensions", .sign "(", .number "26", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS", .sign ";"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part6 : List Asn1.Item := [
  .name "SIGNATURE", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "agorithmIdentifier", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "signature", .name "BIT", .name "STRING", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part7 : List Asn1.Item := [
  .name "SIGNED", .sign "{", .name "ToBeSigned", .sign "}", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "toBeSigned", .name "ToBeSigned", .sign ",",
  .name "algorithmIdentifier", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "signature", .name "BIT", .name "STRING", .sign ",",
  .sign "...", .sign ",",
  .sign "[[", .number "4", .sign ":",
  .name "altAlgorithmIdentifier", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAltAlgorithms", .sign "}", .sign "}", .name "OPTIONAL", .sign ",",
  .name "altSignature", .name "BIT", .name "STRING", .name "OPTIONAL", .sign "]]",
  .sign "}", .sign "(", .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "altAlgorithmIdentifier", .name "PRESENT", .sign ",", .name "altSignature", .name "PRESENT", .sign "}", .sign "|",
  .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "altAlgorithmIdentifier", .name "ABSENT", .sign ",", .name "altSignature", .name "ABSENT", .sign "}", .sign ")"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part8 : List Asn1.Item := [
  .name "HASH", .sign "{", .name "ToBeHashed", .sign "}", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "algorithmIdentifier", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "hashValue", .name "BIT", .name "STRING", .sign "(", .name "CONSTRAINED", .name "BY", .sign "{",
  .name "ToBeHashed", .sign "}", .sign ")", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part9 : List Asn1.Item := [
  .name "ENCRYPTED", .sign "{", .name "ToBeEnciphered", .sign "}", .sign "::=", .name "BIT", .name "STRING", .sign "(", .name "CONSTRAINED", .name "BY", .sign "{",
  .name "ToBeEnciphered", .sign "}", .sign ")"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part10 : List Asn1.Item := [
  .name "ENCRYPTED-HASH", .sign "{", .name "ToBeSigned", .sign "}", .sign "::=", .name "BIT", .name "STRING", .sign "(", .name "CONSTRAINED", .name "BY", .sign "{",
  .name "ToBeSigned",
  .sign "}", .sign ")"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part11 : List Asn1.Item := [
  .name "ALGORITHM", .sign "::=", .name "CLASS", .sign "{",
  .field "Type", .name "OPTIONAL", .sign ",",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .sign "[", .name "PARMS", .field "Type", .sign "]",
  .name "IDENTIFIED", .name "BY", .field "id", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part12 : List Asn1.Item := [
  .name "AlgorithmIdentifier", .sign "{", .name "ALGORITHM", .sign ":", .name "SupportedAlgorithms", .sign "}", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "algorithm", .name "ALGORITHM", .sign ".", .field "id", .sign "(", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign ")", .sign ",",
  .name "parameters", .name "ALGORITHM", .sign ".", .field "Type", .sign "(", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "{", .sign "@", .name "algorithm", .sign "}", .sign ")", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part13 : List Asn1.Item := [
  .name "SupportedAlgorithms", .name "ALGORITHM", .sign "::=", .sign "{", .sign "...", .sign "}",
  .name "SupportedAltAlgorithms", .name "ALGORITHM", .sign "::=", .sign "{", .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part14 : List Asn1.Item := [
  .name "FingerPrint", .sign "{", .name "ToBeFingerprinted", .sign "}", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "algorithmIdentifier", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "fingerprint", .name "BIT", .name "STRING", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part15 : List Asn1.Item := [
  .name "ecPublicKey", .name "ALGORITHM", .sign "::=", .sign "{",
  .name "PARMS", .name "SupportedCurves",
  .name "IDENTIFIED", .name "BY", .name "id-ecPublicKey", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part16 : List Asn1.Item := [
  .name "id-ecPublicKey", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "member-body", .sign "(", .number "2", .sign ")", .name "us", .sign "(", .number "840", .sign ")", .name "ansi-X9-62", .sign "(", .number "10045", .sign ")",
  .name "keyType", .sign "(", .number "2", .sign ")", .number "1", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part17 : List Asn1.Item := [
  .name "SupportedCurves", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "dummyCurv", .sign ",", .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part18 : List Asn1.Item := [
  .name "dummyCurv", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .number "2", .number "5", .number "5", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part19 : List Asn1.Item := [
  .name "Certificate", .sign "::=", .name "SIGNED", .sign "{", .name "TBSCertificate", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part20 : List Asn1.Item := [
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
  .sign "}", .sign "(", .name "CONSTRAINED", .name "BY", .sign "{", .sign "}", .sign ")"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part21 : List Asn1.Item := [
  .name "Version", .sign "::=", .name "INTEGER", .sign "{", .name "v1", .sign "(", .number "0", .sign ")", .sign ",", .name "v2", .sign "(", .number "1", .sign ")", .sign ",", .name "v3", .sign "(", .number "2", .sign ")", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part22 : List Asn1.Item := [
  .name "CertificateSerialNumber", .sign "::=", .name "INTEGER"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part23 : List Asn1.Item := [
  .name "Validity", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "notBefore", .name "Time", .sign ",",
  .name "notAfter", .name "Time", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part24 : List Asn1.Item := [
  .name "SubjectPublicKeyInfo", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "algorithm", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "subjectPublicKey", .name "PublicKey", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part25 : List Asn1.Item := [
  .name "PublicKey", .sign "::=", .name "BIT", .name "STRING"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part26 : List Asn1.Item := [
  .name "Time", .sign "::=", .name "CHOICE", .sign "{",
  .name "utcTime", .name "UTCTime", .sign ",",
  .name "generalizedTime", .name "GeneralizedTime", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part27 : List Asn1.Item := [
  .name "Extensions", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "Extension"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part28 : List Asn1.Item := [
  .name "Extension", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "extnId", .name "EXTENSION", .sign ".", .field "id", .sign "(", .sign "{", .name "ExtensionSet", .sign "}", .sign ")", .sign ",",
  .name "critical", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .name "extnValue", .name "OCTET", .name "STRING",
  .sign "(", .name "CONTAINING", .name "EXTENSION", .sign ".", .field "ExtnType", .sign "(", .sign "{", .name "ExtensionSet", .sign "}", .sign "{", .sign "@", .name "extnId", .sign "}", .sign ")",
  .name "ENCODED", .name "BY", .name "der", .sign ")", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part29 : List Asn1.Item := [
  .name "der", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "ber-derived", .sign "(", .number "2", .sign ")", .name "distinguished-encoding", .sign "(", .number "1", .sign ")", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part30 : List Asn1.Item := [
  .name "ExtensionSet", .name "EXTENSION", .sign "::=", .sign "{", .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part31 : List Asn1.Item := [
  .name "EXTENSION", .sign "::=", .name "CLASS", .sign "{",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign ",",
  .field "ExtnType", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "SYNTAX", .field "ExtnType",
  .name "IDENTIFIED", .name "BY", .field "id", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part32 : List Asn1.Item := [
  .name "Certificates", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "userCertificate", .name "Certificate", .sign ",",
  .name "certificationPath", .name "ForwardCertificationPath", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part33 : List Asn1.Item := [
  .name "ForwardCertificationPath", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "CrossCertificates"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part34 : List Asn1.Item := [
  .name "CrossCertificates", .sign "::=", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "Certificate"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part35 : List Asn1.Item := [
  .name "CertificationPath", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "userCertificate", .name "Certificate", .sign ",",
  .name "theCACertificates", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "CertificatePair", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part36 : List Asn1.Item := [
  .name "PkiPath", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "Certificate"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part37 : List Asn1.Item := [
  .name "CertificateList", .sign "::=", .name "SIGNED", .sign "{", .name "CertificateListContent", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part38 : List Asn1.Item := [
  .name "CertificateListContent", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "version", .name "Version", .name "OPTIONAL", .sign ",",
  .name "signature", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "issuer", .name "Name", .sign ",",
  .name "thisUpdate", .name "Time", .sign ",",
  .name "nextUpdate", .name "Time", .name "OPTIONAL", .sign ",",
  .name "revokedCertificates", .name "SEQUENCE", .name "OF", .name "SEQUENCE", .sign "{",
  .name "serialNumber", .name "CertificateSerialNumber", .sign ",",
  .name "revocationDate", .name "Time", .sign ",",
  .name "crlEntryExtensions", .name "Extensions", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}", .name "OPTIONAL", .sign ",",
  .sign "...", .sign ",",
  .sign "...", .sign ",",
  .name "crlExtensions", .sign "[", .number "0", .sign "]", .name "Extensions", .name "OPTIONAL", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part39 : List Asn1.Item := [
  .name "CertAVL", .sign "::=", .name "SIGNED", .sign "{", .name "TBSCertAVL", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part40 : List Asn1.Item := [
  .name "TBSCertAVL", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "version", .sign "[", .number "0", .sign "]", .name "IMPLICIT", .name "Version", .name "DEFAULT", .name "v1", .sign ",",
  .name "serialNumber", .name "AvlSerialNumber", .name "OPTIONAL", .sign ",",
  .name "signature", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "issuer", .name "Name", .sign ",",
  .name "constrained", .name "BOOLEAN", .sign ",",
  .name "entries", .name "SEQUENCE", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .sign ")", .name "OF", .name "SEQUENCE", .sign "{",
  .name "idType", .name "CHOICE", .sign "{",
  .name "certIdentifier", .sign "[", .number "0", .sign "]", .name "PKCertIdentifier", .sign ",",
  .name "entityGroup", .name "DistinguishedName", .sign ",",
  .sign "...", .sign "}", .sign ",",
  .name "entryExtensions", .sign "[", .number "1", .sign "]", .name "IMPLICIT", .name "Extensions", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}", .sign ",",
  .sign "...", .sign ",",
  .sign "...", .sign ",",
  .name "avlExtensions", .name "Extensions", .name "OPTIONAL", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part41 : List Asn1.Item := [
  .name "AvlSerialNumber", .sign "::=", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part42 : List Asn1.Item := [
  .name "PKCertIdentifier", .sign "::=", .name "CHOICE", .sign "{",
  .name "issuerSerialNumber", .name "IssuerSerialNumber", .sign ",",
  .name "fingerprintPKC", .sign "[", .number "0", .sign "]", .name "IMPLICIT", .name "FingerPrint", .sign "{", .name "Certificate", .sign "}", .sign ",",
  .name "fingerprintPK", .sign "[", .number "1", .sign "]", .name "IMPLICIT", .name "FingerPrint", .sign "{", .name "PublicKey", .sign "}", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part43 : List Asn1.Item := [
  .name "IssuerSerialNumber", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "issuer", .name "Name", .sign ",",
  .name "serialNumber", .name "CertificateSerialNumber", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part44 : List Asn1.Item := [
  .name "pkiUser", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "KIND", .name "auxiliary",
  .name "MAY", .name "CONTAIN", .sign "{", .name "userCertificate", .sign "}",
  .name "LDAP-NAME", .sign "{", .quoted "pkiUser", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-oc-pkiUser", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part45 : List Asn1.Item := [
  .name "pkiCA", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "KIND", .name "auxiliary",
  .name "MAY", .name "CONTAIN", .sign "{", .name "cACertificate", .sign "|",
  .name "certificateRevocationList", .sign "|",
  .name "eepkCertificateRevocationList", .sign "|",
  .name "authorityRevocationList", .sign "|",
  .name "crossCertificatePair", .sign "}",
  .name "LDAP-NAME", .sign "{", .quoted "pkiCA", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-oc-pkiCA", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part46 : List Asn1.Item := [
  .name "cRLDistributionPoint", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "KIND", .name "structural",
  .name "MUST", .name "CONTAIN", .sign "{", .name "commonName", .sign "}",
  .name "MAY", .name "CONTAIN", .sign "{", .name "certificateRevocationList", .sign "|",
  .name "eepkCertificateRevocationList", .sign "|",
  .name "authorityRevocationList", .sign "|",
  .name "deltaRevocationList", .sign "}",
  .name "LDAP-NAME", .sign "{", .quoted "cRLDistributionPoint", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-oc-cRLDistributionPoint", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part47 : List Asn1.Item := [
  .name "cRLDistPtNameForm", .name "NAME-FORM", .sign "::=", .sign "{",
  .name "NAMES", .name "cRLDistributionPoint",
  .name "WITH", .name "ATTRIBUTES", .sign "{", .name "commonName", .sign "}",
  .name "ID", .name "id-nf-cRLDistPtNameForm", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part48 : List Asn1.Item := [
  .name "deltaCRL", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "KIND", .name "auxiliary",
  .name "MAY", .name "CONTAIN", .sign "{", .name "deltaRevocationList", .sign "}",
  .name "LDAP-NAME", .sign "{", .quoted "deltaCRL", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-oc-deltaCRL", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part49 : List Asn1.Item := [
  .name "cpCps", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "KIND", .name "auxiliary",
  .name "MAY", .name "CONTAIN", .sign "{", .name "certificatePolicy", .sign "|",
  .name "certificationPracticeStmt", .sign "}",
  .name "LDAP-NAME", .sign "{", .quoted "cpCps", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-oc-cpCps", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part50 : List Asn1.Item := [
  .name "pkiCertPath", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "KIND", .name "auxiliary",
  .name "MAY", .name "CONTAIN", .sign "{", .name "pkiPath", .sign "}",
  .name "LDAP-NAME", .sign "{", .quoted "pkiCertPath", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-oc-pkiCertPath", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part51 : List Asn1.Item := [
  .name "userCertificate", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "Certificate",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "certificateExactMatch",
  .name "LDAP-SYNTAX", .name "x509Certificate", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "userCertificate", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-at-userCertificate", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part52 : List Asn1.Item := [
  .name "cACertificate", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "Certificate",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "certificateExactMatch",
  .name "LDAP-SYNTAX", .name "x509Certificate", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "cACertificate", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-at-cAcertificate", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part53 : List Asn1.Item := [
  .name "crossCertificatePair", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "CertificatePair",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "certificatePairExactMatch",
  .name "LDAP-SYNTAX", .name "x509CertificatePair", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "crossCertificatePair", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-at-crossCertificatePair", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part54 : List Asn1.Item := [
  .name "CertificatePair", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "issuedToThisCA", .sign "[", .number "0", .sign "]", .name "Certificate", .name "OPTIONAL", .sign ",",
  .name "issuedByThisCA", .sign "[", .number "1", .sign "]", .name "Certificate", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}",
  .sign "(", .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "issuedToThisCA", .name "PRESENT", .sign "}", .sign "|",
  .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "issuedByThisCA", .name "PRESENT", .sign "}", .sign ")"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part55 : List Asn1.Item := [
  .name "certificateRevocationList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "CertificateList",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "certificateListExactMatch",
  .name "LDAP-SYNTAX", .name "x509CertificateList", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "certificateRevocationList", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-at-certificateRevocationList", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part56 : List Asn1.Item := [
  .name "eepkCertificateRevocationList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "CertificateList",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "certificateListExactMatch",
  .name "LDAP-SYNTAX", .name "x509CertificateList", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "eepkCertificateRevocationList", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-at-eepkCertificateRevocationList", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part57 : List Asn1.Item := [
  .name "authorityRevocationList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "CertificateList",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "certificateListExactMatch",
  .name "LDAP-SYNTAX", .name "x509CertificateList", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "authorityRevocationList", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-at-authorityRevocationList", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part58 : List Asn1.Item := [
  .name "deltaRevocationList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "CertificateList",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "certificateListExactMatch",
  .name "LDAP-SYNTAX", .name "x509CertificateList", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "deltaRevocationList", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-at-deltaRevocationList", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part59 : List Asn1.Item := [
  .name "supportedAlgorithms", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "SupportedAlgorithm",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "algorithmIdentifierMatch",
  .name "LDAP-SYNTAX", .name "x509SupportedAlgorithm", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "supportedAlgorithms", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-at-supportedAlgorithms", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part60 : List Asn1.Item := [
  .name "SupportedAlgorithm", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "algorithmIdentifier", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "intendedUsage", .sign "[", .number "0", .sign "]", .name "KeyUsage", .name "OPTIONAL", .sign ",",
  .name "intendedCertificatePolicies", .sign "[", .number "1", .sign "]", .name "CertificatePoliciesSyntax", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part61 : List Asn1.Item := [
  .name "certificationPracticeStmt", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "InfoSyntax",
  .name "ID", .name "id-at-certificationPracticeStmt", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part62 : List Asn1.Item := [
  .name "InfoSyntax", .sign "::=", .name "CHOICE", .sign "{",
  .name "content", .name "UnboundedDirectoryString", .sign ",",
  .name "pointer", .name "SEQUENCE", .sign "{",
  .name "name", .name "GeneralNames", .sign ",",
  .name "hash", .name "HASH", .sign "{", .name "HashedPolicyInfo", .sign "}", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part63 : List Asn1.Item := [
  .name "POLICY", .sign "::=", .name "TYPE-IDENTIFIER"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part64 : List Asn1.Item := [
  .name "HashedPolicyInfo", .sign "::=", .name "POLICY", .sign ".", .field "Type", .sign "(", .sign "{", .name "Policies", .sign "}", .sign ")"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part65 : List Asn1.Item := [
  .name "Policies", .name "POLICY", .sign "::=", .sign "{", .sign "...", .sign "}",
  .name "certificatePolicy", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "PolicySyntax",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "policyMatch",
  .name "ID", .name "id-at-certificatePolicy", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part66 : List Asn1.Item := [
  .name "PolicySyntax", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "policyIdentifier", .name "PolicyID", .sign ",",
  .name "policySyntax", .name "InfoSyntax", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part67 : List Asn1.Item := [
  .name "PolicyID", .sign "::=", .name "CertPolicyId"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part68 : List Asn1.Item := [
  .name "pkiPath", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "PkiPath",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "pkiPathMatch",
  .name "ID", .name "id-at-pkiPath", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part69 : List Asn1.Item := [
  .name "supportedPublicKeyAlgorithms", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "SupportedPublicKeyAlgorithms",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "algorithmIdentifierMatch",
  .name "LDAP-SYNTAX", .name "x509SupportedPublicKeyAlgos", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "supportedPublicKeyAlgorithms", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-at-supportedPublicKeyAlgorithms", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part70 : List Asn1.Item := [
  .name "SupportedPublicKeyAlgorithms", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "algorithmIdentifier", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedPublicKeyAlgos", .sign "}", .sign "}", .sign ",",
  .name "minKeySize", .name "INTEGER", .sign ",",
  .name "extensions", .sign "[", .number "0", .sign "]", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "OidOrAttr", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part71 : List Asn1.Item := [
  .name "SupportedPublicKeyAlgos", .name "ALGORITHM", .sign "::=", .sign "{", .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part72 : List Asn1.Item := [
  .name "OidOrAttr", .sign "::=", .name "CHOICE", .sign "{",
  .name "oid", .name "ATTRIBUTE", .sign ".", .field "id", .sign "(", .sign "{", .name "ExtAttributes", .sign "}", .sign ")", .sign ",",
  .name "attribute", .name "Attribute", .sign "{", .sign "{", .name "ExtAttributes", .sign "}", .sign "}", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part73 : List Asn1.Item := [
  .name "ExtAttributes", .name "ATTRIBUTE", .sign "::=", .sign "{", .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part74 : List Asn1.Item := [
  .name "userPassword", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OCTET", .name "STRING", .sign "(", .name "SIZE", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")", .sign ")",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "octetStringMatch",
  .name "LDAP-SYNTAX", .name "octetString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "userPassword", .sign "}",
  .name "ID", .name "id-at-userPassword", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part75 : List Asn1.Item := [
  .name "x509SupportedPublicKeyAlgos", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "DIRECTORY", .name "SYNTAX", .name "SupportedPublicKeyAlgorithms",
  .name "ID", .name "id-asx-x509SupportedPublicKeyAlgos", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part76 : List Asn1.Item := [
  .name "x509Certificate", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "DIRECTORY", .name "SYNTAX", .name "Certificate",
  .name "ID", .name "id-lsx-x509Certificate", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part77 : List Asn1.Item := [
  .name "x509CertificateList", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "DIRECTORY", .name "SYNTAX", .name "CertificateList",
  .name "ID", .name "id-lsx-x509CertificateList", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part78 : List Asn1.Item := [
  .name "x509CertificatePair", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "DIRECTORY", .name "SYNTAX", .name "CertificatePair",
  .name "ID", .name "id-lsx-x509CertificatePair", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part79 : List Asn1.Item := [
  .name "x509SupportedAlgorithm", .name "SYNTAX-NAME", .sign "::=", .sign "{"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part80 : List Asn1.Item := [
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "DIRECTORY", .name "SYNTAX", .name "SupportedAlgorithm",
  .name "ID", .name "id-lsx-x509SupportedAlgorithm", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part81 : List Asn1.Item := [
  .name "id-oc-cRLDistributionPoint", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "19", .sign "}",
  .name "id-oc-pkiUser", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "21", .sign "}",
  .name "id-oc-pkiCA", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "22", .sign "}",
  .name "id-oc-deltaCRL", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "23", .sign "}",
  .name "id-oc-cpCps", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "30", .sign "}",
  .name "id-oc-pkiCertPath", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "31", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part82 : List Asn1.Item := [
  .name "id-nf-cRLDistPtNameForm", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-nf", .number "14", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part83 : List Asn1.Item := [
  .name "id-at-userPassword", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "35", .sign "}",
  .name "id-at-userCertificate", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "36", .sign "}",
  .name "id-at-cAcertificate", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "37", .sign "}",
  .name "id-at-authorityRevocationList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "38", .sign "}",
  .name "id-at-certificateRevocationList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "39", .sign "}",
  .name "id-at-crossCertificatePair", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "40", .sign "}",
  .name "id-at-supportedAlgorithms", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "52", .sign "}",
  .name "id-at-deltaRevocationList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "53", .sign "}",
  .name "id-at-certificationPracticeStmt", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "68", .sign "}",
  .name "id-at-certificatePolicy", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "69", .sign "}",
  .name "id-at-pkiPath", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "70", .sign "}",
  .name "id-at-eepkCertificateRevocationList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "101", .sign "}",
  .name "id-at-supportedPublicKeyAlgorithms", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "103", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part84 : List Asn1.Item := [
  .name "id-asx-x509SupportedPublicKeyAlgos", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-asx", .number "10", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part85 : List Asn1.Item := [
  .name "id-lsx-x509Certificate", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "8", .sign "}",
  .name "id-lsx-x509CertificateList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "9", .sign "}",
  .name "id-lsx-x509CertificatePair", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "10", .sign "}",
  .name "id-lsx-x509SupportedAlgorithm", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "49", .sign "}"]

/-- (X.509, annex A) -/
def AuthenticationFramework.part86 : List Asn1.Item := [
  .name "END"]

/-- All of it. -/
def AuthenticationFramework : String := Asn1.textOf ([AuthenticationFramework.part1, AuthenticationFramework.part2, AuthenticationFramework.part3, AuthenticationFramework.part4, AuthenticationFramework.part5, AuthenticationFramework.part6, AuthenticationFramework.part7, AuthenticationFramework.part8, AuthenticationFramework.part9, AuthenticationFramework.part10, AuthenticationFramework.part11, AuthenticationFramework.part12, AuthenticationFramework.part13, AuthenticationFramework.part14, AuthenticationFramework.part15, AuthenticationFramework.part16, AuthenticationFramework.part17, AuthenticationFramework.part18, AuthenticationFramework.part19, AuthenticationFramework.part20, AuthenticationFramework.part21, AuthenticationFramework.part22, AuthenticationFramework.part23, AuthenticationFramework.part24, AuthenticationFramework.part25, AuthenticationFramework.part26, AuthenticationFramework.part27, AuthenticationFramework.part28, AuthenticationFramework.part29, AuthenticationFramework.part30, AuthenticationFramework.part31, AuthenticationFramework.part32, AuthenticationFramework.part33, AuthenticationFramework.part34, AuthenticationFramework.part35, AuthenticationFramework.part36, AuthenticationFramework.part37, AuthenticationFramework.part38, AuthenticationFramework.part39, AuthenticationFramework.part40, AuthenticationFramework.part41, AuthenticationFramework.part42, AuthenticationFramework.part43, AuthenticationFramework.part44, AuthenticationFramework.part45, AuthenticationFramework.part46, AuthenticationFramework.part47, AuthenticationFramework.part48, AuthenticationFramework.part49, AuthenticationFramework.part50] ++
  [AuthenticationFramework.part51, AuthenticationFramework.part52, AuthenticationFramework.part53, AuthenticationFramework.part54, AuthenticationFramework.part55, AuthenticationFramework.part56, AuthenticationFramework.part57, AuthenticationFramework.part58, AuthenticationFramework.part59, AuthenticationFramework.part60, AuthenticationFramework.part61, AuthenticationFramework.part62, AuthenticationFramework.part63, AuthenticationFramework.part64, AuthenticationFramework.part65, AuthenticationFramework.part66, AuthenticationFramework.part67, AuthenticationFramework.part68, AuthenticationFramework.part69, AuthenticationFramework.part70, AuthenticationFramework.part71, AuthenticationFramework.part72, AuthenticationFramework.part73, AuthenticationFramework.part74, AuthenticationFramework.part75, AuthenticationFramework.part76, AuthenticationFramework.part77, AuthenticationFramework.part78, AuthenticationFramework.part79, AuthenticationFramework.part80, AuthenticationFramework.part81, AuthenticationFramework.part82, AuthenticationFramework.part83, AuthenticationFramework.part84, AuthenticationFramework.part85, AuthenticationFramework.part86]).flatten

/-- (X.509, annex A) -/
def CertificateExtensions.part1 : List Asn1.Item := [
  .name "CertificateExtensions",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "certificateExtensions", .sign "(", .number "26", .sign ")", .number "9", .sign "}",
  .name "DEFINITIONS", .name "IMPLICIT", .name "TAGS", .sign "::=",
  .name "BEGIN"]

/-- (X.509, annex A) -/
def CertificateExtensions.part2 : List Asn1.Item := [
  .name "IMPORTS"]

/-- (X.509, annex A) -/
def CertificateExtensions.part3 : List Asn1.Item := [
  .name "id-at", .sign ",", .name "id-ce", .sign ",", .name "id-ldx", .sign ",", .name "id-mr",
  .name "FROM", .name "UsefulDefinitions",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "usefulDefinitions", .sign "(", .number "0", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.509, annex A) -/
def CertificateExtensions.part4 : List Asn1.Item := [
  .name "Name", .sign ",", .name "RelativeDistinguishedName", .sign ",", .name "Attribute", .sign "{", .sign "}", .sign ",", .name "MATCHING-RULE", .sign ",",
  .name "SupportedAttributes", .sign ",", .name "SYNTAX-NAME",
  .name "FROM", .name "InformationFramework",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "informationFramework", .sign "(", .number "1", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.509, annex A) -/
def CertificateExtensions.part5 : List Asn1.Item := [
  .name "AvlSerialNumber", .sign ",", .name "CertificateSerialNumber", .sign ",", .name "CertificateList", .sign ",", .name "AlgorithmIdentifier", .sign "{", .sign "}", .sign ",",
  .name "EXTENSION", .sign ",", .name "Time", .sign ",", .name "PolicyID", .sign ",", .name "SupportedAlgorithms",
  .name "FROM", .name "AuthenticationFramework"]

/-- (X.509, annex A) -/
def CertificateExtensions.part6 : List Asn1.Item := [
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "authenticationFramework", .sign "(", .number "7", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.509, annex A) -/
def CertificateExtensions.part7 : List Asn1.Item := [
  .name "UnboundedDirectoryString",
  .name "FROM", .name "SelectedAttributeTypes",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "selectedAttributeTypes", .sign "(", .number "5", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.509, annex A) -/
def CertificateExtensions.part8 : List Asn1.Item := [
  .name "ORAddress",
  .name "FROM", .name "PkiPmiExternalDataTypes",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "pkiPmiExternalDataTypes", .sign "(", .number "40", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS", .sign ";"]

/-- (X.509, annex A) -/
def CertificateExtensions.part9 : List Asn1.Item := [
  .name "authorityKeyIdentifier", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AuthorityKeyIdentifier",
  .name "IDENTIFIED", .name "BY", .name "id-ce-authorityKeyIdentifier", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part10 : List Asn1.Item := [
  .name "AuthorityKeyIdentifier", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "keyIdentifier", .sign "[", .number "0", .sign "]", .name "KeyIdentifier", .name "OPTIONAL", .sign ",",
  .name "authorityCertIssuer", .sign "[", .number "1", .sign "]", .name "GeneralNames", .name "OPTIONAL", .sign ",",
  .name "authorityCertSerialNumber", .sign "[", .number "2", .sign "]", .name "CertificateSerialNumber", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}",
  .sign "(", .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "authorityCertIssuer", .name "PRESENT", .sign ",",
  .name "authorityCertSerialNumber", .name "PRESENT", .sign "}", .sign "|",
  .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "authorityCertIssuer", .name "ABSENT", .sign ",",
  .name "authorityCertSerialNumber", .name "ABSENT", .sign "}", .sign ")"]

/-- (X.509, annex A) -/
def CertificateExtensions.part11 : List Asn1.Item := [
  .name "KeyIdentifier", .sign "::=", .name "OCTET", .name "STRING"]

/-- (X.509, annex A) -/
def CertificateExtensions.part12 : List Asn1.Item := [
  .name "subjectKeyIdentifier", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "SubjectKeyIdentifier",
  .name "IDENTIFIED", .name "BY", .name "id-ce-subjectKeyIdentifier", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part13 : List Asn1.Item := [
  .name "SubjectKeyIdentifier", .sign "::=", .name "KeyIdentifier"]

/-- (X.509, annex A) -/
def CertificateExtensions.part14 : List Asn1.Item := [
  .name "keyUsage", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "KeyUsage",
  .name "IDENTIFIED", .name "BY", .name "id-ce-keyUsage", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part15 : List Asn1.Item := [
  .name "KeyUsage", .sign "::=", .name "BIT", .name "STRING", .sign "{",
  .name "digitalSignature", .sign "(", .number "0", .sign ")", .sign ",",
  .name "contentCommitment", .sign "(", .number "1", .sign ")", .sign ",",
  .name "keyEncipherment", .sign "(", .number "2", .sign ")", .sign ",",
  .name "dataEncipherment", .sign "(", .number "3", .sign ")", .sign ",",
  .name "keyAgreement", .sign "(", .number "4", .sign ")", .sign ",",
  .name "keyCertSign", .sign "(", .number "5", .sign ")", .sign ",",
  .name "cRLSign", .sign "(", .number "6", .sign ")", .sign ",",
  .name "encipherOnly", .sign "(", .number "7", .sign ")", .sign ",",
  .name "decipherOnly", .sign "(", .number "8", .sign ")", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part16 : List Asn1.Item := [
  .name "extKeyUsage", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "KeyPurposeId",
  .name "IDENTIFIED", .name "BY", .name "id-ce-extKeyUsage", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part17 : List Asn1.Item := [
  .name "KeyPurposeId", .sign "::=", .name "OBJECT", .name "IDENTIFIER"]

/-- (X.509, annex A) -/
def CertificateExtensions.part18 : List Asn1.Item := [
  .name "privateKeyUsagePeriod", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "PrivateKeyUsagePeriod",
  .name "IDENTIFIED", .name "BY", .name "id-ce-privateKeyUsagePeriod", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part19 : List Asn1.Item := [
  .name "PrivateKeyUsagePeriod", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "notBefore", .sign "[", .number "0", .sign "]", .name "GeneralizedTime", .name "OPTIONAL", .sign ",",
  .name "notAfter", .sign "[", .number "1", .sign "]", .name "GeneralizedTime", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}",
  .sign "(", .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "notBefore", .name "PRESENT", .sign "}", .sign "|",
  .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "notAfter", .name "PRESENT", .sign "}", .sign ")"]

/-- (X.509, annex A) -/
def CertificateExtensions.part20 : List Asn1.Item := [
  .name "certificatePolicies", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "CertificatePoliciesSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-certificatePolicies", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part21 : List Asn1.Item := [
  .name "CertificatePoliciesSyntax", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "PolicyInformation"]

/-- (X.509, annex A) -/
def CertificateExtensions.part22 : List Asn1.Item := [
  .name "PolicyInformation", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "policyIdentifier", .name "CertPolicyId", .sign ",",
  .name "policyQualifiers", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "PolicyQualifierInfo", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part23 : List Asn1.Item := [
  .name "CertPolicyId", .sign "::=", .name "OBJECT", .name "IDENTIFIER"]

/-- (X.509, annex A) -/
def CertificateExtensions.part24 : List Asn1.Item := [
  .name "PolicyQualifierInfo", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "policyQualifierId", .name "CERT-POLICY-QUALIFIER", .sign ".", .field "id", .sign "(", .sign "{", .name "SupportedPolicyQualifiers", .sign "}", .sign ")", .sign ",",
  .name "qualifier", .name "CERT-POLICY-QUALIFIER", .sign ".", .field "Qualifier",
  .sign "(", .sign "{", .name "SupportedPolicyQualifiers", .sign "}", .sign "{", .sign "@", .name "policyQualifierId", .sign "}", .sign ")", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part25 : List Asn1.Item := [
  .name "SupportedPolicyQualifiers", .name "CERT-POLICY-QUALIFIER", .sign "::=", .sign "{", .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part26 : List Asn1.Item := [
  .name "anyPolicy", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce-certificatePolicies", .number "0", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part27 : List Asn1.Item := [
  .name "CERT-POLICY-QUALIFIER", .sign "::=", .name "CLASS", .sign "{",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign ",",
  .field "Qualifier", .name "OPTIONAL", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "POLICY-QUALIFIER-ID", .field "id",
  .sign "[", .name "QUALIFIER-TYPE", .field "Qualifier", .sign "]", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part28 : List Asn1.Item := [
  .name "policyMappings", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "PolicyMappingsSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-policyMappings", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part29 : List Asn1.Item := [
  .name "PolicyMappingsSyntax", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "SEQUENCE", .sign "{",
  .name "issuerDomainPolicy", .name "CertPolicyId", .sign ",",
  .name "subjectDomainPolicy", .name "CertPolicyId", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part30 : List Asn1.Item := [
  .name "authorizationValidation", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AvlId",
  .name "IDENTIFIED", .name "BY", .name "id-ce-authorizationValidation", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part31 : List Asn1.Item := [
  .name "AvlId", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "issuer", .name "Name", .sign ",",
  .name "serialNumber", .name "AvlSerialNumber", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part32 : List Asn1.Item := [
  .name "subjectAltName", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "GeneralNames",
  .name "IDENTIFIED", .name "BY", .name "id-ce-subjectAltName", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part33 : List Asn1.Item := [
  .name "GeneralNames", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "GeneralName"]

/-- (X.509, annex A) -/
def CertificateExtensions.part34 : List Asn1.Item := [
  .name "GeneralName", .sign "::=", .name "CHOICE", .sign "{",
  .name "otherName", .sign "[", .number "0", .sign "]", .name "INSTANCE", .name "OF", .name "OTHER-NAME", .sign ",",
  .name "rfc822Name", .sign "[", .number "1", .sign "]", .name "IA5String", .sign ",",
  .name "dNSName", .sign "[", .number "2", .sign "]", .name "IA5String", .sign ",",
  .name "x400Address", .sign "[", .number "3", .sign "]", .name "ORAddress", .sign ",",
  .name "directoryName", .sign "[", .number "4", .sign "]", .name "Name", .sign ",",
  .name "ediPartyName", .sign "[", .number "5", .sign "]", .name "EDIPartyName", .sign ",",
  .name "uniformResourceIdentifier", .sign "[", .number "6", .sign "]", .name "IA5String", .sign ",",
  .name "iPAddress", .sign "[", .number "7", .sign "]", .name "OCTET", .name "STRING", .sign ",",
  .name "registeredID", .sign "[", .number "8", .sign "]", .name "OBJECT", .name "IDENTIFIER", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part35 : List Asn1.Item := [
  .name "OTHER-NAME", .sign "::=", .name "TYPE-IDENTIFIER"]

/-- (X.509, annex A) -/
def CertificateExtensions.part36 : List Asn1.Item := [
  .name "EDIPartyName", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "nameAssigner", .sign "[", .number "0", .sign "]", .name "UnboundedDirectoryString", .name "OPTIONAL", .sign ",",
  .name "partyName", .sign "[", .number "1", .sign "]", .name "UnboundedDirectoryString", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part37 : List Asn1.Item := [
  .name "issuerAltName", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "GeneralNames",
  .name "IDENTIFIED", .name "BY", .name "id-ce-issuerAltName", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part38 : List Asn1.Item := [
  .name "subjectDirectoryAttributes", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AttributesSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-subjectDirectoryAttributes", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part39 : List Asn1.Item := [
  .name "AttributesSyntax", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "Attribute", .sign "{", .sign "{", .name "SupportedAttributes", .sign "}", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part40 : List Asn1.Item := [
  .name "associatedInformation", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AttributesSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-associatedInformation", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part41 : List Asn1.Item := [
  .name "basicConstraints", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "BasicConstraintsSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-basicConstraints", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part42 : List Asn1.Item := [
  .name "BasicConstraintsSyntax", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "cA", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .name "pathLenConstraint", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part43 : List Asn1.Item := [
  .name "nameConstraints", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "NameConstraintsSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-nameConstraints", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part44 : List Asn1.Item := [
  .name "NameConstraintsSyntax", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "permittedSubtrees", .sign "[", .number "0", .sign "]", .name "GeneralSubtrees", .name "OPTIONAL", .sign ",",
  .name "excludedSubtrees", .sign "[", .number "1", .sign "]", .name "GeneralSubtrees", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}",
  .sign "(", .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "permittedSubtrees", .name "PRESENT", .sign "}", .sign "|",
  .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "excludedSubtrees", .name "PRESENT", .sign "}", .sign ")"]

/-- (X.509, annex A) -/
def CertificateExtensions.part45 : List Asn1.Item := [
  .name "GeneralSubtrees", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "GeneralSubtree"]

/-- (X.509, annex A) -/
def CertificateExtensions.part46 : List Asn1.Item := [
  .name "GeneralSubtree", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "base", .name "GeneralName", .sign ",",
  .name "minimum", .sign "[", .number "0", .sign "]", .name "BaseDistance", .name "DEFAULT", .number "0", .sign ",",
  .name "maximum", .sign "[", .number "1", .sign "]", .name "BaseDistance", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part47 : List Asn1.Item := [
  .name "BaseDistance", .sign "::=", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")"]

/-- (X.509, annex A) -/
def CertificateExtensions.part48 : List Asn1.Item := [
  .name "policyConstraints", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "PolicyConstraintsSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-policyConstraints", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part49 : List Asn1.Item := [
  .name "PolicyConstraintsSyntax", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "requireExplicitPolicy", .sign "[", .number "0", .sign "]", .name "SkipCerts", .name "OPTIONAL", .sign ",",
  .name "inhibitPolicyMapping", .sign "[", .number "1", .sign "]", .name "SkipCerts", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}",
  .sign "(", .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "requireExplicitPolicy", .name "PRESENT", .sign "}", .sign "|",
  .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "inhibitPolicyMapping", .name "PRESENT", .sign "}", .sign ")"]

/-- (X.509, annex A) -/
def CertificateExtensions.part50 : List Asn1.Item := [
  .name "SkipCerts", .sign "::=", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")"]

/-- (X.509, annex A) -/
def CertificateExtensions.part51 : List Asn1.Item := [
  .name "inhibitAnyPolicy", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "SkipCerts",
  .name "IDENTIFIED", .name "BY", .name "id-ce-inhibitAnyPolicy", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part52 : List Asn1.Item := [
  .name "cRLNumber", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "CRLNumber",
  .name "IDENTIFIED", .name "BY", .name "id-ce-cRLNumber", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part53 : List Asn1.Item := [
  .name "CRLNumber", .sign "::=", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")"]

/-- (X.509, annex A) -/
def CertificateExtensions.part54 : List Asn1.Item := [
  .name "crlScope", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "CRLScopeSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-cRLScope", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part55 : List Asn1.Item := [
  .name "CRLScopeSyntax", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "PerAuthorityScope"]

/-- (X.509, annex A) -/
def CertificateExtensions.part56 : List Asn1.Item := [
  .name "PerAuthorityScope", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "authorityName", .sign "[", .number "0", .sign "]", .name "GeneralName", .name "OPTIONAL", .sign ",",
  .name "distributionPoint", .sign "[", .number "1", .sign "]", .name "DistributionPointName", .name "OPTIONAL", .sign ",",
  .name "onlyContains", .sign "[", .number "2", .sign "]", .name "OnlyCertificateTypes", .name "OPTIONAL", .sign ",",
  .name "onlySomeReasons", .sign "[", .number "4", .sign "]", .name "ReasonFlags", .name "OPTIONAL", .sign ",",
  .name "serialNumberRange", .sign "[", .number "5", .sign "]", .name "NumberRange", .name "OPTIONAL", .sign ",",
  .name "subjectKeyIdRange", .sign "[", .number "6", .sign "]", .name "NumberRange", .name "OPTIONAL", .sign ",",
  .name "nameSubtrees", .sign "[", .number "7", .sign "]", .name "GeneralNames", .name "OPTIONAL", .sign ",",
  .name "baseRevocationInfo", .sign "[", .number "9", .sign "]", .name "BaseRevocationInfo", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part57 : List Asn1.Item := [
  .name "OnlyCertificateTypes", .sign "::=", .name "BIT", .name "STRING", .sign "{",
  .name "user", .sign "(", .number "0", .sign ")", .sign ",",
  .name "authority", .sign "(", .number "1", .sign ")", .sign ",",
  .name "attribute", .sign "(", .number "2", .sign ")", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part58 : List Asn1.Item := [
  .name "NumberRange", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "startingNumber", .sign "[", .number "0", .sign "]", .name "INTEGER", .name "OPTIONAL", .sign ",",
  .name "endingNumber", .sign "[", .number "1", .sign "]", .name "INTEGER", .name "OPTIONAL", .sign ",",
  .name "modulus", .name "INTEGER", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part59 : List Asn1.Item := [
  .name "BaseRevocationInfo", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "cRLStreamIdentifier", .sign "[", .number "0", .sign "]", .name "CRLStreamIdentifier", .name "OPTIONAL", .sign ",",
  .name "cRLNumber", .sign "[", .number "1", .sign "]", .name "CRLNumber", .sign ",",
  .name "baseThisUpdate", .sign "[", .number "2", .sign "]", .name "GeneralizedTime", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part60 : List Asn1.Item := [
  .name "statusReferrals", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "StatusReferrals",
  .name "IDENTIFIED", .name "BY", .name "id-ce-statusReferrals", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part61 : List Asn1.Item := [
  .name "StatusReferrals", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "StatusReferral"]

/-- (X.509, annex A) -/
def CertificateExtensions.part62 : List Asn1.Item := [
  .name "StatusReferral", .sign "::=", .name "CHOICE", .sign "{",
  .name "cRLReferral", .sign "[", .number "0", .sign "]", .name "CRLReferral", .sign ",",
  .name "otherReferral", .sign "[", .number "1", .sign "]", .name "INSTANCE", .name "OF", .name "OTHER-REFERRAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part63 : List Asn1.Item := [
  .name "CRLReferral", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "issuer", .sign "[", .number "0", .sign "]", .name "GeneralName", .name "OPTIONAL", .sign ",",
  .name "location", .sign "[", .number "1", .sign "]", .name "GeneralName", .name "OPTIONAL", .sign ",",
  .name "deltaRefInfo", .sign "[", .number "2", .sign "]", .name "DeltaRefInfo", .name "OPTIONAL", .sign ",",
  .name "cRLScope", .name "CRLScopeSyntax", .sign ",",
  .name "lastUpdate", .sign "[", .number "3", .sign "]", .name "GeneralizedTime", .name "OPTIONAL", .sign ",",
  .name "lastChangedCRL", .sign "[", .number "4", .sign "]", .name "GeneralizedTime", .name "OPTIONAL", .sign ",",
  .sign "...",
  .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part64 : List Asn1.Item := [
  .name "DeltaRefInfo", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "deltaLocation", .name "GeneralName", .sign ",",
  .name "lastDelta", .name "GeneralizedTime", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part65 : List Asn1.Item := [
  .name "OTHER-REFERRAL", .sign "::=", .name "TYPE-IDENTIFIER"]

/-- (X.509, annex A) -/
def CertificateExtensions.part66 : List Asn1.Item := [
  .name "cRLStreamIdentifier", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "CRLStreamIdentifier",
  .name "IDENTIFIED", .name "BY", .name "id-ce-cRLStreamIdentifier", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part67 : List Asn1.Item := [
  .name "CRLStreamIdentifier", .sign "::=", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")"]

/-- (X.509, annex A) -/
def CertificateExtensions.part68 : List Asn1.Item := [
  .name "orderedList", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "OrderedListSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-orderedList", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part69 : List Asn1.Item := [
  .name "OrderedListSyntax", .sign "::=", .name "ENUMERATED", .sign "{",
  .name "ascSerialNum", .sign "(", .number "0", .sign ")", .sign ",",
  .name "ascRevDate", .sign "(", .number "1", .sign ")", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part70 : List Asn1.Item := [
  .name "deltaInfo", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "DeltaInformation",
  .name "IDENTIFIED", .name "BY", .name "id-ce-deltaInfo", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part71 : List Asn1.Item := [
  .name "DeltaInformation", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "deltaLocation", .name "GeneralName", .sign ",",
  .name "nextDelta", .name "GeneralizedTime", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part72 : List Asn1.Item := [
  .name "toBeRevoked", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "ToBeRevokedSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-toBeRevoked", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part73 : List Asn1.Item := [
  .name "ToBeRevokedSyntax", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "ToBeRevokedGroup"]

/-- (X.509, annex A) -/
def CertificateExtensions.part74 : List Asn1.Item := [
  .name "ToBeRevokedGroup", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "certificateIssuer", .sign "[", .number "0", .sign "]", .name "GeneralName", .name "OPTIONAL", .sign ",",
  .name "reasonInfo", .sign "[", .number "1", .sign "]", .name "ReasonInfo", .name "OPTIONAL", .sign ",",
  .name "revocationTime", .name "GeneralizedTime", .sign ",",
  .name "certificateGroup", .name "CertificateGroup", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part75 : List Asn1.Item := [
  .name "ReasonInfo", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "reasonCode", .name "CRLReason", .sign ",",
  .name "holdInstructionCode", .name "HoldInstruction", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part76 : List Asn1.Item := [
  .name "CertificateGroup", .sign "::=", .name "CHOICE", .sign "{",
  .name "serialNumbers", .sign "[", .number "0", .sign "]", .name "CertificateSerialNumbers", .sign ",",
  .name "serialNumberRange", .sign "[", .number "1", .sign "]", .name "CertificateGroupNumberRange", .sign ",",
  .name "nameSubtree", .sign "[", .number "2", .sign "]", .name "GeneralName", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part77 : List Asn1.Item := [
  .name "CertificateGroupNumberRange", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "startingNumber", .sign "[", .number "0", .sign "]", .name "INTEGER", .sign ",",
  .name "endingNumber", .sign "[", .number "1", .sign "]", .name "INTEGER", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part78 : List Asn1.Item := [
  .name "CertificateSerialNumbers", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "CertificateSerialNumber"]

/-- (X.509, annex A) -/
def CertificateExtensions.part79 : List Asn1.Item := [
  .name "revokedGroups", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "RevokedGroupsSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-revokedGroups", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part80 : List Asn1.Item := [
  .name "RevokedGroupsSyntax", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "RevokedGroup"]

/-- (X.509, annex A) -/
def CertificateExtensions.part81 : List Asn1.Item := [
  .name "RevokedGroup", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "certificateIssuer", .sign "[", .number "0", .sign "]", .name "GeneralName", .name "OPTIONAL", .sign ",",
  .name "reasonInfo", .sign "[", .number "1", .sign "]", .name "ReasonInfo", .name "OPTIONAL", .sign ",",
  .name "invalidityDate", .sign "[", .number "2", .sign "]", .name "GeneralizedTime", .name "OPTIONAL", .sign ",",
  .name "revokedcertificateGroup", .sign "[", .number "3", .sign "]", .name "RevokedCertificateGroup", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part82 : List Asn1.Item := [
  .name "RevokedCertificateGroup", .sign "::=", .name "CHOICE", .sign "{",
  .name "serialNumberRange", .name "NumberRange", .sign ",",
  .name "nameSubtree", .name "GeneralName", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part83 : List Asn1.Item := [
  .name "expiredCertsOnCRL", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "ExpiredCertsOnCRL",
  .name "IDENTIFIED", .name "BY", .name "id-ce-expiredCertsOnCRL", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part84 : List Asn1.Item := [
  .name "ExpiredCertsOnCRL", .sign "::=", .name "GeneralizedTime"]

/-- (X.509, annex A) -/
def CertificateExtensions.part85 : List Asn1.Item := [
  .name "reasonCode", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "CRLReason",
  .name "IDENTIFIED", .name "BY", .name "id-ce-reasonCode", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part86 : List Asn1.Item := [
  .name "CRLReason", .sign "::=", .name "ENUMERATED", .sign "{",
  .name "unspecified", .sign "(", .number "0", .sign ")", .sign ",",
  .name "keyCompromise", .sign "(", .number "1", .sign ")", .sign ",",
  .name "cACompromise", .sign "(", .number "2", .sign ")", .sign ",",
  .name "affiliationChanged", .sign "(", .number "3", .sign ")", .sign ",",
  .name "superseded", .sign "(", .number "4", .sign ")", .sign ",",
  .name "cessationOfOperation", .sign "(", .number "5", .sign ")", .sign ",",
  .name "certificateHold", .sign "(", .number "6", .sign ")", .sign ",",
  .name "removeFromCRL", .sign "(", .number "8", .sign ")", .sign ",",
  .name "privilegeWithdrawn", .sign "(", .number "9", .sign ")", .sign ",",
  .name "aACompromise", .sign "(", .number "10", .sign ")", .sign ",",
  .sign "...", .sign ",",
  .name "weakAlgorithmOrKey", .sign "(", .number "11", .sign ")", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part87 : List Asn1.Item := [
  .name "holdInstructionCode", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "HoldInstruction",
  .name "IDENTIFIED", .name "BY", .name "id-ce-holdInstructionCode", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part88 : List Asn1.Item := [
  .name "HoldInstruction", .sign "::=", .name "OBJECT", .name "IDENTIFIER"]

/-- (X.509, annex A) -/
def CertificateExtensions.part89 : List Asn1.Item := [
  .name "invalidityDate", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "GeneralizedTime",
  .name "IDENTIFIED", .name "BY", .name "id-ce-invalidityDate", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part90 : List Asn1.Item := [
  .name "cRLDistributionPoints", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "CRLDistPointsSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-cRLDistributionPoints", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part91 : List Asn1.Item := [
  .name "CRLDistPointsSyntax", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "DistributionPoint"]

/-- (X.509, annex A) -/
def CertificateExtensions.part92 : List Asn1.Item := [
  .name "DistributionPoint", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "distributionPoint", .sign "[", .number "0", .sign "]", .name "DistributionPointName", .name "OPTIONAL", .sign ",",
  .name "reasons", .sign "[", .number "1", .sign "]", .name "ReasonFlags", .name "OPTIONAL", .sign ",",
  .name "cRLIssuer", .sign "[", .number "2", .sign "]", .name "GeneralNames", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part93 : List Asn1.Item := [
  .name "DistributionPointName", .sign "::=", .name "CHOICE", .sign "{",
  .name "fullName", .sign "[", .number "0", .sign "]", .name "GeneralNames", .sign ",",
  .name "nameRelativeToCRLIssuer", .sign "[", .number "1", .sign "]", .name "RelativeDistinguishedName", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part94 : List Asn1.Item := [
  .name "ReasonFlags", .sign "::=", .name "BIT", .name "STRING", .sign "{",
  .name "unused", .sign "(", .number "0", .sign ")", .sign ",",
  .name "keyCompromise", .sign "(", .number "1", .sign ")", .sign ",",
  .name "cACompromise", .sign "(", .number "2", .sign ")", .sign ",",
  .name "affiliationChanged", .sign "(", .number "3", .sign ")", .sign ",",
  .name "superseded", .sign "(", .number "4", .sign ")", .sign ",",
  .name "cessationOfOperation", .sign "(", .number "5", .sign ")", .sign ",",
  .name "certificateHold", .sign "(", .number "6", .sign ")", .sign ",",
  .name "privilegeWithdrawn", .sign "(", .number "7", .sign ")", .sign ",",
  .name "aACompromise", .sign "(", .number "8", .sign ")", .sign ",",
  .name "weakAlgorithmOrKey", .sign "(", .number "9", .sign ")", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part95 : List Asn1.Item := [
  .name "issuingDistributionPoint", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "IssuingDistPointSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-issuingDistributionPoint", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part96 : List Asn1.Item := [
  .name "IssuingDistPointSyntax", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "distributionPoint", .sign "[", .number "0", .sign "]", .name "DistributionPointName", .name "OPTIONAL", .sign ",",
  .name "onlyContainsUserPublicKeyCerts", .sign "[", .number "1", .sign "]", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .name "onlyContainsCACerts", .sign "[", .number "2", .sign "]", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .name "onlySomeReasons", .sign "[", .number "3", .sign "]", .name "ReasonFlags", .name "OPTIONAL", .sign ",",
  .name "indirectCRL", .sign "[", .number "4", .sign "]", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .name "onlyContainsAttributeCerts", .sign "[", .number "5", .sign "]", .name "BOOLEAN", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part97 : List Asn1.Item := [
  .name "certificateIssuer", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "GeneralNames",
  .name "IDENTIFIED", .name "BY", .name "id-ce-certificateIssuer", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part98 : List Asn1.Item := [
  .name "deltaCRLIndicator", .name "EXTENSION", .sign "::=", .sign "{"]

/-- (X.509, annex A) -/
def CertificateExtensions.part99 : List Asn1.Item := [
  .name "SYNTAX", .name "BaseCRLNumber",
  .name "IDENTIFIED", .name "BY", .name "id-ce-deltaCRLIndicator", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part100 : List Asn1.Item := [
  .name "BaseCRLNumber", .sign "::=", .name "CRLNumber"]

/-- (X.509, annex A) -/
def CertificateExtensions.part101 : List Asn1.Item := [
  .name "baseUpdateTime", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "GeneralizedTime",
  .name "IDENTIFIED", .name "BY", .name "id-ce-baseUpdateTime", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part102 : List Asn1.Item := [
  .name "freshestCRL", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "CRLDistPointsSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-freshestCRL", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part103 : List Asn1.Item := [
  .name "protRestrict", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "ProtRestriction",
  .name "IDENTIFIED", .name "BY", .name "id-ce-protRestrict", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part104 : List Asn1.Item := [
  .name "ProtRestriction", .sign "::=", .name "SEQUENCE", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .sign ")", .name "OF", .name "OBJECT", .name "IDENTIFIER"]

/-- (X.509, annex A) -/
def CertificateExtensions.part105 : List Asn1.Item := [
  .name "subjectAltPublicKeyInfo", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "SubjectAltPublicKeyInfo",
  .name "IDENTIFIED", .name "BY", .name "id-ce-subjectAltPublicKeyInfo", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part106 : List Asn1.Item := [
  .name "SubjectAltPublicKeyInfo", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "algorithm", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "subjectAltPublicKey", .name "BIT", .name "STRING", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part107 : List Asn1.Item := [
  .name "altSignatureAlgorithm", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AltSignatureAlgorithm",
  .name "IDENTIFIED", .name "BY", .name "id-ce-altSignatureAlgorithm", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part108 : List Asn1.Item := [
  .name "AltSignatureAlgorithm", .sign "::=", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part109 : List Asn1.Item := [
  .name "altSignatureValue", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AltSignatureValue",
  .name "IDENTIFIED", .name "BY", .name "id-ce-altSignatureValue", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part110 : List Asn1.Item := [
  .name "AltSignatureValue", .sign "::=", .name "BIT", .name "STRING"]

/-- (X.509, annex A) -/
def CertificateExtensions.part111 : List Asn1.Item := [
  .name "aAissuingDistributionPoint", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AAIssuingDistPointSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-aAissuingDistributionPoint", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part112 : List Asn1.Item := [
  .name "AAIssuingDistPointSyntax", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "distributionPoint", .sign "[", .number "0", .sign "]", .name "DistributionPointName", .name "OPTIONAL", .sign ",",
  .name "onlySomeReasons", .sign "[", .number "1", .sign "]", .name "ReasonFlags", .name "OPTIONAL", .sign ",",
  .name "indirectCRL", .sign "[", .number "2", .sign "]", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .name "containsUserAttributeCerts", .sign "[", .number "3", .sign "]", .name "BOOLEAN", .name "DEFAULT", .name "TRUE", .sign ",",
  .name "containsAACerts", .sign "[", .number "4", .sign "]", .name "BOOLEAN", .name "DEFAULT", .name "TRUE", .sign ",",
  .name "containsSOAPublicKeyCerts", .sign "[", .number "5", .sign "]", .name "BOOLEAN", .name "DEFAULT", .name "TRUE", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part113 : List Asn1.Item := [
  .name "certificateExactMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "CertificateExactAssertion",
  .name "LDAP-SYNTAX", .name "certExactAssertion", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "certificateExactMatch", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-mr-certificateExactMatch", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part114 : List Asn1.Item := [
  .name "CertificateExactAssertion", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "serialNumber", .name "CertificateSerialNumber", .sign ",",
  .name "issuer", .name "Name", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part115 : List Asn1.Item := [
  .name "certificateMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "CertificateAssertion",
  .name "LDAP-SYNTAX", .name "certAssertion", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "certificateMatch", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-mr-certificateMatch", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part116 : List Asn1.Item := [
  .name "CertificateAssertion", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "serialNumber", .sign "[", .number "0", .sign "]", .name "CertificateSerialNumber", .name "OPTIONAL", .sign ",",
  .name "issuer", .sign "[", .number "1", .sign "]", .name "Name", .name "OPTIONAL", .sign ",",
  .name "subjectKeyIdentifier", .sign "[", .number "2", .sign "]", .name "SubjectKeyIdentifier", .name "OPTIONAL", .sign ",",
  .name "authorityKeyIdentifier", .sign "[", .number "3", .sign "]", .name "AuthorityKeyIdentifier", .name "OPTIONAL", .sign ",",
  .name "certificateValid", .sign "[", .number "4", .sign "]", .name "Time", .name "OPTIONAL", .sign ",",
  .name "privateKeyValid", .sign "[", .number "5", .sign "]", .name "GeneralizedTime", .name "OPTIONAL", .sign ",",
  .name "subjectPublicKeyAlgID", .sign "[", .number "6", .sign "]", .name "OBJECT", .name "IDENTIFIER", .name "OPTIONAL", .sign ",",
  .name "keyUsage", .sign "[", .number "7", .sign "]", .name "KeyUsage", .name "OPTIONAL", .sign ",",
  .name "subjectAltName", .sign "[", .number "8", .sign "]", .name "AltNameType", .name "OPTIONAL", .sign ",",
  .name "policy", .sign "[", .number "9", .sign "]", .name "CertPolicySet", .name "OPTIONAL", .sign ",",
  .name "pathToName", .sign "[", .number "10", .sign "]", .name "Name", .name "OPTIONAL", .sign ",",
  .name "subject", .sign "[", .number "11", .sign "]", .name "Name", .name "OPTIONAL", .sign ",",
  .name "nameConstraints", .sign "[", .number "12", .sign "]", .name "NameConstraintsSyntax", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part117 : List Asn1.Item := [
  .name "AltNameType", .sign "::=", .name "CHOICE", .sign "{",
  .name "builtinNameForm", .name "ENUMERATED", .sign "{",
  .name "rfc822Name", .sign "(", .number "1", .sign ")", .sign ",",
  .name "dNSName", .sign "(", .number "2", .sign ")", .sign ",",
  .name "x400Address", .sign "(", .number "3", .sign ")", .sign ",",
  .name "directoryName", .sign "(", .number "4", .sign ")", .sign ",",
  .name "ediPartyName", .sign "(", .number "5", .sign ")", .sign ",",
  .name "uniformResourceIdentifier", .sign "(", .number "6", .sign ")", .sign ",",
  .name "iPAddress", .sign "(", .number "7", .sign ")", .sign ",",
  .name "registeredId", .sign "(", .number "8", .sign ")", .sign ",",
  .sign "...", .sign "}", .sign ",",
  .name "otherNameForm", .name "OBJECT", .name "IDENTIFIER", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part118 : List Asn1.Item := [
  .name "CertPolicySet", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "CertPolicyId"]

/-- (X.509, annex A) -/
def CertificateExtensions.part119 : List Asn1.Item := [
  .name "certificatePairExactMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "CertificatePairExactAssertion",
  .name "LDAP-SYNTAX", .name "certPairExactAssertion", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "certificatePairExactMatch", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-mr-certificatePairExactMatch", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part120 : List Asn1.Item := [
  .name "CertificatePairExactAssertion", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "issuedToThisCAAssertion", .sign "[", .number "0", .sign "]", .name "CertificateExactAssertion", .name "OPTIONAL", .sign ",",
  .name "issuedByThisCAAssertion", .sign "[", .number "1", .sign "]", .name "CertificateExactAssertion", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}",
  .sign "(", .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "issuedToThisCAAssertion", .name "PRESENT", .sign "}", .sign "|",
  .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "issuedByThisCAAssertion", .name "PRESENT", .sign "}", .sign ")"]

/-- (X.509, annex A) -/
def CertificateExtensions.part121 : List Asn1.Item := [
  .name "certificatePairMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "CertificatePairAssertion",
  .name "LDAP-SYNTAX", .name "certPairAssertion", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "certificatePairMatch", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-mr-certificatePairMatch", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part122 : List Asn1.Item := [
  .name "CertificatePairAssertion", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "issuedToThisCAAssertion", .sign "[", .number "0", .sign "]", .name "CertificateAssertion", .name "OPTIONAL", .sign ",",
  .name "issuedByThisCAAssertion", .sign "[", .number "1", .sign "]", .name "CertificateAssertion", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}",
  .sign "(", .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "issuedToThisCAAssertion", .name "PRESENT", .sign "}", .sign "|",
  .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "issuedByThisCAAssertion", .name "PRESENT", .sign "}", .sign ")"]

/-- (X.509, annex A) -/
def CertificateExtensions.part123 : List Asn1.Item := [
  .name "certificateListExactMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "CertificateListExactAssertion",
  .name "LDAP-SYNTAX", .name "certListExactAssertion", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "certificateListExactMatch", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-mr-certificateListExactMatch", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part124 : List Asn1.Item := [
  .name "CertificateListExactAssertion", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "issuer", .name "Name", .sign ",",
  .name "thisUpdate", .name "Time", .sign ",",
  .name "distributionPoint", .name "DistributionPointName", .name "OPTIONAL", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part125 : List Asn1.Item := [
  .name "certificateListMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "CertificateListAssertion",
  .name "LDAP-SYNTAX", .name "certListAssertion", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "certificateListMatch", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-mr-certificateListMatch", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part126 : List Asn1.Item := [
  .name "CertificateListAssertion", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "issuer", .name "Name", .name "OPTIONAL", .sign ",",
  .name "minCRLNumber", .sign "[", .number "0", .sign "]", .name "CRLNumber", .name "OPTIONAL", .sign ",",
  .name "maxCRLNumber", .sign "[", .number "1", .sign "]", .name "CRLNumber", .name "OPTIONAL", .sign ",",
  .name "reasonFlags", .name "ReasonFlags", .name "OPTIONAL", .sign ",",
  .name "dateAndTime", .name "Time", .name "OPTIONAL", .sign ",",
  .name "distributionPoint", .sign "[", .number "2", .sign "]", .name "DistributionPointName", .name "OPTIONAL", .sign ",",
  .name "authorityKeyIdentifier", .sign "[", .number "3", .sign "]", .name "AuthorityKeyIdentifier", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part127 : List Asn1.Item := [
  .name "algorithmIdentifierMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}",
  .name "LDAP-SYNTAX", .name "algorithmIdentifier", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "algorithmIdentifierMatch", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-mr-algorithmIdentifierMatch", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part128 : List Asn1.Item := [
  .name "policyMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "PolicyID",
  .name "ID", .name "id-mr-policyMatch", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part129 : List Asn1.Item := [
  .name "pkiPathMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "PkiPathMatchSyntax",
  .name "ID", .name "id-mr-pkiPathMatch", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part130 : List Asn1.Item := [
  .name "PkiPathMatchSyntax", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "firstIssuer", .name "Name", .sign ",",
  .name "lastSubject", .name "Name", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part131 : List Asn1.Item := [
  .name "enhancedCertificateMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "EnhancedCertificateAssertion",
  .name "ID", .name "id-mr-enhancedCertificateMatch", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part132 : List Asn1.Item := [
  .name "EnhancedCertificateAssertion", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "serialNumber", .sign "[", .number "0", .sign "]", .name "CertificateSerialNumber", .name "OPTIONAL", .sign ",",
  .name "issuer", .sign "[", .number "1", .sign "]", .name "Name", .name "OPTIONAL", .sign ",",
  .name "subjectKeyIdentifier", .sign "[", .number "2", .sign "]", .name "SubjectKeyIdentifier", .name "OPTIONAL", .sign ",",
  .name "authorityKeyIdentifier", .sign "[", .number "3", .sign "]", .name "AuthorityKeyIdentifier", .name "OPTIONAL", .sign ",",
  .name "certificateValid", .sign "[", .number "4", .sign "]", .name "Time", .name "OPTIONAL", .sign ",",
  .name "privateKeyValid", .sign "[", .number "5", .sign "]", .name "GeneralizedTime", .name "OPTIONAL", .sign ",",
  .name "subjectPublicKeyAlgID", .sign "[", .number "6", .sign "]", .name "OBJECT", .name "IDENTIFIER", .name "OPTIONAL", .sign ",",
  .name "keyUsage", .sign "[", .number "7", .sign "]", .name "KeyUsage", .name "OPTIONAL", .sign ",",
  .name "subjectAltName", .sign "[", .number "8", .sign "]", .name "AltName", .name "OPTIONAL", .sign ",",
  .name "policy", .sign "[", .number "9", .sign "]", .name "CertPolicySet", .name "OPTIONAL", .sign ",",
  .name "pathToName", .sign "[", .number "10", .sign "]", .name "GeneralNames", .name "OPTIONAL", .sign ",",
  .name "subject", .sign "[", .number "11", .sign "]", .name "Name", .name "OPTIONAL", .sign ",",
  .name "nameConstraints", .sign "[", .number "12", .sign "]", .name "NameConstraintsSyntax", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}",
  .sign "(", .name "ALL", .name "EXCEPT", .sign "(", .sign "{", .sign "}", .sign ")", .sign ")"]

/-- (X.509, annex A) -/
def CertificateExtensions.part133 : List Asn1.Item := [
  .name "AltName", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "altnameType", .name "AltNameType", .sign ",",
  .name "altNameValue", .name "GeneralName", .name "OPTIONAL", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part134 : List Asn1.Item := [
  .name "certExactAssertion", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "DIRECTORY", .name "SYNTAX", .name "CertificateExactAssertion",
  .name "ID", .name "id-ldx-certExactAssertion", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part135 : List Asn1.Item := [
  .name "certAssertion", .name "SYNTAX-NAME", .sign "::=", .sign "{"]

/-- (X.509, annex A) -/
def CertificateExtensions.part136 : List Asn1.Item := [
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "DIRECTORY", .name "SYNTAX", .name "CertificateAssertion",
  .name "ID", .name "id-ldx-certAssertion", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part137 : List Asn1.Item := [
  .name "certPairExactAssertion", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "DIRECTORY", .name "SYNTAX", .name "CertificatePairExactAssertion",
  .name "ID", .name "id-ldx-certPairExactAssertion", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part138 : List Asn1.Item := [
  .name "certPairAssertion", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "DIRECTORY", .name "SYNTAX", .name "CertificatePairAssertion",
  .name "ID", .name "id-ldx-certPairAssertion", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part139 : List Asn1.Item := [
  .name "certListExactAssertion", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "DIRECTORY", .name "SYNTAX", .name "CertificateListExactAssertion",
  .name "ID", .name "id-ldx-certListExactAssertion", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part140 : List Asn1.Item := [
  .name "certListAssertion", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "DIRECTORY", .name "SYNTAX", .name "CertificateListAssertion",
  .name "ID", .name "id-ldx-certListAssertion", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part141 : List Asn1.Item := [
  .name "algorithmIdentifier", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "DIRECTORY", .name "SYNTAX", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}",
  .name "ID", .name "id-ldx-algorithmIdentifier", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part142 : List Asn1.Item := [
  .name "id-ce-subjectDirectoryAttributes", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "9", .sign "}",
  .name "id-ce-subjectKeyIdentifier", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "14", .sign "}",
  .name "id-ce-keyUsage", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "15", .sign "}",
  .name "id-ce-privateKeyUsagePeriod", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "16", .sign "}",
  .name "id-ce-subjectAltName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "17", .sign "}",
  .name "id-ce-issuerAltName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "18", .sign "}",
  .name "id-ce-basicConstraints", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "19", .sign "}",
  .name "id-ce-cRLNumber", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "20", .sign "}",
  .name "id-ce-reasonCode", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "21", .sign "}",
  .name "id-ce-holdInstructionCode", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "23", .sign "}",
  .name "id-ce-invalidityDate", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "24", .sign "}",
  .name "id-ce-deltaCRLIndicator", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "27", .sign "}",
  .name "id-ce-issuingDistributionPoint", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "28", .sign "}",
  .name "id-ce-certificateIssuer", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "29", .sign "}",
  .name "id-ce-nameConstraints", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "30", .sign "}",
  .name "id-ce-cRLDistributionPoints", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "31", .sign "}",
  .name "id-ce-certificatePolicies", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "32", .sign "}",
  .name "id-ce-policyMappings", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "33", .sign "}",
  .name "id-ce-authorityKeyIdentifier", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "35", .sign "}",
  .name "id-ce-policyConstraints", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "36", .sign "}",
  .name "id-ce-extKeyUsage", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "37", .sign "}",
  .name "id-ce-cRLStreamIdentifier", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "40", .sign "}",
  .name "id-ce-cRLScope", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "44", .sign "}",
  .name "id-ce-statusReferrals", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "45", .sign "}",
  .name "id-ce-freshestCRL", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "46", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part143 : List Asn1.Item := [
  .name "id-ce-orderedList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "47", .sign "}",
  .name "id-ce-baseUpdateTime", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "51", .sign "}",
  .name "id-ce-deltaInfo", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "53", .sign "}",
  .name "id-ce-inhibitAnyPolicy", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "54", .sign "}",
  .name "id-ce-toBeRevoked", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "58", .sign "}",
  .name "id-ce-revokedGroups", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "59", .sign "}",
  .name "id-ce-expiredCertsOnCRL", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "60", .sign "}",
  .name "id-ce-aAissuingDistributionPoint", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "63", .sign "}",
  .name "id-ce-authorizationValidation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "70", .sign "}",
  .name "id-ce-protRestrict", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "71", .sign "}",
  .name "id-ce-subjectAltPublicKeyInfo", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "72", .sign "}",
  .name "id-ce-altSignatureAlgorithm", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "73", .sign "}",
  .name "id-ce-altSignatureValue", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "74", .sign "}",
  .name "id-ce-associatedInformation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "75", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part144 : List Asn1.Item := [
  .name "id-mr-certificateExactMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "34", .sign "}",
  .name "id-mr-certificateMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "35", .sign "}",
  .name "id-mr-certificatePairExactMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "36", .sign "}",
  .name "id-mr-certificatePairMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "37", .sign "}",
  .name "id-mr-certificateListExactMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "38", .sign "}",
  .name "id-mr-certificateListMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "39", .sign "}",
  .name "id-mr-algorithmIdentifierMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "40", .sign "}",
  .name "id-mr-policyMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "60", .sign "}",
  .name "id-mr-pkiPathMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "62", .sign "}",
  .name "id-mr-enhancedCertificateMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "65", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part145 : List Asn1.Item := [
  .name "id-ldx-certExactAssertion", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ldx", .number "1", .sign "}",
  .name "id-ldx-certAssertion", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ldx", .number "2", .sign "}",
  .name "id-ldx-certPairExactAssertion", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ldx", .number "3", .sign "}",
  .name "id-ldx-certPairAssertion", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ldx", .number "4", .sign "}",
  .name "id-ldx-certListExactAssertion", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ldx", .number "5", .sign "}",
  .name "id-ldx-certListAssertion", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ldx", .number "6", .sign "}",
  .name "id-ldx-algorithmIdentifier", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ldx", .number "7", .sign "}"]

/-- (X.509, annex A) -/
def CertificateExtensions.part146 : List Asn1.Item := [
  .name "END"]

/-- All of it. -/
def CertificateExtensions : String := Asn1.textOf ([CertificateExtensions.part1, CertificateExtensions.part2, CertificateExtensions.part3, CertificateExtensions.part4, CertificateExtensions.part5, CertificateExtensions.part6, CertificateExtensions.part7, CertificateExtensions.part8, CertificateExtensions.part9, CertificateExtensions.part10, CertificateExtensions.part11, CertificateExtensions.part12, CertificateExtensions.part13, CertificateExtensions.part14, CertificateExtensions.part15, CertificateExtensions.part16, CertificateExtensions.part17, CertificateExtensions.part18, CertificateExtensions.part19, CertificateExtensions.part20, CertificateExtensions.part21, CertificateExtensions.part22, CertificateExtensions.part23, CertificateExtensions.part24, CertificateExtensions.part25, CertificateExtensions.part26, CertificateExtensions.part27, CertificateExtensions.part28, CertificateExtensions.part29, CertificateExtensions.part30, CertificateExtensions.part31, CertificateExtensions.part32, CertificateExtensions.part33, CertificateExtensions.part34, CertificateExtensions.part35, CertificateExtensions.part36, CertificateExtensions.part37, CertificateExtensions.part38, CertificateExtensions.part39, CertificateExtensions.part40, CertificateExtensions.part41, CertificateExtensions.part42, CertificateExtensions.part43, CertificateExtensions.part44, CertificateExtensions.part45, CertificateExtensions.part46, CertificateExtensions.part47, CertificateExtensions.part48, CertificateExtensions.part49, CertificateExtensions.part50] ++
  [CertificateExtensions.part51, CertificateExtensions.part52, CertificateExtensions.part53, CertificateExtensions.part54, CertificateExtensions.part55, CertificateExtensions.part56, CertificateExtensions.part57, CertificateExtensions.part58, CertificateExtensions.part59, CertificateExtensions.part60, CertificateExtensions.part61, CertificateExtensions.part62, CertificateExtensions.part63, CertificateExtensions.part64, CertificateExtensions.part65, CertificateExtensions.part66, CertificateExtensions.part67, CertificateExtensions.part68, CertificateExtensions.part69, CertificateExtensions.part70, CertificateExtensions.part71, CertificateExtensions.part72, CertificateExtensions.part73, CertificateExtensions.part74, CertificateExtensions.part75, CertificateExtensions.part76, CertificateExtensions.part77, CertificateExtensions.part78, CertificateExtensions.part79, CertificateExtensions.part80, CertificateExtensions.part81, CertificateExtensions.part82, CertificateExtensions.part83, CertificateExtensions.part84, CertificateExtensions.part85, CertificateExtensions.part86, CertificateExtensions.part87, CertificateExtensions.part88, CertificateExtensions.part89, CertificateExtensions.part90, CertificateExtensions.part91, CertificateExtensions.part92, CertificateExtensions.part93, CertificateExtensions.part94, CertificateExtensions.part95, CertificateExtensions.part96, CertificateExtensions.part97, CertificateExtensions.part98, CertificateExtensions.part99, CertificateExtensions.part100] ++
  [CertificateExtensions.part101, CertificateExtensions.part102, CertificateExtensions.part103, CertificateExtensions.part104, CertificateExtensions.part105, CertificateExtensions.part106, CertificateExtensions.part107, CertificateExtensions.part108, CertificateExtensions.part109, CertificateExtensions.part110, CertificateExtensions.part111, CertificateExtensions.part112, CertificateExtensions.part113, CertificateExtensions.part114, CertificateExtensions.part115, CertificateExtensions.part116, CertificateExtensions.part117, CertificateExtensions.part118, CertificateExtensions.part119, CertificateExtensions.part120, CertificateExtensions.part121, CertificateExtensions.part122, CertificateExtensions.part123, CertificateExtensions.part124, CertificateExtensions.part125, CertificateExtensions.part126, CertificateExtensions.part127, CertificateExtensions.part128, CertificateExtensions.part129, CertificateExtensions.part130, CertificateExtensions.part131, CertificateExtensions.part132, CertificateExtensions.part133, CertificateExtensions.part134, CertificateExtensions.part135, CertificateExtensions.part136, CertificateExtensions.part137, CertificateExtensions.part138, CertificateExtensions.part139, CertificateExtensions.part140, CertificateExtensions.part141, CertificateExtensions.part142, CertificateExtensions.part143, CertificateExtensions.part144, CertificateExtensions.part145, CertificateExtensions.part146]).flatten

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part1 : List Asn1.Item := [
  .name "AttributeCertificateDefinitions",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "attributeCertificateDefinitions", .sign "(", .number "32", .sign ")", .number "9", .sign "}",
  .name "DEFINITIONS", .name "IMPLICIT", .name "TAGS", .sign "::=",
  .name "BEGIN"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part2 : List Asn1.Item := [
  .name "IMPORTS"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part3 : List Asn1.Item := [
  .name "id-at", .sign ",", .name "id-ce", .sign ",", .name "id-mr", .sign ",", .name "id-oc",
  .name "FROM", .name "UsefulDefinitions",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "usefulDefinitions", .sign "(", .number "0", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part4 : List Asn1.Item := [
  .name "ATTRIBUTE", .sign ",", .name "Attribute", .sign "{", .sign "}", .sign ",", .name "AttributeType", .sign ",", .name "AttributeTypeAndValue", .sign ",", .name "MATCHING-RULE", .sign ",", .name "Name", .sign ",",
  .name "OBJECT-CLASS", .sign ",", .name "RelativeDistinguishedName", .sign ",", .name "SupportedAttributes", .sign ",", .name "SYNTAX-NAME", .sign ",", .name "top",
  .name "FROM", .name "InformationFramework",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "informationFramework", .sign "(", .number "1", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part5 : List Asn1.Item := [
  .name "AlgorithmIdentifier", .sign ",", .name "Certificate", .sign ",", .name "CertificateList", .sign ",", .name "CertificateSerialNumber", .sign ",",
  .name "EXTENSION", .sign ",", .name "Extensions", .sign ",", .name "InfoSyntax", .sign ",", .name "PolicySyntax", .sign ",", .name "SIGNED", .sign "{", .sign "}", .sign ",", .name "SupportedAlgorithms", .sign ",",
  .name "x509CertificateList",
  .name "FROM", .name "AuthenticationFramework",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "authenticationFramework", .sign "(", .number "7", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part6 : List Asn1.Item := [
  .name "TimeSpecification", .sign ",", .name "UnboundedDirectoryString", .sign ",", .name "UniqueIdentifier",
  .name "FROM", .name "SelectedAttributeTypes",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "selectedAttributeTypes", .sign "(", .number "5", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part7 : List Asn1.Item := [
  .name "certificateListExactMatch", .sign ",", .name "GeneralName", .sign ",", .name "GeneralNames", .sign ",", .name "NameConstraintsSyntax",
  .name "FROM", .name "CertificateExtensions",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "certificateExtensions", .sign "(", .number "26", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS", .sign ";"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part8 : List Asn1.Item := [
  .name "AttributeCertificate", .sign "::=", .name "SIGNED", .sign "{", .name "TBSAttributeCertificate", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part9 : List Asn1.Item := [
  .name "TBSAttributeCertificate", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "version", .name "AttCertVersion", .sign ",",
  .name "holder", .name "Holder", .sign ",",
  .name "issuer", .name "AttCertIssuer", .sign ",",
  .name "signature", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "serialNumber", .name "CertificateSerialNumber", .sign ",",
  .name "attrCertValidityPeriod", .name "AttCertValidityPeriod", .sign ",",
  .name "attributes", .name "SEQUENCE", .name "OF", .name "Attribute", .sign "{", .sign "{", .name "SupportedAttributes", .sign "}", .sign "}", .sign ",",
  .name "issuerUniqueID", .name "UniqueIdentifier", .name "OPTIONAL", .sign ",",
  .sign "...", .sign ",",
  .sign "...", .sign ",",
  .name "extensions", .name "Extensions", .name "OPTIONAL",
  .sign "}", .sign "(", .name "CONSTRAINED", .name "BY", .sign "{", .sign "}", .sign ")"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part10 : List Asn1.Item := [
  .name "AttCertVersion", .sign "::=", .name "INTEGER", .sign "{", .name "v2", .sign "(", .number "1", .sign ")", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part11 : List Asn1.Item := [
  .name "Holder", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "baseCertificateID", .sign "[", .number "0", .sign "]", .name "IssuerSerial", .name "OPTIONAL", .sign ",",
  .name "entityName", .sign "[", .number "1", .sign "]", .name "GeneralNames", .name "OPTIONAL", .sign ",",
  .name "objectDigestInfo", .sign "[", .number "2", .sign "]", .name "ObjectDigestInfo", .name "OPTIONAL", .sign "}",
  .sign "(", .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "baseCertificateID", .name "PRESENT", .sign "}", .sign "|",
  .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "entityName", .name "PRESENT", .sign "}", .sign "|",
  .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "objectDigestInfo", .name "PRESENT", .sign "}", .sign ")"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part12 : List Asn1.Item := [
  .name "IssuerSerial", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "issuer", .name "GeneralNames", .sign ",",
  .name "serial", .name "CertificateSerialNumber", .sign ",",
  .name "issuerUID", .name "UniqueIdentifier", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part13 : List Asn1.Item := [
  .name "ObjectDigestInfo", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "digestedObjectType", .name "ENUMERATED", .sign "{",
  .name "publicKey", .sign "(", .number "0", .sign ")", .sign ",",
  .name "publicKeyCert", .sign "(", .number "1", .sign ")", .sign ",",
  .name "otherObjectTypes", .sign "(", .number "2", .sign ")", .sign "}", .sign ",",
  .name "otherObjectTypeID", .name "OBJECT", .name "IDENTIFIER", .name "OPTIONAL", .sign ",",
  .name "digestAlgorithm", .name "AlgorithmIdentifier", .sign "{", .sign "{", .name "SupportedAlgorithms", .sign "}", .sign "}", .sign ",",
  .name "objectDigest", .name "BIT", .name "STRING", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part14 : List Asn1.Item := [
  .name "AttCertIssuer", .sign "::=", .sign "[", .number "0", .sign "]", .name "SEQUENCE", .sign "{",
  .name "issuerName", .name "GeneralNames", .name "OPTIONAL", .sign ",",
  .name "baseCertificateID", .sign "[", .number "0", .sign "]", .name "IssuerSerial", .name "OPTIONAL", .sign ",",
  .name "objectDigestInfo", .sign "[", .number "1", .sign "]", .name "ObjectDigestInfo", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}",
  .sign "(", .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "issuerName", .name "PRESENT", .sign "}", .sign "|",
  .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "baseCertificateID", .name "PRESENT", .sign "}", .sign "|",
  .name "WITH", .name "COMPONENTS", .sign "{", .sign "...", .sign ",", .name "objectDigestInfo", .name "PRESENT", .sign "}", .sign ")"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part15 : List Asn1.Item := [
  .name "AttCertValidityPeriod", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "notBeforeTime", .name "GeneralizedTime", .sign ",",
  .name "notAfterTime", .name "GeneralizedTime", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part16 : List Asn1.Item := [
  .name "AttributeCertificationPath", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "attributeCertificate", .name "AttributeCertificate", .sign ",",
  .name "acPath", .name "SEQUENCE", .name "OF", .name "ACPathData", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part17 : List Asn1.Item := [
  .name "ACPathData", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "certificate", .sign "[", .number "0", .sign "]", .name "Certificate", .name "OPTIONAL", .sign ",",
  .name "attributeCertificate", .sign "[", .number "1", .sign "]", .name "AttributeCertificate", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part18 : List Asn1.Item := [
  .name "PrivilegePolicy", .sign "::=", .name "OBJECT", .name "IDENTIFIER"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part19 : List Asn1.Item := [
  .name "role", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "RoleSyntax",
  .name "ID", .name "id-at-role", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part20 : List Asn1.Item := [
  .name "RoleSyntax", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "roleAuthority", .sign "[", .number "0", .sign "]", .name "GeneralNames", .name "OPTIONAL", .sign ",",
  .name "roleName", .sign "[", .number "1", .sign "]", .name "GeneralName", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part21 : List Asn1.Item := [
  .name "xmlPrivilegeInfo", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UTF8String",
  .name "ID", .name "id-at-xMLPrivilegeInfo", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part22 : List Asn1.Item := [
  .name "permission", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DualStringSyntax",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "dualStringMatch",
  .name "ID", .name "id-at-permission", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part23 : List Asn1.Item := [
  .name "DualStringSyntax", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "operation", .sign "[", .number "0", .sign "]", .name "UnboundedDirectoryString", .sign ",",
  .name "object", .sign "[", .number "1", .sign "]", .name "UnboundedDirectoryString", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part24 : List Asn1.Item := [
  .name "dualStringMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "DualStringSyntax",
  .name "ID", .name "id-mr-dualStringMatch", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part25 : List Asn1.Item := [
  .name "timeSpecification", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "TimeSpecification",
  .name "IDENTIFIED", .name "BY", .name "id-ce-timeSpecification", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part26 : List Asn1.Item := [
  .name "timeSpecificationMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "TimeSpecification",
  .name "ID", .name "id-mr-timeSpecMatch", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part27 : List Asn1.Item := [
  .name "targetingInformation", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "Targets",
  .name "IDENTIFIED", .name "BY", .name "id-ce-targetingInformation", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part28 : List Asn1.Item := [
  .name "Targets", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "Target",
  .name "Target", .sign "::=", .name "CHOICE", .sign "{",
  .name "targetName", .sign "[", .number "0", .sign "]", .name "GeneralName", .sign ",",
  .name "targetGroup", .sign "[", .number "1", .sign "]", .name "GeneralName", .sign ",",
  .name "targetCert", .sign "[", .number "2", .sign "]", .name "TargetCert", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part29 : List Asn1.Item := [
  .name "TargetCert", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "targetCertificate", .name "IssuerSerial", .sign ",",
  .name "targetName", .name "GeneralName", .name "OPTIONAL", .sign ",",
  .name "certDigestInfo", .name "ObjectDigestInfo", .name "OPTIONAL", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part30 : List Asn1.Item := [
  .name "userNotice", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "UserNotice",
  .name "IDENTIFIED", .name "BY", .name "id-ce-userNotice", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part31 : List Asn1.Item := [
  .name "UserNotice", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "noticeRef", .name "NoticeReference", .name "OPTIONAL", .sign ",",
  .name "explicitText", .name "DisplayText", .name "OPTIONAL", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part32 : List Asn1.Item := [
  .name "NoticeReference", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "organization", .name "DisplayText", .sign ",",
  .name "noticeNumbers", .name "SEQUENCE", .name "OF", .name "INTEGER", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part33 : List Asn1.Item := [
  .name "DisplayText", .sign "::=", .name "CHOICE", .sign "{",
  .name "visibleString", .name "VisibleString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .number "200", .sign ")", .sign ")", .sign ",",
  .name "bmpString", .name "BMPString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .number "200", .sign ")", .sign ")", .sign ",",
  .name "utf8String", .name "UTF8String", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .number "200", .sign ")", .sign ")", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part34 : List Asn1.Item := [
  .name "acceptablePrivilegePolicies", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AcceptablePrivilegePoliciesSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-acceptablePrivilegePolicies", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part35 : List Asn1.Item := [
  .name "AcceptablePrivilegePoliciesSyntax", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "PrivilegePolicy"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part36 : List Asn1.Item := [
  .name "singleUse", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "NULL",
  .name "IDENTIFIED", .name "BY", .name "id-ce-singleUse", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part37 : List Asn1.Item := [
  .name "groupAC", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "NULL",
  .name "IDENTIFIED", .name "BY", .name "id-ce-groupAC", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part38 : List Asn1.Item := [
  .name "noRevAvail", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "NULL",
  .name "IDENTIFIED", .name "BY", .name "id-ce-noRevAvail", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part39 : List Asn1.Item := [
  .name "sOAIdentifier", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "NULL",
  .name "IDENTIFIED", .name "BY", .name "id-ce-sOAIdentifier", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part40 : List Asn1.Item := [
  .name "sOAIdentifierMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "NULL",
  .name "ID", .name "id-mr-sOAIdentifierMatch", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part41 : List Asn1.Item := [
  .name "attributeDescriptor", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AttributeDescriptorSyntax",
  .name "IDENTIFIED", .name "BY", .sign "{", .name "id-ce-attributeDescriptor", .sign "}", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part42 : List Asn1.Item := [
  .name "AttributeDescriptorSyntax", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "identifier", .name "AttributeIdentifier", .sign ",",
  .name "attributeSyntax", .name "OCTET", .name "STRING", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .sign ")", .sign ",",
  .name "name", .sign "[", .number "0", .sign "]", .name "AttributeName", .name "OPTIONAL", .sign ",",
  .name "description", .sign "[", .number "1", .sign "]", .name "AttributeDescription", .name "OPTIONAL", .sign ",",
  .name "dominationRule", .name "PrivilegePolicyIdentifier", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part43 : List Asn1.Item := [
  .name "AttributeIdentifier", .sign "::=", .name "ATTRIBUTE", .sign ".", .field "id", .sign "(", .sign "{", .name "AttributeIDs", .sign "}", .sign ")",
  .name "AttributeIDs", .name "ATTRIBUTE", .sign "::=", .sign "{", .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part44 : List Asn1.Item := [
  .name "AttributeName", .sign "::=", .name "UTF8String", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .sign ")"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part45 : List Asn1.Item := [
  .name "AttributeDescription", .sign "::=", .name "UTF8String", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .sign ")"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part46 : List Asn1.Item := [
  .name "PrivilegePolicyIdentifier", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "privilegePolicy", .name "PrivilegePolicy", .sign ",",
  .name "privPolSyntax", .name "InfoSyntax", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part47 : List Asn1.Item := [
  .name "attDescriptor", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AttributeDescriptorSyntax",
  .name "ID", .name "id-mr-attDescriptorMatch", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part48 : List Asn1.Item := [
  .name "roleSpecCertIdentifier", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "RoleSpecCertIdentifierSyntax",
  .name "IDENTIFIED", .name "BY", .sign "{", .name "id-ce-roleSpecCertIdentifier", .sign "}", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part49 : List Asn1.Item := [
  .name "RoleSpecCertIdentifierSyntax", .sign "::=",
  .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "RoleSpecCertIdentifier"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part50 : List Asn1.Item := [
  .name "RoleSpecCertIdentifier", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "roleName", .sign "[", .number "0", .sign "]", .name "GeneralName", .sign ",",
  .name "roleCertIssuer", .sign "[", .number "1", .sign "]", .name "GeneralName", .sign ",",
  .name "roleCertSerialNumber", .sign "[", .number "2", .sign "]", .name "CertificateSerialNumber", .name "OPTIONAL", .sign ",",
  .name "roleCertLocator", .sign "[", .number "3", .sign "]", .name "GeneralNames", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part51 : List Asn1.Item := [
  .name "roleSpecCertIdMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "RoleSpecCertIdentifierSyntax",
  .name "ID", .name "id-mr-roleSpecCertIdMatch", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part52 : List Asn1.Item := [
  .name "basicAttConstraints", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "BasicAttConstraintsSyntax",
  .name "IDENTIFIED", .name "BY", .sign "{", .name "id-ce-basicAttConstraints", .sign "}", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part53 : List Asn1.Item := [
  .name "BasicAttConstraintsSyntax", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "authority", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .name "pathLenConstraint", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part54 : List Asn1.Item := [
  .name "basicAttConstraintsMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "BasicAttConstraintsSyntax",
  .name "ID", .name "id-mr-basicAttConstraintsMatch", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part55 : List Asn1.Item := [
  .name "delegatedNameConstraints", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "NameConstraintsSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-delegatedNameConstraints", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part56 : List Asn1.Item := [
  .name "delegatedNameConstraintsMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "NameConstraintsSyntax",
  .name "ID", .name "id-mr-delegatedNameConstraintsMatch", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part57 : List Asn1.Item := [
  .name "acceptableCertPolicies", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AcceptableCertPoliciesSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-acceptableCertPolicies", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part58 : List Asn1.Item := [
  .name "AcceptableCertPoliciesSyntax", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "CertPolicyId"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part59 : List Asn1.Item := [
  .name "CertPolicyId", .sign "::=", .name "OBJECT", .name "IDENTIFIER"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part60 : List Asn1.Item := [
  .name "acceptableCertPoliciesMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AcceptableCertPoliciesSyntax",
  .name "ID", .name "id-mr-acceptableCertPoliciesMatch", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part61 : List Asn1.Item := [
  .name "authorityAttributeIdentifier", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AuthorityAttributeIdentifierSyntax",
  .name "IDENTIFIED", .name "BY", .sign "{", .name "id-ce-authorityAttributeIdentifier", .sign "}", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part62 : List Asn1.Item := [
  .name "AuthorityAttributeIdentifierSyntax", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "AuthAttId",
  .name "AuthAttId", .sign "::=", .name "IssuerSerial"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part63 : List Asn1.Item := [
  .name "authAttIdMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AuthorityAttributeIdentifierSyntax",
  .name "ID", .name "id-mr-authAttIdMatch", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part64 : List Asn1.Item := [
  .name "indirectIssuer", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "NULL",
  .name "IDENTIFIED", .name "BY", .name "id-ce-indirectIssuer", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part65 : List Asn1.Item := [
  .name "issuedOnBehalfOf", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "GeneralName",
  .name "IDENTIFIED", .name "BY", .name "id-ce-issuedOnBehalfOf", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part66 : List Asn1.Item := [
  .name "noAssertion", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "NULL",
  .name "IDENTIFIED", .name "BY", .name "id-ce-noAssertion", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part67 : List Asn1.Item := [
  .name "allowedAttributeAssignments", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AllowedAttributeAssignments",
  .name "IDENTIFIED", .name "BY", .name "id-ce-allowedAttributeAssignments", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part68 : List Asn1.Item := [
  .name "AllowedAttributeAssignments", .sign "::=", .name "SET", .name "OF", .name "SEQUENCE", .sign "{",
  .name "attributes", .sign "[", .number "0", .sign "]", .name "SET", .name "OF", .name "CHOICE", .sign "{",
  .name "attributeType", .sign "[", .number "0", .sign "]", .name "AttributeType", .sign ",",
  .name "attributeTypeandValues", .sign "[", .number "1", .sign "]", .name "Attribute", .sign "{", .sign "{", .name "SupportedAttributes", .sign "}", .sign "}", .sign ",",
  .sign "...", .sign "}", .sign ",",
  .name "holderDomain", .sign "[", .number "1", .sign "]", .name "GeneralName", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part69 : List Asn1.Item := [
  .name "attributeMappings", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AttributeMappings",
  .name "IDENTIFIED", .name "BY", .name "id-ce-attributeMappings", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part70 : List Asn1.Item := [
  .name "AttributeMappings", .sign "::=", .name "SET", .name "OF", .name "CHOICE", .sign "{",
  .name "typeMappings", .sign "[", .number "0", .sign "]", .name "SEQUENCE", .sign "{",
  .name "local", .sign "[", .number "0", .sign "]", .name "AttributeType", .sign ",",
  .name "remote", .sign "[", .number "1", .sign "]", .name "AttributeType", .sign ",",
  .sign "...", .sign "}", .sign ",",
  .name "typeValueMappings", .sign "[", .number "1", .sign "]", .name "SEQUENCE", .sign "{",
  .name "local", .sign "[", .number "0", .sign "]", .name "AttributeTypeAndValue", .sign ",",
  .name "remote", .sign "[", .number "1", .sign "]", .name "AttributeTypeAndValue", .sign ",",
  .sign "...", .sign "}", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part71 : List Asn1.Item := [
  .name "holderNameConstraints", .name "EXTENSION", .sign "::=", .sign "{",
  .name "SYNTAX", .name "HolderNameConstraintsSyntax",
  .name "IDENTIFIED", .name "BY", .name "id-ce-holderNameConstraints", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part72 : List Asn1.Item := [
  .name "HolderNameConstraintsSyntax", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "permittedSubtrees", .sign "[", .number "0", .sign "]", .name "GeneralSubtrees", .sign ",",
  .name "excludedSubtrees", .sign "[", .number "1", .sign "]", .name "GeneralSubtrees", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part73 : List Asn1.Item := [
  .name "GeneralSubtrees", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "GeneralSubtree"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part74 : List Asn1.Item := [
  .name "GeneralSubtree", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "base", .name "GeneralName", .sign ",",
  .name "minimum", .sign "[", .number "0", .sign "]", .name "BaseDistance", .name "DEFAULT", .number "0", .sign ",",
  .name "maximum", .sign "[", .number "1", .sign "]", .name "BaseDistance", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part75 : List Asn1.Item := [
  .name "BaseDistance", .sign "::=", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part76 : List Asn1.Item := [
  .name "pmiUser", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "KIND", .name "auxiliary",
  .name "MAY", .name "CONTAIN", .sign "{", .name "attributeCertificateAttribute", .sign "}",
  .name "ID", .name "id-oc-pmiUser", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part77 : List Asn1.Item := [
  .name "pmiAA", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "KIND", .name "auxiliary",
  .name "MAY", .name "CONTAIN", .sign "{", .name "aACertificate", .sign "|",
  .name "attributeCertificateRevocationList", .sign "|",
  .name "eeAttrCertificateRevocationList", .sign "|",
  .name "attributeAuthorityRevocationList", .sign "}",
  .name "ID", .name "id-oc-pmiAA", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part78 : List Asn1.Item := [
  .name "pmiSOA", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "KIND", .name "auxiliary",
  .name "MAY", .name "CONTAIN", .sign "{", .name "attributeCertificateRevocationList", .sign "|",
  .name "eeAttrCertificateRevocationList", .sign "|",
  .name "attributeAuthorityRevocationList", .sign "|",
  .name "attributeDescriptorCertificate", .sign "}",
  .name "ID", .name "id-oc-pmiSOA", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part79 : List Asn1.Item := [
  .name "attCertCRLDistributionPt", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "KIND", .name "auxiliary",
  .name "MAY", .name "CONTAIN", .sign "{", .name "attributeCertificateRevocationList", .sign "|",
  .name "eeAttrCertificateRevocationList", .sign "|",
  .name "attributeAuthorityRevocationList", .sign "}",
  .name "ID", .name "id-oc-attCertCRLDistributionPts", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part80 : List Asn1.Item := [
  .name "pmiDelegationPath", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "KIND", .name "auxiliary",
  .name "MAY", .name "CONTAIN", .sign "{", .name "delegationPath", .sign "}",
  .name "ID", .name "id-oc-pmiDelegationPath", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part81 : List Asn1.Item := [
  .name "privilegePolicy", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "KIND", .name "auxiliary",
  .name "MAY", .name "CONTAIN", .sign "{", .name "privPolicy", .sign "}",
  .name "ID", .name "id-oc-privilegePolicy", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part82 : List Asn1.Item := [
  .name "protectedPrivilegePolicy", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "KIND", .name "auxiliary",
  .name "MAY", .name "CONTAIN", .sign "{", .name "protPrivPolicy", .sign "}",
  .name "ID", .name "id-oc-protectedPrivilegePolicy", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part83 : List Asn1.Item := [
  .name "attributeCertificateAttribute", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "AttributeCertificate",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "attributeCertificateExactMatch",
  .name "ID", .name "id-at-attributeCertificate", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part84 : List Asn1.Item := [
  .name "aACertificate", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "AttributeCertificate",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "attributeCertificateExactMatch",
  .name "ID", .name "id-at-aACertificate", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part85 : List Asn1.Item := [
  .name "attributeDescriptorCertificate", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "AttributeCertificate",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "attributeCertificateExactMatch",
  .name "ID", .name "id-at-attributeDescriptorCertificate", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part86 : List Asn1.Item := [
  .name "attributeCertificateRevocationList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "CertificateList",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "certificateListExactMatch",
  .name "LDAP-SYNTAX", .name "x509CertificateList", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "AttrCertificateRevocationList", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-at-attributeCertificateRevocationList", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part87 : List Asn1.Item := [
  .name "eeAttrCertificateRevocationList", .name "ATTRIBUTE", .sign "::=", .sign "{"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part88 : List Asn1.Item := [
  .name "WITH", .name "SYNTAX", .name "CertificateList",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "certificateListExactMatch",
  .name "LDAP-SYNTAX", .name "x509CertificateList", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "EEAttrCertificateRevocationList", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-at-eeAttrCertificateRevocationList", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part89 : List Asn1.Item := [
  .name "attributeAuthorityRevocationList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "CertificateList",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "certificateListExactMatch",
  .name "LDAP-SYNTAX", .name "x509CertificateList", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "AACertificateRevocationList", .sign "}",
  .name "LDAP-DESC", .quoted "words of X.509, A",
  .name "ID", .name "id-at-attributeAuthorityRevocationList", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part90 : List Asn1.Item := [
  .name "delegationPath", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "AttCertPath",
  .name "ID", .name "id-at-delegationPath", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part91 : List Asn1.Item := [
  .name "AttCertPath", .sign "::=", .name "SEQUENCE", .name "OF", .name "AttributeCertificate"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part92 : List Asn1.Item := [
  .name "privPolicy", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "PolicySyntax",
  .name "ID", .name "id-at-privPolicy", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part93 : List Asn1.Item := [
  .name "protPrivPolicy", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "AttributeCertificate",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "attributeCertificateExactMatch",
  .name "ID", .name "id-at-protPrivPolicy", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part94 : List Asn1.Item := [
  .name "xmlPrivPolicy", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UTF8String",
  .name "ID", .name "id-at-xmlPrivPolicy", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part95 : List Asn1.Item := [
  .name "attributeCertificateExactMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AttributeCertificateExactAssertion",
  .name "ID", .name "id-mr-attributeCertificateExactMatch", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part96 : List Asn1.Item := [
  .name "AttributeCertificateExactAssertion", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "serialNumber", .name "CertificateSerialNumber", .sign ",",
  .name "issuer", .name "AttCertIssuer", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part97 : List Asn1.Item := [
  .name "attributeCertificateMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "AttributeCertificateAssertion",
  .name "ID", .name "id-mr-attributeCertificateMatch", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part98 : List Asn1.Item := [
  .name "AttributeCertificateAssertion", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "holder", .sign "[", .number "0", .sign "]", .name "CHOICE", .sign "{",
  .name "baseCertificateID", .sign "[", .number "0", .sign "]", .name "IssuerSerial", .sign ",",
  .name "holderName", .sign "[", .number "1", .sign "]", .name "GeneralNames", .sign ",",
  .sign "...", .sign "}", .name "OPTIONAL", .sign ",",
  .name "issuer", .sign "[", .number "1", .sign "]", .name "GeneralNames", .name "OPTIONAL", .sign ",",
  .name "attCertValidity", .sign "[", .number "2", .sign "]", .name "GeneralizedTime", .name "OPTIONAL", .sign ",",
  .name "attType", .sign "[", .number "3", .sign "]", .name "SET", .name "OF", .name "AttributeType", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part99 : List Asn1.Item := [
  .name "holderIssuerMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "HolderIssuerAssertion",
  .name "ID", .name "id-mr-holderIssuerMatch", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part100 : List Asn1.Item := [
  .name "HolderIssuerAssertion", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "holder", .sign "[", .number "0", .sign "]", .name "Holder", .name "OPTIONAL", .sign ",",
  .name "issuer", .sign "[", .number "1", .sign "]", .name "AttCertIssuer", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part101 : List Asn1.Item := [
  .name "delegationPathMatch", .name "MATCHING-RULE", .sign "::=", .sign "{"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part102 : List Asn1.Item := [
  .name "SYNTAX", .name "DelMatchSyntax",
  .name "ID", .name "id-mr-delegationPathMatch", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part103 : List Asn1.Item := [
  .name "DelMatchSyntax", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "firstIssuer", .name "AttCertIssuer", .sign ",",
  .name "lastHolder", .name "Holder", .sign ",",
  .sign "...", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part104 : List Asn1.Item := [
  .name "extensionPresenceMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "EXTENSION", .sign ".", .field "id",
  .name "ID", .name "id-mr-extensionPresenceMatch", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part105 : List Asn1.Item := [
  .name "id-oc-pmiUser", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "24", .sign "}",
  .name "id-oc-pmiAA", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "25", .sign "}",
  .name "id-oc-pmiSOA", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "26", .sign "}",
  .name "id-oc-attCertCRLDistributionPts", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "27", .sign "}",
  .name "id-oc-privilegePolicy", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "32", .sign "}",
  .name "id-oc-pmiDelegationPath", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "33", .sign "}",
  .name "id-oc-protectedPrivilegePolicy", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "34", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part106 : List Asn1.Item := [
  .name "id-at-attributeCertificate", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "58", .sign "}",
  .name "id-at-attributeCertificateRevocationList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "59", .sign "}",
  .name "id-at-aACertificate", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "61", .sign "}",
  .name "id-at-attributeDescriptorCertificate", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "62", .sign "}",
  .name "id-at-attributeAuthorityRevocationList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "63", .sign "}",
  .name "id-at-privPolicy", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "71", .sign "}",
  .name "id-at-role", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "72", .sign "}",
  .name "id-at-delegationPath", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "73", .sign "}",
  .name "id-at-protPrivPolicy", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "74", .sign "}",
  .name "id-at-xMLPrivilegeInfo", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "75", .sign "}",
  .name "id-at-xmlPrivPolicy", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "76", .sign "}",
  .name "id-at-permission", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "82", .sign "}",
  .name "id-at-eeAttrCertificateRevocationList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "102", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part107 : List Asn1.Item := [
  .name "id-ce-authorityAttributeIdentifier", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "38", .sign "}",
  .name "id-ce-roleSpecCertIdentifier", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "39", .sign "}",
  .name "id-ce-basicAttConstraints", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "41", .sign "}",
  .name "id-ce-delegatedNameConstraints", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "42", .sign "}",
  .name "id-ce-timeSpecification", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "43", .sign "}",
  .name "id-ce-attributeDescriptor", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "48", .sign "}",
  .name "id-ce-userNotice", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "49", .sign "}",
  .name "id-ce-sOAIdentifier", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "50", .sign "}",
  .name "id-ce-acceptableCertPolicies", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "52", .sign "}",
  .name "id-ce-targetingInformation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "55", .sign "}",
  .name "id-ce-noRevAvail", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "56", .sign "}",
  .name "id-ce-acceptablePrivilegePolicies", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "57", .sign "}",
  .name "id-ce-indirectIssuer", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "61", .sign "}",
  .name "id-ce-noAssertion", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "62", .sign "}",
  .name "id-ce-issuedOnBehalfOf", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "64", .sign "}",
  .name "id-ce-singleUse", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "65", .sign "}",
  .name "id-ce-groupAC", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "66", .sign "}",
  .name "id-ce-allowedAttributeAssignments", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "67", .sign "}",
  .name "id-ce-attributeMappings", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "68", .sign "}",
  .name "id-ce-holderNameConstraints", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ce", .number "69", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part108 : List Asn1.Item := [
  .name "id-mr-attributeCertificateMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "42", .sign "}",
  .name "id-mr-attributeCertificateExactMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "45", .sign "}",
  .name "id-mr-holderIssuerMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "46", .sign "}",
  .name "id-mr-authAttIdMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "53", .sign "}",
  .name "id-mr-roleSpecCertIdMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "54", .sign "}",
  .name "id-mr-basicAttConstraintsMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "55", .sign "}",
  .name "id-mr-delegatedNameConstraintsMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "56", .sign "}",
  .name "id-mr-timeSpecMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "57", .sign "}",
  .name "id-mr-attDescriptorMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "58", .sign "}",
  .name "id-mr-acceptableCertPoliciesMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "59", .sign "}",
  .name "id-mr-delegationPathMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "61", .sign "}",
  .name "id-mr-sOAIdentifierMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "66", .sign "}",
  .name "id-mr-extensionPresenceMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "67", .sign "}",
  .name "id-mr-dualStringMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "69", .sign "}"]

/-- (X.509, annex A) -/
def AttributeCertificateDefinitions.part109 : List Asn1.Item := [
  .name "END"]

/-- All of it. -/
def AttributeCertificateDefinitions : String := Asn1.textOf ([AttributeCertificateDefinitions.part1, AttributeCertificateDefinitions.part2, AttributeCertificateDefinitions.part3, AttributeCertificateDefinitions.part4, AttributeCertificateDefinitions.part5, AttributeCertificateDefinitions.part6, AttributeCertificateDefinitions.part7, AttributeCertificateDefinitions.part8, AttributeCertificateDefinitions.part9, AttributeCertificateDefinitions.part10, AttributeCertificateDefinitions.part11, AttributeCertificateDefinitions.part12, AttributeCertificateDefinitions.part13, AttributeCertificateDefinitions.part14, AttributeCertificateDefinitions.part15, AttributeCertificateDefinitions.part16, AttributeCertificateDefinitions.part17, AttributeCertificateDefinitions.part18, AttributeCertificateDefinitions.part19, AttributeCertificateDefinitions.part20, AttributeCertificateDefinitions.part21, AttributeCertificateDefinitions.part22, AttributeCertificateDefinitions.part23, AttributeCertificateDefinitions.part24, AttributeCertificateDefinitions.part25, AttributeCertificateDefinitions.part26, AttributeCertificateDefinitions.part27, AttributeCertificateDefinitions.part28, AttributeCertificateDefinitions.part29, AttributeCertificateDefinitions.part30, AttributeCertificateDefinitions.part31, AttributeCertificateDefinitions.part32, AttributeCertificateDefinitions.part33, AttributeCertificateDefinitions.part34, AttributeCertificateDefinitions.part35, AttributeCertificateDefinitions.part36, AttributeCertificateDefinitions.part37, AttributeCertificateDefinitions.part38, AttributeCertificateDefinitions.part39, AttributeCertificateDefinitions.part40, AttributeCertificateDefinitions.part41, AttributeCertificateDefinitions.part42, AttributeCertificateDefinitions.part43, AttributeCertificateDefinitions.part44, AttributeCertificateDefinitions.part45, AttributeCertificateDefinitions.part46, AttributeCertificateDefinitions.part47, AttributeCertificateDefinitions.part48, AttributeCertificateDefinitions.part49, AttributeCertificateDefinitions.part50] ++
  [AttributeCertificateDefinitions.part51, AttributeCertificateDefinitions.part52, AttributeCertificateDefinitions.part53, AttributeCertificateDefinitions.part54, AttributeCertificateDefinitions.part55, AttributeCertificateDefinitions.part56, AttributeCertificateDefinitions.part57, AttributeCertificateDefinitions.part58, AttributeCertificateDefinitions.part59, AttributeCertificateDefinitions.part60, AttributeCertificateDefinitions.part61, AttributeCertificateDefinitions.part62, AttributeCertificateDefinitions.part63, AttributeCertificateDefinitions.part64, AttributeCertificateDefinitions.part65, AttributeCertificateDefinitions.part66, AttributeCertificateDefinitions.part67, AttributeCertificateDefinitions.part68, AttributeCertificateDefinitions.part69, AttributeCertificateDefinitions.part70, AttributeCertificateDefinitions.part71, AttributeCertificateDefinitions.part72, AttributeCertificateDefinitions.part73, AttributeCertificateDefinitions.part74, AttributeCertificateDefinitions.part75, AttributeCertificateDefinitions.part76, AttributeCertificateDefinitions.part77, AttributeCertificateDefinitions.part78, AttributeCertificateDefinitions.part79, AttributeCertificateDefinitions.part80, AttributeCertificateDefinitions.part81, AttributeCertificateDefinitions.part82, AttributeCertificateDefinitions.part83, AttributeCertificateDefinitions.part84, AttributeCertificateDefinitions.part85, AttributeCertificateDefinitions.part86, AttributeCertificateDefinitions.part87, AttributeCertificateDefinitions.part88, AttributeCertificateDefinitions.part89, AttributeCertificateDefinitions.part90, AttributeCertificateDefinitions.part91, AttributeCertificateDefinitions.part92, AttributeCertificateDefinitions.part93, AttributeCertificateDefinitions.part94, AttributeCertificateDefinitions.part95, AttributeCertificateDefinitions.part96, AttributeCertificateDefinitions.part97, AttributeCertificateDefinitions.part98, AttributeCertificateDefinitions.part99, AttributeCertificateDefinitions.part100] ++
  [AttributeCertificateDefinitions.part101, AttributeCertificateDefinitions.part102, AttributeCertificateDefinitions.part103, AttributeCertificateDefinitions.part104, AttributeCertificateDefinitions.part105, AttributeCertificateDefinitions.part106, AttributeCertificateDefinitions.part107, AttributeCertificateDefinitions.part108, AttributeCertificateDefinitions.part109]).flatten

end Crypto.Modules.X509
