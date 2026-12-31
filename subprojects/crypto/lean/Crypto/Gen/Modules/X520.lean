import Crypto.Asn1.Lexical

/-!
# The modules of X.520

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.X520

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part1 : List Asn1.Item := [
  .name "SelectedAttributeTypes",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "selectedAttributeTypes", .sign "(", .number "5", .sign ")", .number "9", .sign "}",
  .name "DEFINITIONS", .sign "::=",
  .name "BEGIN"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part2 : List Asn1.Item := [
  .name "IMPORTS"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part3 : List Asn1.Item := [
  .name "id-at", .sign ",", .name "id-avc", .sign ",", .name "id", .sign ",", .name "id-asx", .sign ",", .name "id-cat", .sign ",", .name "id-coat", .sign ",", .name "id-lmr", .sign ",", .name "id-lsx", .sign ",", .name "id-mr", .sign ",", .name "id-not", .sign ",", .name "id-pr",
  .name "FROM", .name "UsefulDefinitions",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "usefulDefinitions", .sign "(", .number "0", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part4 : List Asn1.Item := [
  .name "Attribute", .sign "{", .sign "}", .sign ",", .name "ATTRIBUTE", .sign ",", .name "AttributeType", .sign ",", .name "AttributeValueAssertion", .sign ",", .name "CONTEXT", .sign ",",
  .name "ContextAssertion", .sign ",", .name "DistinguishedName", .sign ",", .name "distinguishedNameMatch", .sign ",",
  .name "MAPPING-BASED-MATCHING", .sign "{", .sign "}", .sign ",", .name "MATCHING-RULE", .sign ",", .name "OBJECT-CLASS", .sign ",",
  .name "objectIdentifierMatch", .sign ",", .name "SubtreeSpecification", .sign ",", .name "SupportedAttributes", .sign ",", .name "SYNTAX-NAME",
  .name "FROM", .name "InformationFramework",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "informationFramework", .sign "(", .number "1", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part5 : List Asn1.Item := [
  .name "AttributeCombination", .sign ",", .name "ContextCombination", .sign ",", .name "MRMapping",
  .name "FROM", .name "ServiceAdministration",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "serviceAdministration", .sign "(", .number "33", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part6 : List Asn1.Item := [
  .name "AttributeTypeDescription", .sign ",", .name "DITContentRuleDescription", .sign ",", .name "DITStructureRuleDescription", .sign ",",
  .name "MatchingRuleDescription", .sign ",", .name "MatchingRuleUseDescription", .sign ",", .name "NameFormDescription", .sign ",",
  .name "ObjectClassDescription",
  .name "FROM", .name "SchemaAdministration",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "schemaAdministration", .sign "(", .number "23", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part7 : List Asn1.Item := [
  .name "AlgorithmIdentifier", .sign "{", .sign "}", .sign ",", .name "Certificate", .sign ",", .name "CertificateList", .sign ",", .name "CertificatePair", .sign ",",
  .name "SupportedAlgorithm", .sign ",", .name "SupportedAlgorithms",
  .name "FROM", .name "AuthenticationFramework",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "authenticationFramework", .sign "(", .number "7", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part8 : List Asn1.Item := [
  .name "G3FacsimileNonBasicParameters",
  .name "FROM", .name "PkiPmiExternalDataTypes",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "pkiPmiExternalDataTypes", .sign "(", .number "40", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part9 : List Asn1.Item := [
  .name "FilterItem", .sign ",", .name "HierarchySelections", .sign ",", .name "SearchControlOptions", .sign ",", .name "ServiceControlOptions",
  .name "FROM", .name "DirectoryAbstractService",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "directoryAbstractService", .sign "(", .number "2", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part10 : List Asn1.Item := [
  .name "PwdAlphabet", .sign ",", .name "PwdVocabulary", .sign ",", .name "UserPwd",
  .name "FROM", .name "PasswordPolicy",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "passwordPolicy", .sign "(", .number "39", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS", .sign ";"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part11 : List Asn1.Item := [
  .name "UnboundedDirectoryString", .sign "::=", .name "CHOICE", .sign "{",
  .name "teletexString", .name "TeletexString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .sign ")", .sign ",",
  .name "printableString", .name "PrintableString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .sign ")", .sign ",",
  .name "bmpString", .name "BMPString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .sign ")", .sign ",",
  .name "universalString", .name "UniversalString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .sign ")", .sign ",",
  .name "uTF8String", .name "UTF8String", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .sign ")", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part12 : List Asn1.Item := [
  .name "DirectoryString", .sign "{", .name "INTEGER", .sign ":", .name "maxSize", .sign "}", .sign "::=", .name "CHOICE", .sign "{",
  .name "teletexString", .name "TeletexString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "maxSize", .sign ",", .sign "...", .sign ")", .sign ")", .sign ",",
  .name "printableString", .name "PrintableString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "maxSize", .sign ",", .sign "...", .sign ")", .sign ")", .sign ",",
  .name "bmpString", .name "BMPString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "maxSize", .sign ",", .sign "...", .sign ")", .sign ")", .sign ",",
  .name "universalString", .name "UniversalString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "maxSize", .sign ",", .sign "...", .sign ")", .sign ")", .sign ",",
  .name "uTF8String", .name "UTF8String", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "maxSize", .sign ",", .sign "...", .sign ")", .sign ")", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part13 : List Asn1.Item := [
  .name "knowledgeInformation", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreMatch",
  .name "OBSOLETE", .name "TRUE",
  .name "ID", .name "id-at-knowledgeInformation", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part14 : List Asn1.Item := [
  .name "name", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "caseIgnoreSubstringsMatch",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "name", .sign "}",
  .name "ID", .name "id-at-name", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part15 : List Asn1.Item := [
  .name "commonName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "name",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "cn", .sign ",", .quoted "commonName", .sign "}",
  .name "ID", .name "id-at-commonName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part16 : List Asn1.Item := [
  .name "surname", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "name",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "sn", .sign "}",
  .name "ID", .name "id-at-surname", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part17 : List Asn1.Item := [
  .name "givenName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "name",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "givenName", .sign "}",
  .name "ID", .name "id-at-givenName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part18 : List Asn1.Item := [
  .name "initials", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "name",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "initials", .sign "}",
  .name "ID", .name "id-at-initials", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part19 : List Asn1.Item := [
  .name "generationQualifier", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "name",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "generationQualifier", .sign "}",
  .name "ID", .name "id-at-generationQualifier", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part20 : List Asn1.Item := [
  .name "uniqueIdentifier", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UniqueIdentifier",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "bitStringMatch",
  .name "LDAP-SYNTAX", .name "bitString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "x500UniqueIdentifier", .sign "}",
  .name "ID", .name "id-at-uniqueIdentifier", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part21 : List Asn1.Item := [
  .name "UniqueIdentifier", .sign "::=", .name "BIT", .name "STRING"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part22 : List Asn1.Item := [
  .name "dnQualifier", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "PrintableString",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreMatch",
  .name "ORDERING", .name "MATCHING", .name "RULE", .name "caseIgnoreOrderingMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "caseIgnoreSubstringsMatch",
  .name "LDAP-SYNTAX", .name "printableString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "dnQualifier", .sign "}",
  .name "ID", .name "id-at-dnQualifier", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part23 : List Asn1.Item := [
  .name "serialNumber", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "PrintableString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .sign ")",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "caseIgnoreSubstringsMatch",
  .name "LDAP-SYNTAX", .name "printableString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "serialNumber", .sign "}",
  .name "ID", .name "id-at-serialNumber", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part24 : List Asn1.Item := [
  .name "pseudonym", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "name",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "ID", .name "id-at-pseudonym", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part25 : List Asn1.Item := [
  .name "uUIDPair", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UUIDPair",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "uUIDPairMatch",
  .name "ID", .name "id-at-uuidpair", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part26 : List Asn1.Item := [
  .name "UUIDPair", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "issuerUUID", .name "UUID", .sign ",",
  .name "subjectUUID", .name "UUID", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part27 : List Asn1.Item := [
  .name "UUID", .sign "::=", .name "OCTET", .name "STRING", .sign "(", .name "SIZE", .sign "(", .number "16", .sign ")", .sign ")"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part28 : List Asn1.Item := [
  .name "uri", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "URI",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "uriMatch",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "uri", .sign "}",
  .name "ID", .name "id-at-uri", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part29 : List Asn1.Item := [
  .name "URI", .sign "::=", .name "UTF8String"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part30 : List Asn1.Item := [
  .name "urn", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "uri",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "urn", .sign "}",
  .name "ID", .name "id-at-urn", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part31 : List Asn1.Item := [
  .name "url", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "uri",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "url", .sign "}",
  .name "ID", .name "id-at-url", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part32 : List Asn1.Item := [
  .name "dnsName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DomainName",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "dnsNameMatch",
  .name "LDAP-SYNTAX", .name "dnsString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "words of X.520, A", .sign "}",
  .name "ID", .name "id-at-dnsName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part33 : List Asn1.Item := [
  .name "DomainName", .sign "::=", .name "UTF8String", .sign "(", .name "CONSTRAINED", .name "BY", .sign "{", .sign "}", .sign ")"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part34 : List Asn1.Item := [
  .name "intEmail", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "IntEmail",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "intEmailMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "intEmailString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "words of X.520, A", .sign "}",
  .name "ID", .name "id-at-intEmail", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part35 : List Asn1.Item := [
  .name "IntEmail", .sign "::=", .name "UTF8String", .sign "(", .name "CONSTRAINED", .name "BY", .sign "{", .sign "}", .sign ")"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part36 : List Asn1.Item := [
  .name "jid", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "Jid",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "jidMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "jidString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "words of X.520, A", .sign "}",
  .name "ID", .name "id-at-jid", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part37 : List Asn1.Item := [
  .name "Jid", .sign "::=", .name "UTF8String", .sign "(", .name "CONSTRAINED", .name "BY", .sign "{",
  .sign "}", .sign ")"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part38 : List Asn1.Item := [
  .name "objectIdentifier", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "oid", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "words of X.520, A", .sign "}",
  .name "ID", .name "id-at-objectIdentifier", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part39 : List Asn1.Item := [
  .name "countryName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "name",
  .name "WITH", .name "SYNTAX", .name "CountryName",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "countryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "c", .sign "}",
  .name "ID", .name "id-at-countryName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part40 : List Asn1.Item := [
  .name "CountryName", .sign "::=", .name "PrintableString", .sign "(", .name "SIZE", .sign "(", .number "2", .sign ")", .sign ")", .sign "(", .name "CONSTRAINED", .name "BY", .sign "{", .sign "}", .sign ")"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part41 : List Asn1.Item := [
  .name "countryCode3c", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "name",
  .name "WITH", .name "SYNTAX", .name "CountryCode3c",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "countryString3c", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "c3", .sign "}",
  .name "ID", .name "id-at-countryCode3c", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part42 : List Asn1.Item := [
  .name "CountryCode3c", .sign "::=", .name "PrintableString", .sign "(", .name "SIZE", .sign "(", .number "3", .sign ")", .sign ")", .sign "(", .name "CONSTRAINED", .name "BY", .sign "{", .sign "}", .sign ")",
  .name "countryCode3n", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "name",
  .name "WITH", .name "SYNTAX", .name "CountryCode3n",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "countryString3n", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "n3", .sign "}",
  .name "ID", .name "id-at-countryCode3n", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part43 : List Asn1.Item := [
  .name "CountryCode3n", .sign "::=", .name "NumericString", .sign "(", .name "SIZE", .sign "(", .number "3", .sign ")", .sign ")", .sign "(", .name "CONSTRAINED", .name "BY", .sign "{", .sign "}", .sign ")"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part44 : List Asn1.Item := [
  .name "localityName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "name",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "l", .sign "}",
  .name "ID", .name "id-at-localityName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part45 : List Asn1.Item := [
  .name "collectiveLocalityName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "localityName",
  .name "COLLECTIVE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "c-l", .sign "}",
  .name "ID", .name "id-at-collectiveLocalityName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part46 : List Asn1.Item := [
  .name "stateOrProvinceName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "name",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "st", .sign "}",
  .name "ID", .name "id-at-stateOrProvinceName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part47 : List Asn1.Item := [
  .name "collectiveStateOrProvinceName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "stateOrProvinceName",
  .name "COLLECTIVE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "c-st", .sign "}",
  .name "ID", .name "id-at-collectiveStateOrProvinceName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part48 : List Asn1.Item := [
  .name "streetAddress", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "caseIgnoreSubstringsMatch",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "street", .sign "}",
  .name "ID", .name "id-at-streetAddress", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part49 : List Asn1.Item := [
  .name "collectiveStreetAddress", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "streetAddress",
  .name "COLLECTIVE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "c-street", .sign "}",
  .name "ID", .name "id-at-collectiveStreetAddress", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part50 : List Asn1.Item := [
  .name "houseIdentifier", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "caseIgnoreSubstringsMatch",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "houseIdentifier", .sign "}",
  .name "ID", .name "id-at-houseIdentifier", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part51 : List Asn1.Item := [
  .name "utmCoordinates", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UtmCoordinates",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "utmCoords", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "utmCoordinates", .sign "}",
  .name "ID", .name "id-at-utmCoordinates", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part52 : List Asn1.Item := [
  .name "UtmCoordinates", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "zone", .name "PrintableString", .sign ",",
  .name "easting", .name "NumericString", .sign ",",
  .name "northing", .name "NumericString", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part53 : List Asn1.Item := [
  .name "organizationName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "name",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "o", .sign "}",
  .name "ID", .name "id-at-organizationName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part54 : List Asn1.Item := [
  .name "collectiveOrganizationName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "organizationName",
  .name "COLLECTIVE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "c-o", .sign "}",
  .name "ID", .name "id-at-collectiveOrganizationName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part55 : List Asn1.Item := [
  .name "organizationalUnitName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "name",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "ou", .sign "}",
  .name "ID", .name "id-at-organizationalUnitName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part56 : List Asn1.Item := [
  .name "collectiveOrganizationalUnitName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "organizationalUnitName",
  .name "COLLECTIVE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "c-ou", .sign "}",
  .name "ID", .name "id-at-collectiveOrganizationalUnitName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part57 : List Asn1.Item := [
  .name "title", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "name",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "title", .sign "}",
  .name "ID", .name "id-at-title", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part58 : List Asn1.Item := [
  .name "organizationIdentifier", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "caseIgnoreSubstringsMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "organizationIdentifier", .sign "}",
  .name "ID", .name "id-at-organizationIdentifier", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part59 : List Asn1.Item := [
  .name "description", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "caseIgnoreSubstringsMatch",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "description", .sign "}",
  .name "ID", .name "id-at-description", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part60 : List Asn1.Item := [
  .name "searchGuide", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "Guide",
  .name "LDAP-SYNTAX", .name "guide", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "searchGuide", .sign "}",
  .name "ID", .name "id-at-searchGuide", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part61 : List Asn1.Item := [
  .name "Guide", .sign "::=", .name "SET", .sign "{",
  .name "objectClass", .sign "[", .number "0", .sign "]", .name "OBJECT-CLASS", .sign ".", .field "id", .name "OPTIONAL", .sign ",",
  .name "criteria", .sign "[", .number "1", .sign "]", .name "Criteria", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part62 : List Asn1.Item := [
  .name "Criteria", .sign "::=", .name "CHOICE", .sign "{",
  .name "type", .sign "[", .number "0", .sign "]", .name "CriteriaItem", .sign ",",
  .name "and", .sign "[", .number "1", .sign "]", .name "SET", .name "OF", .name "Criteria", .sign ",",
  .name "or", .sign "[", .number "2", .sign "]", .name "SET", .name "OF", .name "Criteria", .sign ",",
  .name "not", .sign "[", .number "3", .sign "]", .name "Criteria", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part63 : List Asn1.Item := [
  .name "CriteriaItem", .sign "::=", .name "CHOICE", .sign "{",
  .name "equality", .sign "[", .number "0", .sign "]", .name "AttributeType", .sign ",",
  .name "substrings", .sign "[", .number "1", .sign "]", .name "AttributeType", .sign ",",
  .name "greaterOrEqual", .sign "[", .number "2", .sign "]", .name "AttributeType", .sign ",",
  .name "lessOrEqual", .sign "[", .number "3", .sign "]", .name "AttributeType", .sign ",",
  .name "approximateMatch", .sign "[", .number "4", .sign "]", .name "AttributeType", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part64 : List Asn1.Item := [
  .name "enhancedSearchGuide", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "EnhancedGuide",
  .name "LDAP-SYNTAX", .name "enhancedGuide", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "enhancedSearchGuide", .sign "}",
  .name "ID", .name "id-at-enhancedSearchGuide", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part65 : List Asn1.Item := [
  .name "EnhancedGuide", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "objectClass", .sign "[", .number "0", .sign "]", .name "OBJECT-CLASS", .sign ".", .field "id", .sign ",",
  .name "criteria", .sign "[", .number "1", .sign "]", .name "Criteria", .sign ",",
  .name "subset", .sign "[", .number "2", .sign "]", .name "INTEGER", .sign "{",
  .name "baseObject", .sign "(", .number "0", .sign ")", .sign ",",
  .name "oneLevel", .sign "(", .number "1", .sign ")", .sign ",",
  .name "wholeSubtree", .sign "(", .number "2", .sign ")", .sign "}", .name "DEFAULT", .name "oneLevel", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part66 : List Asn1.Item := [
  .name "businessCategory", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "caseIgnoreSubstringsMatch",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "businessCategory", .sign "}",
  .name "ID", .name "id-at-businessCategory", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part67 : List Asn1.Item := [
  .name "postalAddress", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "PostalAddress",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreListMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "caseIgnoreListSubstringsMatch",
  .name "LDAP-SYNTAX", .name "postalAddr", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "postalAddress", .sign "}",
  .name "ID", .name "id-at-postalAddress", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part68 : List Asn1.Item := [
  .name "PostalAddress", .sign "::=", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "UnboundedDirectoryString"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part69 : List Asn1.Item := [
  .name "collectivePostalAddress", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "postalAddress",
  .name "COLLECTIVE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "postalAddr", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "c-PostalAddress", .sign "}",
  .name "ID", .name "id-at-collectivePostalAddress", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part70 : List Asn1.Item := [
  .name "postalCode", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "caseIgnoreSubstringsMatch",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "postalCode", .sign "}",
  .name "ID", .name "id-at-postalCode", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part71 : List Asn1.Item := [
  .name "collectivePostalCode", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "postalCode",
  .name "COLLECTIVE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "c-PostalCode", .sign "}",
  .name "ID", .name "id-at-collectivePostalCode", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part72 : List Asn1.Item := [
  .name "postOfficeBox", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "caseIgnoreSubstringsMatch",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "postOfficeBox", .sign "}",
  .name "ID", .name "id-at-postOfficeBox", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part73 : List Asn1.Item := [
  .name "collectivePostOfficeBox", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "postOfficeBox",
  .name "COLLECTIVE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "c-PostOfficeBox", .sign "}",
  .name "ID", .name "id-at-collectivePostOfficeBox", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part74 : List Asn1.Item := [
  .name "physicalDeliveryOfficeName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "caseIgnoreSubstringsMatch",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "physicalDeliveryOfficeName", .sign "}",
  .name "ID", .name "id-at-physicalDeliveryOfficeName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part75 : List Asn1.Item := [
  .name "collectivePhysicalDeliveryOfficeName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "physicalDeliveryOfficeName",
  .name "COLLECTIVE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "c-PhysicalDeliveryOfficeName", .sign "}",
  .name "ID", .name "id-at-collectivePhysicalDeliveryOfficeName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part76 : List Asn1.Item := [
  .name "telephoneNumber", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "TelephoneNumber",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "telephoneNumberMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "telephoneNumberSubstringsMatch",
  .name "LDAP-SYNTAX", .name "printableString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "telephoneNumber", .sign "}",
  .name "ID", .name "id-at-telephoneNumber", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part77 : List Asn1.Item := [
  .name "TelephoneNumber", .sign "::=", .name "PrintableString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "ub-telephone-number", .sign ")", .sign ")"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part78 : List Asn1.Item := [
  .name "ub-telephone-number", .name "INTEGER", .sign "::=", .number "32"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part79 : List Asn1.Item := [
  .name "collectiveTelephoneNumber", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "telephoneNumber",
  .name "COLLECTIVE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "printableString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "c-TelephoneNumber", .sign "}",
  .name "ID", .name "id-at-collectiveTelephoneNumber", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part80 : List Asn1.Item := [
  .name "telexNumber", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "TelexNumber",
  .name "LDAP-SYNTAX", .name "telexNr", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "telexNumber", .sign "}",
  .name "ID", .name "id-at-telexNumber", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part81 : List Asn1.Item := [
  .name "TelexNumber", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "telexNumber", .name "PrintableString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "ub-telex-number", .sign ")", .sign ")", .sign ",",
  .name "countryCode", .name "PrintableString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "ub-country-code", .sign ")", .sign ")", .sign ",",
  .name "answerback", .name "PrintableString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "ub-answerback", .sign ")", .sign ")", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part82 : List Asn1.Item := [
  .name "ub-telex-number", .name "INTEGER", .sign "::=", .number "14",
  .name "ub-country-code", .name "INTEGER", .sign "::=", .number "4",
  .name "ub-answerback", .name "INTEGER", .sign "::=", .number "8"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part83 : List Asn1.Item := [
  .name "collectiveTelexNumber", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "telexNumber",
  .name "COLLECTIVE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "telexNr", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "c-TelexNumber", .sign "}",
  .name "ID", .name "id-at-collectiveTelexNumber", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part84 : List Asn1.Item := [
  .name "facsimileTelephoneNumber", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "FacsimileTelephoneNumber",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "facsimileNumberMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "facsimileNumberSubstringsMatch",
  .name "LDAP-SYNTAX", .name "facsimileTelephoneNr", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "facsimileTelephoneNumber", .sign "}",
  .name "ID", .name "id-at-facsimileTelephoneNumber", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part85 : List Asn1.Item := [
  .name "FacsimileTelephoneNumber", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "telephoneNumber", .name "TelephoneNumber", .sign ",",
  .name "parameters", .name "G3FacsimileNonBasicParameters", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part86 : List Asn1.Item := [
  .name "collectiveFacsimileTelephoneNumber", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "facsimileTelephoneNumber",
  .name "COLLECTIVE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "facsimileTelephoneNr", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "c-FacsimileTelephoneNumber", .sign "}",
  .name "ID", .name "id-at-collectiveFacsimileTelephoneNumber", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part87 : List Asn1.Item := [
  .name "x121Address", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "X121Address",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "numericStringMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "numericStringSubstringsMatch",
  .name "LDAP-SYNTAX", .name "numericString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "x121Address", .sign "}",
  .name "ID", .name "id-at-x121Address", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part88 : List Asn1.Item := [
  .name "X121Address", .sign "::=", .name "NumericString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "ub-x121-address", .sign ")", .sign ")"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part89 : List Asn1.Item := [
  .name "ub-x121-address", .name "INTEGER", .sign "::=", .number "15"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part90 : List Asn1.Item := [
  .name "internationalISDNNumber", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "InternationalISDNNumber",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "numericStringMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "numericStringSubstringsMatch",
  .name "LDAP-SYNTAX", .name "numericString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "internationalISDNNumber", .sign "}",
  .name "ID", .name "id-at-internationalISDNNumber", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part91 : List Asn1.Item := [
  .name "InternationalISDNNumber", .sign "::=",
  .name "NumericString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "ub-international-isdn-number", .sign ")", .sign ")"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part92 : List Asn1.Item := [
  .name "ub-international-isdn-number", .name "INTEGER", .sign "::=", .number "16"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part93 : List Asn1.Item := [
  .name "collectiveInternationalISDNNumber", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "internationalISDNNumber",
  .name "COLLECTIVE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "numericString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "c-InternationalISDNNumber", .sign "}",
  .name "ID", .name "id-at-collectiveInternationalISDNNumber", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part94 : List Asn1.Item := [
  .name "registeredAddress", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "postalAddress",
  .name "WITH", .name "SYNTAX", .name "PostalAddress",
  .name "LDAP-SYNTAX", .name "postalAddr", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "registeredAddress", .sign "}",
  .name "ID", .name "id-at-registeredAddress", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part95 : List Asn1.Item := [
  .name "destinationIndicator", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DestinationIndicator",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "caseIgnoreSubstringsMatch",
  .name "LDAP-SYNTAX", .name "printableString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "destinationIndicator", .sign "}",
  .name "ID", .name "id-at-destinationIndicator", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part96 : List Asn1.Item := [
  .name "DestinationIndicator", .sign "::=", .name "PrintableString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .sign ")"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part97 : List Asn1.Item := [
  .name "communicationsService", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "CommunicationsService",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "LDAP-SYNTAX", .name "oid", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "communicationsService", .sign "}",
  .name "ID", .name "id-at-communicationsService", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part98 : List Asn1.Item := [
  .name "CommunicationsService", .sign "::=", .name "OBJECT", .name "IDENTIFIER"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part99 : List Asn1.Item := [
  .name "communicationsNetwork", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "CommunicationsNetwork",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "oid", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "communicationsNetwork", .sign "}",
  .name "ID", .name "id-at-communicationsNetwork", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part100 : List Asn1.Item := [
  .name "CommunicationsNetwork", .sign "::=", .name "OBJECT", .name "IDENTIFIER"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part101 : List Asn1.Item := [
  .name "preferredDeliveryMethod", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "PreferredDeliveryMethod",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "deliveryMethod", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "preferredDeliveryMethod", .sign "}",
  .name "ID", .name "id-at-preferredDeliveryMethod", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part102 : List Asn1.Item := [
  .name "PreferredDeliveryMethod", .sign "::=", .name "SEQUENCE", .name "OF", .name "INTEGER", .sign "{",
  .name "any-delivery-method", .sign "(", .number "0", .sign ")", .sign ",",
  .name "mhs-delivery", .sign "(", .number "1", .sign ")", .sign ",",
  .name "physical-delivery", .sign "(", .number "2", .sign ")", .sign ",",
  .name "telex-delivery", .sign "(", .number "3", .sign ")", .sign ",",
  .name "teletex-delivery", .sign "(", .number "4", .sign ")", .sign ",",
  .name "g3-facsimile-delivery", .sign "(", .number "5", .sign ")", .sign ",",
  .name "g4-facsimile-delivery", .sign "(", .number "6", .sign ")", .sign ",",
  .name "ia5-terminal-delivery", .sign "(", .number "7", .sign ")", .sign ",",
  .name "videotex-delivery", .sign "(", .number "8", .sign ")", .sign ",",
  .name "telephone-delivery", .sign "(", .number "9", .sign ")", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part103 : List Asn1.Item := [
  .name "presentationAddress", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "PresentationAddress",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "presentationAddressMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "presentationAddr", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "presentationAddress", .sign "}",
  .name "ID", .name "id-at-presentationAddress", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part104 : List Asn1.Item := [
  .name "PresentationAddress", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "pSelector", .sign "[", .number "0", .sign "]", .name "OCTET", .name "STRING", .name "OPTIONAL", .sign ",",
  .name "sSelector", .sign "[", .number "1", .sign "]", .name "OCTET", .name "STRING", .name "OPTIONAL", .sign ",",
  .name "tSelector", .sign "[", .number "2", .sign "]", .name "OCTET", .name "STRING", .name "OPTIONAL", .sign ",",
  .name "nAddresses", .sign "[", .number "3", .sign "]", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "OCTET", .name "STRING", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part105 : List Asn1.Item := [
  .name "supportedApplicationContext", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "LDAP-SYNTAX", .name "oid", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "supportedApplicationContext", .sign "}",
  .name "ID", .name "id-at-supportedApplicationContext", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part106 : List Asn1.Item := [
  .name "protocolInformation", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "ProtocolInformation",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "protocolInformationMatch",
  .name "ID", .name "id-at-protocolInformation", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part107 : List Asn1.Item := [
  .name "ProtocolInformation", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "nAddress", .name "OCTET", .name "STRING", .sign ",",
  .name "profiles", .name "SET", .name "OF", .name "OBJECT", .name "IDENTIFIER", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part108 : List Asn1.Item := [
  .name "distinguishedName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DistinguishedName",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "distinguishedNameMatch",
  .name "LDAP-SYNTAX", .name "dn", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "distinguishedName", .sign "}",
  .name "ID", .name "id-at-distinguishedName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part109 : List Asn1.Item := [
  .name "member", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "distinguishedName",
  .name "LDAP-SYNTAX", .name "dn", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "member", .sign "}",
  .name "ID", .name "id-at-member", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part110 : List Asn1.Item := [
  .name "uniqueMember", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "NameAndOptionalUID",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "uniqueMemberMatch",
  .name "LDAP-SYNTAX", .name "nameAndOptionalUID", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "uniqueMember", .sign "}",
  .name "ID", .name "id-at-uniqueMember", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part111 : List Asn1.Item := [
  .name "NameAndOptionalUID", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "dn", .name "DistinguishedName", .sign ",",
  .name "uid", .name "UniqueIdentifier", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part112 : List Asn1.Item := [
  .name "owner", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "distinguishedName",
  .name "LDAP-SYNTAX", .name "dn", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "owner", .sign "}",
  .name "ID", .name "id-at-owner", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part113 : List Asn1.Item := [
  .name "roleOccupant", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "distinguishedName",
  .name "LDAP-SYNTAX", .name "dn", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "roleOccupant", .sign "}",
  .name "ID", .name "id-at-roleOccupant", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part114 : List Asn1.Item := [
  .name "seeAlso", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "distinguishedName",
  .name "LDAP-SYNTAX", .name "dn", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "seeAlso", .sign "}",
  .name "ID", .name "id-at-seeAlso", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part115 : List Asn1.Item := [
  .name "dmdName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "name",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "ID", .name "id-at-dmdName", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part116 : List Asn1.Item := [
  .name "oidC1", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "INTEGER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "integerMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "ID", .name "id-oidC1", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part117 : List Asn1.Item := [
  .name "oidC2", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "INTEGER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "integerMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "ID", .name "id-oidC2", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part118 : List Asn1.Item := [
  .name "oidC", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "INTEGER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "integerMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "ID", .name "id-oidC", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part119 : List Asn1.Item := [
  .name "urnC", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "PrintableString",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseExactMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "printableString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "urnC", .sign "}",
  .name "ID", .name "id-at-urnC", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part120 : List Asn1.Item := [
  .name "tagOid", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "oid", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "tagOid", .sign "}",
  .name "ID", .name "id-at-tagOid", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part121 : List Asn1.Item := [
  .name "uiiFormat", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UiiFormat",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "uiiForm", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "uiiFormat", .sign "}",
  .name "ID", .name "id-at-uiiFormat", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part122 : List Asn1.Item := [
  .name "UiiFormat", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "baseObject", .name "URI", .name "OPTIONAL", .sign ",",
  .name "subset", .name "ENUMERATED", .sign "{",
  .name "baseObject", .sign "(", .number "0", .sign ")", .sign ",",
  .name "oneLevel", .sign "(", .number "1", .sign ")", .sign ",",
  .name "wholeSubtree", .sign "(", .number "2", .sign ")", .sign "}", .name "DEFAULT", .name "baseObject", .sign ",",
  .name "next", .name "CHOICE", .sign "{",
  .name "length", .name "INTEGER", .sign ",",
  .name "filter", .name "UiiFilter", .sign "}", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part123 : List Asn1.Item := [
  .name "UiiFilter", .sign "::=", .name "CHOICE", .sign "{",
  .name "item", .sign "[", .number "0", .sign "]", .name "UiiItem", .sign ",",
  .name "and", .sign "[", .number "1", .sign "]", .name "SET", .name "OF", .name "UiiFilter", .sign ",",
  .name "or", .sign "[", .number "2", .sign "]", .name "SET", .name "OF", .name "UiiFilter", .sign ",",
  .name "not", .sign "[", .number "3", .sign "]", .name "UiiFilter", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part124 : List Asn1.Item := [
  .name "UiiItem", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "type", .name "ATTRIBUTE", .sign ".", .field "id", .sign ",",
  .name "length", .name "INTEGER", .name "OPTIONAL", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part125 : List Asn1.Item := [
  .name "uiiInUrn", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UTF8String",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseExactMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "uiiInUrn", .sign "}",
  .name "ID", .name "id-at-uiiInUrn", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part126 : List Asn1.Item := [
  .name "contentUrl", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "url",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "contentUrl", .sign "}",
  .name "ID", .name "id-at-contentUrl", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part127 : List Asn1.Item := [
  .name "uii", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "BIT", .name "STRING",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "bitStringMatch",
  .name "LDAP-SYNTAX", .name "bitString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "uii", .sign "}",
  .name "ID", .name "id-at-uii", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part128 : List Asn1.Item := [
  .name "epc", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "BIT", .name "STRING",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "bitStringMatch",
  .name "LDAP-SYNTAX", .name "bitString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "epc", .sign "}",
  .name "ID", .name "id-at-epc", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part129 : List Asn1.Item := [
  .name "tagAfi", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OCTET", .name "STRING",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "octetStringMatch",
  .name "LDAP-SYNTAX", .name "octetString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "tagAfi", .sign "}",
  .name "ID", .name "id-at-tagAfi", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part130 : List Asn1.Item := [
  .name "epcFormat", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "EpcFormat",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "epcForm", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "epcFormat", .sign "}",
  .name "ID", .name "id-at-epcFormat", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part131 : List Asn1.Item := [
  .name "EpcFormat", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "fields", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "SEQUENCE", .sign "{",
  .name "bits", .name "INTEGER", .sign ",",
  .name "charField", .name "CHOICE", .sign "{",
  .name "characters", .sign "[", .number "0", .sign "]", .name "INTEGER", .sign ",",
  .name "maxValue", .sign "[", .number "1", .sign "]", .name "INTEGER", .sign "}", .sign ",",
  .name "result", .name "ENUMERATED", .sign "{",
  .name "numericPad", .sign "(", .number "0", .sign ")", .sign ",",
  .name "numeric", .sign "(", .number "1", .sign ")", .sign ",",
  .name "alpha7bits", .sign "(", .number "2", .sign ")", .sign "}", .name "DEFAULT", .name "numericPad", .sign "}", .sign ",",
  .name "digitShift", .sign "[", .number "0", .sign "]", .name "INTEGER", .name "OPTIONAL", .sign ",",
  .name "checkCalc", .sign "[", .number "1", .sign "]", .name "INTEGER", .name "OPTIONAL", .sign ",",
  .name "urnPrefix", .name "UTF8String", .name "OPTIONAL", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part132 : List Asn1.Item := [
  .name "epcInUrn", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "urn",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "epcInUrn", .sign "}",
  .name "ID", .name "id-at-epcInUrn", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part133 : List Asn1.Item := [
  .name "ldapUrl", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "url",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "ldapUrl", .sign "}",
  .name "ID", .name "id-at-ldapUrl", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part134 : List Asn1.Item := [
  .name "tagLocation", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "SUBTYPE", .name "OF", .name "utmCoordinates",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "utmCoords", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "tagLocation", .sign "}",
  .name "ID", .name "id-at-tagLocation", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part135 : List Asn1.Item := [
  .name "dSAProblem", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "ID", .name "id-not-dSAProblem", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part136 : List Asn1.Item := [
  .name "searchServiceProblem", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "ID", .name "id-not-searchServiceProblem", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part137 : List Asn1.Item := [
  .name "serviceType", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "ID", .name "id-not-serviceType", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part138 : List Asn1.Item := [
  .name "attributeTypeList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "ID", .name "id-not-attributeTypeList", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part139 : List Asn1.Item := [
  .name "matchingRuleList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "ID", .name "id-not-matchingRuleList", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part140 : List Asn1.Item := [
  .name "filterItem", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "FilterItem",
  .name "ID", .name "id-not-filterItem", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part141 : List Asn1.Item := [
  .name "attributeCombinations", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "AttributeCombination",
  .name "ID", .name "id-not-attributeCombinations", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part142 : List Asn1.Item := [
  .name "contextTypeList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "ID", .name "id-not-contextTypeList", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part143 : List Asn1.Item := [
  .name "contextList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "ContextAssertion",
  .name "ID", .name "id-not-contextList", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part144 : List Asn1.Item := [
  .name "contextCombinations", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "ContextCombination",
  .name "ID", .name "id-not-contextCombinations", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part145 : List Asn1.Item := [
  .name "hierarchySelectList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "HierarchySelections",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "ID", .name "id-not-hierarchySelectList", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part146 : List Asn1.Item := [
  .name "searchControlOptionsList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "SearchControlOptions",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "ID", .name "id-not-searchControlOptionsList", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part147 : List Asn1.Item := [
  .name "serviceControlOptionsList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "ServiceControlOptions",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "ID", .name "id-not-serviceControlOptionsList", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part148 : List Asn1.Item := [
  .name "multipleMatchingLocalities", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "MultipleMatchingLocalities",
  .name "ID", .name "id-not-multipleMatchingLocalities", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part149 : List Asn1.Item := [
  .name "MultipleMatchingLocalities", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "matchingRuleUsed", .name "MATCHING-RULE", .sign ".", .field "id", .name "OPTIONAL", .sign ",",
  .name "attributeList", .name "SEQUENCE", .name "OF", .name "AttributeValueAssertion", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part150 : List Asn1.Item := [
  .name "proposedRelaxation", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "MRMappings",
  .name "ID", .name "id-not-proposedRelaxation", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part151 : List Asn1.Item := [
  .name "MRMappings", .sign "::=", .name "SEQUENCE", .name "OF", .name "MRMapping"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part152 : List Asn1.Item := [
  .name "appliedRelaxation", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "ID", .name "id-not-appliedRelaxation", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part153 : List Asn1.Item := [
  .name "pwdResponseValue", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "PwdResponse",
  .name "ID", .name "id-not-pwdResponse", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part154 : List Asn1.Item := [
  .name "PwdResponse", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "warning", .name "CHOICE", .sign "{",
  .name "timeleft", .sign "[", .number "0", .sign "]", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")", .sign ",",
  .name "graceRemaining", .sign "[", .number "1", .sign "]", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")", .sign ",",
  .sign "...", .sign "}", .name "OPTIONAL", .sign ",",
  .name "error", .name "ENUMERATED", .sign "{",
  .name "passwordExpired", .sign "(", .number "0", .sign ")", .sign ",",
  .name "changeAfterReset", .sign "(", .number "1", .sign ")", .sign ",",
  .sign "...", .sign "}", .name "OPTIONAL", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part155 : List Asn1.Item := [
  .name "ldapDiagnosticMsg", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UTF8String",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "ID", .name "id-not-ldapDiagnosticMsg", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part156 : List Asn1.Item := [
  .name "uid", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "caseIgnoreSubstringsMatch",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "uid", .sign "}",
  .name "ID", .name "id-coat-uid", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part157 : List Asn1.Item := [
  .name "dc", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "IA5String",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "caseIgnoreMatch",
  .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .name "caseIgnoreSubstringsMatch",
  .name "LDAP-SYNTAX", .name "ia5String", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "dc", .sign "}",
  .name "ID", .name "id-coat-dc", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part158 : List Asn1.Item := [
  .name "caseExactMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "caseExactMatch", .sign "}",
  .name "ID", .name "id-mr-caseExactMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part159 : List Asn1.Item := [
  .name "caseIgnoreMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "caseIgnoreMatch", .sign "}",
  .name "ID", .name "id-mr-caseIgnoreMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part160 : List Asn1.Item := [
  .name "caseExactOrderingMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "caseExactOrderingMatch", .sign "}",
  .name "ID", .name "id-mr-caseExactOrderingMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part161 : List Asn1.Item := [
  .name "caseIgnoreOrderingMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "caseIgnoreOrderingMatch", .sign "}",
  .name "ID", .name "id-mr-caseIgnoreOrderingMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part162 : List Asn1.Item := [
  .name "caseExactSubstringsMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "SubstringAssertion",
  .name "LDAP-SYNTAX", .name "substringAssertion", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "caseExactSubstringsMatch", .sign "}",
  .name "ID", .name "id-mr-caseExactSubstringsMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part163 : List Asn1.Item := [
  .name "caseIgnoreSubstringsMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "SubstringAssertion",
  .name "LDAP-SYNTAX", .name "substringAssertion", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "caseIgnoreSubstringsMatch", .sign "}",
  .name "ID", .name "id-mr-caseIgnoreSubstringsMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part164 : List Asn1.Item := [
  .name "SubstringAssertion", .sign "::=", .name "SEQUENCE", .name "OF", .name "CHOICE", .sign "{",
  .name "initial", .sign "[", .number "0", .sign "]", .name "UnboundedDirectoryString", .sign ",",
  .name "any", .sign "[", .number "1", .sign "]", .name "UnboundedDirectoryString", .sign ",",
  .name "final", .sign "[", .number "2", .sign "]", .name "UnboundedDirectoryString", .sign ",",
  .name "control", .name "Attribute", .sign "{", .sign "{", .name "SupportedAttributes", .sign "}", .sign "}", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part165 : List Asn1.Item := [
  .name "numericStringMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "NumericString",
  .name "LDAP-SYNTAX", .name "numericString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "numericStringMatch", .sign "}",
  .name "ID", .name "id-mr-numericStringMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part166 : List Asn1.Item := [
  .name "numericStringOrderingMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "NumericString",
  .name "LDAP-SYNTAX", .name "numericString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "numericStringOrderingMatch", .sign "}",
  .name "ID", .name "id-mr-numericStringOrderingMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part167 : List Asn1.Item := [
  .name "numericStringSubstringsMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "SubstringAssertion",
  .name "LDAP-SYNTAX", .name "substringAssertion", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "numericStringSubstringsMatch", .sign "}",
  .name "ID", .name "id-mr-numericStringSubstringsMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part168 : List Asn1.Item := [
  .name "caseIgnoreListMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "CaseIgnoreList",
  .name "LDAP-SYNTAX", .name "postalAddr", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "caseIgnoreListMatch", .sign "}",
  .name "ID", .name "id-mr-caseIgnoreListMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part169 : List Asn1.Item := [
  .name "CaseIgnoreList", .sign "::=", .name "SEQUENCE", .name "OF", .name "UnboundedDirectoryString"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part170 : List Asn1.Item := [
  .name "caseIgnoreListSubstringsMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "SubstringAssertion",
  .name "LDAP-SYNTAX", .name "substringAssertion", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "caseIgnoreListSubstringsMatch", .sign "}",
  .name "ID", .name "id-mr-caseIgnoreListSubstringsMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part171 : List Asn1.Item := [
  .name "storedPrefixMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "ID", .name "id-mr-storedPrefixMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part172 : List Asn1.Item := [
  .name "booleanMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "BOOLEAN",
  .name "LDAP-SYNTAX", .name "bitString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "booleanMatch", .sign "}",
  .name "ID", .name "id-mr-booleanMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part173 : List Asn1.Item := [
  .name "integerMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "INTEGER",
  .name "LDAP-SYNTAX", .name "integer", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "integerMatch", .sign "}",
  .name "ID", .name "id-mr-integerMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part174 : List Asn1.Item := [
  .name "integerOrderingMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "INTEGER",
  .name "LDAP-SYNTAX", .name "integer", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "integerOrderingMatch", .sign "}",
  .name "ID", .name "id-mr-integerOrderingMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part175 : List Asn1.Item := [
  .name "bitStringMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "BIT", .name "STRING",
  .name "LDAP-SYNTAX", .name "bitString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "bitStringMatch", .sign "}",
  .name "ID", .name "id-mr-bitStringMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part176 : List Asn1.Item := [
  .name "octetStringMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "OCTET", .name "STRING",
  .name "LDAP-SYNTAX", .name "octetString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "octetStringMatch", .sign "}",
  .name "ID", .name "id-mr-octetStringMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part177 : List Asn1.Item := [
  .name "octetStringOrderingMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "OCTET", .name "STRING",
  .name "LDAP-SYNTAX", .name "octetString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "octetStringOrderingMatch", .sign "}",
  .name "ID", .name "id-mr-octetStringOrderingMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part178 : List Asn1.Item := [
  .name "octetStringSubstringsMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "OctetSubstringAssertion",
  .name "ID", .name "id-mr-octetStringSubstringsMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part179 : List Asn1.Item := [
  .name "OctetSubstringAssertion", .sign "::=", .name "SEQUENCE", .name "OF", .name "CHOICE", .sign "{",
  .name "initial", .sign "[", .number "0", .sign "]", .name "OCTET", .name "STRING", .sign ",",
  .name "any", .sign "[", .number "1", .sign "]", .name "OCTET", .name "STRING", .sign ",",
  .name "final", .sign "[", .number "2", .sign "]", .name "OCTET", .name "STRING", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part180 : List Asn1.Item := [
  .name "telephoneNumberMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "TelephoneNumber",
  .name "LDAP-SYNTAX", .name "telephoneNr", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "telephoneNumberMatch", .sign "}",
  .name "ID", .name "id-mr-telephoneNumberMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part181 : List Asn1.Item := [
  .name "telephoneNumberSubstringsMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "SubstringAssertion",
  .name "LDAP-SYNTAX", .name "substringAssertion", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "telephoneNumberSubstringsMatch", .sign "}",
  .name "ID", .name "id-mr-telephoneNumberSubstringsMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part182 : List Asn1.Item := [
  .name "presentationAddressMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "PresentationAddress",
  .name "ID", .name "id-mr-presentationAddressMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part183 : List Asn1.Item := [
  .name "uniqueMemberMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "NameAndOptionalUID",
  .name "LDAP-SYNTAX", .name "nameAndOptionalUID", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "uniqueMemberMatch", .sign "}",
  .name "ID", .name "id-mr-uniqueMemberMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part184 : List Asn1.Item := [
  .name "protocolInformationMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "OCTET", .name "STRING",
  .name "ID", .name "id-mr-protocolInformationMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part185 : List Asn1.Item := [
  .name "facsimileNumberMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "TelephoneNumber",
  .name "ID", .name "id-mr-facsimileNumberMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part186 : List Asn1.Item := [
  .name "facsimileNumberSubstringsMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "SubstringAssertion",
  .name "ID", .name "id-mr-facsimileNumberSubstringsMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part187 : List Asn1.Item := [
  .name "uUIDPairMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "UUIDPair",
  .name "ID", .name "id-mr-uuidpairmatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part188 : List Asn1.Item := [
  .name "uTCTimeMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "UTCTime",
  .name "ID", .name "id-mr-uTCTimeMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part189 : List Asn1.Item := [
  .name "uTCTimeOrderingMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "UTCTime",
  .name "ID", .name "id-mr-uTCTimeOrderingMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part190 : List Asn1.Item := [
  .name "generalizedTimeMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "GeneralizedTime",
  .name "LDAP-SYNTAX", .name "generalizedTime", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "generalizedTimeMatch", .sign "}",
  .name "ID", .name "id-mr-generalizedTimeMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part191 : List Asn1.Item := [
  .name "generalizedTimeOrderingMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "GeneralizedTime",
  .name "LDAP-SYNTAX", .name "generalizedTime", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "generalizedTimeOrderingMatch", .sign "}",
  .name "ID", .name "id-mr-generalizedTimeOrderingMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part192 : List Asn1.Item := [
  .name "systemProposedMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "ID", .name "id-mr-systemProposedMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part193 : List Asn1.Item := [
  .name "integerFirstComponentMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "INTEGER",
  .name "LDAP-SYNTAX", .name "integer", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "integerFirstComponentMatch", .sign "}",
  .name "ID", .name "id-mr-integerFirstComponentMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part194 : List Asn1.Item := [
  .name "objectIdentifierFirstComponentMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "LDAP-SYNTAX", .name "oid", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "objectIdentifierFirstComponentMatch", .sign "}",
  .name "ID", .name "id-mr-objectIdentifierFirstComponentMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part195 : List Asn1.Item := [
  .name "directoryStringFirstComponentMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "directoryStringFirstComponentMatch", .sign "}",
  .name "ID", .name "id-mr-directoryStringFirstComponentMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part196 : List Asn1.Item := [
  .name "wordMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "wordMatch", .sign "}",
  .name "ID", .name "id-mr-wordMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part197 : List Asn1.Item := [
  .name "keywordMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "keywordMatch", .sign "}",
  .name "ID", .name "id-mr-keywordMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part198 : List Asn1.Item := [
  .name "generalWordMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "SubstringAssertion",
  .name "ID", .name "id-mr-generalWordMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part199 : List Asn1.Item := [
  .name "sequenceMatchType", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "SequenceMatchType",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "ID", .name "id-cat-sequenceMatchType", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part200 : List Asn1.Item := [
  .name "SequenceMatchType", .sign "::=", .name "ENUMERATED", .sign "{",
  .name "sequenceExact", .sign "(", .number "0", .sign ")", .sign ",",
  .name "sequenceDeletion", .sign "(", .number "1", .sign ")", .sign ",",
  .name "sequenceRestrictedDeletion", .sign "(", .number "2", .sign ")", .sign ",",
  .name "sequencePermutation", .sign "(", .number "3", .sign ")", .sign ",",
  .name "sequencePermutationAndDeletion", .sign "(", .number "4", .sign ")", .sign ",",
  .name "sequenceProviderDefined", .sign "(", .number "5", .sign ")", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part201 : List Asn1.Item := [
  .name "wordMatchTypes", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "WordMatchTypes",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "ID", .name "id-cat-wordMatchType", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part202 : List Asn1.Item := [
  .name "WordMatchTypes", .sign "::=", .name "ENUMERATED", .sign "{",
  .name "wordExact", .sign "(", .number "0", .sign ")", .sign ",",
  .name "wordTruncated", .sign "(", .number "1", .sign ")", .sign ",",
  .name "wordPhonetic", .sign "(", .number "2", .sign ")", .sign ",",
  .name "wordProviderDefined", .sign "(", .number "3", .sign ")", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part203 : List Asn1.Item := [
  .name "characterMatchTypes", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "CharacterMatchTypes",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "ID", .name "id-cat-characterMatchTypes", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part204 : List Asn1.Item := [
  .name "CharacterMatchTypes", .sign "::=", .name "ENUMERATED", .sign "{",
  .name "characterExact", .sign "(", .number "0", .sign ")", .sign ",",
  .name "characterCaseIgnore", .sign "(", .number "1", .sign ")", .sign ",",
  .name "characterMapped", .sign "(", .number "2", .sign ")", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part205 : List Asn1.Item := [
  .name "selectedContexts", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "ContextAssertion",
  .name "ID", .name "id-cat-selectedContexts", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part206 : List Asn1.Item := [
  .name "approximateStringMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "ID", .name "id-mr-approximateStringMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part207 : List Asn1.Item := [
  .name "ignoreIfAbsentMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "ID", .name "id-mr-ignoreIfAbsentMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part208 : List Asn1.Item := [
  .name "nullMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "ID", .name "id-mr-nullMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part209 : List Asn1.Item := [
  .name "ZONAL-MATCHING", .sign "::=",
  .name "MAPPING-BASED-MATCHING", .sign "{", .name "ZonalSelect", .sign ",", .name "TRUE", .sign ",", .name "ZonalResult", .sign ",", .name "zonalMatch", .sign ".", .field "id", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part210 : List Asn1.Item := [
  .name "ZonalSelect", .sign "::=", .name "SEQUENCE", .name "OF", .name "AttributeType"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part211 : List Asn1.Item := [
  .name "ZonalResult", .sign "::=", .name "ENUMERATED", .sign "{",
  .name "cannot-select-mapping", .sign "(", .number "0", .sign ")", .sign ",",
  .name "zero-mappings", .sign "(", .number "2", .sign ")", .sign ",",
  .name "multiple-mappings", .sign "(", .number "3", .sign ")", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part212 : List Asn1.Item := [
  .name "zonalMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "UNIQUE-MATCH-INDICATOR", .name "multipleMatchingLocalities",
  .name "ID", .name "id-mr-zonalMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part213 : List Asn1.Item := [
  .name "uriMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "UTF8String",
  .name "LDAP-SYNTAX", .name "directoryString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "uriMatch", .sign "}",
  .name "ID", .name "id-mr-uriMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part214 : List Asn1.Item := [
  .name "dnsNameMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "DomainName",
  .name "LDAP-SYNTAX", .name "dnsString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "dnsNameMatch", .sign "}",
  .name "ID", .name "id-mr-dnsNameMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part215 : List Asn1.Item := [
  .name "intEmailMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "IntEmail",
  .name "LDAP-SYNTAX", .name "dnsString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "intEmailMatch", .sign "}",
  .name "ID", .name "id-mr-intEmailMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part216 : List Asn1.Item := [
  .name "jidMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "Jid",
  .name "LDAP-SYNTAX", .name "dnsString", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "jidMatch", .sign "}",
  .name "ID", .name "id-mr-jidMatch", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part217 : List Asn1.Item := [
  .name "caseExactIA5Match", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "IA5String",
  .name "LDAP-SYNTAX", .name "ia5String", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "caseExactIA5Match", .sign "}",
  .name "ID", .name "id-lmr-caseExactIA5Match", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part218 : List Asn1.Item := [
  .name "caseIgnoreIA5Match", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "IA5String",
  .name "LDAP-SYNTAX", .name "ia5String", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "caseIgnoreIA5Match", .sign "}",
  .name "ID", .name "id-lmr-caseIgnoreIA5Match", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part219 : List Asn1.Item := [
  .name "caseIgnoreIA5SubstringsMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "SubstringAssertion",
  .name "LDAP-SYNTAX", .name "substringAssertion", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "caseIgnoreIA5SubstringsMatch", .sign "}",
  .name "ID", .name "id-lmr-caseIgnoreIA5Match", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part220 : List Asn1.Item := [
  .name "utmCoords", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "UtmCoordinates",
  .name "ID", .name "id-asx-utmCoords", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part221 : List Asn1.Item := [
  .name "uiiForm", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "UiiFormat",
  .name "ID", .name "id-asx-uiiForm", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part222 : List Asn1.Item := [
  .name "epcForm", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "EpcFormat",
  .name "ID", .name "id-asx-epcForm", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part223 : List Asn1.Item := [
  .name "countryString3c", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "CountryCode3c",
  .name "ID", .name "id-asx-countryString3c", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part224 : List Asn1.Item := [
  .name "countryString3n", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "CountryCode3n",
  .name "ID", .name "id-asx-countryString3n", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part225 : List Asn1.Item := [
  .name "dnsString", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "DomainName",
  .name "ID", .name "id-asx-dnsString", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part226 : List Asn1.Item := [
  .name "intEmailString", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "IntEmail",
  .name "ID", .name "id-asx-intEmailString", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part227 : List Asn1.Item := [
  .name "jidString", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "Jid",
  .name "ID", .name "id-asx-jidString", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part228 : List Asn1.Item := [
  .name "attributeTypeDescription", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "AttributeTypeDescription",
  .name "ID", .name "id-lsx-attributeTypeDescription", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part229 : List Asn1.Item := [
  .name "bitString", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "BIT", .name "STRING",
  .name "ID", .name "id-lsx-bitString", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part230 : List Asn1.Item := [
  .name "boolean", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "Boolean",
  .name "DIRECTORY", .name "SYNTAX", .name "BOOLEAN",
  .name "ID", .name "id-lsx-boolean", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part231 : List Asn1.Item := [
  .name "countryString", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "CountryName",
  .name "ID", .name "id-lsx-countryString", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part232 : List Asn1.Item := [
  .name "dn", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "DN",
  .name "DIRECTORY", .name "SYNTAX", .name "DistinguishedName",
  .name "ID", .name "id-lsx-dn", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part233 : List Asn1.Item := [
  .name "deliveryMethod", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "PreferredDeliveryMethod",
  .name "ID", .name "id-lsx-deliveryMethod", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part234 : List Asn1.Item := [
  .name "directoryString", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "UnboundedDirectoryString",
  .name "ID", .name "id-lsx-directoryString", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part235 : List Asn1.Item := [
  .name "dITContentRuleDescription", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "DITContentRuleDescription",
  .name "ID", .name "id-lsx-dITContentRuleDescription", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part236 : List Asn1.Item := [
  .name "dITStructureRuleDescription", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "DITStructureRuleDescription",
  .name "ID", .name "id-lsx-dITStructureRuleDescription", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part237 : List Asn1.Item := [
  .name "enhancedGuide", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "EnhancedGuide",
  .name "ID", .name "id-lsx-enhancedGuide", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part238 : List Asn1.Item := [
  .name "facsimileTelephoneNr", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "FacsimileTelephoneNumber",
  .name "ID", .name "id-lsx-facsimileTelephoneNr", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part239 : List Asn1.Item := [
  .name "fax", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "Fax",
  .name "DIRECTORY", .name "SYNTAX", .name "NULL",
  .name "ID", .name "id-lsx-fax", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part240 : List Asn1.Item := [
  .name "generalizedTime", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "GeneralizedTime",
  .name "ID", .name "id-lsx-generalizedTime", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part241 : List Asn1.Item := [
  .name "guide", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "Guide",
  .name "DIRECTORY", .name "SYNTAX", .name "Guide",
  .name "ID", .name "id-lsx-guide", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part242 : List Asn1.Item := [
  .name "ia5String", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "IA5String",
  .name "ID", .name "id-lsx-ia5String", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part243 : List Asn1.Item := [
  .name "integer", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "INTEGER",
  .name "DIRECTORY", .name "SYNTAX", .name "INTEGER",
  .name "ID", .name "id-lsx-integer", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part244 : List Asn1.Item := [
  .name "jpeg", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "JPEG",
  .name "DIRECTORY", .name "SYNTAX", .name "NULL",
  .name "ID", .name "id-lsx-jpeg", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part245 : List Asn1.Item := [
  .name "matchingRuleDescription", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "MatchingRuleDescription",
  .name "ID", .name "id-lsx-matchingRuleDescription", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part246 : List Asn1.Item := [
  .name "matchingRuleUseDescription", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "MatchingRuleUseDescription",
  .name "ID", .name "id-lsx-matchingRuleUseDescription", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part247 : List Asn1.Item := [
  .name "nameAndOptionalUID", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "NameAndOptionalUID",
  .name "ID", .name "id-lsx-nameAndOptionalUID", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part248 : List Asn1.Item := [
  .name "nameFormDescription", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "NameFormDescription",
  .name "ID", .name "id-lsx-nameFormDescription", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part249 : List Asn1.Item := [
  .name "numericString", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "NumericString",
  .name "ID", .name "id-lsx-numericString", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part250 : List Asn1.Item := [
  .name "objectClassDescription", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "ObjectClassDescription",
  .name "ID", .name "id-lsx-objectClassDescription", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part251 : List Asn1.Item := [
  .name "oid", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "OID",
  .name "DIRECTORY", .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "ID", .name "id-lsx-oid", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part252 : List Asn1.Item := [
  .name "otherMailbox", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "NULL",
  .name "ID", .name "id-lsx-otherMailbox", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part253 : List Asn1.Item := [
  .name "octetString", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "OCTET", .name "STRING",
  .name "ID", .name "id-lsx-octetString", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part254 : List Asn1.Item := [
  .name "postalAddr", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "PostalAddress",
  .name "ID", .name "id-lsx-postalAddr", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part255 : List Asn1.Item := [
  .name "presentationAddr", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "PresentationAddress",
  .name "ID", .name "id-lsx-presentationAddr", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part256 : List Asn1.Item := [
  .name "printableString", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "PrintableString",
  .name "ID", .name "id-lsx-printableString", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part257 : List Asn1.Item := [
  .name "subtreeSpec", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "SubtreeSpecification",
  .name "DIRECTORY", .name "SYNTAX", .name "SubtreeSpecification",
  .name "ID", .name "id-lsx-subtreeSpec", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part258 : List Asn1.Item := [
  .name "telephoneNr", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "TelephoneNumber",
  .name "ID", .name "id-lsx-telephoneNr", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part259 : List Asn1.Item := [
  .name "telexNr", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "TelexNumber",
  .name "ID", .name "id-lsx-telexNr", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part260 : List Asn1.Item := [
  .name "utcTime", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "UTCTime",
  .name "ID", .name "id-lsx-utcTime", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part261 : List Asn1.Item := [
  .name "ldapSyntaxDescription", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "NULL",
  .name "ID", .name "id-lsx-ldapSyntaxDescription", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part262 : List Asn1.Item := [
  .name "substringAssertion", .name "SYNTAX-NAME", .sign "::=", .sign "{",
  .name "LDAP-DESC", .quoted "words of X.520, A",
  .name "DIRECTORY", .name "SYNTAX", .name "SubstringAssertion",
  .name "ID", .name "id-lsx-substringAssertion", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part263 : List Asn1.Item := [
  .name "languageContext", .name "CONTEXT", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "LanguageContextSyntax",
  .name "ID", .name "id-avc-language", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part264 : List Asn1.Item := [
  .name "LanguageContextSyntax", .sign "::=", .name "PrintableString", .sign "(", .name "SIZE", .sign "(", .number "2", .sign "..", .number "3", .sign ")", .sign ")"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part265 : List Asn1.Item := [
  .name "temporalContext", .name "CONTEXT", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "TimeSpecification",
  .name "ASSERTED", .name "AS", .name "TimeAssertion",
  .name "ID", .name "id-avc-temporal", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part266 : List Asn1.Item := [
  .name "TimeSpecification", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "time", .name "CHOICE", .sign "{",
  .name "absolute", .name "SEQUENCE", .sign "{",
  .name "startTime", .sign "[", .number "0", .sign "]", .name "GeneralizedTime", .name "OPTIONAL", .sign ",",
  .name "endTime", .sign "[", .number "1", .sign "]", .name "GeneralizedTime", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}", .sign ",",
  .name "periodic", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "Period", .sign "}", .sign ",",
  .name "notThisTime", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .name "timeZone", .name "TimeZone", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part267 : List Asn1.Item := [
  .name "Period", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "timesOfDay", .sign "[", .number "0", .sign "]", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "DayTimeBand", .name "OPTIONAL", .sign ",",
  .name "days", .sign "[", .number "1", .sign "]", .name "CHOICE", .sign "{",
  .name "intDay", .name "SET", .name "OF", .name "INTEGER", .sign ",",
  .name "bitDay", .name "BIT", .name "STRING", .sign "{",
  .name "sunday", .sign "(", .number "0", .sign ")", .sign ",",
  .name "monday", .sign "(", .number "1", .sign ")", .sign ",",
  .name "tuesday", .sign "(", .number "2", .sign ")", .sign ",",
  .name "wednesday", .sign "(", .number "3", .sign ")", .sign ",",
  .name "thursday", .sign "(", .number "4", .sign ")", .sign ",",
  .name "friday", .sign "(", .number "5", .sign ")", .sign ",",
  .name "saturday", .sign "(", .number "6", .sign ")", .sign "}", .sign ",",
  .name "dayOf", .name "XDayOf", .sign ",",
  .sign "...", .sign "}", .name "OPTIONAL", .sign ",",
  .name "weeks", .sign "[", .number "2", .sign "]", .name "CHOICE", .sign "{",
  .name "allWeeks", .name "NULL", .sign ",",
  .name "intWeek", .name "SET", .name "OF", .name "INTEGER", .sign ",",
  .name "bitWeek", .name "BIT", .name "STRING", .sign "{",
  .name "week1", .sign "(", .number "0", .sign ")", .sign ",",
  .name "week2", .sign "(", .number "1", .sign ")", .sign ",",
  .name "week3", .sign "(", .number "2", .sign ")", .sign ",",
  .name "week4", .sign "(", .number "3", .sign ")", .sign ",",
  .name "week5", .sign "(", .number "4", .sign ")", .sign "}", .sign ",",
  .sign "...", .sign "}", .name "OPTIONAL", .sign ",",
  .name "months", .sign "[", .number "3", .sign "]", .name "CHOICE", .sign "{",
  .name "allMonths", .name "NULL", .sign ",",
  .name "intMonth", .name "SET", .name "OF", .name "INTEGER", .sign ",",
  .name "bitMonth", .name "BIT", .name "STRING", .sign "{",
  .name "january", .sign "(", .number "0", .sign ")", .sign ",",
  .name "february", .sign "(", .number "1", .sign ")", .sign ",",
  .name "march", .sign "(", .number "2", .sign ")", .sign ",",
  .name "april", .sign "(", .number "3", .sign ")", .sign ",",
  .name "may", .sign "(", .number "4", .sign ")", .sign ",",
  .name "june", .sign "(", .number "5", .sign ")", .sign ",",
  .name "july", .sign "(", .number "6", .sign ")", .sign ",",
  .name "august", .sign "(", .number "7", .sign ")", .sign ",",
  .name "september", .sign "(", .number "8", .sign ")", .sign ",",
  .name "october", .sign "(", .number "9", .sign ")", .sign ",",
  .name "november", .sign "(", .number "10", .sign ")", .sign ","]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part268 : List Asn1.Item := [
  .name "december", .sign "(", .number "11", .sign ")", .sign "}", .sign ",",
  .sign "...", .sign "}", .name "OPTIONAL", .sign ",",
  .name "years", .sign "[", .number "4", .sign "]", .name "SET", .name "OF", .name "INTEGER", .sign "(", .number "1000", .sign "..", .name "MAX", .sign ")", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part269 : List Asn1.Item := [
  .name "XDayOf", .sign "::=", .name "CHOICE", .sign "{",
  .name "first", .sign "[", .number "1", .sign "]", .name "NamedDay", .sign ",",
  .name "second", .sign "[", .number "2", .sign "]", .name "NamedDay", .sign ",",
  .name "third", .sign "[", .number "3", .sign "]", .name "NamedDay", .sign ",",
  .name "fourth", .sign "[", .number "4", .sign "]", .name "NamedDay", .sign ",",
  .name "fifth", .sign "[", .number "5", .sign "]", .name "NamedDay", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part270 : List Asn1.Item := [
  .name "NamedDay", .sign "::=", .name "CHOICE", .sign "{",
  .name "intNamedDays", .name "ENUMERATED", .sign "{",
  .name "sunday", .sign "(", .number "1", .sign ")", .sign ",",
  .name "monday", .sign "(", .number "2", .sign ")", .sign ",",
  .name "tuesday", .sign "(", .number "3", .sign ")", .sign ",",
  .name "wednesday", .sign "(", .number "4", .sign ")", .sign ",",
  .name "thursday", .sign "(", .number "5", .sign ")", .sign ",",
  .name "friday", .sign "(", .number "6", .sign ")", .sign ",",
  .name "saturday", .sign "(", .number "7", .sign ")", .sign "}", .sign ",",
  .name "bitNamedDays", .name "BIT", .name "STRING", .sign "{",
  .name "sunday", .sign "(", .number "0", .sign ")", .sign ",",
  .name "monday", .sign "(", .number "1", .sign ")", .sign ",",
  .name "tuesday", .sign "(", .number "2", .sign ")", .sign ",",
  .name "wednesday", .sign "(", .number "3", .sign ")", .sign ",",
  .name "thursday", .sign "(", .number "4", .sign ")", .sign ",",
  .name "friday", .sign "(", .number "5", .sign ")", .sign ",",
  .name "saturday", .sign "(", .number "6", .sign ")", .sign "}", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part271 : List Asn1.Item := [
  .name "DayTimeBand", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "startDayTime", .sign "[", .number "0", .sign "]", .name "DayTime", .name "DEFAULT", .sign "{", .name "hour", .number "0", .sign "}", .sign ",",
  .name "endDayTime", .sign "[", .number "1", .sign "]", .name "DayTime", .name "DEFAULT", .sign "{", .name "hour", .number "23", .sign ",", .name "minute", .number "59", .sign ",", .name "second", .number "59", .sign "}", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part272 : List Asn1.Item := [
  .name "DayTime", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "hour", .sign "[", .number "0", .sign "]", .name "INTEGER", .sign "(", .number "0", .sign "..", .number "23", .sign ")", .sign ",",
  .name "minute", .sign "[", .number "1", .sign "]", .name "INTEGER", .sign "(", .number "0", .sign "..", .number "59", .sign ")", .name "DEFAULT", .number "0", .sign ",",
  .name "second", .sign "[", .number "2", .sign "]", .name "INTEGER", .sign "(", .number "0", .sign "..", .number "59", .sign ")", .name "DEFAULT", .number "0", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part273 : List Asn1.Item := [
  .name "TimeZone", .sign "::=", .name "INTEGER", .sign "(", .sign "-", .number "12", .sign "..", .number "12", .sign ")"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part274 : List Asn1.Item := [
  .name "TimeAssertion", .sign "::=", .name "CHOICE", .sign "{",
  .name "now", .name "NULL", .sign ",",
  .name "at", .name "GeneralizedTime", .sign ",",
  .name "between", .name "SEQUENCE", .sign "{",
  .name "startTime", .sign "[", .number "0", .sign "]", .name "GeneralizedTime", .sign ",",
  .name "endTime", .sign "[", .number "1", .sign "]", .name "GeneralizedTime", .name "OPTIONAL", .sign ",",
  .name "entirely", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .sign "...", .sign "}", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part275 : List Asn1.Item := [
  .name "localeContext", .name "CONTEXT", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "LocaleContextSyntax",
  .name "ID", .name "id-avc-locale", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part276 : List Asn1.Item := [
  .name "LocaleContextSyntax", .sign "::=", .name "CHOICE", .sign "{",
  .name "localeID1", .name "OBJECT", .name "IDENTIFIER", .sign ",",
  .name "localeID2", .name "UnboundedDirectoryString", .sign ",",
  .sign "...", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part277 : List Asn1.Item := [
  .name "ldapAttributeOptionContext", .name "CONTEXT", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "AttributeOptionList",
  .name "ASSERTED", .name "AS", .name "AttributeOptionList",
  .name "ABSENT-MATCH", .name "FALSE",
  .name "ID", .name "id-avc-ldapAttributeOption", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part278 : List Asn1.Item := [
  .name "AttributeOptionList", .sign "::=", .name "SEQUENCE", .name "OF", .name "UTF8String"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part279 : List Asn1.Item := [
  .name "id-at-knowledgeInformation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "2", .sign "}",
  .name "id-at-commonName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "3", .sign "}",
  .name "id-at-surname", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "4", .sign "}",
  .name "id-at-serialNumber", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "5", .sign "}",
  .name "id-at-countryName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "6", .sign "}",
  .name "id-at-localityName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "7", .sign "}",
  .name "id-at-collectiveLocalityName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "7", .number "1", .sign "}",
  .name "id-at-stateOrProvinceName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "8", .sign "}",
  .name "id-at-collectiveStateOrProvinceName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "8", .number "1", .sign "}",
  .name "id-at-streetAddress", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "9", .sign "}",
  .name "id-at-collectiveStreetAddress", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "9", .number "1", .sign "}",
  .name "id-at-organizationName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "10", .sign "}",
  .name "id-at-collectiveOrganizationName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "10", .number "1", .sign "}",
  .name "id-at-organizationalUnitName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "11", .sign "}",
  .name "id-at-collectiveOrganizationalUnitName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "11", .number "1", .sign "}",
  .name "id-at-title", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "12", .sign "}",
  .name "id-at-description", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "13", .sign "}",
  .name "id-at-searchGuide", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "14", .sign "}",
  .name "id-at-businessCategory", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "15", .sign "}",
  .name "id-at-postalAddress", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "16", .sign "}",
  .name "id-at-collectivePostalAddress", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "16", .number "1", .sign "}",
  .name "id-at-postalCode", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "17", .sign "}",
  .name "id-at-collectivePostalCode", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "17", .number "1", .sign "}",
  .name "id-at-postOfficeBox", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "18", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part280 : List Asn1.Item := [
  .name "id-at-collectivePostOfficeBox", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "18", .number "1", .sign "}",
  .name "id-at-physicalDeliveryOfficeName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "19", .sign "}",
  .name "id-at-collectivePhysicalDeliveryOfficeName",
  .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "19", .number "1", .sign "}",
  .name "id-at-telephoneNumber", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "20", .sign "}",
  .name "id-at-collectiveTelephoneNumber", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "20", .number "1", .sign "}",
  .name "id-at-telexNumber", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "21", .sign "}",
  .name "id-at-collectiveTelexNumber", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "21", .number "1", .sign "}",
  .name "id-at-facsimileTelephoneNumber", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "23", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part281 : List Asn1.Item := [
  .name "id-at-collectiveFacsimileTelephoneNumber", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "23", .number "1", .sign "}",
  .name "id-at-x121Address", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "24", .sign "}",
  .name "id-at-internationalISDNNumber", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "25", .sign "}",
  .name "id-at-collectiveInternationalISDNNumber", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "25", .number "1", .sign "}",
  .name "id-at-registeredAddress", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "26", .sign "}",
  .name "id-at-destinationIndicator", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "27", .sign "}",
  .name "id-at-preferredDeliveryMethod", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "28", .sign "}",
  .name "id-at-presentationAddress", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "29", .sign "}",
  .name "id-at-supportedApplicationContext", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "30", .sign "}",
  .name "id-at-member", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "31", .sign "}",
  .name "id-at-owner", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "32", .sign "}",
  .name "id-at-roleOccupant", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "33", .sign "}",
  .name "id-at-seeAlso", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "34", .sign "}",
  .name "id-at-name", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "41", .sign "}",
  .name "id-at-givenName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "42", .sign "}",
  .name "id-at-initials", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "43", .sign "}",
  .name "id-at-generationQualifier", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "44", .sign "}",
  .name "id-at-uniqueIdentifier", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "45", .sign "}",
  .name "id-at-dnQualifier", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "46", .sign "}",
  .name "id-at-enhancedSearchGuide", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "47", .sign "}",
  .name "id-at-protocolInformation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "48", .sign "}",
  .name "id-at-distinguishedName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "49", .sign "}",
  .name "id-at-uniqueMember", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "50", .sign "}",
  .name "id-at-houseIdentifier", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "51", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part282 : List Asn1.Item := [
  .name "id-at-dmdName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "54", .sign "}",
  .name "id-at-pseudonym", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "65", .sign "}",
  .name "id-at-communicationsService", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "66", .sign "}",
  .name "id-at-communicationsNetwork", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "67", .sign "}",
  .name "id-at-uuidpair", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "77", .sign "}",
  .name "id-at-tagOid", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "78", .sign "}",
  .name "id-at-uiiFormat", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "79", .sign "}",
  .name "id-at-uiiInUrn", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "80", .sign "}",
  .name "id-at-contentUrl", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "81", .sign "}",
  .name "id-at-uri", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "83", .sign "}",
  .name "id-at-urn", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "86", .sign "}",
  .name "id-at-url", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "87", .sign "}",
  .name "id-at-utmCoordinates", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "88", .sign "}",
  .name "id-at-urnC", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "89", .sign "}",
  .name "id-at-uii", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "90", .sign "}",
  .name "id-at-epc", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "91", .sign "}",
  .name "id-at-tagAfi", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "92", .sign "}",
  .name "id-at-epcFormat", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "93", .sign "}",
  .name "id-at-epcInUrn", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "94", .sign "}",
  .name "id-at-ldapUrl", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "95", .sign "}",
  .name "id-at-tagLocation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "96", .sign "}",
  .name "id-at-organizationIdentifier", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "97", .sign "}",
  .name "id-at-countryCode3c", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "98", .sign "}",
  .name "id-at-countryCode3n", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "99", .sign "}",
  .name "id-at-dnsName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "100", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part283 : List Asn1.Item := [
  .name "id-at-intEmail", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "104", .sign "}",
  .name "id-at-jid", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "105", .sign "}",
  .name "id-at-objectIdentifier", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "106", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part284 : List Asn1.Item := [
  .name "id-asx-utmCoords", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-asx", .number "4", .sign "}",
  .name "id-asx-uiiForm", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-asx", .number "5", .sign "}",
  .name "id-asx-epcForm", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-asx", .number "6", .sign "}",
  .name "id-asx-countryString3c", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-asx", .number "7", .sign "}",
  .name "id-asx-countryString3n", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-asx", .number "8", .sign "}",
  .name "id-asx-dnsString", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-asx", .number "9", .sign "}",
  .name "id-asx-intEmailString", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-asx", .number "11", .sign "}",
  .name "id-asx-jidString", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-asx", .number "12", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part285 : List Asn1.Item := [
  .name "id-lsx-attributeTypeDescription", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "3", .sign "}",
  .name "id-lsx-bitString", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "6", .sign "}",
  .name "id-lsx-boolean", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "7", .sign "}",
  .name "id-lsx-countryString", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "11", .sign "}",
  .name "id-lsx-dn", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "12", .sign "}",
  .name "id-lsx-deliveryMethod", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "14", .sign "}",
  .name "id-lsx-directoryString", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "15", .sign "}",
  .name "id-lsx-dITContentRuleDescription", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "16", .sign "}",
  .name "id-lsx-dITStructureRuleDescription", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "17", .sign "}",
  .name "id-lsx-enhancedGuide", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "21", .sign "}",
  .name "id-lsx-facsimileTelephoneNr", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "22", .sign "}",
  .name "id-lsx-fax", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "23", .sign "}",
  .name "id-lsx-generalizedTime", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "24", .sign "}",
  .name "id-lsx-guide", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "25", .sign "}",
  .name "id-lsx-ia5String", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "26", .sign "}",
  .name "id-lsx-integer", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "27", .sign "}",
  .name "id-lsx-jpeg", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "28", .sign "}",
  .name "id-lsx-matchingRuleDescription", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "30", .sign "}",
  .name "id-lsx-matchingRuleUseDescription", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "31", .sign "}",
  .name "id-lsx-nameAndOptionalUID", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "34", .sign "}",
  .name "id-lsx-nameFormDescription", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "35", .sign "}",
  .name "id-lsx-numericString", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "36", .sign "}",
  .name "id-lsx-objectClassDescription", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "37", .sign "}",
  .name "id-lsx-oid", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "38", .sign "}",
  .name "id-lsx-otherMailbox", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "39", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part286 : List Asn1.Item := [
  .name "id-lsx-octetString", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "40", .sign "}",
  .name "id-lsx-postalAddr", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "41", .sign "}",
  .name "id-lsx-presentationAddr", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "43", .sign "}",
  .name "id-lsx-printableString", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "44", .sign "}",
  .name "id-lsx-subtreeSpec", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "45", .sign "}",
  .name "id-lsx-telephoneNr", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "50", .sign "}",
  .name "id-lsx-telexNr", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "52", .sign "}",
  .name "id-lsx-utcTime", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "53", .sign "}",
  .name "id-lsx-ldapSyntaxDescription", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "54", .sign "}",
  .name "id-lsx-substringAssertion", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lsx", .number "58", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part287 : List Asn1.Item := [
  .name "id-oidC1", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id", .number "0", .sign "}",
  .name "id-oidC2", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id", .number "1", .sign "}",
  .name "id-oidC", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id", .number "2", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part288 : List Asn1.Item := [
  .name "id-cat-sequenceMatchType", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-cat", .number "1", .sign "}",
  .name "id-cat-wordMatchType", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-cat", .number "2", .sign "}",
  .name "id-cat-characterMatchTypes", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-cat", .number "3", .sign "}",
  .name "id-cat-selectedContexts", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-cat", .number "4", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part289 : List Asn1.Item := [
  .name "id-not-dSAProblem", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "0", .sign "}",
  .name "id-not-searchServiceProblem", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "1", .sign "}",
  .name "id-not-serviceType", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "2", .sign "}",
  .name "id-not-attributeTypeList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "3", .sign "}",
  .name "id-not-matchingRuleList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "4", .sign "}",
  .name "id-not-filterItem", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "5", .sign "}",
  .name "id-not-attributeCombinations", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "6", .sign "}",
  .name "id-not-contextTypeList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "7", .sign "}",
  .name "id-not-contextList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "8", .sign "}",
  .name "id-not-contextCombinations", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "9", .sign "}",
  .name "id-not-hierarchySelectList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "10", .sign "}",
  .name "id-not-searchControlOptionsList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "11", .sign "}",
  .name "id-not-serviceControlOptionsList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "12", .sign "}",
  .name "id-not-multipleMatchingLocalities", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "13", .sign "}",
  .name "id-not-proposedRelaxation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "14", .sign "}",
  .name "id-not-appliedRelaxation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "15", .sign "}",
  .name "id-not-pwdResponse", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "16", .sign "}",
  .name "id-not-ldapDiagnosticMsg", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-not", .number "17", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part290 : List Asn1.Item := [
  .name "id-pr-targetDsaUnavailable", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "1", .sign "}",
  .name "id-pr-dataSourceUnavailable", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "2", .sign "}",
  .name "id-pr-unidentifiedOperation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "3", .sign "}",
  .name "id-pr-unavailableOperation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "4", .sign "}",
  .name "id-pr-searchAttributeViolation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "5", .sign "}",
  .name "id-pr-searchAttributeCombinationViolation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "6", .sign "}",
  .name "id-pr-searchValueNotAllowed", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "7", .sign "}",
  .name "id-pr-missingSearchAttribute", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "8", .sign "}",
  .name "id-pr-searchValueViolation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "9", .sign "}",
  .name "id-pr-attributeNegationViolation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "10", .sign "}",
  .name "id-pr-searchValueRequired", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "11", .sign "}",
  .name "id-pr-invalidSearchValue", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "12", .sign "}",
  .name "id-pr-searchContextViolation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "13", .sign "}",
  .name "id-pr-searchContextCombinationViolation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "14", .sign "}",
  .name "id-pr-missingSearchContext", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "15", .sign "}",
  .name "id-pr-searchContextValueViolation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "16", .sign "}",
  .name "id-pr-searchContextValueRequired", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "17", .sign "}",
  .name "id-pr-invalidContextSearchValue", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "18", .sign "}",
  .name "id-pr-unsupportedMatchingRule", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "19", .sign "}",
  .name "id-pr-attributeMatchingViolation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "20", .sign "}",
  .name "id-pr-unsupportedMatchingUse", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "21", .sign "}",
  .name "id-pr-matchingUseViolation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "22", .sign "}",
  .name "id-pr-hierarchySelectForbidden", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "23", .sign "}",
  .name "id-pr-invalidHierarchySelect", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "24", .sign "}",
  .name "id-pr-unavailableHierarchySelect", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "25", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part291 : List Asn1.Item := [
  .name "id-pr-invalidSearchControlOptions", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "26", .sign "}",
  .name "id-pr-invalidServiceControlOptions", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "27", .sign "}",
  .name "id-pr-searchSubsetViolation", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "28", .sign "}",
  .name "id-pr-unmatchedKeyAttributes", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "29", .sign "}",
  .name "id-pr-ambiguousKeyAttributes", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "30", .sign "}",
  .name "id-pr-unavailableRelaxationLevel", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "31", .sign "}",
  .name "id-pr-emptyHierarchySelection", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "32", .sign "}",
  .name "id-pr-administratorImposedLimit", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "33", .sign "}",
  .name "id-pr-permanentRestriction", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "34", .sign "}",
  .name "id-pr-temporaryRestriction", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "35", .sign "}",
  .name "id-pr-relaxationNotSupported", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-pr", .number "36", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part292 : List Asn1.Item := [
  .name "id-coat-uid", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-coat", .number "1", .sign "}",
  .name "id-coat-dc", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-coat", .number "25", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part293 : List Asn1.Item := [
  .name "id-mr-caseIgnoreMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "2", .sign "}",
  .name "id-mr-caseIgnoreOrderingMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "3", .sign "}",
  .name "id-mr-caseIgnoreSubstringsMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "4", .sign "}",
  .name "id-mr-caseExactMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "5", .sign "}",
  .name "id-mr-caseExactOrderingMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "6", .sign "}",
  .name "id-mr-caseExactSubstringsMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "7", .sign "}",
  .name "id-mr-numericStringMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "8", .sign "}",
  .name "id-mr-numericStringOrderingMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "9", .sign "}",
  .name "id-mr-numericStringSubstringsMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "10", .sign "}",
  .name "id-mr-caseIgnoreListMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "11", .sign "}",
  .name "id-mr-caseIgnoreListSubstringsMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "12", .sign "}",
  .name "id-mr-booleanMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "13", .sign "}",
  .name "id-mr-integerMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "14", .sign "}",
  .name "id-mr-integerOrderingMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "15", .sign "}",
  .name "id-mr-bitStringMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "16", .sign "}",
  .name "id-mr-octetStringMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "17", .sign "}",
  .name "id-mr-octetStringOrderingMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "18", .sign "}",
  .name "id-mr-octetStringSubstringsMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "19", .sign "}",
  .name "id-mr-telephoneNumberMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "20", .sign "}",
  .name "id-mr-telephoneNumberSubstringsMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "21", .sign "}",
  .name "id-mr-presentationAddressMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "22", .sign "}",
  .name "id-mr-uniqueMemberMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "23", .sign "}",
  .name "id-mr-protocolInformationMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "24", .sign "}",
  .name "id-mr-uTCTimeMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "25", .sign "}",
  .name "id-mr-uTCTimeOrderingMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "26", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part294 : List Asn1.Item := [
  .name "id-mr-generalizedTimeMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "27", .sign "}",
  .name "id-mr-generalizedTimeOrderingMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "28", .sign "}",
  .name "id-mr-integerFirstComponentMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "29", .sign "}",
  .name "id-mr-objectIdentifierFirstComponentMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "30", .sign "}",
  .name "id-mr-directoryStringFirstComponentMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "31", .sign "}",
  .name "id-mr-wordMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "32", .sign "}",
  .name "id-mr-keywordMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "33", .sign "}",
  .name "id-mr-storedPrefixMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "41", .sign "}",
  .name "id-mr-systemProposedMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "47", .sign "}",
  .name "id-mr-generalWordMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "48", .sign "}",
  .name "id-mr-approximateStringMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "49", .sign "}",
  .name "id-mr-ignoreIfAbsentMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "50", .sign "}",
  .name "id-mr-nullMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "51", .sign "}",
  .name "id-mr-zonalMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "52", .sign "}",
  .name "id-mr-facsimileNumberMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "63", .sign "}",
  .name "id-mr-facsimileNumberSubstringsMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "64", .sign "}",
  .name "id-mr-uuidpairmatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "68", .sign "}",
  .name "id-mr-uriMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "70", .sign "}",
  .name "id-mr-dnsNameMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "74", .sign "}",
  .name "id-mr-intEmailMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "75", .sign "}",
  .name "id-mr-jidMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "76", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part295 : List Asn1.Item := [
  .name "id-lmr-caseExactIA5Match", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lmr", .number "1", .sign "}",
  .name "id-lmr-caseIgnoreIA5Match", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lmr", .number "2", .sign "}",
  .name "id-lmr-caseIgnoreIA5SubstringsMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-lmr", .number "3", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part296 : List Asn1.Item := [
  .name "id-avc-language", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-avc", .number "0", .sign "}",
  .name "id-avc-temporal", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-avc", .number "1", .sign "}",
  .name "id-avc-locale", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-avc", .number "2", .sign "}",
  .name "id-avc-ldapAttributeOption", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-avc", .number "5", .sign "}"]

/-- (X.520, annex A) -/
def SelectedAttributeTypes.part297 : List Asn1.Item := [
  .name "END"]

/-- All of it. -/
def SelectedAttributeTypes : String := Asn1.textOf ([SelectedAttributeTypes.part1, SelectedAttributeTypes.part2, SelectedAttributeTypes.part3, SelectedAttributeTypes.part4, SelectedAttributeTypes.part5, SelectedAttributeTypes.part6, SelectedAttributeTypes.part7, SelectedAttributeTypes.part8, SelectedAttributeTypes.part9, SelectedAttributeTypes.part10, SelectedAttributeTypes.part11, SelectedAttributeTypes.part12, SelectedAttributeTypes.part13, SelectedAttributeTypes.part14, SelectedAttributeTypes.part15, SelectedAttributeTypes.part16, SelectedAttributeTypes.part17, SelectedAttributeTypes.part18, SelectedAttributeTypes.part19, SelectedAttributeTypes.part20, SelectedAttributeTypes.part21, SelectedAttributeTypes.part22, SelectedAttributeTypes.part23, SelectedAttributeTypes.part24, SelectedAttributeTypes.part25, SelectedAttributeTypes.part26, SelectedAttributeTypes.part27, SelectedAttributeTypes.part28, SelectedAttributeTypes.part29, SelectedAttributeTypes.part30, SelectedAttributeTypes.part31, SelectedAttributeTypes.part32, SelectedAttributeTypes.part33, SelectedAttributeTypes.part34, SelectedAttributeTypes.part35, SelectedAttributeTypes.part36, SelectedAttributeTypes.part37, SelectedAttributeTypes.part38, SelectedAttributeTypes.part39, SelectedAttributeTypes.part40, SelectedAttributeTypes.part41, SelectedAttributeTypes.part42, SelectedAttributeTypes.part43, SelectedAttributeTypes.part44, SelectedAttributeTypes.part45, SelectedAttributeTypes.part46, SelectedAttributeTypes.part47, SelectedAttributeTypes.part48, SelectedAttributeTypes.part49, SelectedAttributeTypes.part50] ++
  [SelectedAttributeTypes.part51, SelectedAttributeTypes.part52, SelectedAttributeTypes.part53, SelectedAttributeTypes.part54, SelectedAttributeTypes.part55, SelectedAttributeTypes.part56, SelectedAttributeTypes.part57, SelectedAttributeTypes.part58, SelectedAttributeTypes.part59, SelectedAttributeTypes.part60, SelectedAttributeTypes.part61, SelectedAttributeTypes.part62, SelectedAttributeTypes.part63, SelectedAttributeTypes.part64, SelectedAttributeTypes.part65, SelectedAttributeTypes.part66, SelectedAttributeTypes.part67, SelectedAttributeTypes.part68, SelectedAttributeTypes.part69, SelectedAttributeTypes.part70, SelectedAttributeTypes.part71, SelectedAttributeTypes.part72, SelectedAttributeTypes.part73, SelectedAttributeTypes.part74, SelectedAttributeTypes.part75, SelectedAttributeTypes.part76, SelectedAttributeTypes.part77, SelectedAttributeTypes.part78, SelectedAttributeTypes.part79, SelectedAttributeTypes.part80, SelectedAttributeTypes.part81, SelectedAttributeTypes.part82, SelectedAttributeTypes.part83, SelectedAttributeTypes.part84, SelectedAttributeTypes.part85, SelectedAttributeTypes.part86, SelectedAttributeTypes.part87, SelectedAttributeTypes.part88, SelectedAttributeTypes.part89, SelectedAttributeTypes.part90, SelectedAttributeTypes.part91, SelectedAttributeTypes.part92, SelectedAttributeTypes.part93, SelectedAttributeTypes.part94, SelectedAttributeTypes.part95, SelectedAttributeTypes.part96, SelectedAttributeTypes.part97, SelectedAttributeTypes.part98, SelectedAttributeTypes.part99, SelectedAttributeTypes.part100] ++
  [SelectedAttributeTypes.part101, SelectedAttributeTypes.part102, SelectedAttributeTypes.part103, SelectedAttributeTypes.part104, SelectedAttributeTypes.part105, SelectedAttributeTypes.part106, SelectedAttributeTypes.part107, SelectedAttributeTypes.part108, SelectedAttributeTypes.part109, SelectedAttributeTypes.part110, SelectedAttributeTypes.part111, SelectedAttributeTypes.part112, SelectedAttributeTypes.part113, SelectedAttributeTypes.part114, SelectedAttributeTypes.part115, SelectedAttributeTypes.part116, SelectedAttributeTypes.part117, SelectedAttributeTypes.part118, SelectedAttributeTypes.part119, SelectedAttributeTypes.part120, SelectedAttributeTypes.part121, SelectedAttributeTypes.part122, SelectedAttributeTypes.part123, SelectedAttributeTypes.part124, SelectedAttributeTypes.part125, SelectedAttributeTypes.part126, SelectedAttributeTypes.part127, SelectedAttributeTypes.part128, SelectedAttributeTypes.part129, SelectedAttributeTypes.part130, SelectedAttributeTypes.part131, SelectedAttributeTypes.part132, SelectedAttributeTypes.part133, SelectedAttributeTypes.part134, SelectedAttributeTypes.part135, SelectedAttributeTypes.part136, SelectedAttributeTypes.part137, SelectedAttributeTypes.part138, SelectedAttributeTypes.part139, SelectedAttributeTypes.part140, SelectedAttributeTypes.part141, SelectedAttributeTypes.part142, SelectedAttributeTypes.part143, SelectedAttributeTypes.part144, SelectedAttributeTypes.part145, SelectedAttributeTypes.part146, SelectedAttributeTypes.part147, SelectedAttributeTypes.part148, SelectedAttributeTypes.part149, SelectedAttributeTypes.part150] ++
  [SelectedAttributeTypes.part151, SelectedAttributeTypes.part152, SelectedAttributeTypes.part153, SelectedAttributeTypes.part154, SelectedAttributeTypes.part155, SelectedAttributeTypes.part156, SelectedAttributeTypes.part157, SelectedAttributeTypes.part158, SelectedAttributeTypes.part159, SelectedAttributeTypes.part160, SelectedAttributeTypes.part161, SelectedAttributeTypes.part162, SelectedAttributeTypes.part163, SelectedAttributeTypes.part164, SelectedAttributeTypes.part165, SelectedAttributeTypes.part166, SelectedAttributeTypes.part167, SelectedAttributeTypes.part168, SelectedAttributeTypes.part169, SelectedAttributeTypes.part170, SelectedAttributeTypes.part171, SelectedAttributeTypes.part172, SelectedAttributeTypes.part173, SelectedAttributeTypes.part174, SelectedAttributeTypes.part175, SelectedAttributeTypes.part176, SelectedAttributeTypes.part177, SelectedAttributeTypes.part178, SelectedAttributeTypes.part179, SelectedAttributeTypes.part180, SelectedAttributeTypes.part181, SelectedAttributeTypes.part182, SelectedAttributeTypes.part183, SelectedAttributeTypes.part184, SelectedAttributeTypes.part185, SelectedAttributeTypes.part186, SelectedAttributeTypes.part187, SelectedAttributeTypes.part188, SelectedAttributeTypes.part189, SelectedAttributeTypes.part190, SelectedAttributeTypes.part191, SelectedAttributeTypes.part192, SelectedAttributeTypes.part193, SelectedAttributeTypes.part194, SelectedAttributeTypes.part195, SelectedAttributeTypes.part196, SelectedAttributeTypes.part197, SelectedAttributeTypes.part198, SelectedAttributeTypes.part199, SelectedAttributeTypes.part200] ++
  [SelectedAttributeTypes.part201, SelectedAttributeTypes.part202, SelectedAttributeTypes.part203, SelectedAttributeTypes.part204, SelectedAttributeTypes.part205, SelectedAttributeTypes.part206, SelectedAttributeTypes.part207, SelectedAttributeTypes.part208, SelectedAttributeTypes.part209, SelectedAttributeTypes.part210, SelectedAttributeTypes.part211, SelectedAttributeTypes.part212, SelectedAttributeTypes.part213, SelectedAttributeTypes.part214, SelectedAttributeTypes.part215, SelectedAttributeTypes.part216, SelectedAttributeTypes.part217, SelectedAttributeTypes.part218, SelectedAttributeTypes.part219, SelectedAttributeTypes.part220, SelectedAttributeTypes.part221, SelectedAttributeTypes.part222, SelectedAttributeTypes.part223, SelectedAttributeTypes.part224, SelectedAttributeTypes.part225, SelectedAttributeTypes.part226, SelectedAttributeTypes.part227, SelectedAttributeTypes.part228, SelectedAttributeTypes.part229, SelectedAttributeTypes.part230, SelectedAttributeTypes.part231, SelectedAttributeTypes.part232, SelectedAttributeTypes.part233, SelectedAttributeTypes.part234, SelectedAttributeTypes.part235, SelectedAttributeTypes.part236, SelectedAttributeTypes.part237, SelectedAttributeTypes.part238, SelectedAttributeTypes.part239, SelectedAttributeTypes.part240, SelectedAttributeTypes.part241, SelectedAttributeTypes.part242, SelectedAttributeTypes.part243, SelectedAttributeTypes.part244, SelectedAttributeTypes.part245, SelectedAttributeTypes.part246, SelectedAttributeTypes.part247, SelectedAttributeTypes.part248, SelectedAttributeTypes.part249, SelectedAttributeTypes.part250] ++
  [SelectedAttributeTypes.part251, SelectedAttributeTypes.part252, SelectedAttributeTypes.part253, SelectedAttributeTypes.part254, SelectedAttributeTypes.part255, SelectedAttributeTypes.part256, SelectedAttributeTypes.part257, SelectedAttributeTypes.part258, SelectedAttributeTypes.part259, SelectedAttributeTypes.part260, SelectedAttributeTypes.part261, SelectedAttributeTypes.part262, SelectedAttributeTypes.part263, SelectedAttributeTypes.part264, SelectedAttributeTypes.part265, SelectedAttributeTypes.part266, SelectedAttributeTypes.part267, SelectedAttributeTypes.part268, SelectedAttributeTypes.part269, SelectedAttributeTypes.part270, SelectedAttributeTypes.part271, SelectedAttributeTypes.part272, SelectedAttributeTypes.part273, SelectedAttributeTypes.part274, SelectedAttributeTypes.part275, SelectedAttributeTypes.part276, SelectedAttributeTypes.part277, SelectedAttributeTypes.part278, SelectedAttributeTypes.part279, SelectedAttributeTypes.part280, SelectedAttributeTypes.part281, SelectedAttributeTypes.part282, SelectedAttributeTypes.part283, SelectedAttributeTypes.part284, SelectedAttributeTypes.part285, SelectedAttributeTypes.part286, SelectedAttributeTypes.part287, SelectedAttributeTypes.part288, SelectedAttributeTypes.part289, SelectedAttributeTypes.part290, SelectedAttributeTypes.part291, SelectedAttributeTypes.part292, SelectedAttributeTypes.part293, SelectedAttributeTypes.part294, SelectedAttributeTypes.part295, SelectedAttributeTypes.part296, SelectedAttributeTypes.part297]).flatten

/-- (X.520, annex C) -/
def UpperBounds.part1 : List Asn1.Item := [
  .name "UpperBounds", .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "upperBounds", .sign "(", .number "10", .sign ")", .number "7", .sign "}",
  .name "DEFINITIONS", .sign "::=",
  .name "BEGIN"]

/-- (X.520, annex C) -/
def UpperBounds.part2 : List Asn1.Item := [
  .name "ub-answerback", .name "INTEGER", .sign "::=", .number "8",
  .name "ub-business-category", .name "INTEGER", .sign "::=", .number "128",
  .name "ub-common-name", .name "INTEGER", .sign "::=", .number "64",
  .name "ub-content", .name "INTEGER", .sign "::=", .number "32768",
  .name "ub-country-code", .name "INTEGER", .sign "::=", .number "4",
  .name "ub-description", .name "INTEGER", .sign "::=", .number "1024",
  .name "ub-destination-indicator", .name "INTEGER", .sign "::=", .number "128",
  .name "ub-directory-string-first-component-match", .name "INTEGER", .sign "::=", .number "32768",
  .name "ub-domainLocalID", .name "INTEGER", .sign "::=", .number "64",
  .name "ub-international-isdn-number", .name "INTEGER", .sign "::=", .number "16",
  .name "ub-knowledge-information", .name "INTEGER", .sign "::=", .number "32768",
  .name "ub-labeledURI", .name "INTEGER", .sign "::=", .number "32768",
  .name "ub-localeContextSyntax", .name "INTEGER", .sign "::=", .number "128",
  .name "ub-locality-name", .name "INTEGER", .sign "::=", .number "128",
  .name "ub-match", .name "INTEGER", .sign "::=", .number "128",
  .name "ub-name", .name "INTEGER", .sign "::=", .number "128",
  .name "ub-organization-name", .name "INTEGER", .sign "::=", .number "64",
  .name "ub-organizational-unit-name", .name "INTEGER", .sign "::=", .number "64",
  .name "ub-physical-office-name", .name "INTEGER", .sign "::=", .number "128",
  .name "ub-post-office-box", .name "INTEGER", .sign "::=", .number "40",
  .name "ub-postal-code", .name "INTEGER", .sign "::=", .number "40",
  .name "ub-postal-line", .name "INTEGER", .sign "::=", .number "6",
  .name "ub-postal-string", .name "INTEGER", .sign "::=", .number "30",
  .name "ub-privacy-mark-length", .name "INTEGER", .sign "::=", .number "128",
  .name "ub-pseudonym", .name "INTEGER", .sign "::=", .number "128",
  .name "ub-saslMechanism", .name "INTEGER", .sign "::=", .number "64",
  .name "ub-schema", .name "INTEGER", .sign "::=", .number "1024",
  .name "ub-search", .name "INTEGER", .sign "::=", .number "32768",
  .name "ub-serial-number", .name "INTEGER", .sign "::=", .number "64",
  .name "ub-state-name", .name "INTEGER", .sign "::=", .number "128",
  .name "ub-street-address", .name "INTEGER", .sign "::=", .number "128",
  .name "ub-surname", .name "INTEGER", .sign "::=", .number "64",
  .name "ub-tag", .name "INTEGER", .sign "::=", .number "64",
  .name "ub-telephone-number", .name "INTEGER", .sign "::=", .number "32",
  .name "ub-teletex-terminal-id", .name "INTEGER", .sign "::=", .number "1024",
  .name "ub-telex-number", .name "INTEGER", .sign "::=", .number "14",
  .name "ub-title", .name "INTEGER", .sign "::=", .number "64",
  .name "ub-user-password", .name "INTEGER", .sign "::=", .number "128",
  .name "ub-x121-address", .name "INTEGER", .sign "::=", .number "15"]

/-- (X.520, annex C) -/
def UpperBounds.part3 : List Asn1.Item := [
  .name "END"]

/-- All of it. -/
def UpperBounds : String := Asn1.textOf ([UpperBounds.part1, UpperBounds.part2, UpperBounds.part3]).flatten

end Crypto.Modules.X520
