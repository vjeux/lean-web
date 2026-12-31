import Crypto.Asn1.Lexical

/-!
# What X.501 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.X501

/-- (X.501, 9.2) -/
def section_9_2.part1 : List Asn1.Item := [
  .name "Name", .sign "::=", .name "CHOICE", .sign "{", .name "rdnSequence", .name "RDNSequence", .sign "}"]

/-- (X.501, 9.2) -/
def section_9_2.part2 : List Asn1.Item := [
  .name "RDNSequence", .sign "::=", .name "SEQUENCE", .name "OF", .name "RelativeDistinguishedName"]

/-- (X.501, 9.2) -/
def section_9_2.part3 : List Asn1.Item := [
  .name "DistinguishedName", .sign "::=", .name "RDNSequence"]

/-- All of it. -/
def section_9_2 : String := Asn1.textOf ([section_9_2.part1, section_9_2.part2, section_9_2.part3]).flatten

/-- (X.501, 9.3) -/
def section_9_3.part1 : List Asn1.Item := [
  .name "RelativeDistinguishedName", .sign "::=", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "AttributeTypeAndValue"]

/-- (X.501, 9.3) -/
def section_9_3.part2 : List Asn1.Item := [
  .name "AttributeTypeAndValue", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "type", .name "ATTRIBUTE", .sign ".", .field "id", .sign "(", .sign "{", .name "SupportedAttributes", .sign "}", .sign ")", .sign ",",
  .name "value", .name "ATTRIBUTE", .sign ".", .field "Type", .sign "(", .sign "{", .name "SupportedAttributes", .sign "}", .sign "{", .sign "@", .name "type", .sign "}", .sign ")", .sign ",",
  .sign "...", .sign "}"]

/-- All of it. -/
def section_9_3 : String := Asn1.textOf ([section_9_3.part1, section_9_3.part2]).flatten

/-- (X.501, 13.3.3) -/
def section_13_3_3.part1 : List Asn1.Item := [
  .name "OBJECT-CLASS", .sign "::=", .name "CLASS", .sign "{",
  .field "Superclasses", .name "OBJECT-CLASS", .name "OPTIONAL", .sign ",",
  .field "kind", .name "ObjectClassKind", .name "DEFAULT", .name "structural", .sign ",",
  .field "MandatoryAttributes", .name "ATTRIBUTE", .name "OPTIONAL", .sign ",",
  .field "OptionalAttributes", .name "ATTRIBUTE", .name "OPTIONAL", .sign ",",
  .field "ldapName", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "UTF8String", .name "OPTIONAL", .sign ",",
  .field "ldapDesc", .name "UTF8String", .name "OPTIONAL", .sign ",",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .sign "[", .name "SUBCLASS", .name "OF", .field "Superclasses", .sign "]",
  .sign "[", .name "KIND", .field "kind", .sign "]",
  .sign "[", .name "MUST", .name "CONTAIN", .field "MandatoryAttributes", .sign "]",
  .sign "[", .name "MAY", .name "CONTAIN", .field "OptionalAttributes", .sign "]",
  .sign "[", .name "LDAP-NAME", .field "ldapName", .sign "]",
  .sign "[", .name "LDAP-DESC", .field "ldapDesc", .sign "]",
  .name "ID", .field "id", .sign "}"]

/-- (X.501, 13.3.3) -/
def section_13_3_3.part2 : List Asn1.Item := [
  .name "ObjectClassKind", .sign "::=", .name "ENUMERATED", .sign "{",
  .name "abstract", .sign "(", .number "0", .sign ")", .sign ",",
  .name "structural", .sign "(", .number "1", .sign ")", .sign ",",
  .name "auxiliary", .sign "(", .number "2", .sign ")", .sign "}"]

/-- All of it. -/
def section_13_3_3 : String := Asn1.textOf ([section_13_3_3.part1, section_13_3_3.part2]).flatten

/-- (X.501, 13.3.3) -/
def section_13_3_3'1.part1 : List Asn1.Item := [
  .name "top", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "KIND", .name "abstract",
  .name "MUST", .name "CONTAIN", .sign "{", .name "objectClass", .sign "}",
  .name "LDAP-NAME", .sign "{", .quoted "top", .sign "}",
  .name "ID", .name "id-oc-top", .sign "}"]

/-- (X.501, 13.3.3) -/
def section_13_3_3'1.part2 : List Asn1.Item := [
  .name "alias", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "MUST", .name "CONTAIN", .sign "{", .name "aliasedEntryName", .sign "}",
  .name "LDAP-NAME", .sign "{", .quoted "alias", .sign "}",
  .name "ID", .name "id-oc-alias", .sign "}"]

/-- All of it. -/
def section_13_3_3'1 : String := Asn1.textOf ([section_13_3_3'1.part1, section_13_3_3'1.part2]).flatten

/-- (X.501, 13.3.3) -/
def section_13_3_3'2.part1 : List Asn1.Item := [
  .name "parent", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "KIND", .name "abstract",
  .name "ID", .name "id-oc-parent", .sign "}"]

/-- (X.501, 13.3.3) -/
def section_13_3_3'2.part2 : List Asn1.Item := [
  .name "child", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "KIND", .name "auxiliary",
  .name "ID", .name "id-oc-child", .sign "}"]

/-- All of it. -/
def section_13_3_3'2 : String := Asn1.textOf ([section_13_3_3'2.part1, section_13_3_3'2.part2]).flatten

/-- (X.501, 13.4.8) -/
def section_13_4_8.part1 : List Asn1.Item := [
  .name "ATTRIBUTE", .sign "::=", .name "CLASS", .sign "{",
  .field "derivation", .name "ATTRIBUTE", .name "OPTIONAL", .sign ",",
  .field "Type", .name "OPTIONAL", .sign ",",
  .field "equality-match", .name "MATCHING-RULE", .name "OPTIONAL", .sign ",",
  .field "ordering-match", .name "MATCHING-RULE", .name "OPTIONAL", .sign ",",
  .field "substrings-match", .name "MATCHING-RULE", .name "OPTIONAL", .sign ",",
  .field "single-valued", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .field "collective", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .field "dummy", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .field "no-user-modification", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .field "usage", .name "AttributeUsage", .name "DEFAULT", .name "userApplications", .sign ",",
  .field "ldapSyntax", .name "SYNTAX-NAME", .sign ".", .field "id", .name "OPTIONAL", .sign ",",
  .field "ldapName", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "UTF8String", .name "OPTIONAL", .sign ",",
  .field "ldapDesc", .name "UTF8String", .name "OPTIONAL", .sign ",",
  .field "obsolete", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .sign "[", .name "SUBTYPE", .name "OF", .field "derivation", .sign "]",
  .sign "[", .name "WITH", .name "SYNTAX", .field "Type", .sign "]",
  .sign "[", .name "EQUALITY", .name "MATCHING", .name "RULE", .field "equality-match", .sign "]",
  .sign "[", .name "ORDERING", .name "MATCHING", .name "RULE", .field "ordering-match", .sign "]",
  .sign "[", .name "SUBSTRINGS", .name "MATCHING", .name "RULE", .field "substrings-match", .sign "]",
  .sign "[", .name "SINGLE", .name "VALUE", .field "single-valued", .sign "]",
  .sign "[", .name "COLLECTIVE", .field "collective", .sign "]",
  .sign "[", .name "DUMMY", .field "dummy", .sign "]",
  .sign "[", .name "NO", .name "USER", .name "MODIFICATION", .field "no-user-modification", .sign "]",
  .sign "[", .name "USAGE", .field "usage", .sign "]",
  .sign "[", .name "LDAP-SYNTAX", .field "ldapSyntax", .sign "]",
  .sign "[", .name "LDAP-NAME", .field "ldapName", .sign "]",
  .sign "[", .name "LDAP-DESC", .field "ldapDesc", .sign "]",
  .sign "[", .name "OBSOLETE", .field "obsolete", .sign "]",
  .name "ID", .field "id", .sign "}"]

/-- (X.501, 13.4.8) -/
def section_13_4_8.part2 : List Asn1.Item := [
  .name "AttributeUsage", .sign "::=", .name "ENUMERATED", .sign "{",
  .name "userApplications", .sign "(", .number "0", .sign ")", .sign ",",
  .name "directoryOperation", .sign "(", .number "1", .sign ")", .sign ",",
  .name "distributedOperation", .sign "(", .number "2", .sign ")", .sign ",",
  .name "dSAOperation", .sign "(", .number "3", .sign ")", .sign ",",
  .sign "...", .sign "}"]

/-- All of it. -/
def section_13_4_8 : String := Asn1.textOf ([section_13_4_8.part1, section_13_4_8.part2]).flatten

/-- (X.501, 13.4.8) -/
def section_13_4_8'1.part1 : List Asn1.Item := [
  .name "objectClass", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "LDAP-SYNTAX", .name "oid", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "objectClass", .sign "}",
  .name "ID", .name "id-at-objectClass", .sign "}"]

/-- (X.501, 13.4.8) -/
def section_13_4_8'1.part2 : List Asn1.Item := [
  .name "aliasedEntryName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DistinguishedName",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "distinguishedNameMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "dn", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "aliasedObjectName", .sign "}",
  .name "ID", .name "id-at-aliasedEntryName", .sign "}"]

/-- All of it. -/
def section_13_4_8'1 : String := Asn1.textOf ([section_13_4_8'1.part1, section_13_4_8'1.part2]).flatten

/-- (see X.501, 13.5.2) -/
def section_13_5_2.part1 : List Asn1.Item := [
  .name "MATCHING-RULE", .sign "::=", .name "CLASS", .sign "{",
  .field "ParentMatchingRules", .name "MATCHING-RULE", .name "OPTIONAL", .sign ",",
  .field "AssertionType", .name "OPTIONAL", .sign ",",
  .field "uniqueMatchIndicator", .name "ATTRIBUTE", .name "OPTIONAL", .sign ",",
  .field "ldapSyntax", .name "SYNTAX-NAME", .sign ".", .field "id", .name "OPTIONAL", .sign ",",
  .field "ldapName", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "UTF8String", .name "OPTIONAL", .sign ",",
  .field "ldapDesc", .name "UTF8String", .name "OPTIONAL", .sign ",",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .sign "[", .name "PARENT", .field "ParentMatchingRules", .sign "]",
  .sign "[", .name "SYNTAX", .field "AssertionType", .sign "]",
  .sign "[", .name "UNIQUE-MATCH-INDICATOR", .field "uniqueMatchIndicator", .sign "]",
  .sign "[", .name "LDAP-SYNTAX", .field "ldapSyntax", .sign "]",
  .sign "[", .name "LDAP-NAME", .field "ldapName", .sign "]",
  .sign "[", .name "LDAP-DESC", .field "ldapDesc", .sign "]",
  .name "ID", .field "id", .sign "}"]

/-- All of it. -/
def section_13_5_2 : String := Asn1.textOf ([section_13_5_2.part1]).flatten

/-- (see X.501, 13.5.2) -/
def section_13_5_2'1.part1 : List Asn1.Item := [
  .name "objectIdentifierMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "LDAP-SYNTAX", .name "oid", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "objectIdentifierMatch", .sign "}",
  .name "ID", .name "id-mr-objectIdentifierMatch", .sign "}"]

/-- All of it. -/
def section_13_5_2'1 : String := Asn1.textOf ([section_13_5_2'1.part1]).flatten

/-- (see X.501, 13.5.2) -/
def section_13_5_2'2.part1 : List Asn1.Item := [
  .name "distinguishedNameMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "DistinguishedName",
  .name "LDAP-SYNTAX", .name "dn", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "distinguishedNameMatch", .sign "}",
  .name "ID", .name "id-mr-distinguishedNameMatch", .sign "}"]

/-- All of it. -/
def section_13_5_2'2 : String := Asn1.textOf ([section_13_5_2'2.part1]).flatten

end Crypto.Pieces.X501
