import Crypto.Asn1.Lexical

/-!
# The modules of X.501

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.X501

/-- (X.501, annex A) -/
def UsefulDefinitions.part1 : List Asn1.Item := [
  .name "UsefulDefinitions", .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "usefulDefinitions", .sign "(", .number "0", .sign ")", .number "9", .sign "}",
  .name "DEFINITIONS", .sign "::=",
  .name "BEGIN"]

/-- (X.501, annex A) -/
def UsefulDefinitions.part2 : List Asn1.Item := [
  .name "ID", .sign "::=", .name "OBJECT", .name "IDENTIFIER"]

/-- (X.501, annex A) -/
def UsefulDefinitions.part3 : List Asn1.Item := [
  .name "ds", .name "ID", .sign "::=", .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .sign "}"]

/-- (X.501, annex A) -/
def UsefulDefinitions.part4 : List Asn1.Item := [
  .name "id", .name "ID", .sign "::=", .sign "{", .name "joint-iso-itu-t", .name "registration-procedures", .sign "(", .number "17", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "directory-defs", .sign "(", .number "2", .sign ")", .sign "}"]

/-- (X.501, annex A) -/
def UsefulDefinitions.part5 : List Asn1.Item := [
  .name "internet", .name "ID", .sign "::=", .sign "{", .name "iso", .sign "(", .number "1", .sign ")", .name "identified-organization", .sign "(", .number "3", .sign ")", .name "dod", .sign "(", .number "6", .sign ")", .name "internet", .sign "(", .number "1", .sign ")", .sign "}",
  .name "ldap-dir", .name "ID", .sign "::=", .sign "{", .name "internet", .name "directory", .sign "(", .number "1", .sign ")", .sign "}",
  .name "intSecurity", .name "ID", .sign "::=", .sign "{", .name "internet", .name "security", .sign "(", .number "5", .sign ")", .sign "}",
  .name "ldap-enterprise", .name "ID", .sign "::=", .sign "{", .name "internet", .name "private", .sign "(", .number "4", .sign ")", .name "enterprise", .sign "(", .number "1", .sign ")", .sign "}",
  .name "ldap-x509", .name "ID", .sign "::=", .sign "{", .name "ldap-dir", .name "x509", .sign "(", .number "15", .sign ")", .sign "}",
  .name "ldap-openLDAP", .name "ID", .sign "::=", .sign "{", .name "ldap-enterprise", .name "openLDAP", .sign "(", .number "4203", .sign ")", .name "ldap", .sign "(", .number "1", .sign ")", .sign "}",
  .name "openLDAP-attributes", .name "ID", .sign "::=", .sign "{", .name "ldap-openLDAP", .name "attributeType", .sign "(", .number "3", .sign ")", .sign "}",
  .name "openLDAP-controls", .name "ID", .sign "::=", .sign "{", .name "ldap-openLDAP", .name "controls", .sign "(", .number "10", .sign ")", .sign "}",
  .name "ldap-wall", .name "ID", .sign "::=", .sign "{", .name "ldap-enterprise", .name "wahl", .sign "(", .number "1466", .sign ")", .sign "}",
  .name "ldap-dynExt", .name "ID", .sign "::=", .sign "{", .name "ldap-wall", .number "101", .number "119", .sign "}",
  .name "ldap-attr", .name "ID", .sign "::=", .sign "{", .name "ldap-wall", .number "101", .number "120", .sign "}",
  .name "ldap-match", .name "ID", .sign "::=", .sign "{", .name "ldap-wall", .number "109", .number "114", .sign "}",
  .name "ldap-syntax", .name "ID", .sign "::=", .sign "{", .name "ldap-wall", .number "115", .number "121", .number "1", .sign "}",
  .name "cosine", .name "ID", .sign "::=", .sign "{", .name "itu-t", .sign "(", .number "0", .sign ")", .name "data", .sign "(", .number "9", .sign ")", .name "pss", .sign "(", .number "2342", .sign ")", .name "ucl", .sign "(", .number "19200300", .sign ")", .name "pilot", .sign "(", .number "100", .sign ")", .sign "}",
  .name "cosineAttr", .name "ID", .sign "::=", .sign "{", .name "cosine", .name "pilotAttributeType", .sign "(", .number "1", .sign ")", .sign "}"]

/-- (X.501, annex A) -/
def UsefulDefinitions.part6 : List Asn1.Item := [
  .name "module", .name "ID", .sign "::=", .sign "{", .name "ds", .number "1", .sign "}",
  .name "serviceElement", .name "ID", .sign "::=", .sign "{", .name "ds", .number "2", .sign "}",
  .name "applicationContext", .name "ID", .sign "::=", .sign "{", .name "ds", .number "3", .sign "}",
  .name "attributeType", .name "ID", .sign "::=", .sign "{", .name "ds", .number "4", .sign "}",
  .name "attributeSyntaxVendor", .name "ID", .sign "::=", .sign "{", .name "ds", .number "5", .sign "}",
  .name "objectClass", .name "ID", .sign "::=", .sign "{", .name "ds", .number "6", .sign "}",
  .name "algorithm", .name "ID", .sign "::=", .sign "{", .name "ds", .number "8", .sign "}",
  .name "abstractSyntax", .name "ID", .sign "::=", .sign "{", .name "ds", .number "9", .sign "}",
  .name "dsaOperationalAttribute", .name "ID", .sign "::=", .sign "{", .name "ds", .number "12", .sign "}",
  .name "matchingRule", .name "ID", .sign "::=", .sign "{", .name "ds", .number "13", .sign "}",
  .name "knowledgeMatchingRule", .name "ID", .sign "::=", .sign "{", .name "ds", .number "14", .sign "}",
  .name "nameForm", .name "ID", .sign "::=", .sign "{", .name "ds", .number "15", .sign "}",
  .name "group", .name "ID", .sign "::=", .sign "{", .name "ds", .number "16", .sign "}",
  .name "subentry", .name "ID", .sign "::=", .sign "{", .name "ds", .number "17", .sign "}",
  .name "operationalAttributeType", .name "ID", .sign "::=", .sign "{", .name "ds", .number "18", .sign "}",
  .name "operationalBinding", .name "ID", .sign "::=", .sign "{", .name "ds", .number "19", .sign "}",
  .name "schemaObjectClass", .name "ID", .sign "::=", .sign "{", .name "ds", .number "20", .sign "}",
  .name "schemaOperationalAttribute", .name "ID", .sign "::=", .sign "{", .name "ds", .number "21", .sign "}",
  .name "administrativeRoles", .name "ID", .sign "::=", .sign "{", .name "ds", .number "23", .sign "}",
  .name "accessControlAttribute", .name "ID", .sign "::=", .sign "{", .name "ds", .number "24", .sign "}",
  .name "accessControlSchemes", .name "ID", .sign "::=", .sign "{", .name "ds", .number "28", .sign "}",
  .name "certificateExtension", .name "ID", .sign "::=", .sign "{", .name "ds", .number "29", .sign "}",
  .name "managementObject", .name "ID", .sign "::=", .sign "{", .name "ds", .number "30", .sign "}",
  .name "attributeValueContext", .name "ID", .sign "::=", .sign "{", .name "ds", .number "31", .sign "}",
  .name "idmProtocol", .name "ID", .sign "::=", .sign "{", .name "ds", .number "33", .sign "}",
  .name "problem", .name "ID", .sign "::=", .sign "{", .name "ds", .number "34", .sign "}",
  .name "notification", .name "ID", .sign "::=", .sign "{", .name "ds", .number "35", .sign "}",
  .name "matchingRestriction", .name "ID", .sign "::=", .sign "{", .name "ds", .number "36", .sign "}"]

/-- (X.501, annex A) -/
def UsefulDefinitions.part7 : List Asn1.Item := [
  .name "controlAttributeType", .name "ID", .sign "::=", .sign "{", .name "ds", .number "37", .sign "}",
  .name "keyPurposes", .name "ID", .sign "::=", .sign "{", .name "ds", .number "38", .sign "}",
  .name "passwordQuality", .name "ID", .sign "::=", .sign "{", .name "ds", .number "39", .sign "}",
  .name "attributeSyntax", .name "ID", .sign "::=", .sign "{", .name "ds", .number "40", .sign "}",
  .name "avRestriction", .name "ID", .sign "::=", .sign "{", .name "ds", .number "41", .sign "}",
  .name "cmsContentType", .name "ID", .sign "::=", .sign "{", .name "ds", .number "42", .sign "}"]

/-- (X.501, annex A) -/
def UsefulDefinitions.part8 : List Asn1.Item := [
  .name "id-oc", .name "ID", .sign "::=", .name "objectClass",
  .name "id-at", .name "ID", .sign "::=", .name "attributeType",
  .name "id-as", .name "ID", .sign "::=", .name "abstractSyntax",
  .name "id-mr", .name "ID", .sign "::=", .name "matchingRule",
  .name "id-nf", .name "ID", .sign "::=", .name "nameForm",
  .name "id-sc", .name "ID", .sign "::=", .name "subentry",
  .name "id-oa", .name "ID", .sign "::=", .name "operationalAttributeType",
  .name "id-ob", .name "ID", .sign "::=", .name "operationalBinding",
  .name "id-doa", .name "ID", .sign "::=", .name "dsaOperationalAttribute",
  .name "id-kmr", .name "ID", .sign "::=", .name "knowledgeMatchingRule",
  .name "id-soc", .name "ID", .sign "::=", .name "schemaObjectClass",
  .name "id-soa", .name "ID", .sign "::=", .name "schemaOperationalAttribute",
  .name "id-ar", .name "ID", .sign "::=", .name "administrativeRoles",
  .name "id-aca", .name "ID", .sign "::=", .name "accessControlAttribute",
  .name "id-ac", .name "ID", .sign "::=", .name "applicationContext",
  .name "id-acScheme", .name "ID", .sign "::=", .name "accessControlSchemes",
  .name "id-ce", .name "ID", .sign "::=", .name "certificateExtension",
  .name "id-mgt", .name "ID", .sign "::=", .name "managementObject",
  .name "id-avc", .name "ID", .sign "::=", .name "attributeValueContext",
  .name "id-idm", .name "ID", .sign "::=", .name "idmProtocol",
  .name "id-pr", .name "ID", .sign "::=", .name "problem",
  .name "id-not", .name "ID", .sign "::=", .name "notification",
  .name "id-mre", .name "ID", .sign "::=", .name "matchingRestriction",
  .name "id-cat", .name "ID", .sign "::=", .name "controlAttributeType",
  .name "id-kp", .name "ID", .sign "::=", .name "keyPurposes",
  .name "id-pq", .name "ID", .sign "::=", .name "passwordQuality",
  .name "id-ats", .name "ID", .sign "::=", .name "attributeSyntax",
  .name "id-asx", .name "ID", .sign "::=", .name "attributeSyntax",
  .name "id-lsx", .name "ID", .sign "::=", .name "ldap-syntax",
  .name "id-ldx", .name "ID", .sign "::=", .name "ldap-x509",
  .name "id-lat", .name "ID", .sign "::=", .name "ldap-attr",
  .name "id-lmr", .name "ID", .sign "::=", .name "ldap-match",
  .name "id-oat", .name "ID", .sign "::=", .name "openLDAP-attributes",
  .name "id-coat", .name "ID", .sign "::=", .name "cosineAttr",
  .name "id-avr", .name "ID", .sign "::=", .name "avRestriction",
  .name "id-cmsct", .name "ID", .sign "::=", .name "cmsContentType"]

/-- (X.501, annex A) -/
def UsefulDefinitions.part9 : List Asn1.Item := [
  .name "END"]

/-- All of it. -/
def UsefulDefinitions : String := Asn1.textOf ([UsefulDefinitions.part1, UsefulDefinitions.part2, UsefulDefinitions.part3, UsefulDefinitions.part4, UsefulDefinitions.part5, UsefulDefinitions.part6, UsefulDefinitions.part7, UsefulDefinitions.part8, UsefulDefinitions.part9]).flatten

/-- (X.501, annex B) -/
def InformationFramework.part1 : List Asn1.Item := [
  .name "InformationFramework",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "informationFramework", .sign "(", .number "1", .sign ")", .number "9", .sign "}",
  .name "DEFINITIONS", .sign "::=",
  .name "BEGIN"]

/-- (X.501, annex B) -/
def InformationFramework.part2 : List Asn1.Item := [
  .name "IMPORTS"]

/-- (X.501, annex B) -/
def InformationFramework.part3 : List Asn1.Item := [
  .name "id-ar", .sign ",", .name "id-at", .sign ",", .name "id-mr", .sign ",", .name "id-nf", .sign ",", .name "id-oa", .sign ",", .name "id-oc", .sign ",", .name "id-sc",
  .name "FROM", .name "UsefulDefinitions",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "usefulDefinitions", .sign "(", .number "0", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.501, annex B) -/
def InformationFramework.part4 : List Asn1.Item := [
  .name "SearchRule",
  .name "FROM", .name "ServiceAdministration",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "serviceAdministration", .sign "(", .number "33", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.501, annex B) -/
def InformationFramework.part5 : List Asn1.Item := [
  .name "TypeAndContextAssertion",
  .name "FROM", .name "DirectoryAbstractService",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "directoryAbstractService", .sign "(", .number "2", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS"]

/-- (X.501, annex B) -/
def InformationFramework.part6 : List Asn1.Item := [
  .name "booleanMatch", .sign ",", .name "commonName", .sign ",", .name "dn", .sign ",", .name "generalizedTime", .sign ",", .name "generalizedTimeMatch", .sign ",",
  .name "generalizedTimeOrderingMatch", .sign ",", .name "integerFirstComponentMatch", .sign ",", .name "integerMatch", .sign ",",
  .name "integerOrderingMatch", .sign ",", .name "objectIdentifierFirstComponentMatch", .sign ",", .name "oid", .sign ",", .name "subtreeSpec", .sign ",",
  .name "UnboundedDirectoryString",
  .name "FROM", .name "SelectedAttributeTypes",
  .sign "{", .name "joint-iso-itu-t", .name "ds", .sign "(", .number "5", .sign ")", .name "module", .sign "(", .number "1", .sign ")", .name "selectedAttributeTypes", .sign "(", .number "5", .sign ")", .number "9", .sign "}", .name "WITH", .name "SUCCESSORS", .sign ";"]

/-- (X.501, annex B) -/
def InformationFramework.part7 : List Asn1.Item := [
  .name "Attribute", .sign "{", .name "ATTRIBUTE", .sign ":", .name "SupportedAttributes", .sign "}", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "type", .name "ATTRIBUTE", .sign ".", .field "id", .sign "(", .sign "{", .name "SupportedAttributes", .sign "}", .sign ")", .sign ",",
  .name "values", .name "SET", .name "SIZE", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")", .name "OF", .name "ATTRIBUTE", .sign ".", .field "Type", .sign "(", .sign "{", .name "SupportedAttributes", .sign "}", .sign "{", .sign "@", .name "type", .sign "}", .sign ")", .sign ",",
  .name "valuesWithContext", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "SEQUENCE", .sign "{",
  .name "value", .name "ATTRIBUTE", .sign ".", .field "Type", .sign "(", .sign "{", .name "SupportedAttributes", .sign "}", .sign "{", .sign "@", .name "type", .sign "}", .sign ")", .sign ",",
  .name "contextList", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "Context", .sign ",",
  .sign "...", .sign "}", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part8 : List Asn1.Item := [
  .name "AttributeType", .sign "::=", .name "ATTRIBUTE", .sign ".", .field "id"]

/-- (X.501, annex B) -/
def InformationFramework.part9 : List Asn1.Item := [
  .name "AttributeValue", .sign "::=", .name "ATTRIBUTE", .sign ".", .field "Type"]

/-- (X.501, annex B) -/
def InformationFramework.part10 : List Asn1.Item := [
  .name "Context", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "contextType", .name "CONTEXT", .sign ".", .field "id", .sign "(", .sign "{", .name "SupportedContexts", .sign "}", .sign ")", .sign ",",
  .name "contextValues",
  .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "CONTEXT", .sign ".", .field "Type", .sign "(", .sign "{", .name "SupportedContexts", .sign "}", .sign "{", .sign "@", .name "contextType", .sign "}", .sign ")", .sign ","]

/-- (X.501, annex B) -/
def InformationFramework.part11 : List Asn1.Item := [
  .name "fallback", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part12 : List Asn1.Item := [
  .name "AttributeValueAssertion", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "type", .name "ATTRIBUTE", .sign ".", .field "id", .sign "(", .sign "{", .name "SupportedAttributes", .sign "}", .sign ")", .sign ",",
  .name "assertion", .name "ATTRIBUTE", .sign ".", .field "equality-match", .sign ".", .field "AssertionType",
  .sign "(", .sign "{", .name "SupportedAttributes", .sign "}", .sign "{", .sign "@", .name "type", .sign "}", .sign ")", .sign ",",
  .name "assertedContexts", .name "CHOICE", .sign "{",
  .name "allContexts", .sign "[", .number "0", .sign "]", .name "NULL", .sign ",",
  .name "selectedContexts", .sign "[", .number "1", .sign "]", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "ContextAssertion", .sign "}", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part13 : List Asn1.Item := [
  .name "ContextAssertion", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "contextType", .name "CONTEXT", .sign ".", .field "id", .sign "(", .sign "{", .name "SupportedContexts", .sign "}", .sign ")", .sign ",",
  .name "contextValues", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF",
  .name "CONTEXT", .sign ".", .field "Assertion", .sign "(", .sign "{", .name "SupportedContexts", .sign "}", .sign "{", .sign "@", .name "contextType", .sign "}", .sign ")", .sign ",",
  .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part14 : List Asn1.Item := [
  .name "AttributeTypeAssertion", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "type", .name "ATTRIBUTE", .sign ".", .field "id", .sign "(", .sign "{", .name "SupportedAttributes", .sign "}", .sign ")", .sign ",",
  .name "assertedContexts", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "ContextAssertion", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part15 : List Asn1.Item := [
  .name "SupportedAttributes", .name "ATTRIBUTE", .sign "::=", .sign "{", .name "objectClass", .sign "|", .name "aliasedEntryName", .sign ",", .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part16 : List Asn1.Item := [
  .name "SupportedContexts", .name "CONTEXT", .sign "::=", .sign "{", .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part17 : List Asn1.Item := [
  .name "Name", .sign "::=", .name "CHOICE", .sign "{", .name "rdnSequence", .name "RDNSequence", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part18 : List Asn1.Item := [
  .name "RDNSequence", .sign "::=", .name "SEQUENCE", .name "OF", .name "RelativeDistinguishedName"]

/-- (X.501, annex B) -/
def InformationFramework.part19 : List Asn1.Item := [
  .name "DistinguishedName", .sign "::=", .name "RDNSequence"]

/-- (X.501, annex B) -/
def InformationFramework.part20 : List Asn1.Item := [
  .name "RelativeDistinguishedName", .sign "::=", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "AttributeTypeAndValue"]

/-- (X.501, annex B) -/
def InformationFramework.part21 : List Asn1.Item := [
  .name "AttributeTypeAndValue", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "type", .name "ATTRIBUTE", .sign ".", .field "id", .sign "(", .sign "{", .name "SupportedAttributes", .sign "}", .sign ")", .sign ",",
  .name "value", .name "ATTRIBUTE", .sign ".", .field "Type", .sign "(", .sign "{", .name "SupportedAttributes", .sign "}", .sign "{", .sign "@", .name "type", .sign "}", .sign ")", .sign ",",
  .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part22 : List Asn1.Item := [
  .name "SubtreeSpecification", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "base", .sign "[", .number "0", .sign "]", .name "LocalName", .name "DEFAULT", .sign "{", .sign "}", .sign ",",
  .name "COMPONENTS", .name "OF", .name "ChopSpecification", .sign ",",
  .name "specificationFilter", .sign "[", .number "4", .sign "]", .name "Refinement", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part23 : List Asn1.Item := [
  .name "LocalName", .sign "::=", .name "RDNSequence"]

/-- (X.501, annex B) -/
def InformationFramework.part24 : List Asn1.Item := [
  .name "ChopSpecification", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "specificExclusions", .sign "[", .number "1", .sign "]", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "CHOICE", .sign "{",
  .name "chopBefore", .sign "[", .number "0", .sign "]", .name "LocalName", .sign ",",
  .name "chopAfter", .sign "[", .number "1", .sign "]", .name "LocalName", .sign ",",
  .sign "...", .sign "}", .name "OPTIONAL", .sign ",",
  .name "minimum", .sign "[", .number "2", .sign "]", .name "BaseDistance", .name "DEFAULT", .number "0", .sign ",",
  .name "maximum", .sign "[", .number "3", .sign "]", .name "BaseDistance", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part25 : List Asn1.Item := [
  .name "BaseDistance", .sign "::=", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")"]

/-- (X.501, annex B) -/
def InformationFramework.part26 : List Asn1.Item := [
  .name "Refinement", .sign "::=", .name "CHOICE", .sign "{",
  .name "item", .sign "[", .number "0", .sign "]", .name "OBJECT-CLASS", .sign ".", .field "id", .sign ",",
  .name "and", .sign "[", .number "1", .sign "]", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "Refinement", .sign ",",
  .name "or", .sign "[", .number "2", .sign "]", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "Refinement", .sign ",",
  .name "not", .sign "[", .number "3", .sign "]", .name "Refinement", .sign ",",
  .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part27 : List Asn1.Item := [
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

/-- (X.501, annex B) -/
def InformationFramework.part28 : List Asn1.Item := [
  .name "ObjectClassKind", .sign "::=", .name "ENUMERATED", .sign "{",
  .name "abstract", .sign "(", .number "0", .sign ")", .sign ",",
  .name "structural", .sign "(", .number "1", .sign ")", .sign ",",
  .name "auxiliary", .sign "(", .number "2", .sign ")", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part29 : List Asn1.Item := [
  .name "top", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "KIND", .name "abstract",
  .name "MUST", .name "CONTAIN", .sign "{", .name "objectClass", .sign "}",
  .name "LDAP-NAME", .sign "{", .quoted "top", .sign "}",
  .name "ID", .name "id-oc-top", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part30 : List Asn1.Item := [
  .name "alias", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "MUST", .name "CONTAIN", .sign "{", .name "aliasedEntryName", .sign "}",
  .name "LDAP-NAME", .sign "{", .quoted "alias", .sign "}",
  .name "ID", .name "id-oc-alias", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part31 : List Asn1.Item := [
  .name "parent", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "KIND", .name "abstract",
  .name "ID", .name "id-oc-parent", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part32 : List Asn1.Item := [
  .name "child", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "KIND", .name "auxiliary",
  .name "ID", .name "id-oc-child", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part33 : List Asn1.Item := [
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

/-- (X.501, annex B) -/
def InformationFramework.part34 : List Asn1.Item := [
  .name "AttributeUsage", .sign "::=", .name "ENUMERATED", .sign "{",
  .name "userApplications", .sign "(", .number "0", .sign ")", .sign ",",
  .name "directoryOperation", .sign "(", .number "1", .sign ")", .sign ",",
  .name "distributedOperation", .sign "(", .number "2", .sign ")", .sign ",",
  .name "dSAOperation", .sign "(", .number "3", .sign ")", .sign ",",
  .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part35 : List Asn1.Item := [
  .name "objectClass", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "LDAP-SYNTAX", .name "oid", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "objectClass", .sign "}",
  .name "ID", .name "id-at-objectClass", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part36 : List Asn1.Item := [
  .name "aliasedEntryName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DistinguishedName",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "distinguishedNameMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "dn", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "aliasedObjectName", .sign "}",
  .name "ID", .name "id-at-aliasedEntryName", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part37 : List Asn1.Item := [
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

/-- (X.501, annex B) -/
def InformationFramework.part38 : List Asn1.Item := [
  .name "objectIdentifierMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "LDAP-SYNTAX", .name "oid", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "objectIdentifierMatch", .sign "}",
  .name "ID", .name "id-mr-objectIdentifierMatch", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part39 : List Asn1.Item := [
  .name "distinguishedNameMatch", .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "DistinguishedName",
  .name "LDAP-SYNTAX", .name "dn", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "distinguishedNameMatch", .sign "}",
  .name "ID", .name "id-mr-distinguishedNameMatch", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part40 : List Asn1.Item := [
  .name "MAPPING-BASED-MATCHING",
  .sign "{", .name "SelectedBy", .sign ",", .name "BOOLEAN", .sign ":", .name "combinable", .sign ",", .name "MappingResult", .sign ",", .name "OBJECT", .name "IDENTIFIER", .sign ":", .name "matchingRule", .sign "}", .sign "::=",
  .name "CLASS", .sign "{",
  .field "selectBy", .name "SelectedBy", .name "OPTIONAL", .sign ",",
  .field "ApplicableTo", .name "ATTRIBUTE", .sign ",",
  .field "subtypesIncluded", .name "BOOLEAN", .name "DEFAULT", .name "TRUE", .sign ",",
  .field "combinable", .name "BOOLEAN", .sign "(", .name "combinable", .sign ")", .sign ",",
  .field "mappingResults", .name "MappingResult", .name "OPTIONAL", .sign ",",
  .field "userControl", .name "BOOLEAN", .name "DEFAULT", .name "FALSE", .sign ",",
  .field "exclusive", .name "BOOLEAN", .name "DEFAULT", .name "TRUE", .sign ",",
  .field "matching-rule", .name "MATCHING-RULE", .sign ".", .field "id", .sign "(", .name "matchingRule", .sign ")", .sign ",",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .sign "[", .name "SELECT", .name "BY", .field "selectBy", .sign "]",
  .name "APPLICABLE", .name "TO", .field "ApplicableTo",
  .sign "[", .name "SUBTYPES", .name "INCLUDED", .field "subtypesIncluded", .sign "]",
  .name "COMBINABLE", .field "combinable",
  .sign "[", .name "MAPPING", .name "RESULTS", .field "mappingResults", .sign "]",
  .sign "[", .name "USER", .name "CONTROL", .field "userControl", .sign "]",
  .sign "[", .name "EXCLUSIVE", .field "exclusive", .sign "]",
  .name "MATCHING", .name "RULE", .field "matching-rule",
  .name "ID", .field "id", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part41 : List Asn1.Item := [
  .name "NAME-FORM", .sign "::=", .name "CLASS", .sign "{",
  .field "namedObjectClass", .name "OBJECT-CLASS", .sign ",",
  .field "MandatoryAttributes", .name "ATTRIBUTE", .sign ",",
  .field "OptionalAttributes", .name "ATTRIBUTE", .name "OPTIONAL", .sign ",",
  .field "ldapName", .name "SEQUENCE", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "UTF8String", .name "OPTIONAL", .sign ",",
  .field "ldapDesc", .name "UTF8String", .name "OPTIONAL", .sign ",",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "NAMES", .field "namedObjectClass",
  .name "WITH", .name "ATTRIBUTES", .field "MandatoryAttributes",
  .sign "[", .name "AND", .name "OPTIONALLY", .field "OptionalAttributes", .sign "]",
  .sign "[", .name "LDAP-NAME", .field "ldapName", .sign "]",
  .sign "[", .name "LDAP-DESC", .field "ldapDesc", .sign "]",
  .name "ID", .field "id", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part42 : List Asn1.Item := [
  .name "DITStructureRule", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "ruleIdentifier", .name "RuleIdentifier", .sign ",",
  .name "nameForm", .name "NAME-FORM", .sign ".", .field "id", .sign ",",
  .name "superiorStructureRules", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "RuleIdentifier", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part43 : List Asn1.Item := [
  .name "RuleIdentifier", .sign "::=", .name "INTEGER"]

/-- (X.501, annex B) -/
def InformationFramework.part44 : List Asn1.Item := [
  .name "STRUCTURE-RULE", .sign "::=", .name "CLASS", .sign "{",
  .field "nameForm", .name "NAME-FORM", .sign ",",
  .field "SuperiorStructureRules", .name "STRUCTURE-RULE", .sign ".", .field "id", .name "OPTIONAL", .sign ",",
  .field "id", .name "RuleIdentifier", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "NAME", .name "FORM", .field "nameForm",
  .sign "[", .name "SUPERIOR", .name "RULES", .field "SuperiorStructureRules", .sign "]",
  .name "ID", .field "id", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part45 : List Asn1.Item := [
  .name "DITContentRule", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "structuralObjectClass", .name "OBJECT-CLASS", .sign ".", .field "id", .sign ",",
  .name "auxiliaries", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "OBJECT-CLASS", .sign ".", .field "id", .name "OPTIONAL", .sign ",",
  .name "mandatory", .sign "[", .number "1", .sign "]", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "ATTRIBUTE", .sign ".", .field "id", .name "OPTIONAL", .sign ",",
  .name "optional", .sign "[", .number "2", .sign "]", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "ATTRIBUTE", .sign ".", .field "id", .name "OPTIONAL", .sign ",",
  .name "precluded", .sign "[", .number "3", .sign "]", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "ATTRIBUTE", .sign ".", .field "id", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part46 : List Asn1.Item := [
  .name "CONTENT-RULE", .sign "::=", .name "CLASS", .sign "{",
  .field "structuralClass", .name "OBJECT-CLASS", .sign ".", .field "id", .name "UNIQUE", .sign ",",
  .field "Auxiliaries", .name "OBJECT-CLASS", .name "OPTIONAL", .sign ",",
  .field "Mandatory", .name "ATTRIBUTE", .name "OPTIONAL", .sign ",",
  .field "Optional", .name "ATTRIBUTE", .name "OPTIONAL", .sign ",",
  .field "Precluded", .name "ATTRIBUTE", .name "OPTIONAL", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "STRUCTURAL", .name "OBJECT-CLASS", .field "structuralClass",
  .sign "[", .name "AUXILIARY", .name "OBJECT-CLASSES", .field "Auxiliaries", .sign "]",
  .sign "[", .name "MUST", .name "CONTAIN", .field "Mandatory", .sign "]",
  .sign "[", .name "MAY", .name "CONTAIN", .field "Optional", .sign "]",
  .sign "[", .name "MUST-NOT", .name "CONTAIN", .field "Precluded", .sign "]", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part47 : List Asn1.Item := [
  .name "CONTEXT", .sign "::=", .name "CLASS", .sign "{",
  .field "Type", .sign ",",
  .field "defaultValue", .field "Type", .name "OPTIONAL", .sign ",",
  .field "Assertion", .name "OPTIONAL", .sign ",",
  .field "absentMatch", .name "BOOLEAN", .name "DEFAULT", .name "TRUE", .sign ",",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "WITH", .name "SYNTAX", .field "Type",
  .sign "[", .name "DEFAULT-VALUE", .field "defaultValue", .sign "]",
  .sign "[", .name "ASSERTED", .name "AS", .field "Assertion", .sign "]",
  .sign "[", .name "ABSENT-MATCH", .field "absentMatch", .sign "]",
  .name "ID", .field "id", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part48 : List Asn1.Item := [
  .name "DITContextUse", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "attributeType", .name "ATTRIBUTE", .sign ".", .field "id", .sign ",",
  .name "mandatoryContexts", .sign "[", .number "1", .sign "]", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "CONTEXT", .sign ".", .field "id", .name "OPTIONAL", .sign ",",
  .name "optionalContexts", .sign "[", .number "2", .sign "]", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "CONTEXT", .sign ".", .field "id", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part49 : List Asn1.Item := [
  .name "DIT-CONTEXT-USE-RULE", .sign "::=", .name "CLASS", .sign "{",
  .field "attributeType", .name "ATTRIBUTE", .sign ".", .field "id", .name "UNIQUE", .sign ",",
  .field "Mandatory", .name "CONTEXT", .name "OPTIONAL", .sign ",",
  .field "Optional", .name "CONTEXT", .name "OPTIONAL", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "ATTRIBUTE", .name "TYPE", .field "attributeType",
  .sign "[", .name "MANDATORY", .name "CONTEXTS", .field "Mandatory", .sign "]",
  .sign "[", .name "OPTIONAL", .name "CONTEXTS", .field "Optional", .sign "]", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part50 : List Asn1.Item := [
  .name "FRIENDS", .sign "::=", .name "CLASS", .sign "{",
  .field "anchor", .name "ATTRIBUTE", .sign ".", .field "id", .name "UNIQUE", .sign ",",
  .field "Friends", .name "ATTRIBUTE", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "ANCHOR", .field "anchor",
  .name "FRIENDS", .field "Friends", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part51 : List Asn1.Item := [
  .name "SYNTAX-NAME", .sign "::=", .name "CLASS", .sign "{",
  .field "ldapDesc", .name "UTF8String", .sign ",",
  .field "Type", .name "OPTIONAL", .sign ",",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .name "LDAP-DESC", .field "ldapDesc",
  .sign "[", .name "DIRECTORY", .name "SYNTAX", .field "Type", .sign "]",
  .name "ID", .field "id", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part52 : List Asn1.Item := [
  .name "subentry", .name "OBJECT-CLASS", .sign "::=", .sign "{"]

/-- (X.501, annex B) -/
def InformationFramework.part53 : List Asn1.Item := [
  .name "SUBCLASS", .name "OF", .sign "{", .name "top", .sign "}",
  .name "KIND", .name "structural",
  .name "MUST", .name "CONTAIN", .sign "{", .name "commonName", .sign "|",
  .name "subtreeSpecification", .sign "}",
  .name "LDAP-NAME", .sign "{", .quoted "subentry", .sign "}",
  .name "ID", .name "id-sc-subentry", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part54 : List Asn1.Item := [
  .name "subentryNameForm", .name "NAME-FORM", .sign "::=", .sign "{",
  .name "NAMES", .name "subentry",
  .name "WITH", .name "ATTRIBUTES", .sign "{", .name "commonName", .sign "}",
  .name "ID", .name "id-nf-subentryNameForm", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part55 : List Asn1.Item := [
  .name "subtreeSpecification", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "SubtreeSpecification",
  .name "USAGE", .name "directoryOperation",
  .name "LDAP-SYNTAX", .name "subtreeSpec", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "subtreeSpecification", .sign "}",
  .name "ID", .name "id-oa-subtreeSpecification", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part56 : List Asn1.Item := [
  .name "administrativeRole", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OBJECT-CLASS", .sign ".", .field "id",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "USAGE", .name "directoryOperation",
  .name "LDAP-SYNTAX", .name "oid", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "administrativeRole", .sign "}",
  .name "ID", .name "id-oa-administrativeRole", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part57 : List Asn1.Item := [
  .name "createTimestamp", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "GeneralizedTime",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "generalizedTimeMatch",
  .name "ORDERING", .name "MATCHING", .name "RULE", .name "generalizedTimeOrderingMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "NO", .name "USER", .name "MODIFICATION", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "LDAP-SYNTAX", .name "generalizedTime", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "createTimestamp", .sign "}",
  .name "ID", .name "id-oa-createTimestamp", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part58 : List Asn1.Item := [
  .name "modifyTimestamp", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "GeneralizedTime",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "generalizedTimeMatch",
  .name "ORDERING", .name "MATCHING", .name "RULE", .name "generalizedTimeOrderingMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "NO", .name "USER", .name "MODIFICATION", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "LDAP-SYNTAX", .name "generalizedTime", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "modifyTimestamp", .sign "}",
  .name "ID", .name "id-oa-modifyTimestamp", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part59 : List Asn1.Item := [
  .name "subschemaTimestamp", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "GeneralizedTime",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "generalizedTimeMatch",
  .name "ORDERING", .name "MATCHING", .name "RULE", .name "generalizedTimeOrderingMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "NO", .name "USER", .name "MODIFICATION", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "ID", .name "id-oa-subschemaTimestamp", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part60 : List Asn1.Item := [
  .name "creatorsName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DistinguishedName",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "distinguishedNameMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "NO", .name "USER", .name "MODIFICATION", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "LDAP-SYNTAX", .name "dn", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "creatorsName", .sign "}",
  .name "ID", .name "id-oa-creatorsName", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part61 : List Asn1.Item := [
  .name "modifiersName", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DistinguishedName",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "distinguishedNameMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "NO", .name "USER", .name "MODIFICATION", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "LDAP-SYNTAX", .name "dn", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "modifiersName", .sign "}",
  .name "ID", .name "id-oa-modifiersName", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part62 : List Asn1.Item := [
  .name "subschemaSubentryList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DistinguishedName",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "distinguishedNameMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "NO", .name "USER", .name "MODIFICATION", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "LDAP-SYNTAX", .name "dn", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "subschemaSubentry", .sign "}",
  .name "ID", .name "id-oa-subschemaSubentryList", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part63 : List Asn1.Item := [
  .name "accessControlSubentryList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DistinguishedName",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "distinguishedNameMatch",
  .name "NO", .name "USER", .name "MODIFICATION", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "ID", .name "id-oa-accessControlSubentryList", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part64 : List Asn1.Item := [
  .name "collectiveAttributeSubentryList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DistinguishedName",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "distinguishedNameMatch",
  .name "NO", .name "USER", .name "MODIFICATION", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "ID", .name "id-oa-collectiveAttributeSubentryList", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part65 : List Asn1.Item := [
  .name "contextDefaultSubentryList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DistinguishedName",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "distinguishedNameMatch",
  .name "NO", .name "USER", .name "MODIFICATION", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "ID", .name "id-oa-contextDefaultSubentryList", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part66 : List Asn1.Item := [
  .name "serviceAdminSubentryList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DistinguishedName",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "distinguishedNameMatch",
  .name "NO", .name "USER", .name "MODIFICATION", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "ID", .name "id-oa-serviceAdminSubentryList", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part67 : List Asn1.Item := [
  .name "pwdAdminSubentryList", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DistinguishedName",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "distinguishedNameMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "NO", .name "USER", .name "MODIFICATION", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "LDAP-SYNTAX", .name "dn", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "pwdAdminSubentryList", .sign "}",
  .name "ID", .name "id-oa-pwdAdminSubentryList", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part68 : List Asn1.Item := [
  .name "hasSubordinates", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "BOOLEAN",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "booleanMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "NO", .name "USER", .name "MODIFICATION", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "ID", .name "id-oa-hasSubordinates", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part69 : List Asn1.Item := [
  .name "accessControlSubentry", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "KIND", .name "auxiliary",
  .name "ID", .name "id-sc-accessControlSubentry", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part70 : List Asn1.Item := [
  .name "collectiveAttributeSubentry", .name "OBJECT-CLASS", .sign "::=", .sign "{"]

/-- (X.501, annex B) -/
def InformationFramework.part71 : List Asn1.Item := [
  .name "KIND", .name "auxiliary",
  .name "ID", .name "id-sc-collectiveAttributeSubentry", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part72 : List Asn1.Item := [
  .name "collectiveExclusions", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "OBJECT", .name "IDENTIFIER",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "USAGE", .name "directoryOperation",
  .name "ID", .name "id-oa-collectiveExclusions", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part73 : List Asn1.Item := [
  .name "contextAssertionSubentry", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "KIND", .name "auxiliary",
  .name "MUST", .name "CONTAIN", .sign "{", .name "contextAssertionDefaults", .sign "}",
  .name "ID", .name "id-sc-contextAssertionSubentry", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part74 : List Asn1.Item := [
  .name "contextAssertionDefaults", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "TypeAndContextAssertion",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierFirstComponentMatch",
  .name "USAGE", .name "directoryOperation",
  .name "ID", .name "id-oa-contextAssertionDefault", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part75 : List Asn1.Item := [
  .name "serviceAdminSubentry", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "KIND", .name "auxiliary",
  .name "MUST", .name "CONTAIN", .sign "{", .name "searchRules", .sign "}",
  .name "ID", .name "id-sc-serviceAdminSubentry", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part76 : List Asn1.Item := [
  .name "searchRules", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "SearchRuleDescription",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "integerFirstComponentMatch",
  .name "USAGE", .name "directoryOperation",
  .name "ID", .name "id-oa-searchRules", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part77 : List Asn1.Item := [
  .name "SearchRuleDescription", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "COMPONENTS", .name "OF", .name "SearchRule", .sign ",",
  .name "name", .sign "[", .number "28", .sign "]", .name "SET", .name "SIZE", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .name "OF", .name "UnboundedDirectoryString", .name "OPTIONAL", .sign ",",
  .name "description", .sign "[", .number "29", .sign "]", .name "UnboundedDirectoryString", .name "OPTIONAL", .sign ",",
  .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part78 : List Asn1.Item := [
  .name "pwdAdminSubentry", .name "OBJECT-CLASS", .sign "::=", .sign "{",
  .name "KIND", .name "auxiliary",
  .name "MUST", .name "CONTAIN", .sign "{", .name "pwdAttribute", .sign "}",
  .name "LDAP-NAME", .sign "{", .quoted "pwdAdminSubentry", .sign "}",
  .name "ID", .name "id-sc-pwdAdminSubentry", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part79 : List Asn1.Item := [
  .name "pwdAttribute", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "ATTRIBUTE", .sign ".", .field "id",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "objectIdentifierMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "LDAP-SYNTAX", .name "oid", .sign ".", .field "id",
  .name "LDAP-NAME", .sign "{", .quoted "pwdAttribute", .sign "}",
  .name "ID", .name "id-at-pwdAttribute", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part80 : List Asn1.Item := [
  .name "pwdHistory", .sign "{", .name "ATTRIBUTE", .sign ":", .name "passwordAttribute", .sign ",", .name "MATCHING-RULE", .sign ":", .name "historyMatch", .sign ",", .name "OBJECT", .name "IDENTIFIER", .sign ":", .name "id", .sign "}",
  .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "PwdHistory", .sign "{", .name "passwordAttribute", .sign "}",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "historyMatch",
  .name "USAGE", .name "directoryOperation",
  .name "ID", .name "id", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part81 : List Asn1.Item := [
  .name "PwdHistory", .sign "{", .name "ATTRIBUTE", .sign ":", .name "passwordAttribute", .sign "}", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "time", .name "GeneralizedTime", .sign ",",
  .name "password", .name "passwordAttribute", .sign ".", .field "Type", .sign ",",
  .sign "...", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part82 : List Asn1.Item := [
  .name "pwdRecentlyExpired", .sign "{", .name "ATTRIBUTE", .sign ":", .name "passwordAttribute", .sign ",", .name "OBJECT", .name "IDENTIFIER", .sign ":", .name "id", .sign "}", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "passwordAttribute", .sign ".", .field "Type",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "passwordAttribute", .sign ".", .field "equality-match",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "ID", .name "id", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part83 : List Asn1.Item := [
  .name "pwdHistoryMatch", .sign "{", .name "ATTRIBUTE", .sign ":", .name "passwordAttribute", .sign ",", .name "OBJECT", .name "IDENTIFIER", .sign ":", .name "id", .sign "}",
  .name "MATCHING-RULE", .sign "::=", .sign "{",
  .name "SYNTAX", .name "passwordAttribute", .sign ".", .field "Type",
  .name "ID", .name "id", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part84 : List Asn1.Item := [
  .name "hierarchyLevel", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "HierarchyLevel",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "integerMatch",
  .name "ORDERING", .name "MATCHING", .name "RULE", .name "integerOrderingMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "NO", .name "USER", .name "MODIFICATION", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "ID", .name "id-oa-hierarchyLevel", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part85 : List Asn1.Item := [
  .name "HierarchyLevel", .sign "::=", .name "INTEGER"]

/-- (X.501, annex B) -/
def InformationFramework.part86 : List Asn1.Item := [
  .name "hierarchyBelow", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "HierarchyBelow",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "booleanMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "NO", .name "USER", .name "MODIFICATION", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "ID", .name "id-oa-hierarchyBelow", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part87 : List Asn1.Item := [
  .name "HierarchyBelow", .sign "::=", .name "BOOLEAN"]

/-- (X.501, annex B) -/
def InformationFramework.part88 : List Asn1.Item := [
  .name "hierarchyParent", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DistinguishedName",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "distinguishedNameMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "ID", .name "id-oa-hierarchyParent", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part89 : List Asn1.Item := [
  .name "hierarchyTop", .name "ATTRIBUTE", .sign "::=", .sign "{",
  .name "WITH", .name "SYNTAX", .name "DistinguishedName",
  .name "EQUALITY", .name "MATCHING", .name "RULE", .name "distinguishedNameMatch",
  .name "SINGLE", .name "VALUE", .name "TRUE",
  .name "USAGE", .name "directoryOperation",
  .name "ID", .name "id-oa-hierarchyTop", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part90 : List Asn1.Item := [
  .name "id-oc-top", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "0", .sign "}",
  .name "id-oc-alias", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "1", .sign "}",
  .name "id-oc-parent", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "28", .sign "}",
  .name "id-oc-child", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oc", .number "29", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part91 : List Asn1.Item := [
  .name "id-at-objectClass", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "0", .sign "}",
  .name "id-at-aliasedEntryName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "1", .sign "}",
  .name "id-at-pwdAttribute", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-at", .number "84", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part92 : List Asn1.Item := [
  .name "id-mr-objectIdentifierMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "0", .sign "}",
  .name "id-mr-distinguishedNameMatch", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-mr", .number "1", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part93 : List Asn1.Item := [
  .name "id-oa-excludeAllCollectiveAttributes", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "0", .sign "}",
  .name "id-oa-createTimestamp", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "1", .sign "}",
  .name "id-oa-modifyTimestamp", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "2", .sign "}",
  .name "id-oa-creatorsName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "3", .sign "}",
  .name "id-oa-modifiersName", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "4", .sign "}",
  .name "id-oa-administrativeRole", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "5", .sign "}",
  .name "id-oa-subtreeSpecification", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "6", .sign "}",
  .name "id-oa-collectiveExclusions", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "7", .sign "}",
  .name "id-oa-subschemaTimestamp", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "8", .sign "}",
  .name "id-oa-hasSubordinates", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "9", .sign "}",
  .name "id-oa-subschemaSubentryList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "10", .sign "}",
  .name "id-oa-accessControlSubentryList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "11", .sign "}",
  .name "id-oa-collectiveAttributeSubentryList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "12", .sign "}",
  .name "id-oa-contextDefaultSubentryList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "13", .sign "}",
  .name "id-oa-contextAssertionDefault", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "14", .sign "}",
  .name "id-oa-serviceAdminSubentryList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "15", .sign "}",
  .name "id-oa-searchRules", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "16", .sign "}",
  .name "id-oa-hierarchyLevel", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "17", .sign "}",
  .name "id-oa-hierarchyBelow", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "18", .sign "}",
  .name "id-oa-hierarchyParent", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "19", .sign "}",
  .name "id-oa-hierarchyTop", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "20", .sign "}",
  .name "id-oa-pwdAdminSubentryList", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "21", .sign "}",
  .name "id-oa-allAttributeTypes", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-oa", .number "48", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part94 : List Asn1.Item := [
  .name "id-sc-subentry", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-sc", .number "0", .sign "}",
  .name "id-sc-accessControlSubentry", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-sc", .number "1", .sign "}",
  .name "id-sc-collectiveAttributeSubentry", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-sc", .number "2", .sign "}",
  .name "id-sc-contextAssertionSubentry", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-sc", .number "3", .sign "}",
  .name "id-sc-serviceAdminSubentry", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-sc", .number "4", .sign "}",
  .name "id-sc-pwdAdminSubentry", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-sc", .number "5", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part95 : List Asn1.Item := [
  .name "id-nf-subentryNameForm", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-nf", .number "16", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part96 : List Asn1.Item := [
  .name "id-ar-autonomousArea", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ar", .number "1", .sign "}",
  .name "id-ar-accessControlSpecificArea", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ar", .number "2", .sign "}",
  .name "id-ar-accessControlInnerArea", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ar", .number "3", .sign "}",
  .name "id-ar-subschemaAdminSpecificArea", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ar", .number "4", .sign "}",
  .name "id-ar-collectiveAttributeSpecificArea", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ar", .number "5", .sign "}",
  .name "id-ar-collectiveAttributeInnerArea", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ar", .number "6", .sign "}",
  .name "id-ar-contextDefaultSpecificArea", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ar", .number "7", .sign "}",
  .name "id-ar-serviceSpecificArea", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ar", .number "8", .sign "}",
  .name "id-ar-pwdAdminSpecificArea", .name "OBJECT", .name "IDENTIFIER", .sign "::=", .sign "{", .name "id-ar", .number "9", .sign "}"]

/-- (X.501, annex B) -/
def InformationFramework.part97 : List Asn1.Item := [
  .name "END"]

/-- All of it. -/
def InformationFramework : String := Asn1.textOf ([InformationFramework.part1, InformationFramework.part2, InformationFramework.part3, InformationFramework.part4, InformationFramework.part5, InformationFramework.part6, InformationFramework.part7, InformationFramework.part8, InformationFramework.part9, InformationFramework.part10, InformationFramework.part11, InformationFramework.part12, InformationFramework.part13, InformationFramework.part14, InformationFramework.part15, InformationFramework.part16, InformationFramework.part17, InformationFramework.part18, InformationFramework.part19, InformationFramework.part20, InformationFramework.part21, InformationFramework.part22, InformationFramework.part23, InformationFramework.part24, InformationFramework.part25, InformationFramework.part26, InformationFramework.part27, InformationFramework.part28, InformationFramework.part29, InformationFramework.part30, InformationFramework.part31, InformationFramework.part32, InformationFramework.part33, InformationFramework.part34, InformationFramework.part35, InformationFramework.part36, InformationFramework.part37, InformationFramework.part38, InformationFramework.part39, InformationFramework.part40, InformationFramework.part41, InformationFramework.part42, InformationFramework.part43, InformationFramework.part44, InformationFramework.part45, InformationFramework.part46, InformationFramework.part47, InformationFramework.part48, InformationFramework.part49, InformationFramework.part50] ++
  [InformationFramework.part51, InformationFramework.part52, InformationFramework.part53, InformationFramework.part54, InformationFramework.part55, InformationFramework.part56, InformationFramework.part57, InformationFramework.part58, InformationFramework.part59, InformationFramework.part60, InformationFramework.part61, InformationFramework.part62, InformationFramework.part63, InformationFramework.part64, InformationFramework.part65, InformationFramework.part66, InformationFramework.part67, InformationFramework.part68, InformationFramework.part69, InformationFramework.part70, InformationFramework.part71, InformationFramework.part72, InformationFramework.part73, InformationFramework.part74, InformationFramework.part75, InformationFramework.part76, InformationFramework.part77, InformationFramework.part78, InformationFramework.part79, InformationFramework.part80, InformationFramework.part81, InformationFramework.part82, InformationFramework.part83, InformationFramework.part84, InformationFramework.part85, InformationFramework.part86, InformationFramework.part87, InformationFramework.part88, InformationFramework.part89, InformationFramework.part90, InformationFramework.part91, InformationFramework.part92, InformationFramework.part93, InformationFramework.part94, InformationFramework.part95, InformationFramework.part96, InformationFramework.part97]).flatten

end Crypto.Modules.X501
