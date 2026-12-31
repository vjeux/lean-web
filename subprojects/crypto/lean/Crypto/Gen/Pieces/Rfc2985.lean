/-!
# What RFC 2985 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc2985

/-- (RFC 2985, 5.5.1) -/
def section_5_5_1 : String := "   friendlyName ATTRIBUTE ::= {
           WITH SYNTAX BMPString (SIZE(1..pkcs-9-ub-friendlyName))
           EQUALITY MATCHING RULE caseIgnoreMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-friendlyName
   }"

/-- (RFC 2985, 5.5.2) -/
def section_5_5_2 : String := "   localKeyId ATTRIBUTE ::= {
           WITH SYNTAX OCTET STRING
           EQUALITY MATCHING RULE octetStringMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-localKeyId
   }"

/-- (RFC 2985, 6.1) -/
def section_6_1 : String := "   pkcs9CaseIgnoreMatch MATCHING-RULE ::= {
           SYNTAX  PKCS9String {pkcs9-ub-match}
           ID              id-mr-pkcs9CaseIgnoreMatch
   }"

end Crypto.Pieces.Rfc2985
