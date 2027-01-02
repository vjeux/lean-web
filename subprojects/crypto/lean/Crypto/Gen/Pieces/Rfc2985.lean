/-!
# What RFC 2985 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc2985

/-- (RFC 2985, 5.3.1) -/
def section_5_3_1.part1 : String := "   contentType ATTRIBUTE ::= {
           WITH SYNTAX ContentType
           EQUALITY MATCHING RULE objectIdentifierMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-contentType
   }"

/-- (RFC 2985, 5.3.1) -/
def section_5_3_1.part2 : String := "   ContentType ::= OBJECT IDENTIFIER"

/-- All of it. -/
def section_5_3_1 : String := "\n\n".intercalate ([section_5_3_1.part1, section_5_3_1.part2])

/-- (RFC 2985, 5.3.2) -/
def section_5_3_2.part1 : String := "   messageDigest ATTRIBUTE ::= {
           WITH SYNTAX MessageDigest
           EQUALITY MATCHING RULE octetStringMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-messageDigest
   }"

/-- (RFC 2985, 5.3.2) -/
def section_5_3_2.part2 : String := "   MessageDigest ::= OCTET STRING"

/-- All of it. -/
def section_5_3_2 : String := "\n\n".intercalate ([section_5_3_2.part1, section_5_3_2.part2])

/-- (RFC 2985, 5.3.3) -/
def section_5_3_3.part1 : String := "   signingTime ATTRIBUTE ::= {
           WITH SYNTAX SigningTime
           EQUALITY MATCHING RULE signingTimeMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-signingTime
   }"

/-- (RFC 2985, 5.3.3) -/
def section_5_3_3.part2 : String := "   SigningTime ::= Time -- imported from ISO/IEC 9594-8"

/-- All of it. -/
def section_5_3_3 : String := "\n\n".intercalate ([section_5_3_3.part1, section_5_3_3.part2])

/-- (RFC 2985, 5.3.4) -/
def section_5_3_4.part1 : String := "   randomNonce ATTRIBUTE ::= {
           WITH SYNTAX RandomNonce
           EQUALITY MATCHING RULE octetStringMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-randomNonce
   }"

/-- (RFC 2985, 5.3.4) -/
def section_5_3_4.part2 : String := "   RandomNonce ::= OCTET STRING (SIZE(4..MAX))"

/-- All of it. -/
def section_5_3_4 : String := "\n\n".intercalate ([section_5_3_4.part1, section_5_3_4.part2])

/-- (RFC 2985, 5.3.5) -/
def section_5_3_5.part1 : String := "   sequenceNumber ATTRIBUTE ::= {
           WITH SYNTAX SequenceNumber
           EQUALITY MATCHING RULE integerMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-sequenceNumber
   }"

/-- (RFC 2985, 5.3.5) -/
def section_5_3_5.part2 : String := "   SequenceNumber ::= INTEGER (1..MAX)"

/-- All of it. -/
def section_5_3_5 : String := "\n\n".intercalate ([section_5_3_5.part1, section_5_3_5.part2])

/-- (RFC 2985, 5.3.6) -/
def section_5_3_6 : String := "   counterSignature ATTRIBUTE ::= {
           WITH SYNTAX SignerInfo
           ID pkcs-9-at-counterSignature
   }"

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

/-- (RFC 2985, 5.6.1) -/
def section_5_6_1 : String := "   signingDescription ATTRIBUTE ::= {
           WITH SYNTAX DirectoryString {pkcs-9-ub-signingDescription}
           EQUALITY MATCHING RULE caseIgnoreMatch
           SINGLE VALUE TRUE
           ID pkcs-9-at-signingDescription
   }"

/-- (RFC 2985, 5.6.2) -/
def section_5_6_2.part1 : String := "   smimeCapabilities ATTRIBUTE ::= {
           WITH SYNTAX SMIMECapabilities
           SINGLE VALUE
           ID pkcs-9-at-smimeCapabilities
   }"

/-- (RFC 2985, 5.6.2) -/
def section_5_6_2.part2 : String := "   SMIMECapabilities ::= SEQUENCE OF SMIMECapability"

/-- (RFC 2985, 5.6.2) -/
def section_5_6_2.part3 : String := "   SMIMECapability ::= SEQUENCE {
           algorithm  ALGORITHM.&id ({SMIMEv3Algorithms}),
           parameters ALGORITHM.&Type ({SMIMEv3Algorithms}{@algorithm})
   }"

/-- (RFC 2985, 5.6.2) -/
def section_5_6_2.part4 : String := "   SMIMEv3Algorithms ALGORITHM ::= {... -- See RFC 2633 -- }"

/-- All of it. -/
def section_5_6_2 : String := "\n\n".intercalate ([section_5_6_2.part1, section_5_6_2.part2, section_5_6_2.part3, section_5_6_2.part4])

/-- (RFC 2985, 6.1) -/
def section_6_1 : String := "   pkcs9CaseIgnoreMatch MATCHING-RULE ::= {
           SYNTAX  PKCS9String {pkcs9-ub-match}
           ID              id-mr-pkcs9CaseIgnoreMatch
   }"

end Crypto.Pieces.Rfc2985
