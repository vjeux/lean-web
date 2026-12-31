/-!
# What RFC 9345 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc9345

/-- (RFC 9345, 4.2) -/
def section_4_2.part1 : String := "       ext-delegationUsage EXTENSION  ::= {
           SYNTAX DelegationUsage IDENTIFIED BY id-pe-delegationUsage
       }"

/-- (RFC 9345, 4.2) -/
def section_4_2.part2 : String := "       DelegationUsage ::= NULL"

/-- (RFC 9345, 4.2) -/
def section_4_2.part3 : String := "       id-pe-delegationUsage OBJECT IDENTIFIER ::=
           { iso(1) identified-organization(3) dod(6) internet(1)
             private(4) enterprise(1) id-cloudflare(44363) 44 }"

/-- All of it. -/
def section_4_2 : String := "\n\n".intercalate ([section_4_2.part1, section_4_2.part2, section_4_2.part3])

end Crypto.Pieces.Rfc9345
