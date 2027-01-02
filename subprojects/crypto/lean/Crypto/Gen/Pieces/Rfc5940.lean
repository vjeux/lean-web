/-!
# What RFC 5940 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc5940

/-- (RFC 5940, 2) -/
def section_2.part1 : String := "   RevocationInfoChoices ::= SET OF RevocationInfoChoice"

/-- (RFC 5940, 2) -/
def section_2.part2 : String := "   RevocationInfoChoice ::= CHOICE {
     crl        CertificateList,
     other  [1] IMPLICIT OtherRevocationInfoFormat }"

/-- (RFC 5940, 2) -/
def section_2.part3 : String := "   OtherRevocationInfoFormat ::= SEQUENCE {
     otherRevInfoFormat  OBJECT IDENTIFIER,
     otherRevInfo        ANY DEFINED BY otherRevInfoFormat }"

/-- All of it. -/
def section_2 : String := "\n\n".intercalate ([section_2.part1, section_2.part2, section_2.part3])

/-- (RFC 5940, 2) -/
def section_2'1 : String := "   id-ri OBJECT IDENTIFIER ::= { iso(1) identified-organization(3)
     dod(6) internet(1) security(5) mechanisms(5) pkix(7) ri(16) }"

/-- (RFC 5940, 3) -/
def section_3 : String := "   id-ri-ocsp-response OBJECT IDENTIFIER ::= { id-ri 2 }"

/-- (RFC 5940, 4) -/
def section_4 : String := "   id-ri-scvp OBJECT IDENTIFIER ::= { id-ri 4 }"

/-- (RFC 5940, 4) -/
def section_4'1 : String := "   SCVPReqRes ::= SEQUENCE {
     request  [0] EXPLICIT ContentInfo OPTIONAL,
     response     ContentInfo }"

end Crypto.Pieces.Rfc5940
