/-!
# What RFC 5639 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc5639

/-- (RFC 5639, 4.1) -/
def section_4_1 : String := "      ecStdCurvesAndGeneration OBJECT IDENTIFIER::= {iso(1)
      identified-organization(3) teletrust(36) algorithm(3) signature-algorithm(3) ecSign(2) 8}"

/-- (RFC 5639, 4.1) -/
def section_4_1'1 : String := "      ellipticCurve OBJECT IDENTIFIER ::= {ecStdCurvesAndGeneration 1}"

/-- (RFC 5639, 4.1) -/
def section_4_1'2 : String := "      versionOne OBJECT IDENTIFIER ::= {ellipticCurve 1}"

/-- (RFC 5639, 4.1) -/
def section_4_1'3.part1 : String := "      brainpoolP160r1 OBJECT IDENTIFIER ::= {versionOne 1}"

/-- (RFC 5639, 4.1) -/
def section_4_1'3.part2 : String := "      brainpoolP160t1 OBJECT IDENTIFIER ::= {versionOne 2}"

/-- (RFC 5639, 4.1) -/
def section_4_1'3.part3 : String := "      brainpoolP192r1 OBJECT IDENTIFIER ::= {versionOne 3}"

/-- (RFC 5639, 4.1) -/
def section_4_1'3.part4 : String := "      brainpoolP192t1 OBJECT IDENTIFIER ::= {versionOne 4}"

/-- (RFC 5639, 4.1) -/
def section_4_1'3.part5 : String := "      brainpoolP224r1 OBJECT IDENTIFIER ::= {versionOne 5}"

/-- (RFC 5639, 4.1) -/
def section_4_1'3.part6 : String := "      brainpoolP224t1 OBJECT IDENTIFIER ::= {versionOne 6}"

/-- (RFC 5639, 4.1) -/
def section_4_1'3.part7 : String := "      brainpoolP256r1 OBJECT IDENTIFIER ::= {versionOne 7}"

/-- (RFC 5639, 4.1) -/
def section_4_1'3.part8 : String := "      brainpoolP256t1 OBJECT IDENTIFIER ::= {versionOne 8}"

/-- (RFC 5639, 4.1) -/
def section_4_1'3.part9 : String := "      brainpoolP320r1 OBJECT IDENTIFIER ::= {versionOne 9}"

/-- (RFC 5639, 4.1) -/
def section_4_1'3.part10 : String := "      brainpoolP320t1 OBJECT IDENTIFIER ::= {versionOne 10}"

/-- (RFC 5639, 4.1) -/
def section_4_1'3.part11 : String := "      brainpoolP384r1 OBJECT IDENTIFIER ::= {versionOne 11}"

/-- (RFC 5639, 4.1) -/
def section_4_1'3.part12 : String := "      brainpoolP384t1 OBJECT IDENTIFIER ::= {versionOne 12}
      brainpoolP512r1 OBJECT IDENTIFIER ::= {versionOne 13}"

/-- (RFC 5639, 4.1) -/
def section_4_1'3.part13 : String := "      brainpoolP512t1 OBJECT IDENTIFIER ::= {versionOne 14}"

/-- All of it. -/
def section_4_1'3 : String := "\n\n".intercalate ([section_4_1'3.part1, section_4_1'3.part2, section_4_1'3.part3, section_4_1'3.part4, section_4_1'3.part5, section_4_1'3.part6, section_4_1'3.part7, section_4_1'3.part8, section_4_1'3.part9, section_4_1'3.part10, section_4_1'3.part11, section_4_1'3.part12, section_4_1'3.part13])

end Crypto.Pieces.Rfc5639
