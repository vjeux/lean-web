/-!
# What RFC 5480 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc5480

/-- (RFC 5480, 2) -/
def section_2 : String := "     SubjectPublicKeyInfo  ::=  SEQUENCE  {
       algorithm         AlgorithmIdentifier,
       subjectPublicKey  BIT STRING
     }"

/-- (RFC 5480, 2) -/
def section_2'1 : String := "      AlgorithmIdentifier  ::=  SEQUENCE  {
        algorithm   OBJECT IDENTIFIER,
        parameters  ANY DEFINED BY algorithm OPTIONAL
      }"

/-- (RFC 5480, 2.1.1) -/
def section_2_1_1 : String := "     id-ecPublicKey OBJECT IDENTIFIER ::= {
       iso(1) member-body(2) us(840) ansi-X9-62(10045) keyType(2) 1 }"

/-- (RFC 5480, 2.1.1) -/
def section_2_1_1'1 : String := "     ECParameters ::= CHOICE {
       namedCurve         OBJECT IDENTIFIER
       -- implicitCurve   NULL
       -- specifiedCurve  SpecifiedECDomain
     }
       -- implicitCurve and specifiedCurve MUST NOT be used in PKIX.
       -- Details for SpecifiedECDomain can be found in [X9.62].
       -- Any future additions to this CHOICE should be coordinated
       -- with ANSI X9."

/-- (RFC 5480, 2.1.1.1) -/
def section_2_1_1_1.part1 : String := "     secp192r1 OBJECT IDENTIFIER ::= {
       iso(1) member-body(2) us(840) ansi-X9-62(10045) curves(3)
       prime(1) 1 }"

/-- (RFC 5480, 2.1.1.1) -/
def section_2_1_1_1.part2 : String := "     sect163k1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 1 }"

/-- (RFC 5480, 2.1.1.1) -/
def section_2_1_1_1.part3 : String := "     sect163r2 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 15 }"

/-- (RFC 5480, 2.1.1.1) -/
def section_2_1_1_1.part4 : String := "     secp224r1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 33 }"

/-- (RFC 5480, 2.1.1.1) -/
def section_2_1_1_1.part5 : String := "     sect233k1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 26 }"

/-- (RFC 5480, 2.1.1.1) -/
def section_2_1_1_1.part6 : String := "     sect233r1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 27 }"

/-- (RFC 5480, 2.1.1.1) -/
def section_2_1_1_1.part7 : String := "     secp256r1 OBJECT IDENTIFIER ::= {
       iso(1) member-body(2) us(840) ansi-X9-62(10045) curves(3)
       prime(1) 7 }"

/-- (RFC 5480, 2.1.1.1) -/
def section_2_1_1_1.part8 : String := "     sect283k1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 16 }"

/-- (RFC 5480, 2.1.1.1) -/
def section_2_1_1_1.part9 : String := "     sect283r1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 17 }"

/-- (RFC 5480, 2.1.1.1) -/
def section_2_1_1_1.part10 : String := "     secp384r1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 34 }"

/-- (RFC 5480, 2.1.1.1) -/
def section_2_1_1_1.part11 : String := "     sect409k1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 36 }"

/-- (RFC 5480, 2.1.1.1) -/
def section_2_1_1_1.part12 : String := "     sect409r1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 37 }"

/-- (RFC 5480, 2.1.1.1) -/
def section_2_1_1_1.part13 : String := "     secp521r1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 35 }"

/-- (RFC 5480, 2.1.1.1) -/
def section_2_1_1_1.part14 : String := "     sect571k1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 38 }"

/-- (RFC 5480, 2.1.1.1) -/
def section_2_1_1_1.part15 : String := "     sect571r1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 39 }"

/-- All of it. -/
def section_2_1_1_1 : String := "\n\n".intercalate ([section_2_1_1_1.part1, section_2_1_1_1.part2, section_2_1_1_1.part3, section_2_1_1_1.part4, section_2_1_1_1.part5, section_2_1_1_1.part6, section_2_1_1_1.part7, section_2_1_1_1.part8, section_2_1_1_1.part9, section_2_1_1_1.part10, section_2_1_1_1.part11, section_2_1_1_1.part12, section_2_1_1_1.part13, section_2_1_1_1.part14, section_2_1_1_1.part15])

/-- (RFC 5480, 2.1.2) -/
def section_2_1_2 : String := "     id-ecDH OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) schemes(1)
       ecdh(12) }"

/-- (RFC 5480, 2.1.2) -/
def section_2_1_2'1 : String := "     id-ecMQV OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) schemes(1)
       ecmqv(13) }"

/-- (RFC 5480, 2.2) -/
def section_2_2 : String := "     ECPoint ::= OCTET STRING"

end Crypto.Pieces.Rfc5480
