/-!
# What SEC 2 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Sec2

/-- (SEC 2, A.1) -/
def section_A_1.part1 : String := "Parameters{CURVES:IOSet} ::= CHOICE {
ecParameters ECParameters,
namedCurve CURVES.&id({IOSet}),
implicitCA NULL"

/-- (SEC 2, A.1) -/
def section_A_1.part2 : String := "}"

/-- All of it. -/
def section_A_1 : String := "\n\n".intercalate ([section_A_1.part1, section_A_1.part2])

/-- (SEC 2, A.1) -/
def section_A_1'1.part1 : String := "ECParameters ::= SEQUENCE {
version INTEGER { ecpVer1(1) } (ecpVer1),
fieldID FieldID {{FieldTypes}},
curve Curve,
base ECPoint,
order INTEGER,
cofactor INTEGER OPTIONAL,
..."

/-- (SEC 2, A.1) -/
def section_A_1'1.part2 : String := "}"

/-- All of it. -/
def section_A_1'1 : String := "\n\n".intercalate ([section_A_1'1.part1, section_A_1'1.part2])

/-- (SEC 2, A.2) -/
def section_A_2.part1 : String := "certicom-arc OBJECT IDENTIFIER ::= {
iso(1) identified-organization(3) certicom(132)"

/-- (SEC 2, A.2) -/
def section_A_2.part2 : String := "}"

/-- All of it. -/
def section_A_2 : String := "\n\n".intercalate ([section_A_2.part1, section_A_2.part2])

/-- (SEC 2, A.2) -/
def section_A_2'1.part1 : String := "ansi-X9-62 OBJECT IDENTIFIER ::= {
iso(1) member-body(2) us(840) 10045"

/-- (SEC 2, A.2) -/
def section_A_2'1.part2 : String := "}"

/-- All of it. -/
def section_A_2'1 : String := "\n\n".intercalate ([section_A_2'1.part1, section_A_2'1.part2])

/-- (SEC 2, A.2) -/
def section_A_2'2 : String := "ellipticCurve OBJECT IDENTIFIER ::= { certicom-arc curve(0) }"

/-- (SEC 2, A.2.1) -/
def section_A_2_1.part1 : String := "--
-- Curves over prime-order fields:
--
secp192k1 OBJECT IDENTIFIER ::= { ellipticCurve 31 }
secp192r1 OBJECT IDENTIFIER ::= { ansi-X9-62 curves(3) prime(1) 1 }"

/-- (SEC 2, A.2.1) -/
def section_A_2_1.part2 : String := "secp224k1 OBJECT IDENTIFIER ::= { ellipticCurve 32 }
secp224r1 OBJECT IDENTIFIER ::= { ellipticCurve 33 }
secp256k1 OBJECT IDENTIFIER ::= { ellipticCurve 10 }
secp256r1 OBJECT IDENTIFIER ::= { ansi-X9-62 curves(3) prime(1) 7 }"

/-- (SEC 2, A.2.1) -/
def section_A_2_1.part3 : String := "secp384r1 OBJECT IDENTIFIER ::= { ellipticCurve 34 }"

/-- (SEC 2, A.2.1) -/
def section_A_2_1.part4 : String := "secp521r1 OBJECT IDENTIFIER ::= { ellipticCurve 35 }"

/-- All of it. -/
def section_A_2_1 : String := "\n\n".intercalate ([section_A_2_1.part1, section_A_2_1.part2, section_A_2_1.part3, section_A_2_1.part4])

/-- (SEC 2, A.2.2) -/
def section_A_2_2.part1 : String := "--
-- Curves over characteristic 2 fields.
--
sect163k1 OBJECT IDENTIFIER ::= { ellipticCurve 1 }
sect163r1 OBJECT IDENTIFIER ::= { ellipticCurve 2 }
sect163r2 OBJECT IDENTIFIER ::= { ellipticCurve 15 }"

/-- (SEC 2, A.2.2) -/
def section_A_2_2.part2 : String := "sect233k1 OBJECT IDENTIFIER ::= { ellipticCurve 26 }
sect233r1 OBJECT IDENTIFIER ::= { ellipticCurve 27 }"

/-- (SEC 2, A.2.2) -/
def section_A_2_2.part3 : String := "sect239k1 OBJECT IDENTIFIER ::= { ellipticCurve 3 }"

/-- (SEC 2, A.2.2) -/
def section_A_2_2.part4 : String := "sect283k1 OBJECT IDENTIFIER ::= { ellipticCurve 16 }
sect283r1 OBJECT IDENTIFIER ::= { ellipticCurve 17 }"

/-- (SEC 2, A.2.2) -/
def section_A_2_2.part5 : String := "sect409k1 OBJECT IDENTIFIER ::= { ellipticCurve 36 }
sect409r1 OBJECT IDENTIFIER ::= { ellipticCurve 37 }"

/-- (SEC 2, A.2.2) -/
def section_A_2_2.part6 : String := "sect571k1 OBJECT IDENTIFIER ::= { ellipticCurve 38 }
sect571r1 OBJECT IDENTIFIER ::= { ellipticCurve 39 }"

/-- All of it. -/
def section_A_2_2 : String := "\n\n".intercalate ([section_A_2_2.part1, section_A_2_2.part2, section_A_2_2.part3, section_A_2_2.part4, section_A_2_2.part5, section_A_2_2.part6])

/-- (SEC 2, A.2.3) -/
def section_A_2_3.part1 : String := "SECGCurveNames CURVES ::= {
-- Curves over prime-order fields:
{ ID secp192k1 } |
{ ID secp192r1 } |
{ ID secp224k1 } |
{ ID secp224r1 } |
{ ID secp256k1 } |
{ ID secp256r1 } |
{ ID secp384r1 } |
{ ID secp521r1 } |
-- Curves over characteristic 2 fields:
{ ID sect163k1 } |
{ ID sect163r1 } |
{ ID sect163r2 } |
{ ID sect233k1 } |
{ ID sect233r1 } |
{ ID sect239k1 } |
{ ID sect283k1 } |
{ ID sect283r1 } |
{ ID sect409k1 } |
{ ID sect409r1 } |
{ ID sect571k1 } |
{ ID sect571r1 } ,
..."

/-- (SEC 2, A.2.3) -/
def section_A_2_3.part2 : String := "}"

/-- All of it. -/
def section_A_2_3 : String := "\n\n".intercalate ([section_A_2_3.part1, section_A_2_3.part2])

/-- (SEC 2, A.2.3) -/
def section_A_2_3'1 : String := "CURVES ::= CLASS {
&curve-id OBJECT IDENTIFIER UNIQUE
} WITH SYNTAX { ID &curve-id }"

end Crypto.Pieces.Sec2
