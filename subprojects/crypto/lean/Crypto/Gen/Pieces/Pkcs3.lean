/-!
# What PKCS #3 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Pkcs3

/-- (PKCS #3, 9) -/
def section_9 : String := "pkcs-3 OBJECT IDENTIFIER ::=
{ iso(1) member-body(2) us(840) rsadsi(113549)
pkcs(1) 3 }"

/-- (PKCS #3, 9) -/
def section_9'1 : String := "dhKeyAgreement OBJECT IDENTIFIER ::= { pkcs-3 1 }"

/-- (PKCS #3, 9) -/
def section_9'2 : String := "DHParameter ::= SEQUENCE {
prime INTEGER, -- p
base INTEGER, -- g
privateValueLength INTEGER OPTIONAL }"

end Crypto.Pieces.Pkcs3
