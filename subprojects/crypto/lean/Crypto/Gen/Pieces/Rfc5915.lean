/-!
# What RFC 5915 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc5915

/-- (see RFC 5915, 3, erratum 3962) -/
def section_3 : String := "   ECPrivateKey ::= SEQUENCE {
     version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
     privateKey     OCTET STRING,
     parameters [0] ECParameters OPTIONAL,
     publicKey  [1] BIT STRING OPTIONAL
   }"

end Crypto.Pieces.Rfc5915
