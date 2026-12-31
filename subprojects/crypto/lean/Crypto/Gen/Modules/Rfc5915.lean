/-!
# The modules of RFC 5915

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc5915

/-- (RFC 5915, appendix A, erratum 3962) -/
def ECPrivateKey.part1 : String := "   ECPrivateKey { iso(1) identified-organization(3) dod(6)
     internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
     id-mod-ecprivateKey(65) }"

/-- (RFC 5915, appendix A, erratum 3962) -/
def ECPrivateKey.part2 : String := "   DEFINITIONS EXPLICIT TAGS ::="

/-- (RFC 5915, appendix A, erratum 3962) -/
def ECPrivateKey.part3 : String := "   BEGIN"

/-- (RFC 5915, appendix A, erratum 3962) -/
def ECPrivateKey.part4 : String := "   -- EXPORTS ALL;"

/-- (RFC 5915, appendix A, erratum 3962) -/
def ECPrivateKey.part5 : String := "   IMPORTS"

/-- (RFC 5915, appendix A, erratum 3962) -/
def ECPrivateKey.part6 : String := "   -- FROM New PKIX ASN.1 [RFC5912]"

/-- (RFC 5915, appendix A, erratum 3962) -/
def ECPrivateKey.part7 : String := "   ECParameters, NamedCurve
     FROM PKIXAlgs-2009
       { iso(1) identified-organization(3) dod(6) internet(1)
         security(5) mechanisms(5) pkix(7) id-mod(0)
         id-mod-pkix1-algorithms2008-02(56) }"

/-- (RFC 5915, appendix A, erratum 3962) -/
def ECPrivateKey.part8 : String := "   ;"

/-- (RFC 5915, appendix A, erratum 3962) -/
def ECPrivateKey.part9 : String := "   ECPrivateKey ::= SEQUENCE {
     version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
     privateKey     OCTET STRING,
     parameters [0] ECParameters OPTIONAL,
     publicKey  [1] BIT STRING OPTIONAL
   }"

/-- (RFC 5915, appendix A, erratum 3962) -/
def ECPrivateKey.part10 : String := "   END"

/-- All of it. -/
def ECPrivateKey : String := "\n\n".intercalate ([ECPrivateKey.part1, ECPrivateKey.part2, ECPrivateKey.part3, ECPrivateKey.part4, ECPrivateKey.part5, ECPrivateKey.part6, ECPrivateKey.part7, ECPrivateKey.part8, ECPrivateKey.part9, ECPrivateKey.part10])

end Crypto.Modules.Rfc5915
