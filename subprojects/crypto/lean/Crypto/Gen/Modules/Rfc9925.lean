/-!
# The modules of RFC 9925

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc9925

/-- (RFC 9925, appendix A) -/
def SignatureAlgorithmNone.part1 : String := "   SignatureAlgorithmNone
     { iso(1) identified-organization(3) dod(6) internet(1)
       security(5) mechanisms(5) pkix(7) id-mod(0)
       id-mod-algUnsigned-2025(122) }"

/-- (RFC 9925, appendix A) -/
def SignatureAlgorithmNone.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::=
   BEGIN"

/-- (RFC 9925, appendix A) -/
def SignatureAlgorithmNone.part3 : String := "   IMPORTS
     SIGNATURE-ALGORITHM
     FROM AlgorithmInformation-2009  -- in [RFC5912]
       { iso(1) identified-organization(3) dod(6) internet(1)
         security(5) mechanisms(5) pkix(7) id-mod(0)
         id-mod-algorithmInformation-02(58) }
     ATTRIBUTE
     FROM PKIX-CommonTypes-2009 -- in [RFC5912]
       { iso(1) identified-organization(3) dod(6) internet(1)
         security(5) mechanisms(5) pkix(7) id-mod(0)
         id-mod-pkixCommon-02(57) } ;"

/-- (RFC 9925, appendix A) -/
def SignatureAlgorithmNone.part4 : String := "   -- Unsigned Signature Algorithm"

/-- (RFC 9925, appendix A) -/
def SignatureAlgorithmNone.part5 : String := "   id-alg-unsigned OBJECT IDENTIFIER ::= { iso(1)
      identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) alg(6) 36 }"

/-- (RFC 9925, appendix A) -/
def SignatureAlgorithmNone.part6 : String := "   sa-unsigned SIGNATURE-ALGORITHM ::= {
      IDENTIFIER id-alg-unsigned
      PARAMS ARE absent
   }"

/-- (RFC 9925, appendix A) -/
def SignatureAlgorithmNone.part7 : String := "   id-rdna-unsigned OBJECT IDENTIFIER ::= { iso(1)
      identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) rdna(25) 1 }"

/-- (RFC 9925, appendix A) -/
def SignatureAlgorithmNone.part8 : String := "   at-unsigned ATTRIBUTE ::= {
      TYPE UTF8String (SIZE (0))
      IDENTIFIED BY id-rdna-unsigned
   }"

/-- (RFC 9925, appendix A) -/
def SignatureAlgorithmNone.part9 : String := "   END"

/-- All of it. -/
def SignatureAlgorithmNone : String := "\n\n".intercalate ([SignatureAlgorithmNone.part1, SignatureAlgorithmNone.part2, SignatureAlgorithmNone.part3, SignatureAlgorithmNone.part4, SignatureAlgorithmNone.part5, SignatureAlgorithmNone.part6, SignatureAlgorithmNone.part7, SignatureAlgorithmNone.part8, SignatureAlgorithmNone.part9])

end Crypto.Modules.Rfc9925
