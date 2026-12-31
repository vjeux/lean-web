/-!
# The modules of RFC 9881

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc9881

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part1 : String := "   X509-ML-DSA-2025
   { iso(1) identified-organization(3) dod(6)
     internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
     id-mod-x509-ml-dsa-2025(119) }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::= BEGIN"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part3 : String := "   EXPORTS ALL;"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part4 : String := "   IMPORTS"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part5 : String := "    PUBLIC-KEY, SIGNATURE-ALGORITHM
      FROM AlgorithmInformation-2009  -- [RFC 5912]
        { iso(1) identified-organization(3) dod(6) internet(1)
          security(5) mechanisms(5) pkix(7) id-mod(0)
          id-mod-algorithmInformation-02(58) } ;"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part6 : String := "   --
   -- ML-DSA Identifiers
   --"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part7 : String := "   nistAlgorithms OBJECT IDENTIFIER ::= { joint-iso-itu-t(2)
     country(16) us(840) organization(1) gov(101) csor(3)
     nistAlgorithm(4) }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part8 : String := "   sigAlgs OBJECT IDENTIFIER ::= { nistAlgorithms 3 }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part9 : String := "   id-ml-dsa-44 OBJECT IDENTIFIER ::= { sigAlgs 17 }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part10 : String := "   id-ml-dsa-65 OBJECT IDENTIFIER ::= { sigAlgs 18 }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part11 : String := "   id-ml-dsa-87 OBJECT IDENTIFIER ::= { sigAlgs 19 }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part12 : String := "   --
   -- Public Key Algorithms
   --"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part13 : String := "   PublicKeys PUBLIC-KEY ::= {
     -- This expands PublicKeys from [RFC 5912]
     pk-ml-dsa-44 |
     pk-ml-dsa-65 |
     pk-ml-dsa-87,
     ...
   }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part14 : String := "   --
   -- ML-DSA Public Keys
   --"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part15 : String := "   pk-ml-dsa-44 PUBLIC-KEY ::= {
     IDENTIFIER id-ml-dsa-44
     -- KEY no ASN.1 wrapping; 1312 octets --
     PARAMS ARE absent
     CERT-KEY-USAGE { digitalSignature, nonRepudiation,
                      keyCertSign, cRLSign }
     PRIVATE-KEY ML-DSA-44-PrivateKey
     }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part16 : String := "   ML-DSA-44-PrivateKey ::= CHOICE {
     seed [0] OCTET STRING (SIZE (32)),
     expandedKey OCTET STRING (SIZE (2560)),
     both SEQUENCE {
         seed OCTET STRING (SIZE (32)),
         expandedKey OCTET STRING (SIZE (2560))
         }
     }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part17 : String := "   pk-ml-dsa-65 PUBLIC-KEY ::= {
     IDENTIFIER id-ml-dsa-65
     -- KEY no ASN.1 wrapping; 1952 octets --
     PARAMS ARE absent
     CERT-KEY-USAGE { digitalSignature, nonRepudiation,
                      keyCertSign, cRLSign }
     PRIVATE-KEY ML-DSA-65-PrivateKey
     }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part18 : String := "   ML-DSA-65-PrivateKey ::= CHOICE {
     seed [0] OCTET STRING (SIZE (32)),
     expandedKey OCTET STRING (SIZE (4032)),
     both SEQUENCE {
         seed OCTET STRING (SIZE (32)),
         expandedKey OCTET STRING (SIZE (4032))
         }
     }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part19 : String := "   pk-ml-dsa-87 PUBLIC-KEY ::= {
     IDENTIFIER id-ml-dsa-87
     -- KEY no ASN.1 wrapping; 2592 octets --
     PARAMS ARE absent
     CERT-KEY-USAGE { digitalSignature, nonRepudiation,
                       keyCertSign, cRLSign }
     PRIVATE-KEY ML-DSA-87-PrivateKey
     }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part20 : String := "   ML-DSA-87-PrivateKey ::= CHOICE {
     seed [0] OCTET STRING (SIZE (32)),
     expandedKey OCTET STRING (SIZE (4896)),
     both SEQUENCE {
         seed OCTET STRING (SIZE (32)),
         expandedKey OCTET STRING (SIZE (4896))
         }
     }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part21 : String := "   ML-DSA-44-PublicKey ::= OCTET STRING (SIZE (1312))"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part22 : String := "   ML-DSA-65-PublicKey ::= OCTET STRING (SIZE (1952))"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part23 : String := "   ML-DSA-87-PublicKey ::= OCTET STRING (SIZE (2592))"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part24 : String := "   --
   -- Signature Algorithms
   --"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part25 : String := "   SignatureAlgorithms SIGNATURE-ALGORITHM ::= {
     -- This expands SignatureAlgorithms from [RFC 5912]
     sa-ml-dsa-44 |
     sa-ml-dsa-65 |
     sa-ml-dsa-87,
     ... }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part26 : String := "   --
   -- ML-DSA Signature Algorithm Identifiers
   --"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part27 : String := "   sa-ml-dsa-44 SIGNATURE-ALGORITHM ::= {
     IDENTIFIER id-ml-dsa-44
     PARAMS ARE absent
     PUBLIC-KEYS { pk-ml-dsa-44 }
     SMIME-CAPS { IDENTIFIED BY id-ml-dsa-44 }
     }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part28 : String := "   sa-ml-dsa-65 SIGNATURE-ALGORITHM ::= {
     IDENTIFIER id-ml-dsa-65
     PARAMS ARE absent
     PUBLIC-KEYS { pk-ml-dsa-65 }
     SMIME-CAPS { IDENTIFIED BY id-ml-dsa-65 }
     }"

/-- (RFC 9881, appendix A, erratum 8699, erratum 8700) -/
def X509_ML_DSA_2025.part29 : String := "   sa-ml-dsa-87 SIGNATURE-ALGORITHM ::= {
     IDENTIFIER id-ml-dsa-87
     PARAMS ARE absent
     PUBLIC-KEYS { pk-ml-dsa-87 }
     SMIME-CAPS { IDENTIFIED BY id-ml-dsa-87 }
     }
   END"

/-- All of it. -/
def X509_ML_DSA_2025 : String := "\n\n".intercalate ([X509_ML_DSA_2025.part1, X509_ML_DSA_2025.part2, X509_ML_DSA_2025.part3, X509_ML_DSA_2025.part4, X509_ML_DSA_2025.part5, X509_ML_DSA_2025.part6, X509_ML_DSA_2025.part7, X509_ML_DSA_2025.part8, X509_ML_DSA_2025.part9, X509_ML_DSA_2025.part10, X509_ML_DSA_2025.part11, X509_ML_DSA_2025.part12, X509_ML_DSA_2025.part13, X509_ML_DSA_2025.part14, X509_ML_DSA_2025.part15, X509_ML_DSA_2025.part16, X509_ML_DSA_2025.part17, X509_ML_DSA_2025.part18, X509_ML_DSA_2025.part19, X509_ML_DSA_2025.part20, X509_ML_DSA_2025.part21, X509_ML_DSA_2025.part22, X509_ML_DSA_2025.part23, X509_ML_DSA_2025.part24, X509_ML_DSA_2025.part25, X509_ML_DSA_2025.part26, X509_ML_DSA_2025.part27, X509_ML_DSA_2025.part28, X509_ML_DSA_2025.part29])

end Crypto.Modules.Rfc9881
