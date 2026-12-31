/-!
# The modules of RFC 9935

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc9935

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part1 : String := "   X509-ML-KEM-2025
   { iso(1) identified-organization(3) dod(6)
     internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
     id-mod-x509-ml-kem-2025(121) }"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::= BEGIN"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part3 : String := "   EXPORTS ALL;"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part4 : String := "   IMPORTS"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part5 : String := "    PUBLIC-KEY
      FROM AlgorithmInformation-2009  -- [RFC 5912]
        { iso(1) identified-organization(3) dod(6) internet(1)
          security(5) mechanisms(5) pkix(7) id-mod(0)
          id-mod-algorithmInformation-02(58) }"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part6 : String := "    KEM-ALGORITHM
      FROM KEMAlgorithmInformation-2023  -- [RFC 9629]
        { iso(1) identified-organization(3) dod(6) internet(1)
          security(5) mechanisms(5) pkix(7) id-mod(0)
          id-mod-kemAlgorithmInformation-2023(109) };"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part7 : String := "   --
   -- ML-KEM Identifiers
   --"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part8 : String := "   nistAlgorithms OBJECT IDENTIFIER ::= { joint-iso-ccitt(2)
     country(16) us(840) organization(1) gov(101) csor(3)
     nistAlgorithm(4) }"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part9 : String := "   kems OBJECT IDENTIFIER ::= { nistAlgorithms 4 }"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part10 : String := "   id-alg-ml-kem-512 OBJECT IDENTIFIER ::= { kems 1 }"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part11 : String := "   id-alg-ml-kem-768 OBJECT IDENTIFIER ::= { kems 2 }"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part12 : String := "   id-alg-ml-kem-1024 OBJECT IDENTIFIER ::= { kems 3 }"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part13 : String := "   --
   -- Public Key Algorithms
   --"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part14 : String := "   PublicKeys PUBLIC-KEY ::= {
     -- This expands PublicKeys from [RFC 5912]
     pk-ml-kem-512 |
     pk-ml-kem-768 |
     pk-ml-kem-1024,
     ...
     }"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part15 : String := "   --
   -- ML-KEM Public Keys
   --"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part16 : String := "   pk-ml-kem-512 PUBLIC-KEY ::= {
     IDENTIFIER id-alg-ml-kem-512
     -- KEY no ASN.1 wrapping; 800 octets --
     PARAMS ARE absent
     CERT-KEY-USAGE { keyEncipherment }
     PRIVATE-KEY ML-KEM-512-PrivateKey
     }"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part17 : String := "   ML-KEM-512-PrivateKey ::= CHOICE {
     seed [0] OCTET STRING (SIZE (64)),
     expandedKey OCTET STRING (SIZE (1632)),
     both SEQUENCE {
         seed OCTET STRING (SIZE (64)),
         expandedKey OCTET STRING (SIZE (1632))
         }
     }"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part18 : String := "   pk-ml-kem-768 PUBLIC-KEY ::= {
     IDENTIFIER id-alg-ml-kem-768
     -- KEY no ASN.1 wrapping; 1184 octets --
     PARAMS ARE absent
     CERT-KEY-USAGE { keyEncipherment }
     PRIVATE-KEY ML-KEM-768-PrivateKey
     }"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part19 : String := "   ML-KEM-768-PrivateKey ::= CHOICE {
     seed [0] OCTET STRING (SIZE (64)),
     expandedKey OCTET STRING (SIZE (2400)),
     both SEQUENCE {
         seed OCTET STRING (SIZE (64)),
         expandedKey OCTET STRING (SIZE (2400))
         }
     }"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part20 : String := "   pk-ml-kem-1024 PUBLIC-KEY ::= {
     IDENTIFIER id-alg-ml-kem-1024
     -- KEY no ASN.1 wrapping; 1568 octets --
     PARAMS ARE absent
     CERT-KEY-USAGE { keyEncipherment }
     PRIVATE-KEY ML-KEM-1024-PrivateKey
     }"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part21 : String := "   ML-KEM-1024-PrivateKey ::= CHOICE {
     seed [0] OCTET STRING (SIZE (64)),
     expandedKey OCTET STRING (SIZE (3168)),
     both SEQUENCE {
         seed OCTET STRING (SIZE (64)),
         expandedKey OCTET STRING (SIZE (3168))
         }
     }"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part22 : String := "   ML-KEM-512-PublicKey ::= OCTET STRING (SIZE (800))"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part23 : String := "   ML-KEM-768-PublicKey ::= OCTET STRING (SIZE (1184))"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part24 : String := "   ML-KEM-1024-PublicKey ::= OCTET STRING (SIZE (1568))"

/-- (RFC 9935, appendix A) -/
def X509_ML_KEM_2025.part25 : String := "   END"

/-- All of it. -/
def X509_ML_KEM_2025 : String := "\n\n".intercalate ([X509_ML_KEM_2025.part1, X509_ML_KEM_2025.part2, X509_ML_KEM_2025.part3, X509_ML_KEM_2025.part4, X509_ML_KEM_2025.part5, X509_ML_KEM_2025.part6, X509_ML_KEM_2025.part7, X509_ML_KEM_2025.part8, X509_ML_KEM_2025.part9, X509_ML_KEM_2025.part10, X509_ML_KEM_2025.part11, X509_ML_KEM_2025.part12, X509_ML_KEM_2025.part13, X509_ML_KEM_2025.part14, X509_ML_KEM_2025.part15, X509_ML_KEM_2025.part16, X509_ML_KEM_2025.part17, X509_ML_KEM_2025.part18, X509_ML_KEM_2025.part19, X509_ML_KEM_2025.part20, X509_ML_KEM_2025.part21, X509_ML_KEM_2025.part22, X509_ML_KEM_2025.part23, X509_ML_KEM_2025.part24, X509_ML_KEM_2025.part25])

end Crypto.Modules.Rfc9935
