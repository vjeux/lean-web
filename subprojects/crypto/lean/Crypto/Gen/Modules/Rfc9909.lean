/-!
# The modules of RFC 9909

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc9909

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part1 : String := "   X509-SLH-DSA-Module-2025
     { iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0) id-mod-x509-slh-dsa-2025(120) }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::= BEGIN"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part3 : String := "   EXPORTS ALL;"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part4 : String := "   IMPORTS
     PUBLIC-KEY, SIGNATURE-ALGORITHM, SMIME-CAPS
       FROM AlgorithmInformation-2009  -- in [RFC5912]
       { iso(1) identified-organization(3) dod(6) internet(1)
         security(5) mechanisms(5) pkix(7) id-mod(0)
         id-mod-algorithmInformation-02(58) }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part5 : String := "     pk-slh-dsa-sha2-128s, pk-slh-dsa-sha2-128f,
     pk-slh-dsa-sha2-192s, pk-slh-dsa-sha2-192f,
     pk-slh-dsa-sha2-256s, pk-slh-dsa-sha2-256f,
     pk-slh-dsa-shake-128s, pk-slh-dsa-shake-128f,
     pk-slh-dsa-shake-192s, pk-slh-dsa-shake-192f,
     pk-slh-dsa-shake-256s, pk-slh-dsa-shake-256f,
     sa-slh-dsa-sha2-128s, sa-slh-dsa-sha2-128f,
     sa-slh-dsa-sha2-192s, sa-slh-dsa-sha2-192f,
     sa-slh-dsa-sha2-256s, sa-slh-dsa-sha2-256f,
     sa-slh-dsa-shake-128s, sa-slh-dsa-shake-128f,
     sa-slh-dsa-shake-192s, sa-slh-dsa-shake-192f,
     sa-slh-dsa-shake-256s, sa-slh-dsa-shake-256f
       FROM SLH-DSA-Module-2024  -- in [RFC9814]
       { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
         id-smime(16) id-mod(0) id-mod-slh-dsa-2024(81) } ;"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part6 : String := "   --
   -- HashSLH-DSA object identifiers from [CSOR]
   --"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part7 : String := "   nistAlgorithms OBJECT IDENTIFIER ::= { joint-iso-itu-t(2)
     country(16) us(840) organization(1) gov(101) csor(3) 4 }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part8 : String := "   sigAlgs OBJECT IDENTIFIER ::= { nistAlgorithms 3 }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part9 : String := "   id-hash-slh-dsa-sha2-128s-with-sha256 OBJECT IDENTIFIER ::= {
     sigAlgs 35 }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part10 : String := "   id-hash-slh-dsa-sha2-128f-with-sha256 OBJECT IDENTIFIER ::= {
     sigAlgs 36 }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part11 : String := "   id-hash-slh-dsa-sha2-192s-with-sha512 OBJECT IDENTIFIER ::= {
     sigAlgs 37 }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part12 : String := "   id-hash-slh-dsa-sha2-192f-with-sha512 OBJECT IDENTIFIER ::= {
     sigAlgs 38 }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part13 : String := "   id-hash-slh-dsa-sha2-256s-with-sha512 OBJECT IDENTIFIER ::= {
     sigAlgs 39 }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part14 : String := "   id-hash-slh-dsa-sha2-256f-with-sha512 OBJECT IDENTIFIER ::= {
     sigAlgs 40 }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part15 : String := "   id-hash-slh-dsa-shake-128s-with-shake128 OBJECT IDENTIFIER ::= {
     sigAlgs 41 }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part16 : String := "   id-hash-slh-dsa-shake-128f-with-shake128 OBJECT IDENTIFIER ::= {
     sigAlgs 42 }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part17 : String := "   id-hash-slh-dsa-shake-192s-with-shake256 OBJECT IDENTIFIER ::= {
     sigAlgs 43 }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part18 : String := "   id-hash-slh-dsa-shake-192f-with-shake256 OBJECT IDENTIFIER ::= {
     sigAlgs 44 }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part19 : String := "   id-hash-slh-dsa-shake-256s-with-shake256 OBJECT IDENTIFIER ::= {
     sigAlgs 45 }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part20 : String := "   id-hash-slh-dsa-shake-256f-with-shake256 OBJECT IDENTIFIER ::= {
     sigAlgs 46 }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part21 : String := "   --
   -- HashSLH-DSA public key identifiers
   --"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part22 : String := "   pk-hash-slh-dsa-sha2-128s-with-sha256 PUBLIC-KEY ::= {
     IDENTIFIER id-hash-slh-dsa-sha2-128s-with-sha256
     -- KEY no ASN.1 wrapping --
     CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
     -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part23 : String := "   pk-hash-slh-dsa-sha2-128f-with-sha256 PUBLIC-KEY ::= {
     IDENTIFIER id-hash-slh-dsa-sha2-128f-with-sha256
     -- KEY no ASN.1 wrapping --
     CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
     -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part24 : String := "   pk-hash-slh-dsa-sha2-192s-with-sha512 PUBLIC-KEY ::= {
     IDENTIFIER id-hash-slh-dsa-sha2-192s-with-sha512
     -- KEY no ASN.1 wrapping --
     CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
     -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part25 : String := "   pk-hash-slh-dsa-sha2-192f-with-sha512 PUBLIC-KEY ::= {
     IDENTIFIER id-hash-slh-dsa-sha2-192f-with-sha512
     -- KEY no ASN.1 wrapping --
     CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
     -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part26 : String := "   pk-hash-slh-dsa-sha2-256s-with-sha512 PUBLIC-KEY ::= {
     IDENTIFIER id-hash-slh-dsa-sha2-256s-with-sha512
     -- KEY no ASN.1 wrapping --
     CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
     -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part27 : String := "   pk-hash-slh-dsa-sha2-256f-with-sha512 PUBLIC-KEY ::= {
     IDENTIFIER id-hash-slh-dsa-sha2-256f-with-sha512
     -- KEY no ASN.1 wrapping --
     CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
     -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part28 : String := "   pk-hash-slh-dsa-shake-128s-with-shake128 PUBLIC-KEY ::= {
     IDENTIFIER id-hash-slh-dsa-shake-128s-with-shake128
     -- KEY no ASN.1 wrapping --
     CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
     -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part29 : String := "   pk-hash-slh-dsa-shake-128f-with-shake128 PUBLIC-KEY ::= {
     IDENTIFIER id-hash-slh-dsa-shake-128f-with-shake128
     -- KEY no ASN.1 wrapping --
     CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
     -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part30 : String := "   pk-hash-slh-dsa-shake-192s-with-shake256 PUBLIC-KEY ::= {
     IDENTIFIER id-hash-slh-dsa-shake-192s-with-shake256
     -- KEY no ASN.1 wrapping --
     CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
     -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part31 : String := "   pk-hash-slh-dsa-shake-192f-with-shake256 PUBLIC-KEY ::= {
     IDENTIFIER id-hash-slh-dsa-shake-192f-with-shake256
     -- KEY no ASN.1 wrapping --
     CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
     -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part32 : String := "   pk-hash-slh-dsa-shake-256s-with-shake256 PUBLIC-KEY ::= {
     IDENTIFIER id-hash-slh-dsa-shake-256s-with-shake256
     -- KEY no ASN.1 wrapping --
     CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
     -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part33 : String := "   pk-hash-slh-dsa-shake-256f-with-shake256 PUBLIC-KEY ::= {
     IDENTIFIER id-hash-slh-dsa-shake-256f-with-shake256
     -- KEY no ASN.1 wrapping --
     CERT-KEY-USAGE
         { digitalSignature, nonRepudiation, keyCertSign, cRLSign }
     -- PRIVATE-KEY no ASN.1 wrapping -- }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part34 : String := "   --
   -- HashSLH-DSA signature algorithm identifiers
   --"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part35 : String := "   sa-hash-slh-dsa-sha2-128s-with-sha256 SIGNATURE-ALGORITHM ::= {
     IDENTIFIER id-hash-slh-dsa-sha2-128s-with-sha256
     PARAMS ARE absent
     PUBLIC-KEYS { pk-hash-slh-dsa-sha2-128s-with-sha256 }
     SMIME-CAPS {
       IDENTIFIED BY id-hash-slh-dsa-sha2-128s-with-sha256 } }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part36 : String := "   sa-hash-slh-dsa-sha2-128f-with-sha256 SIGNATURE-ALGORITHM ::= {
     IDENTIFIER id-hash-slh-dsa-sha2-128f-with-sha256
     PARAMS ARE absent
     PUBLIC-KEYS { pk-hash-slh-dsa-sha2-128f-with-sha256 }
     SMIME-CAPS {
       IDENTIFIED BY id-hash-slh-dsa-sha2-128f-with-sha256 } }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part37 : String := "   sa-hash-slh-dsa-sha2-192s-with-sha512 SIGNATURE-ALGORITHM ::= {
     IDENTIFIER id-hash-slh-dsa-sha2-192s-with-sha512
     PARAMS ARE absent
     PUBLIC-KEYS { pk-hash-slh-dsa-sha2-192s-with-sha512 }
     SMIME-CAPS {
       IDENTIFIED BY id-hash-slh-dsa-sha2-192s-with-sha512 } }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part38 : String := "   sa-hash-slh-dsa-sha2-192f-with-sha512 SIGNATURE-ALGORITHM ::= {
     IDENTIFIER id-hash-slh-dsa-sha2-192f-with-sha512
     PARAMS ARE absent
     PUBLIC-KEYS { pk-hash-slh-dsa-sha2-192f-with-sha512 }
     SMIME-CAPS {
       IDENTIFIED BY id-hash-slh-dsa-sha2-192f-with-sha512 } }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part39 : String := "   sa-hash-slh-dsa-sha2-256s-with-sha512 SIGNATURE-ALGORITHM ::= {
     IDENTIFIER id-hash-slh-dsa-sha2-256s-with-sha512
     PARAMS ARE absent
     PUBLIC-KEYS { pk-hash-slh-dsa-sha2-256s-with-sha512 }
     SMIME-CAPS {
       IDENTIFIED BY id-hash-slh-dsa-sha2-256s-with-sha512 } }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part40 : String := "   sa-hash-slh-dsa-sha2-256f-with-sha512 SIGNATURE-ALGORITHM ::= {
     IDENTIFIER id-hash-slh-dsa-sha2-256f-with-sha512
     PARAMS ARE absent
     PUBLIC-KEYS { pk-hash-slh-dsa-sha2-256f-with-sha512 }
     SMIME-CAPS {
       IDENTIFIED BY id-hash-slh-dsa-sha2-256f-with-sha512 } }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part41 : String := "   sa-hash-slh-dsa-shake-128s-with-shake128 SIGNATURE-ALGORITHM ::= {
     IDENTIFIER id-hash-slh-dsa-shake-128s-with-shake128
     PARAMS ARE absent
     PUBLIC-KEYS { pk-hash-slh-dsa-shake-128s-with-shake128 }
     SMIME-CAPS {
       IDENTIFIED BY id-hash-slh-dsa-shake-128s-with-shake128 } }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part42 : String := "   sa-hash-slh-dsa-shake-128f-with-shake128 SIGNATURE-ALGORITHM ::= {
     IDENTIFIER id-hash-slh-dsa-shake-128f-with-shake128
     PARAMS ARE absent
     PUBLIC-KEYS { pk-hash-slh-dsa-shake-128f-with-shake128 }
     SMIME-CAPS {
       IDENTIFIED BY id-hash-slh-dsa-shake-128f-with-shake128 } }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part43 : String := "   sa-hash-slh-dsa-shake-192s-with-shake256 SIGNATURE-ALGORITHM ::= {
     IDENTIFIER id-hash-slh-dsa-shake-192s-with-shake256
     PARAMS ARE absent
     PUBLIC-KEYS { pk-hash-slh-dsa-shake-192s-with-shake256 }
     SMIME-CAPS {
       IDENTIFIED BY id-hash-slh-dsa-shake-192s-with-shake256 } }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part44 : String := "   sa-hash-slh-dsa-shake-192f-with-shake256 SIGNATURE-ALGORITHM ::= {
     IDENTIFIER id-hash-slh-dsa-shake-192f-with-shake256
     PARAMS ARE absent
     PUBLIC-KEYS { pk-hash-slh-dsa-shake-192f-with-shake256 }
     SMIME-CAPS {
       IDENTIFIED BY id-hash-slh-dsa-shake-192f-with-shake256 } }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part45 : String := "   sa-hash-slh-dsa-shake-256s-with-shake256 SIGNATURE-ALGORITHM ::= {
     IDENTIFIER id-hash-slh-dsa-shake-256s-with-shake256
     PARAMS ARE absent
     PUBLIC-KEYS { pk-hash-slh-dsa-shake-256s-with-shake256 }
     SMIME-CAPS {
       IDENTIFIED BY id-hash-slh-dsa-shake-256s-with-shake256 } }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part46 : String := "   sa-hash-slh-dsa-shake-256f-with-shake256 SIGNATURE-ALGORITHM ::= {
     IDENTIFIER id-hash-slh-dsa-shake-256f-with-shake256
     PARAMS ARE absent
     PUBLIC-KEYS { pk-hash-slh-dsa-shake-256f-with-shake256 }
     SMIME-CAPS {
       IDENTIFIED BY id-hash-slh-dsa-shake-256f-with-shake256 } }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part47 : String := "   --
   -- Expand SignatureAlgorithms from RFC 5912
   --
   SignatureAlgorithms SIGNATURE-ALGORITHM ::= {
     sa-slh-dsa-sha2-128s |
     sa-slh-dsa-sha2-128f |
     sa-slh-dsa-sha2-192s |
     sa-slh-dsa-sha2-192f |
     sa-slh-dsa-sha2-256s |
     sa-slh-dsa-sha2-256f |
     sa-slh-dsa-shake-128s |
     sa-slh-dsa-shake-128f |
     sa-slh-dsa-shake-192s |
     sa-slh-dsa-shake-192f |
     sa-slh-dsa-shake-256s |
     sa-slh-dsa-shake-256f |
     sa-hash-slh-dsa-sha2-128s-with-sha256 |
     sa-hash-slh-dsa-sha2-128f-with-sha256 |
     sa-hash-slh-dsa-sha2-192s-with-sha512 |
     sa-hash-slh-dsa-sha2-192f-with-sha512 |
     sa-hash-slh-dsa-sha2-256s-with-sha512 |
     sa-hash-slh-dsa-sha2-256f-with-sha512 |
     sa-hash-slh-dsa-shake-128s-with-shake128 |
     sa-hash-slh-dsa-shake-128f-with-shake128 |
     sa-hash-slh-dsa-shake-192s-with-shake256 |
     sa-hash-slh-dsa-shake-192f-with-shake256 |
     sa-hash-slh-dsa-shake-256s-with-shake256 |
     sa-hash-slh-dsa-shake-256f-with-shake256,
     ... }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part48 : String := "   SMimeCaps SMIME-CAPS ::= {
     sa-slh-dsa-sha2-128s.&smimeCaps |
     sa-slh-dsa-sha2-128f.&smimeCaps |
     sa-slh-dsa-sha2-192s.&smimeCaps |
     sa-slh-dsa-sha2-192f.&smimeCaps |
     sa-slh-dsa-sha2-256s.&smimeCaps |
     sa-slh-dsa-sha2-256f.&smimeCaps |
     sa-slh-dsa-shake-128s.&smimeCaps |
     sa-slh-dsa-shake-128f.&smimeCaps |
     sa-slh-dsa-shake-192s.&smimeCaps |
     sa-slh-dsa-shake-192f.&smimeCaps |
     sa-slh-dsa-shake-256s.&smimeCaps |
     sa-slh-dsa-shake-256f.&smimeCaps |
     sa-hash-slh-dsa-sha2-128s-with-sha256.&smimeCaps |
     sa-hash-slh-dsa-sha2-128f-with-sha256.&smimeCaps |
     sa-hash-slh-dsa-sha2-192s-with-sha512.&smimeCaps |
     sa-hash-slh-dsa-sha2-192f-with-sha512.&smimeCaps |
     sa-hash-slh-dsa-sha2-256s-with-sha512.&smimeCaps |
     sa-hash-slh-dsa-sha2-256f-with-sha512.&smimeCaps |
     sa-hash-slh-dsa-shake-128s-with-shake128.&smimeCaps |
     sa-hash-slh-dsa-shake-128f-with-shake128.&smimeCaps |
     sa-hash-slh-dsa-shake-192s-with-shake256.&smimeCaps |
     sa-hash-slh-dsa-shake-192f-with-shake256.&smimeCaps |
     sa-hash-slh-dsa-shake-256s-with-shake256.&smimeCaps |
     sa-hash-slh-dsa-shake-256f-with-shake256.&smimeCaps,
     ... }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part49 : String := "   --
   -- Expand PublicKeyAlgorithms from RFC 5912
   --
   PublicKeyAlgorithms PUBLIC-KEY ::= {
     pk-slh-dsa-sha2-128s |
     pk-slh-dsa-sha2-128f |
     pk-slh-dsa-sha2-192s |
     pk-slh-dsa-sha2-192f |
     pk-slh-dsa-sha2-256s |
     pk-slh-dsa-sha2-256f |
     pk-slh-dsa-shake-128s |
     pk-slh-dsa-shake-128f |
     pk-slh-dsa-shake-192s |
     pk-slh-dsa-shake-192f |
     pk-slh-dsa-shake-256s |
     pk-slh-dsa-shake-256f |
     pk-hash-slh-dsa-sha2-128s-with-sha256 |
     pk-hash-slh-dsa-sha2-128f-with-sha256 |
     pk-hash-slh-dsa-sha2-192s-with-sha512 |
     pk-hash-slh-dsa-sha2-192f-with-sha512 |
     pk-hash-slh-dsa-sha2-256s-with-sha512 |
     pk-hash-slh-dsa-sha2-256f-with-sha512 |
     pk-hash-slh-dsa-shake-128s-with-shake128 |
     pk-hash-slh-dsa-shake-128f-with-shake128 |
     pk-hash-slh-dsa-shake-192s-with-shake256 |
     pk-hash-slh-dsa-shake-192f-with-shake256 |
     pk-hash-slh-dsa-shake-256s-with-shake256 |
     pk-hash-slh-dsa-shake-256f-with-shake256,
      ... }"

/-- (RFC 9909, appendix A) -/
def X509_SLH_DSA_Module_2025.part50 : String := "   END"

/-- All of it. -/
def X509_SLH_DSA_Module_2025 : String := "\n\n".intercalate ([X509_SLH_DSA_Module_2025.part1, X509_SLH_DSA_Module_2025.part2, X509_SLH_DSA_Module_2025.part3, X509_SLH_DSA_Module_2025.part4, X509_SLH_DSA_Module_2025.part5, X509_SLH_DSA_Module_2025.part6, X509_SLH_DSA_Module_2025.part7, X509_SLH_DSA_Module_2025.part8, X509_SLH_DSA_Module_2025.part9, X509_SLH_DSA_Module_2025.part10, X509_SLH_DSA_Module_2025.part11, X509_SLH_DSA_Module_2025.part12, X509_SLH_DSA_Module_2025.part13, X509_SLH_DSA_Module_2025.part14, X509_SLH_DSA_Module_2025.part15, X509_SLH_DSA_Module_2025.part16, X509_SLH_DSA_Module_2025.part17, X509_SLH_DSA_Module_2025.part18, X509_SLH_DSA_Module_2025.part19, X509_SLH_DSA_Module_2025.part20, X509_SLH_DSA_Module_2025.part21, X509_SLH_DSA_Module_2025.part22, X509_SLH_DSA_Module_2025.part23, X509_SLH_DSA_Module_2025.part24, X509_SLH_DSA_Module_2025.part25, X509_SLH_DSA_Module_2025.part26, X509_SLH_DSA_Module_2025.part27, X509_SLH_DSA_Module_2025.part28, X509_SLH_DSA_Module_2025.part29, X509_SLH_DSA_Module_2025.part30, X509_SLH_DSA_Module_2025.part31, X509_SLH_DSA_Module_2025.part32, X509_SLH_DSA_Module_2025.part33, X509_SLH_DSA_Module_2025.part34, X509_SLH_DSA_Module_2025.part35, X509_SLH_DSA_Module_2025.part36, X509_SLH_DSA_Module_2025.part37, X509_SLH_DSA_Module_2025.part38, X509_SLH_DSA_Module_2025.part39, X509_SLH_DSA_Module_2025.part40, X509_SLH_DSA_Module_2025.part41, X509_SLH_DSA_Module_2025.part42, X509_SLH_DSA_Module_2025.part43, X509_SLH_DSA_Module_2025.part44, X509_SLH_DSA_Module_2025.part45, X509_SLH_DSA_Module_2025.part46, X509_SLH_DSA_Module_2025.part47, X509_SLH_DSA_Module_2025.part48, X509_SLH_DSA_Module_2025.part49, X509_SLH_DSA_Module_2025.part50])

end Crypto.Modules.Rfc9909
