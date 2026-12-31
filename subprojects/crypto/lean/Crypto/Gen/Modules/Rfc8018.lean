/-!
# The modules of RFC 8018

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc8018

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part1 : String := "   PKCS5v2-1 {
      iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-5(5)
      modules(16) pkcs5v2-1(2)
   }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part2 : String := "   DEFINITIONS EXPLICIT TAGS ::="

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part3 : String := "   BEGIN"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part4 : String := "   -- ========================
   -- Basic object identifiers
   -- ========================"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part5 : String := "   nistAlgorithms OBJECT IDENTIFIER ::= {joint-iso-itu-t(2) country(16)
                                         us(840) organization(1)
                                         gov(101) csor(3) 4}
   oiw    OBJECT IDENTIFIER ::= {iso(1) identified-organization(3) 14}
   rsadsi OBJECT IDENTIFIER ::= {iso(1) member-body(2) us(840) 113549}
   pkcs   OBJECT IDENTIFIER ::= {rsadsi 1}
   pkcs-5 OBJECT IDENTIFIER ::= {pkcs 5}"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part6 : String := "   -- =======================
   -- Basic types and classes
   -- ======================="

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part7 : String := "   AlgorithmIdentifier { ALGORITHM-IDENTIFIER:InfoObjectSet } ::=
     SEQUENCE {
       algorithm ALGORITHM-IDENTIFIER.&id({InfoObjectSet}),
       parameters ALGORITHM-IDENTIFIER.&Type({InfoObjectSet}
       {@algorithm}) OPTIONAL
   }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part8 : String := "   ALGORITHM-IDENTIFIER ::= TYPE-IDENTIFIER"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part9 : String := "   -- ======
   -- PBKDF2
   -- ======
   PBKDF2Algorithms ALGORITHM-IDENTIFIER ::= {
      {PBKDF2-params IDENTIFIED BY id-PBKDF2},
      ...
   }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part10 : String := "   id-PBKDF2 OBJECT IDENTIFIER ::= {pkcs-5 12}"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part11 : String := "   algid-hmacWithSHA1 AlgorithmIdentifier {{PBKDF2-PRFs}} ::=
      {algorithm id-hmacWithSHA1, parameters NULL : NULL}"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part12 : String := "   PBKDF2-params ::= SEQUENCE {
       salt CHOICE {
         specified OCTET STRING,
         otherSource AlgorithmIdentifier {{PBKDF2-SaltSources}}
       },
       iterationCount INTEGER (1..MAX),
       keyLength INTEGER (1..MAX) OPTIONAL,
       prf AlgorithmIdentifier {{PBKDF2-PRFs}} DEFAULT
       algid-hmacWithSHA1
   }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part13 : String := "   PBKDF2-SaltSources ALGORITHM-IDENTIFIER ::= { ... }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part14 : String := "   PBKDF2-PRFs ALGORITHM-IDENTIFIER ::= {
     {NULL IDENTIFIED BY id-hmacWithSHA1}        |
     {NULL IDENTIFIED BY id-hmacWithSHA224}      |
     {NULL IDENTIFIED BY id-hmacWithSHA256}      |
     {NULL IDENTIFIED BY id-hmacWithSHA384}      |
     {NULL IDENTIFIED BY id-hmacWithSHA512}      |
     {NULL IDENTIFIED BY id-hmacWithSHA512-224}  |
     {NULL IDENTIFIED BY id-hmacWithSHA512-256},
     ...
   }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part15 : String := "   -- =====
   -- PBES1
   -- ====="

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part16 : String := "   PBES1Algorithms ALGORITHM-IDENTIFIER ::= {
      {PBEParameter IDENTIFIED BY pbeWithMD2AndDES-CBC}  |
      {PBEParameter IDENTIFIED BY pbeWithMD2AndRC2-CBC}  |
      {PBEParameter IDENTIFIED BY pbeWithMD5AndDES-CBC}  |
      {PBEParameter IDENTIFIED BY pbeWithMD5AndRC2-CBC}  |
      {PBEParameter IDENTIFIED BY pbeWithSHA1AndDES-CBC} |
      {PBEParameter IDENTIFIED BY pbeWithSHA1AndRC2-CBC},
      ...
   }
   pbeWithMD2AndDES-CBC OBJECT IDENTIFIER ::= {pkcs-5 1}
   pbeWithMD2AndRC2-CBC OBJECT IDENTIFIER ::= {pkcs-5 4}
   pbeWithMD5AndDES-CBC OBJECT IDENTIFIER ::= {pkcs-5 3}
   pbeWithMD5AndRC2-CBC OBJECT IDENTIFIER ::= {pkcs-5 6}
   pbeWithSHA1AndDES-CBC OBJECT IDENTIFIER ::= {pkcs-5 10}
   pbeWithSHA1AndRC2-CBC OBJECT IDENTIFIER ::= {pkcs-5 11}"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part17 : String := "   PBEParameter ::= SEQUENCE {
       salt OCTET STRING (SIZE(8)),
       iterationCount INTEGER
   }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part18 : String := "   -- =====
   -- PBES2
   -- ====="

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part19 : String := "   PBES2Algorithms ALGORITHM-IDENTIFIER ::= {
      {PBES2-params IDENTIFIED BY id-PBES2},
      ...
   }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part20 : String := "   id-PBES2 OBJECT IDENTIFIER ::= {pkcs-5 13}"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part21 : String := "   PBES2-params ::= SEQUENCE {
      keyDerivationFunc AlgorithmIdentifier {{PBES2-KDFs}},
      encryptionScheme AlgorithmIdentifier {{PBES2-Encs}}
   }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part22 : String := "   PBES2-KDFs ALGORITHM-IDENTIFIER ::= {
      {PBKDF2-params IDENTIFIED BY id-PBKDF2},
      ...
   }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part23 : String := "   PBES2-Encs ALGORITHM-IDENTIFIER ::= { ... }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part24 : String := "   -- ======
   -- PBMAC1
   -- ======"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part25 : String := "   PBMAC1Algorithms ALGORITHM-IDENTIFIER ::= {
      {PBMAC1-params IDENTIFIED BY id-PBMAC1},
      ...
   }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part26 : String := "   id-PBMAC1 OBJECT IDENTIFIER ::= {pkcs-5 14}"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part27 : String := "   PBMAC1-params ::=  SEQUENCE {
       keyDerivationFunc AlgorithmIdentifier {{PBMAC1-KDFs}},
       messageAuthScheme AlgorithmIdentifier {{PBMAC1-MACs}}
   }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part28 : String := "   PBMAC1-KDFs ALGORITHM-IDENTIFIER ::= {
      {PBKDF2-params IDENTIFIED BY id-PBKDF2},
      ...
   }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part29 : String := "   PBMAC1-MACs ALGORITHM-IDENTIFIER ::= { ... }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part30 : String := "   -- =====================
   -- Supporting techniques
   -- ====================="

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part31 : String := "   digestAlgorithm OBJECT IDENTIFIER     ::= {rsadsi 2}
   encryptionAlgorithm OBJECT IDENTIFIER ::= {rsadsi 3}"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part32 : String := "   SupportingAlgorithms ALGORITHM-IDENTIFIER ::= {
      {NULL IDENTIFIED BY id-hmacWithSHA1}                   |
      {OCTET STRING (SIZE(8)) IDENTIFIED BY desCBC}          |
      {OCTET STRING (SIZE(8)) IDENTIFIED BY des-EDE3-CBC}    |
      {RC2-CBC-Parameter IDENTIFIED BY rc2CBC}               |
      {RC5-CBC-Parameters IDENTIFIED BY rc5-CBC-PAD}        |
      {OCTET STRING (SIZE(16)) IDENTIFIED BY aes128-CBC-PAD} |
      {OCTET STRING (SIZE(16)) IDENTIFIED BY aes192-CBC-PAD} |
      {OCTET STRING (SIZE(16)) IDENTIFIED BY aes256-CBC-PAD},
       ...
   }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part33 : String := "   id-hmacWithSHA1 OBJECT IDENTIFIER ::= {digestAlgorithm 7}
   id-hmacWithSHA224 OBJECT IDENTIFIER ::= {digestAlgorithm 8}
   id-hmacWithSHA256 OBJECT IDENTIFIER ::= {digestAlgorithm 9}
   id-hmacWithSHA384 OBJECT IDENTIFIER ::= {digestAlgorithm 10}
   id-hmacWithSHA512 OBJECT IDENTIFIER ::= {digestAlgorithm 11}
   id-hmacWithSHA512-224 OBJECT IDENTIFIER ::= {digestAlgorithm 12}
   id-hmacWithSHA512-256 OBJECT IDENTIFIER ::= {digestAlgorithm 13}"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part34 : String := "   desCBC OBJECT IDENTIFIER ::= {oiw secsig(3) algorithms(2) 7}"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part35 : String := "   des-EDE3-CBC OBJECT IDENTIFIER ::= {encryptionAlgorithm 7}"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part36 : String := "   rc2CBC OBJECT IDENTIFIER ::= {encryptionAlgorithm 2}"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part37 : String := "   RC2-CBC-Parameter ::= SEQUENCE {
      rc2ParameterVersion INTEGER OPTIONAL,
      iv OCTET STRING (SIZE(8))
   }
   rc5-CBC-PAD OBJECT IDENTIFIER ::= {encryptionAlgorithm 9}"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part38 : String := "   RC5-CBC-Parameters ::= SEQUENCE {
      version INTEGER {v1-0(16)} (v1-0),
      rounds INTEGER (8..127),
      blockSizeInBits INTEGER (64 | 128),
      iv OCTET STRING OPTIONAL
   }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part39 : String := "   aes OBJECT IDENTIFIER ::= { nistAlgorithms 1 }
   aes128-CBC-PAD OBJECT IDENTIFIER ::= { aes 2 }
   aes192-CBC-PAD OBJECT IDENTIFIER ::= { aes 22 }
   aes256-CBC-PAD OBJECT IDENTIFIER ::= { aes 42 }"

/-- (RFC 8018, appendix C, erratum 5808, erratum 5809, erratum 6156) -/
def PKCS5v2_1.part40 : String := "   END"

/-- All of it. -/
def PKCS5v2_1 : String := "\n\n".intercalate ([PKCS5v2_1.part1, PKCS5v2_1.part2, PKCS5v2_1.part3, PKCS5v2_1.part4, PKCS5v2_1.part5, PKCS5v2_1.part6, PKCS5v2_1.part7, PKCS5v2_1.part8, PKCS5v2_1.part9, PKCS5v2_1.part10, PKCS5v2_1.part11, PKCS5v2_1.part12, PKCS5v2_1.part13, PKCS5v2_1.part14, PKCS5v2_1.part15, PKCS5v2_1.part16, PKCS5v2_1.part17, PKCS5v2_1.part18, PKCS5v2_1.part19, PKCS5v2_1.part20, PKCS5v2_1.part21, PKCS5v2_1.part22, PKCS5v2_1.part23, PKCS5v2_1.part24, PKCS5v2_1.part25, PKCS5v2_1.part26, PKCS5v2_1.part27, PKCS5v2_1.part28, PKCS5v2_1.part29, PKCS5v2_1.part30, PKCS5v2_1.part31, PKCS5v2_1.part32, PKCS5v2_1.part33, PKCS5v2_1.part34, PKCS5v2_1.part35, PKCS5v2_1.part36, PKCS5v2_1.part37, PKCS5v2_1.part38, PKCS5v2_1.part39, PKCS5v2_1.part40])

end Crypto.Modules.Rfc8018
