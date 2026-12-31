/-!
# The modules of RFC 9879

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc9879

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part1 : String := "   PKCS12-PBMAC1-2023
     { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
       smime(16) id-mod(0) id-pkcs12-pbmac1-2023(76) }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part2 : String := "   DEFINITIONS EXPLICIT TAGS ::=
   BEGIN"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part3 : String := "   IMPORTS"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part4 : String := "   AlgorithmIdentifier, ALGORITHM-IDENTIFIER, rsadsi
     FROM PKCS5v2-1 -- From [RFC8018]
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-5(5)
        modules(16) pkcs5v2-1(2) }
   ;"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part5 : String := "   -- object identifier arcs"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part6 : String := "   pkcs OBJECT IDENTIFIER ::= { rsadsi 1 }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part7 : String := "   pkcs-5 OBJECT IDENTIFIER ::= { pkcs 5 }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part8 : String := "   digestAlgorithm OBJECT IDENTIFIER ::= { rsadsi 2 }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part9 : String := "   -- HMAC object identifiers"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part10 : String := "   id-hmacWithSHA1 OBJECT IDENTIFIER ::= { digestAlgorithm 7 }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part11 : String := "   id-hmacWithSHA224 OBJECT IDENTIFIER ::= { digestAlgorithm 8 }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part12 : String := "   id-hmacWithSHA256 OBJECT IDENTIFIER ::= { digestAlgorithm 9 }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part13 : String := "   id-hmacWithSHA384 OBJECT IDENTIFIER ::= { digestAlgorithm 10 }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part14 : String := "   id-hmacWithSHA512 OBJECT IDENTIFIER ::= { digestAlgorithm 11 }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part15 : String := "   id-hmacWithSHA512-224 OBJECT IDENTIFIER ::= { digestAlgorithm 12 }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part16 : String := "   id-hmacWithSHA512-256 OBJECT IDENTIFIER ::= { digestAlgorithm 13 }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part17 : String := "   -- PBKDF2-PRF algorithm identifiers"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part18 : String := "   PBKDF2-PRFs ALGORITHM-IDENTIFIER ::= {
     { NULL IDENTIFIED BY id-hmacWithSHA1 }       |
     { NULL IDENTIFIED BY id-hmacWithSHA224 }     |
     { NULL IDENTIFIED BY id-hmacWithSHA256 }     |
     { NULL IDENTIFIED BY id-hmacWithSHA384 }     |
     { NULL IDENTIFIED BY id-hmacWithSHA512 }     |
     { NULL IDENTIFIED BY id-hmacWithSHA512-224 } |
     { NULL IDENTIFIED BY id-hmacWithSHA512-256 },
     ...
     }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part19 : String := "   -- HMAC algorithm identifiers"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part20 : String := "   algid-hmacWithSHA1 AlgorithmIdentifier {{PBKDF2-PRFs}} ::=
     { algorithm id-hmacWithSHA1, parameters NULL : NULL }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part21 : String := "   algid-hmacWithSHA224 AlgorithmIdentifier {{PBKDF2-PRFs}} ::=
     { algorithm id-hmacWithSHA224, parameters NULL : NULL }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part22 : String := "   algid-hmacWithSHA256 AlgorithmIdentifier {{PBKDF2-PRFs}} ::=
     { algorithm id-hmacWithSHA256, parameters NULL : NULL }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part23 : String := "   algid-hmacWithSHA384 AlgorithmIdentifier {{PBKDF2-PRFs}} ::=
     { algorithm id-hmacWithSHA384, parameters NULL : NULL }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part24 : String := "   algid-hmacWithSHA512 AlgorithmIdentifier {{PBKDF2-PRFs}} ::=
     { algorithm id-hmacWithSHA512, parameters NULL : NULL }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part25 : String := "   algid-hmacWithSHA512-224 AlgorithmIdentifier {{PBKDF2-PRFs}} ::=
     { algorithm id-hmacWithSHA512-224, parameters NULL : NULL }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part26 : String := "   algid-hmacWithSHA512-256 AlgorithmIdentifier {{PBKDF2-PRFs}} ::=
     { algorithm id-hmacWithSHA512-256, parameters NULL : NULL }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part27 : String := "   -- PBMAC1-params"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part28 : String := "   PBMAC1-params ::=  SEQUENCE {
     keyDerivationFunc AlgorithmIdentifier {{PBMAC1-KDFs}},
     messageAuthScheme AlgorithmIdentifier {{PBMAC1-MACs}} }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part29 : String := "   PBMAC1-KDFs ALGORITHM-IDENTIFIER ::= {
     { PBKDF2-params IDENTIFIED BY id-PBKDF2},
     ...
   }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part30 : String := "   PBMAC1-MACs ALGORITHM-IDENTIFIER ::= { ... }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part31 : String := "   id-PBKDF2 OBJECT IDENTIFIER ::= { pkcs-5 12 }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part32 : String := "   PBKDF2-params ::= SEQUENCE {
     salt CHOICE {
       specified OCTET STRING,
       otherSource AlgorithmIdentifier {{PBKDF2-SaltSources}}
     },
     iterationCount INTEGER (1..MAX),
     keyLength INTEGER (1..MAX) OPTIONAL,
     prf AlgorithmIdentifier {{PBKDF2-PRFs}} DEFAULT algid-hmacWithSHA1
   }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part33 : String := "   PBKDF2-SaltSources ALGORITHM-IDENTIFIER ::= { ... }"

/-- (RFC 9879, appendix B) -/
def PKCS12_PBMAC1_2023.part34 : String := "   END"

/-- All of it. -/
def PKCS12_PBMAC1_2023 : String := "\n\n".intercalate ([PKCS12_PBMAC1_2023.part1, PKCS12_PBMAC1_2023.part2, PKCS12_PBMAC1_2023.part3, PKCS12_PBMAC1_2023.part4, PKCS12_PBMAC1_2023.part5, PKCS12_PBMAC1_2023.part6, PKCS12_PBMAC1_2023.part7, PKCS12_PBMAC1_2023.part8, PKCS12_PBMAC1_2023.part9, PKCS12_PBMAC1_2023.part10, PKCS12_PBMAC1_2023.part11, PKCS12_PBMAC1_2023.part12, PKCS12_PBMAC1_2023.part13, PKCS12_PBMAC1_2023.part14, PKCS12_PBMAC1_2023.part15, PKCS12_PBMAC1_2023.part16, PKCS12_PBMAC1_2023.part17, PKCS12_PBMAC1_2023.part18, PKCS12_PBMAC1_2023.part19, PKCS12_PBMAC1_2023.part20, PKCS12_PBMAC1_2023.part21, PKCS12_PBMAC1_2023.part22, PKCS12_PBMAC1_2023.part23, PKCS12_PBMAC1_2023.part24, PKCS12_PBMAC1_2023.part25, PKCS12_PBMAC1_2023.part26, PKCS12_PBMAC1_2023.part27, PKCS12_PBMAC1_2023.part28, PKCS12_PBMAC1_2023.part29, PKCS12_PBMAC1_2023.part30, PKCS12_PBMAC1_2023.part31, PKCS12_PBMAC1_2023.part32, PKCS12_PBMAC1_2023.part33, PKCS12_PBMAC1_2023.part34])

end Crypto.Modules.Rfc9879
