/-!
# What RFC 8018 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc8018

/-- (RFC 8018, appendix A) -/
def section_A : String := "   rsadsi OBJECT IDENTIFIER ::= {iso(1) member-body(2) us(840) 113549}
   pkcs OBJECT IDENTIFIER   ::= {rsadsi 1}
   pkcs-5 OBJECT IDENTIFIER ::= {pkcs 5}"

/-- (RFC 8018, A.2, erratum 5808, erratum 6156) -/
def section_A_2 : String := "      id-PBKDF2 OBJECT IDENTIFIER ::= {pkcs-5 12}"

/-- (RFC 8018, A.2, erratum 5808, erratum 6156) -/
def section_A_2'1 : String := "   PBKDF2-params ::= SEQUENCE {
       salt CHOICE {
           specified OCTET STRING,
           otherSource AlgorithmIdentifier {{PBKDF2-SaltSources}}
       },
       iterationCount INTEGER (1..MAX),
       keyLength INTEGER (1..MAX) OPTIONAL,
       prf AlgorithmIdentifier {{PBKDF2-PRFs}} DEFAULT
       algid-hmacWithSHA1 }"

/-- (RFC 8018, A.2, erratum 5808, erratum 6156) -/
def section_A_2'2 : String := "      PBKDF2-SaltSources ALGORITHM-IDENTIFIER ::= { ... }"

/-- (RFC 8018, A.2, erratum 5808, erratum 6156) -/
def section_A_2'3 : String := "      PBKDF2-PRFs ALGORITHM-IDENTIFIER ::= {
        {NULL IDENTIFIED BY id-hmacWithSHA1}        |
        {NULL IDENTIFIED BY id-hmacWithSHA224}      |
        {NULL IDENTIFIED BY id-hmacWithSHA256}      |
        {NULL IDENTIFIED BY id-hmacWithSHA384}      |
        {NULL IDENTIFIED BY id-hmacWithSHA512}      |
        {NULL IDENTIFIED BY id-hmacWithSHA512-224}  |
        {NULL IDENTIFIED BY id-hmacWithSHA512-256},
        ...
      }"

/-- (RFC 8018, A.2, erratum 5808, erratum 6156) -/
def section_A_2'4 : String := "         algid-hmacWithSHA1 AlgorithmIdentifier {{PBKDF2-PRFs}} ::=
             {algorithm id-hmacWithSHA1, parameters NULL : NULL}"

/-- (RFC 8018, A.4) -/
def section_A_4 : String := "   id-PBES2 OBJECT IDENTIFIER ::= {pkcs-5 13}"

/-- (RFC 8018, A.4) -/
def section_A_4'1 : String := "   PBES2-params ::= SEQUENCE {
      keyDerivationFunc AlgorithmIdentifier {{PBES2-KDFs}},
      encryptionScheme AlgorithmIdentifier {{PBES2-Encs}} }"

/-- (RFC 8018, A.4) -/
def section_A_4'2 : String := "   PBES2-KDFs ALGORITHM-IDENTIFIER ::=
      { {PBKDF2-params IDENTIFIED BY id-PBKDF2}, ... }"

/-- (RFC 8018, A.4) -/
def section_A_4'3 : String := "   PBES2-Encs ALGORITHM-IDENTIFIER ::= { ... }"

/-- (see RFC 8018, A.5) -/
def section_A_5.part1 : String := "   id-PBMAC1 OBJECT IDENTIFIER ::= {pkcs-5 14}"

/-- (see RFC 8018, A.5) -/
def section_A_5.part2 : String := "   PBMAC1-params ::=  SEQUENCE {
      keyDerivationFunc AlgorithmIdentifier {{PBMAC1-KDFs}},
      messageAuthScheme AlgorithmIdentifier {{PBMAC1-MACs}} }"

/-- All of it. -/
def section_A_5 : String := "\n\n".intercalate ([section_A_5.part1, section_A_5.part2])

/-- (see RFC 8018, A.5) -/
def section_A_5'1 : String := "   PBMAC1-KDFs ALGORITHM-IDENTIFIER ::=
      { {PBKDF2-params IDENTIFIED BY id-PBKDF2}, ... }"

/-- (see RFC 8018, A.5) -/
def section_A_5'2 : String := "   PBMAC1-MACs ALGORITHM-IDENTIFIER ::= { ... }"

/-- (RFC 8018, appendix B) -/
def section_B : String := "   digestAlgorithm OBJECT IDENTIFIER ::= {rsadsi 2} encryptionAlgorithm
   OBJECT IDENTIFIER ::= {rsadsi 3}"

/-- (RFC 8018, B.1.1) -/
def section_B_1_1 : String := "   id-hmacWithSHA1 OBJECT IDENTIFIER ::= {digestAlgorithm 7}"

/-- (RFC 8018, B.1.2) -/
def section_B_1_2 : String := "   id-hmacWithSHA224 OBJECT IDENTIFIER ::= {digestAlgorithm 8}
   id-hmacWithSHA256 OBJECT IDENTIFIER ::= {digestAlgorithm 9}
   id-hmacWithSHA384 OBJECT IDENTIFIER ::= {digestAlgorithm 10}
   id-hmacWithSHA512 OBJECT IDENTIFIER ::= {digestAlgorithm 11}
   id-hmacWithSHA512-224 OBJECT IDENTIFIER ::= {digestAlgorithm 12}
   id-hmacWithSHA512-256 OBJECT IDENTIFIER ::= {digestAlgorithm 13}"

/-- (RFC 8018, B.2.1) -/
def section_B_2_1 : String := "   desCBC OBJECT IDENTIFIER ::=
      {iso(1) identified-organization(3) oiw(14) secsig(3)
       algorithms(2) 7}"

/-- (RFC 8018, B.2.2) -/
def section_B_2_2 : String := "   des-EDE3-CBC OBJECT IDENTIFIER ::= {encryptionAlgorithm 7}"

/-- (see RFC 8018, B.2.3) -/
def section_B_2_3 : String := "   rc2CBC OBJECT IDENTIFIER ::= {encryptionAlgorithm 2}"

/-- (see RFC 8018, B.2.3) -/
def section_B_2_3'1 : String := "   RC2-CBC-Parameter ::= SEQUENCE {
       rc2ParameterVersion INTEGER OPTIONAL,
       iv OCTET STRING (SIZE(8)) }"

/-- (RFC 8018, B.2.5) -/
def section_B_2_5 : String := "   aes128-CBC-PAD OBJECT IDENTIFIER ::= {aes 2}"

end Crypto.Pieces.Rfc8018
