/-!
# What RFC 4055 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc4055

/-- (RFC 4055, 1.2) -/
def section_1_2 : String := "      rsaEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 1 }"

/-- (RFC 4055, 1.2) -/
def section_1_2'1 : String := "      RSAPublicKey  ::=  SEQUENCE  {
         modulus            INTEGER,    -- n
         publicExponent     INTEGER  }  -- e"

/-- (RFC 4055, 2.1, erratum 2724) -/
def section_2_1.part1 : String := "      id-sha1  OBJECT IDENTIFIER  ::=  { iso(1)
                           identified-organization(3) oiw(14)
                           secsig(3) algorithms(2) 26 }
      id-sha224  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
                           country(16) us(840) organization(1) gov(101)
                           csor(3) nistalgorithm(4) hashalgs(2) 4 }
      id-sha256  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
                           country(16) us(840) organization(1) gov(101)
                           csor(3) nistalgorithm(4) hashalgs(2) 1 }
      id-sha384  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
                           country(16) us(840) organization(1) gov(101)
                           csor(3) nistalgorithm(4) hashalgs(2) 2 }"

/-- (RFC 4055, 2.1, erratum 2724) -/
def section_2_1.part2 : String := "      id-sha512  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
                           country(16) us(840) organization(1) gov(101)
                           csor(3) nistalgorithm(4) hashalgs(2) 3 }"

/-- All of it. -/
def section_2_1 : String := "\n\n".intercalate ([section_2_1.part1, section_2_1.part2])

/-- (RFC 4055, 2.1, erratum 2724) -/
def section_2_1'1 : String := "      sha1Identifier  AlgorithmIdentifier  ::=  { id-sha1, NULL }
      sha224Identifier  AlgorithmIdentifier  ::=  { id-sha224, NULL }
      sha256Identifier  AlgorithmIdentifier  ::=  { id-sha256, NULL }
      sha384Identifier  AlgorithmIdentifier  ::=  { id-sha384, NULL }
      sha512Identifier  AlgorithmIdentifier  ::=  { id-sha512, NULL }"

/-- (RFC 4055, 2.2) -/
def section_2_2 : String := "      id-mgf1  OBJECT IDENTIFIER  ::=  { pkcs-1 8 }"

/-- (RFC 4055, 2.2) -/
def section_2_2'1 : String := "      mgf1SHA1Identifier  AlgorithmIdentifier  ::=
                           { id-mgf1, sha1Identifier }
      mgf1SHA224Identifier  AlgorithmIdentifier  ::=
                           { id-mgf1, sha224Identifier }
      mgf1SHA256Identifier  AlgorithmIdentifier  ::=
                           { id-mgf1, sha256Identifier }
      mgf1SHA384Identifier  AlgorithmIdentifier  ::=
                           { id-mgf1, sha384Identifier }
      mgf1SHA512Identifier  AlgorithmIdentifier  ::=
                           { id-mgf1, sha512Identifier }"

/-- (RFC 4055, 3.1) -/
def section_3_1.part1 : String := "      id-RSASSA-PSS  OBJECT IDENTIFIER  ::=  { pkcs-1 10 }"

/-- (RFC 4055, 3.1) -/
def section_3_1.part2 : String := "      RSASSA-PSS-params  ::=  SEQUENCE  {
         hashAlgorithm      [0] HashAlgorithm DEFAULT
                                   sha1Identifier,
         maskGenAlgorithm   [1] MaskGenAlgorithm DEFAULT
                                   mgf1SHA1Identifier,
         saltLength         [2] INTEGER DEFAULT 20,
         trailerField       [3] INTEGER DEFAULT 1  }"

/-- All of it. -/
def section_3_1 : String := "\n\n".intercalate ([section_3_1.part1, section_3_1.part2])

/-- (RFC 4055, 3.1) -/
def section_3_1'1.part1 : String := "      rSASSA-PSS-Default-Identifier  AlgorithmIdentifier  ::=  {
                           id-RSASSA-PSS, rSASSA-PSS-Default-Params }"

/-- (RFC 4055, 3.1) -/
def section_3_1'1.part2 : String := "      rSASSA-PSS-Default-Params RSASSA-PSS-Params ::= {
                           sha1Identifier, mgf1SHA1Identifier, 20, 1}"

/-- All of it. -/
def section_3_1'1 : String := "\n\n".intercalate ([section_3_1'1.part1, section_3_1'1.part2])

/-- (RFC 4055, 4.1) -/
def section_4_1.part1 : String := "      id-RSAES-OAEP  OBJECT IDENTIFIER  ::=  { pkcs-1 7 }"

/-- (RFC 4055, 4.1) -/
def section_4_1.part2 : String := "      RSAES-OAEP-params  ::=  SEQUENCE  {
         hashFunc          [0] AlgorithmIdentifier DEFAULT
                                  sha1Identifier,
         maskGenFunc       [1] AlgorithmIdentifier DEFAULT
                                  mgf1SHA1Identifier,
         pSourceFunc       [2] AlgorithmIdentifier DEFAULT
                                  pSpecifiedEmptyIdentifier  }"

/-- (RFC 4055, 4.1) -/
def section_4_1.part3 : String := "      pSpecifiedEmptyIdentifier  AlgorithmIdentifier  ::=
                           { id-pSpecified, nullOctetString }"

/-- (RFC 4055, 4.1) -/
def section_4_1.part4 : String := "      nullOctetString  OCTET STRING (SIZE (0))  ::=  { ''H }"

/-- All of it. -/
def section_4_1 : String := "\n\n".intercalate ([section_4_1.part1, section_4_1.part2, section_4_1.part3, section_4_1.part4])

/-- (RFC 4055, 4.1) -/
def section_4_1'1.part1 : String := "      rSAES-OAEP-Default-Identifier  AlgorithmIdentifier  ::=
                            { id-RSAES-OAEP,
                              rSAES-OAEP-Default-Params }"

/-- (RFC 4055, 4.1) -/
def section_4_1'1.part2 : String := "      rSAES-OAEP-Default-Params RSASSA-OAEP-params ::=
                               { sha1Identifier,
                                 mgf1SHA1Identifier,
                                 pSpecifiedEmptyIdentifier  }"

/-- All of it. -/
def section_4_1'1 : String := "\n\n".intercalate ([section_4_1'1.part1, section_4_1'1.part2])

/-- (RFC 4055, 5) -/
def section_5 : String := "      sha224WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 14 }"

/-- (RFC 4055, 5) -/
def section_5'1 : String := "      sha256WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 11 }"

/-- (RFC 4055, 5) -/
def section_5'2 : String := "      sha384WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 12 }"

/-- (RFC 4055, 5) -/
def section_5'3 : String := "      sha512WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 13 }"

end Crypto.Pieces.Rfc4055
