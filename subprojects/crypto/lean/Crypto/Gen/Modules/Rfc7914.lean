/-!
# The modules of RFC 7914

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc7914

/-- (RFC 7914, 7.1, erratum 5871) -/
def Module_scrypt_0.part1 : String := "   Module-scrypt-0 {1 3 6 1 4 1 11591 4 10}"

/-- (RFC 7914, 7.1, erratum 5871) -/
def Module_scrypt_0.part2 : String := "   DEFINITIONS ::= BEGIN"

/-- (RFC 7914, 7.1, erratum 5871) -/
def Module_scrypt_0.part3 : String := "   IMPORTS
     ALGORITHM-IDENTIFIER
       FROM PKCS5v2-0 -- [RFC2898]
         { iso(1) member-body(2) us(840) rsadsi(113549)
           pkcs(1) pkcs-5(5) modules(16) pkcs5v2-0(1) } ;"

/-- (RFC 7914, 7.1, erratum 5871) -/
def Module_scrypt_0.part4 : String := "   id-scrypt OBJECT IDENTIFIER ::= {1 3 6 1 4 1 11591 4 11}"

/-- (RFC 7914, 7.1, erratum 5871) -/
def Module_scrypt_0.part5 : String := "   Scrypt-params ::= SEQUENCE {
       salt OCTET STRING,
       costParameter INTEGER (1..MAX),
       blockSize INTEGER (1..MAX),
       parallelizationParameter INTEGER (1..MAX),
       keyLength INTEGER (1..MAX) OPTIONAL
   }"

/-- (RFC 7914, 7.1, erratum 5871) -/
def Module_scrypt_0.part6 : String := "   PBES2-KDFs ALGORITHM-IDENTIFIER ::=
          { {Scrypt-params IDENTIFIED BY id-scrypt}, ... }"

/-- (RFC 7914, 7.1, erratum 5871) -/
def Module_scrypt_0.part7 : String := "   END"

/-- All of it. -/
def Module_scrypt_0 : String := "\n\n".intercalate ([Module_scrypt_0.part1, Module_scrypt_0.part2, Module_scrypt_0.part3, Module_scrypt_0.part4, Module_scrypt_0.part5, Module_scrypt_0.part6, Module_scrypt_0.part7])

end Crypto.Modules.Rfc7914
