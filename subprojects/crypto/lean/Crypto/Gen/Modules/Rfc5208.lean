/-!
# The modules of RFC 5208

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc5208

/-- (RFC 5208, appendix A) -/
def PKCS_8.part1 : String := "PKCS-8 {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-8(8)
         modules(1) pkcs-8(1)}"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part2 : String := "-- $Revision: 1.5 $"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part3 : String := "-- This module has been checked for conformance with the ASN.1
-- standard by the OSS ASN.1 Tools"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part4 : String := "DEFINITIONS IMPLICIT TAGS ::="

/-- (RFC 5208, appendix A) -/
def PKCS_8.part5 : String := "BEGIN"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part6 : String := "-- EXPORTS All --
-- All types and values defined in this module is exported for use in
-- other ASN.1 modules."

/-- (RFC 5208, appendix A) -/
def PKCS_8.part7 : String := "IMPORTS"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part8 : String := "informationFramework
         FROM UsefulDefinitions {joint-iso-itu-t(2) ds(5) module(1)
                                 usefulDefinitions(0) 3}"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part9 : String := "Attribute
         FROM InformationFramework informationFramework"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part10 : String := "AlgorithmIdentifier, ALGORITHM-IDENTIFIER
         FROM PKCS-5 {iso(1) member-body(2) us(840) rsadsi(113549)
         pkcs(1) pkcs-5(5) modules(16) pkcs-5(1)};"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part11 : String := "-- Private-key information syntax"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part12 : String := "PrivateKeyInfo ::= SEQUENCE {
   version Version,
   privateKeyAlgorithm AlgorithmIdentifier {{PrivateKeyAlgorithms}},
   privateKey PrivateKey,
   attributes [0] Attributes OPTIONAL }"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part13 : String := "Version ::= INTEGER {v1(0)} (v1,...)"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part14 : String := "PrivateKey ::= OCTET STRING"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part15 : String := "Attributes ::= SET OF Attribute"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part16 : String := "-- Encrypted private-key information syntax"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part17 : String := "EncryptedPrivateKeyInfo ::= SEQUENCE {
    encryptionAlgorithm AlgorithmIdentifier {{KeyEncryptionAlgorithms}},
    encryptedData EncryptedData
}"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part18 : String := "EncryptedData ::= OCTET STRING"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part19 : String := "PrivateKeyAlgorithms ALGORITHM-IDENTIFIER ::= {
     ... -- For local profiles
}"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part20 : String := "KeyEncryptionAlgorithms ALGORITHM-IDENTIFIER ::= {
     ... -- For local profiles
}"

/-- (RFC 5208, appendix A) -/
def PKCS_8.part21 : String := "END"

/-- All of it. -/
def PKCS_8 : String := "\n\n".intercalate ([PKCS_8.part1, PKCS_8.part2, PKCS_8.part3, PKCS_8.part4, PKCS_8.part5, PKCS_8.part6, PKCS_8.part7, PKCS_8.part8, PKCS_8.part9, PKCS_8.part10, PKCS_8.part11, PKCS_8.part12, PKCS_8.part13, PKCS_8.part14, PKCS_8.part15, PKCS_8.part16, PKCS_8.part17, PKCS_8.part18, PKCS_8.part19, PKCS_8.part20, PKCS_8.part21])

end Crypto.Modules.Rfc5208
