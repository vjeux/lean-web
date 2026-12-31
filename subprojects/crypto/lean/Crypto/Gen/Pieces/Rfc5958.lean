/-!
# What RFC 5958 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc5958

/-- (RFC 5958, 2, erratum 2653) -/
def section_2.part1 : String := "     ct-asymmetric-key-package CONTENT-TYPE ::=
       { TYPE AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }"

/-- (RFC 5958, 2, erratum 2653) -/
def section_2.part2 : String := "     id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
       { joint-iso-itu-t(2) country(16) us(840) organization(1)
         gov(101) dod(2) infosec(1) formats(2)
         key-package-content-types(78) 5
       }"

/-- (RFC 5958, 2, erratum 2653) -/
def section_2.part3 : String := "     AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey"

/-- (RFC 5958, 2, erratum 2653) -/
def section_2.part4 : String := "     OneAsymmetricKey ::= SEQUENCE {
       version                   Version,
       privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
       privateKey                PrivateKey,
       attributes            [0] Attributes OPTIONAL,
       ...,
       [[2: publicKey        [1] PublicKey OPTIONAL ]],
       ...
     }
     PrivateKeyInfo ::= OneAsymmetricKey"

/-- (RFC 5958, 2, erratum 2653) -/
def section_2.part5 : String := "     -- PrivateKeyInfo is used by [P12].  If any items tagged as version
     -- 2 are used, the version must be v2, else the version should be
     -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208]."

/-- (RFC 5958, 2, erratum 2653) -/
def section_2.part6 : String := "     Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)"

/-- (RFC 5958, 2, erratum 2653) -/
def section_2.part7 : String := "     PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                        { PUBLIC-KEY,
                                          { PrivateKeyAlgorithms } }"

/-- (RFC 5958, 2, erratum 2653) -/
def section_2.part8 : String := "     PrivateKey ::= OCTET STRING
                        -- Content varies based on type of key.  The
                        -- algorithm identifier dictates the format of
                        -- the key."

/-- (RFC 5958, 2, erratum 2653) -/
def section_2.part9 : String := "     PublicKey ::= BIT STRING
                        -- Content varies based on type of key.  The
                        -- algorithm identifier dictates the format of
                        -- the key."

/-- (RFC 5958, 2, erratum 2653) -/
def section_2.part10 : String := "     Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }"

/-- All of it. -/
def section_2 : String := "\n\n".intercalate ([section_2.part1, section_2.part2, section_2.part3, section_2.part4, section_2.part5, section_2.part6, section_2.part7, section_2.part8, section_2.part9, section_2.part10])

/-- (RFC 5958, 3) -/
def section_3.part1 : String := "     EncryptedPrivateKeyInfo ::= SEQUENCE {
       encryptionAlgorithm  EncryptionAlgorithmIdentifier,
       encryptedData        EncryptedData }"

/-- (RFC 5958, 3) -/
def section_3.part2 : String := "     EncryptionAlgorithmIdentifier ::= AlgorithmIdentifier
                                        { CONTENT-ENCRYPTION,
                                          { KeyEncryptionAlgorithms } }"

/-- (RFC 5958, 3) -/
def section_3.part3 : String := "     EncryptedData ::= OCTET STRING"

/-- All of it. -/
def section_3 : String := "\n\n".intercalate ([section_3.part1, section_3.part2, section_3.part3])

end Crypto.Pieces.Rfc5958
