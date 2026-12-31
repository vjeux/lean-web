/-!
# The modules of RFC 5958

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc5958

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part1 : String := "   AsymmetricKeyPackageModuleV1
     { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
       smime(16) modules(0) id-mod-asymmetricKeyPkgV1(50) }"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::="

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part3 : String := "   BEGIN"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part4 : String := "   -- EXPORTS ALL"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part5 : String := "   IMPORTS"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part6 : String := "   -- FROM New SMIME ASN.1 [RFC5911]"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part7 : String := "   Attribute{}, CONTENT-TYPE
    FROM CryptographicMessageSyntax-2009
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
        smime(16) modules(0) id-mod-cms-2004-02(41) }"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part8 : String := "   -- From New PKIX ASN.1 [RFC5912]
   ATTRIBUTE
    FROM PKIX-CommonTypes-2009
      { iso(1) identified-organization(3) dod(6) internet(1)
        security(5) mechanisms(5) pkix(7) id-mod(0)
        id-mod-pkixCommon-02(57) }"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part9 : String := "   -- From New PKIX ASN.1 [RFC5912]"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part10 : String := "   AlgorithmIdentifier{}, ALGORITHM, PUBLIC-KEY, CONTENT-ENCRYPTION
     FROM AlgorithmInformation-2009
       { iso(1) identified-organization(3) dod(6) internet(1)
         security(5) mechanisms(5) pkix(7) id-mod(0)
         id-mod-algorithmInformation-02(58) }"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part11 : String := "   ;"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part12 : String := "   ContentSet CONTENT-TYPE ::= {
    ct-asymmetric-key-package,
    ... -- Expect additional content types --
   }
   ct-asymmetric-key-package CONTENT-TYPE ::=
    { TYPE AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part13 : String := "   id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
     { joint-iso-itu-t(2) country(16) us(840) organization(1)
         gov(101) dod(2) infosec(1) formats(2)
         key-package-content-types(78) 5
     }"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part14 : String := "   AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part15 : String := "   OneAsymmetricKey ::= SEQUENCE {
     version                   Version,
     privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
     privateKey                PrivateKey,
     attributes            [0] Attributes OPTIONAL,
     ...,
     [[2: publicKey        [1] PublicKey OPTIONAL ]],
     ...
   }"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part16 : String := "   PrivateKeyInfo ::= OneAsymmetricKey"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part17 : String := "   -- PrivateKeyInfo is used by [P12]. If any items tagged as version
   -- 2 are used, the version must be v2, else the version should be
   -- v1. When v1, PrivateKeyInfo is the same as it was in [RFC5208]."

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part18 : String := "   Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part19 : String := "   PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                      { PUBLIC-KEY,
                                        { PrivateKeyAlgorithms } }"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part20 : String := "   PrivateKey ::= OCTET STRING
                     -- Content varies based on type of key. The
                     -- algorithm identifier dictates the format of
                     -- the key."

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part21 : String := "   PublicKey ::= BIT STRING
                     -- Content varies based on type of key. The
                     -- algorithm identifier dictates the format of
                     -- the key."

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part22 : String := "   Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part23 : String := "   OneAsymmetricKeyAttributes ATTRIBUTE ::= {
     ... -- For local profiles
   }"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part24 : String := "   -- An alternate representation that makes full use of ASN.1
   -- constraints follows.  Also note that PUBLIC-KEY needs to be
   -- imported from the new PKIX ASN.1 Algorithm Information module
   -- and PrivateKeyAlgorithms needs to be commented out."

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part25 : String := "   -- OneAsymmetricKey ::= SEQUENCE {
   --  version                  Version,
   --  privateKeyAlgorithm      SEQUENCE {
   --   algorithm                 PUBLIC-KEY.&id({PublicKeySet}),
   --    parameters               PUBLIC-KEY.&Params({PublicKeySet}
   --                               {@privateKeyAlgorithm.algorithm})
   --                               OPTIONAL}
   --  privateKey               OCTET STRING (CONTAINING
   --                             PUBLIC-KEY.&PrivateKey({PublicKeySet}
   --                             {@privateKeyAlgorithm.algorithm})),
   --  attributes           [0] Attributes OPTIONAL,
   --  ...,
   --  [[2: publicKey       [1] BIT STRING (CONTAINING
   --                             PUBLIC-KEY.&Params({PublicKeySet}
   --                             {@privateKeyAlgorithm.algorithm}))
   --                             OPTIONAL ]],
   --  ...
   --    }"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part26 : String := "   EncryptedPrivateKeyInfo ::= SEQUENCE {
     encryptionAlgorithm  EncryptionAlgorithmIdentifier,
     encryptedData        EncryptedData }"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part27 : String := "   EncryptionAlgorithmIdentifier ::= AlgorithmIdentifier
                                       { CONTENT-ENCRYPTION,
                                         { KeyEncryptionAlgorithms } }"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part28 : String := "   EncryptedData ::= OCTET STRING -- Encrypted PrivateKeyInfo"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part29 : String := "   PrivateKeyAlgorithms PUBLIC-KEY ::= {
     ... -- Extensible
   }"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part30 : String := "   KeyEncryptionAlgorithms CONTENT-ENCRYPTION ::= {
     ... -- Extensible
   }"

/-- (RFC 5958, appendix A, erratum 2653, erratum 8490) -/
def AsymmetricKeyPackageModuleV1.part31 : String := "   END"

/-- All of it. -/
def AsymmetricKeyPackageModuleV1 : String := "\n\n".intercalate ([AsymmetricKeyPackageModuleV1.part1, AsymmetricKeyPackageModuleV1.part2, AsymmetricKeyPackageModuleV1.part3, AsymmetricKeyPackageModuleV1.part4, AsymmetricKeyPackageModuleV1.part5, AsymmetricKeyPackageModuleV1.part6, AsymmetricKeyPackageModuleV1.part7, AsymmetricKeyPackageModuleV1.part8, AsymmetricKeyPackageModuleV1.part9, AsymmetricKeyPackageModuleV1.part10, AsymmetricKeyPackageModuleV1.part11, AsymmetricKeyPackageModuleV1.part12, AsymmetricKeyPackageModuleV1.part13, AsymmetricKeyPackageModuleV1.part14, AsymmetricKeyPackageModuleV1.part15, AsymmetricKeyPackageModuleV1.part16, AsymmetricKeyPackageModuleV1.part17, AsymmetricKeyPackageModuleV1.part18, AsymmetricKeyPackageModuleV1.part19, AsymmetricKeyPackageModuleV1.part20, AsymmetricKeyPackageModuleV1.part21, AsymmetricKeyPackageModuleV1.part22, AsymmetricKeyPackageModuleV1.part23, AsymmetricKeyPackageModuleV1.part24, AsymmetricKeyPackageModuleV1.part25, AsymmetricKeyPackageModuleV1.part26, AsymmetricKeyPackageModuleV1.part27, AsymmetricKeyPackageModuleV1.part28, AsymmetricKeyPackageModuleV1.part29, AsymmetricKeyPackageModuleV1.part30, AsymmetricKeyPackageModuleV1.part31])

end Crypto.Modules.Rfc5958
