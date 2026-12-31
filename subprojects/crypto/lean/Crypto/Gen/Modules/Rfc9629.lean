/-!
# The modules of RFC 9629

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc9629

/-- (RFC 9629, 6.1) -/
def KEMAlgorithmInformation_2023.part1 : String := "     KEMAlgorithmInformation-2023
       { iso(1) identified-organization(3) dod(6) internet(1)
         security(5) mechanisms(5) pkix(7) id-mod(0)
             id-mod-kemAlgorithmInformation-2023(109) }"

/-- (RFC 9629, 6.1) -/
def KEMAlgorithmInformation_2023.part2 : String := "     DEFINITIONS EXPLICIT TAGS ::=
     BEGIN
     -- EXPORTS ALL;
     IMPORTS
       ParamOptions, PUBLIC-KEY, SMIME-CAPS
       FROM AlgorithmInformation-2009
         { iso(1) identified-organization(3) dod(6) internet(1)
           security(5) mechanisms(5) pkix(7) id-mod(0)
           id-mod-algorithmInformation-02(58) } ;"

/-- (RFC 9629, 6.1) -/
def KEMAlgorithmInformation_2023.part3 : String := "     -- KEM-ALGORITHM
     --"

/-- (RFC 9629, 6.1) -/
def KEMAlgorithmInformation_2023.part4 : String := "     -- Describes the basic properties of a KEM algorithm
     --"

/-- (RFC 9629, 6.1) -/
def KEMAlgorithmInformation_2023.part5 : String := "     -- Suggested prefix for KEM algorithm objects is: kema-
     --"

/-- (RFC 9629, 6.1) -/
def KEMAlgorithmInformation_2023.part6 : String := "     --  &id - contains the OID identifying the KEM algorithm
     --  &Value - if present, contains a type definition for the kemct;
     --               if absent, implies that no ASN.1 encoding is
     --               performed on the kemct value
     --  &Params - if present, contains the type for the algorithm
     --               parameters; if absent, implies no parameters
     --  &paramPresence - parameter presence requirement
     --  &PublicKeySet - specifies which public keys are used with
     --               this algorithm
     --  &Ukm - if absent, type for user keying material
     --  &ukmPresence - specifies the requirements to define the UKM
     --               field
     --  &smimeCaps - contains the object describing how the S/MIME
     --               capabilities are presented.
     --"

/-- (RFC 9629, 6.1) -/
def KEMAlgorithmInformation_2023.part7 : String := "     -- Example:
     -- kema-kem-rsa KEM-ALGORITHM ::= {
     --    IDENTIFIER id-kem-rsa
     --    PARAMS TYPE RsaKemParameters ARE optional
     --    PUBLIC-KEYS { pk-rsa | pk-rsa-kem }
     --    UKM ARE optional
     --    SMIME-CAPS { TYPE GenericHybridParameters
     --        IDENTIFIED BY id-rsa-kem }
     -- }"

/-- (RFC 9629, 6.1) -/
def KEMAlgorithmInformation_2023.part8 : String := "     KEM-ALGORITHM ::= CLASS {
       &id             OBJECT IDENTIFIER UNIQUE,
       &Value          OPTIONAL,
       &Params         OPTIONAL,
       &paramPresence  ParamOptions DEFAULT absent,
       &PublicKeySet   PUBLIC-KEY OPTIONAL,
       &Ukm            OPTIONAL,
       &ukmPresence    ParamOptions DEFAULT absent,
       &smimeCaps      SMIME-CAPS OPTIONAL
     } WITH SYNTAX {
       IDENTIFIER &id
       [VALUE &Value]
       [PARAMS [TYPE &Params] ARE &paramPresence]
       [PUBLIC-KEYS &PublicKeySet]
       [UKM [TYPE &Ukm] ARE &ukmPresence]
       [SMIME-CAPS &smimeCaps]
     }"

/-- (RFC 9629, 6.1) -/
def KEMAlgorithmInformation_2023.part9 : String := "     END"

/-- All of it. -/
def KEMAlgorithmInformation_2023 : String := "\n\n".intercalate ([KEMAlgorithmInformation_2023.part1, KEMAlgorithmInformation_2023.part2, KEMAlgorithmInformation_2023.part3, KEMAlgorithmInformation_2023.part4, KEMAlgorithmInformation_2023.part5, KEMAlgorithmInformation_2023.part6, KEMAlgorithmInformation_2023.part7, KEMAlgorithmInformation_2023.part8, KEMAlgorithmInformation_2023.part9])

/-- (RFC 9629, 6.2) -/
def CMS_KEMRecipientInfo_2023.part1 : String := "     CMS-KEMRecipientInfo-2023
       { iso(1) member-body(2) us(840) rsadsi(113549)
         pkcs(1) pkcs-9(9) smime(16) modules(0)
         id-mod-cms-kemri-2023(77) }"

/-- (RFC 9629, 6.2) -/
def CMS_KEMRecipientInfo_2023.part2 : String := "     DEFINITIONS IMPLICIT TAGS ::=
     BEGIN
     -- EXPORTS ALL;
     IMPORTS
       OTHER-RECIPIENT, CMSVersion, RecipientIdentifier,
       EncryptedKey, KeyDerivationAlgorithmIdentifier,
       KeyEncryptionAlgorithmIdentifier, UserKeyingMaterial
         FROM CryptographicMessageSyntax-2010  -- RFC 6268
           { iso(1) member-body(2) us(840) rsadsi(113549)
             pkcs(1) pkcs-9(9) smime(16) modules(0)
             id-mod-cms-2009(58) }
       KEM-ALGORITHM
         FROM KEMAlgorithmInformation-2023  -- RFC 9629
           { iso(1) identified-organization(3) dod(6) internet(1)
             security(5) mechanisms(5) pkix(7) id-mod(0)
             id-mod-kemAlgorithmInformation-2023(109) }
       AlgorithmIdentifier{}
         FROM AlgorithmInformation-2009  -- RFC 5912
           { iso(1) identified-organization(3) dod(6) internet(1)
             security(5) mechanisms(5) pkix(7) id-mod(0)
             id-mod-algorithmInformation-02(58) } ;"

/-- (RFC 9629, 6.2) -/
def CMS_KEMRecipientInfo_2023.part3 : String := "     --
     -- OtherRecipientInfo Types (ori-)
     --"

/-- (RFC 9629, 6.2) -/
def CMS_KEMRecipientInfo_2023.part4 : String := "     SupportedOtherRecipInfo OTHER-RECIPIENT ::= { ori-KEM, ... }"

/-- (RFC 9629, 6.2) -/
def CMS_KEMRecipientInfo_2023.part5 : String := "     ori-KEM OTHER-RECIPIENT ::= {
       KEMRecipientInfo IDENTIFIED BY id-ori-kem }"

/-- (RFC 9629, 6.2) -/
def CMS_KEMRecipientInfo_2023.part6 : String := "     id-ori OBJECT IDENTIFIER ::= { iso(1) member-body(2) us(840)
       rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) 13 }"

/-- (RFC 9629, 6.2) -/
def CMS_KEMRecipientInfo_2023.part7 : String := "     id-ori-kem OBJECT IDENTIFIER ::= { id-ori 3 }"

/-- (RFC 9629, 6.2) -/
def CMS_KEMRecipientInfo_2023.part8 : String := "     --
     -- KEMRecipientInfo
     --"

/-- (RFC 9629, 6.2) -/
def CMS_KEMRecipientInfo_2023.part9 : String := "     KEMRecipientInfo ::= SEQUENCE {
       version CMSVersion,  -- always set to 0
       rid RecipientIdentifier,
       kem KEMAlgorithmIdentifier,
       kemct OCTET STRING,
       kdf KeyDerivationAlgorithmIdentifier,
       kekLength INTEGER (1..65535),
       ukm [0] EXPLICIT UserKeyingMaterial OPTIONAL,
       wrap KeyEncryptionAlgorithmIdentifier,
       encryptedKey EncryptedKey }"

/-- (RFC 9629, 6.2) -/
def CMS_KEMRecipientInfo_2023.part10 : String := "     KEMAlgSet KEM-ALGORITHM ::= { ... }"

/-- (RFC 9629, 6.2) -/
def CMS_KEMRecipientInfo_2023.part11 : String := "     KEMAlgorithmIdentifier ::=
       AlgorithmIdentifier{ KEM-ALGORITHM, {KEMAlgSet} }"

/-- (RFC 9629, 6.2) -/
def CMS_KEMRecipientInfo_2023.part12 : String := "     --
     -- CMSORIforKEMOtherInfo
     --"

/-- (RFC 9629, 6.2) -/
def CMS_KEMRecipientInfo_2023.part13 : String := "     CMSORIforKEMOtherInfo ::= SEQUENCE {
       wrap KeyEncryptionAlgorithmIdentifier,
       kekLength INTEGER (1..65535),
       ukm [0] EXPLICIT UserKeyingMaterial OPTIONAL }"

/-- (RFC 9629, 6.2) -/
def CMS_KEMRecipientInfo_2023.part14 : String := "     END"

/-- All of it. -/
def CMS_KEMRecipientInfo_2023 : String := "\n\n".intercalate ([CMS_KEMRecipientInfo_2023.part1, CMS_KEMRecipientInfo_2023.part2, CMS_KEMRecipientInfo_2023.part3, CMS_KEMRecipientInfo_2023.part4, CMS_KEMRecipientInfo_2023.part5, CMS_KEMRecipientInfo_2023.part6, CMS_KEMRecipientInfo_2023.part7, CMS_KEMRecipientInfo_2023.part8, CMS_KEMRecipientInfo_2023.part9, CMS_KEMRecipientInfo_2023.part10, CMS_KEMRecipientInfo_2023.part11, CMS_KEMRecipientInfo_2023.part12, CMS_KEMRecipientInfo_2023.part13, CMS_KEMRecipientInfo_2023.part14])

end Crypto.Modules.Rfc9629
