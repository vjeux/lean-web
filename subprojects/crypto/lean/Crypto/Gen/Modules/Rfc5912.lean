/-!
# The modules of RFC 5912

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc5912

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part1 : String := "  PKIX-CommonTypes-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkixCommon-02(57)}"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part2 : String := "  DEFINITIONS EXPLICIT TAGS ::=
  BEGIN"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part3 : String := "  --  ATTRIBUTE
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part4 : String := "  --  Describe the set of data associated with an attribute of some type
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part5 : String := "  --  &id is an OID identifying the attribute
  --  &Type is the ASN.1 type structure for the attribute; not all
  --      attributes have a data structure, so this field is optional
  --  &minCount contains the minimum number of times the attribute can
  --      occur in an AttributeSet
  --  &maxCount contains the maximum number of times the attribute can
  --      appear in an AttributeSet
  --      Note: this cannot be automatically enforced as the field
  --      cannot be defaulted to MAX.
  --  &equality-match contains information about how matching should be
  --      done
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part6 : String := "  --  Currently we are using two different prefixes for attributes.
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part7 : String := "  --  at- for certificate attributes
  --  aa- for CMS attributes
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part8 : String := "  ATTRIBUTE ::= CLASS {
      &id             OBJECT IDENTIFIER UNIQUE,
      &Type           OPTIONAL,
      &equality-match MATCHING-RULE OPTIONAL,
      &minCount       INTEGER DEFAULT 1,
      &maxCount       INTEGER OPTIONAL
  } WITH SYNTAX {
      [TYPE &Type]
      [EQUALITY MATCHING RULE &equality-match]
      [COUNTS [MIN &minCount] [MAX &maxCount]]
      IDENTIFIED BY &id
  }"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part9 : String := "  -- Specification of MATCHING-RULE information object class
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part10 : String := "  MATCHING-RULE ::= CLASS {
    &ParentMatchingRules   MATCHING-RULE OPTIONAL,
    &AssertionType         OPTIONAL,
    &uniqueMatchIndicator  ATTRIBUTE OPTIONAL,
    &id                    OBJECT IDENTIFIER UNIQUE
  }
  WITH SYNTAX {
    [PARENT &ParentMatchingRules]
    [SYNTAX &AssertionType]
    [UNIQUE-MATCH-INDICATOR &uniqueMatchIndicator]
    ID &id
  }"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part11 : String := "  --  AttributeSet
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part12 : String := "  --  Used when a set of attributes is to occur.
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part13 : String := "  --  type contains the identifier of the attribute
  --  values contains a set of values where the structure of the ASN.1
  --      is defined by the attribute
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part14 : String := "  --  The parameter contains the set of objects describing
  --      those attributes that can occur in this location.
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part15 : String := "  AttributeSet{ATTRIBUTE:AttrSet} ::= SEQUENCE {
      type      ATTRIBUTE.&id({AttrSet}),
      values    SET SIZE (1..MAX) OF ATTRIBUTE.
                    &Type({AttrSet}{@type})
  }"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part16 : String := "  --  SingleAttribute
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part17 : String := "  --  Used for a single valued attribute
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part18 : String := "  --  The parameter contains the set of objects describing the
  --      attributes that can occur in this location
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part19 : String := "  SingleAttribute{ATTRIBUTE:AttrSet} ::= SEQUENCE {
      type      ATTRIBUTE.&id({AttrSet}),
      value     ATTRIBUTE.&Type({AttrSet}{@type})
  }"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part20 : String := "  --  EXTENSION
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part21 : String := "  --  This class definition is used to describe the association of
  --      object identifier and ASN.1 type structure for extensions
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part22 : String := "  --  All extensions are prefixed with ext-
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part23 : String := "  --  &id contains the object identifier for the extension
  --  &ExtnType specifies the ASN.1 type structure for the extension
  --  &Critical contains the set of legal values for the critical field.
  --      This is normally {TRUE|FALSE} but in some instances may be
  --      restricted to just one of these values.
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part24 : String := "  EXTENSION ::= CLASS {
      &id  OBJECT IDENTIFIER UNIQUE,
      &ExtnType,
      &Critical    BOOLEAN DEFAULT {TRUE | FALSE }
  } WITH SYNTAX {
      SYNTAX &ExtnType IDENTIFIED BY &id
      [CRITICALITY &Critical]
  }"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part25 : String := "  --  Extensions
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part26 : String := "  --  Used for a sequence of extensions.
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part27 : String := "  --  The parameter contains the set of legal extensions that can
  --  occur in this sequence.
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part28 : String := "  Extensions{EXTENSION:ExtensionSet} ::=
      SEQUENCE SIZE (1..MAX) OF Extension{{ExtensionSet}}"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part29 : String := "  --  Extension
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part30 : String := "  --  Used for a single extension
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part31 : String := "  --  The parameter contains the set of legal extensions that can
  --      occur in this extension.
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part32 : String := "  --  The restriction on the critical field has been commented out
  --  the authors are not completely sure it is correct.
  --  The restriction could be done using custom code rather than
  --  compiler-generated code, however.
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part33 : String := "  Extension{EXTENSION:ExtensionSet} ::= SEQUENCE {
      extnID      EXTENSION.&id({ExtensionSet}),
      critical    BOOLEAN
  --                     (EXTENSION.&Critical({ExtensionSet}{@extnID}))
                       DEFAULT FALSE,
      extnValue   OCTET STRING (CONTAINING
                  EXTENSION.&ExtnType({ExtensionSet}{@extnID}))"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part34 : String := "                  --  contains the DER encoding of the ASN.1 value
                  --  corresponding to the extension type identified
                  --  by extnID
  }"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part35 : String := "  --  Security Category
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part36 : String := "  --  Security categories are used both for specifying clearances and
  --  for labeling objects.  We move this here from RFC 3281 so that
  --  they will use a common single object class to express this
  --  information.
  --"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part37 : String := "  SECURITY-CATEGORY ::= TYPE-IDENTIFIER"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part38 : String := "  SecurityCategory{SECURITY-CATEGORY:Supported} ::= SEQUENCE {
      type      [0]  IMPLICIT SECURITY-CATEGORY.
              &id({Supported}),
      value     [1]  EXPLICIT SECURITY-CATEGORY.
              &Type({Supported}{@type})
  }"

/-- (RFC 5912, 2) -/
def PKIX_CommonTypes_2009.part39 : String := "  END"

/-- All of it. -/
def PKIX_CommonTypes_2009 : String := "\n\n".intercalate ([PKIX_CommonTypes_2009.part1, PKIX_CommonTypes_2009.part2, PKIX_CommonTypes_2009.part3, PKIX_CommonTypes_2009.part4, PKIX_CommonTypes_2009.part5, PKIX_CommonTypes_2009.part6, PKIX_CommonTypes_2009.part7, PKIX_CommonTypes_2009.part8, PKIX_CommonTypes_2009.part9, PKIX_CommonTypes_2009.part10, PKIX_CommonTypes_2009.part11, PKIX_CommonTypes_2009.part12, PKIX_CommonTypes_2009.part13, PKIX_CommonTypes_2009.part14, PKIX_CommonTypes_2009.part15, PKIX_CommonTypes_2009.part16, PKIX_CommonTypes_2009.part17, PKIX_CommonTypes_2009.part18, PKIX_CommonTypes_2009.part19, PKIX_CommonTypes_2009.part20, PKIX_CommonTypes_2009.part21, PKIX_CommonTypes_2009.part22, PKIX_CommonTypes_2009.part23, PKIX_CommonTypes_2009.part24, PKIX_CommonTypes_2009.part25, PKIX_CommonTypes_2009.part26, PKIX_CommonTypes_2009.part27, PKIX_CommonTypes_2009.part28, PKIX_CommonTypes_2009.part29, PKIX_CommonTypes_2009.part30, PKIX_CommonTypes_2009.part31, PKIX_CommonTypes_2009.part32, PKIX_CommonTypes_2009.part33, PKIX_CommonTypes_2009.part34, PKIX_CommonTypes_2009.part35, PKIX_CommonTypes_2009.part36, PKIX_CommonTypes_2009.part37, PKIX_CommonTypes_2009.part38, PKIX_CommonTypes_2009.part39])

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part1 : String := "AlgorithmInformation-2009
    {iso(1) identified-organization(3) dod(6) internet(1) security(5)
    mechanisms(5) pkix(7) id-mod(0)
    id-mod-algorithmInformation-02(58)}"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part2 : String := "DEFINITIONS EXPLICIT TAGS ::=
BEGIN
EXPORTS ALL;
IMPORTS"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part3 : String := "KeyUsage
FROM PKIX1Implicit-2009
    {iso(1) identified-organization(3) dod(6) internet(1)
    security(5) mechanisms(5) pkix(7) id-mod(0)
    id-mod-pkix1-implicit-02(59)} ;"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part4 : String := "--  Suggested prefixes for algorithm objects are:
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part5 : String := "--  mda-   Message Digest Algorithms
--  sa-    Signature Algorithms
--  kta-   Key Transport Algorithms (Asymmetric)
--  kaa-   Key Agreement Algorithms  (Asymmetric)
--  kwa-   Key Wrap Algorithms (Symmetric)
--  kda-   Key Derivation Algorithms
--  maca-  Message Authentication Code Algorithms
--  pk-    Public Key
--  cea-   Content (symmetric) Encryption Algorithms
--  cap-   S/MIME Capabilities"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part6 : String := "ParamOptions ::= ENUMERATED {
   required,         -- Parameters MUST be encoded in structure
   preferredPresent, -- Parameters SHOULD be encoded in structure
   preferredAbsent,  -- Parameters SHOULD NOT be encoded in structure
   absent,           -- Parameters MUST NOT be encoded in structure
   inheritable,      -- Parameters are inherited if not present
   optional,         -- Parameters MAY be encoded in the structure
   ...
}"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part7 : String := "--  DIGEST-ALGORITHM
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part8 : String := "--  Describes the basic information for ASN.1 and a digest
--      algorithm.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part9 : String := "--  &id - contains the OID identifying the digest algorithm
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part10 : String := "--  Additional information such as the length of the hash could have
--      been encoded.  Without a clear understanding of what information
--      is needed by applications, such extraneous information was not
--      considered to be of sufficent importance.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part11 : String := "--  Example:
--  mda-sha1 DIGEST-ALGORITHM ::= {
--      IDENTIFIER id-sha1
--      PARAMS TYPE NULL ARE preferredAbsent
--  }"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part12 : String := "DIGEST-ALGORITHM ::= CLASS {"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part13 : String := "    &id                 OBJECT IDENTIFIER UNIQUE,
    &Params             OPTIONAL,
    &paramPresence      ParamOptions DEFAULT absent
} WITH SYNTAX {
    IDENTIFIER &id
    [PARAMS [TYPE &Params] ARE &paramPresence ]
}"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part14 : String := "--  SIGNATURE-ALGORITHM
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part15 : String := "--  Describes the basic properties of a signature algorithm
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part16 : String := "--  &id - contains the OID identifying the signature algorithm
--  &Value - contains a type definition for the value structure of
--              the signature; if absent, implies that no ASN.1
--              encoding is performed on the value
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--  &HashSet - The set of hash algorithms used with this
--                  signature algorithm
--  &PublicKeySet - the set of public key algorithms for this
--                  signature algorithm
--  &smimeCaps - contains the object describing how the S/MIME
--              capabilities are presented.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part17 : String := "--  Example:
--  sig-RSA-PSS SIGNATURE-ALGORITHM ::= {
--     IDENTIFIER id-RSASSA-PSS
--     PARAMS TYPE RSASSA-PSS-params ARE required
--     HASHES { mda-sha1 | mda-md5, ... }
--     PUBLIC-KEYS { pk-rsa | pk-rsa-pss }
-- }"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part18 : String := "SIGNATURE-ALGORITHM ::= CLASS {
    &id             OBJECT IDENTIFIER UNIQUE,
    &Value          OPTIONAL,
    &Params         OPTIONAL,
    &paramPresence  ParamOptions DEFAULT absent,
    &HashSet        DIGEST-ALGORITHM OPTIONAL,
    &PublicKeySet   PUBLIC-KEY OPTIONAL,
    &smimeCaps      SMIME-CAPS OPTIONAL
} WITH SYNTAX {
    IDENTIFIER &id
    [VALUE &Value]
    [PARAMS [TYPE &Params] ARE &paramPresence ]
    [HASHES &HashSet]
    [PUBLIC-KEYS &PublicKeySet]
    [SMIME-CAPS &smimeCaps]
}"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part19 : String := "--  PUBLIC-KEY
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part20 : String := "--  Describes the basic properties of a public key
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part21 : String := "--  &id - contains the OID identifying the public key
--  &KeyValue - contains the type for the key value
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--  &keyUsage - contains the set of bits that are legal for this
--              key type.  Note that is does not make any statement
--              about how bits may be paired.
--  &PrivateKey - contains a type structure for encoding the private
--              key information.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part22 : String := "--  Example:
--  pk-rsa-pss PUBLIC-KEY ::= {
--      IDENTIFIER id-RSASSA-PSS
--      KEY RSAPublicKey
--      PARAMS TYPE RSASSA-PSS-params ARE optional
--      CERT-KEY-USAGE { .... }
--  }"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part23 : String := "PUBLIC-KEY ::= CLASS {
    &id             OBJECT IDENTIFIER UNIQUE,
    &KeyValue       OPTIONAL,
    &Params         OPTIONAL,
    &paramPresence  ParamOptions DEFAULT absent,
    &keyUsage       KeyUsage OPTIONAL,
    &PrivateKey     OPTIONAL
} WITH SYNTAX {
    IDENTIFIER &id
    [KEY &KeyValue]
    [PARAMS [TYPE &Params] ARE &paramPresence]
    [CERT-KEY-USAGE &keyUsage]
    [PRIVATE-KEY &PrivateKey]
}"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part24 : String := "--  KEY-TRANSPORT
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part25 : String := "--  Describes the basic properties of a key transport algorithm
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part26 : String := "--  &id - contains the OID identifying the key transport algorithm
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part27 : String := "--  &paramPresence - parameter presence requirement
--  &PublicKeySet - specifies which public keys are used with
--                       this algorithm
--  &smimeCaps - contains the object describing how the S/MIME
--              capabilities are presented.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part28 : String := "--  Example:
--  kta-rsaTransport KEY-TRANSPORT ::= {
--      IDENTIFIER &id
--      PARAMS TYPE NULL ARE required
--      PUBLIC-KEYS  { pk-rsa | pk-rsa-pss }
--  }"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part29 : String := "KEY-TRANSPORT ::= CLASS {
    &id                 OBJECT IDENTIFIER UNIQUE,
    &Params             OPTIONAL,
    &paramPresence      ParamOptions DEFAULT absent,
    &PublicKeySet       PUBLIC-KEY OPTIONAL,
    &smimeCaps          SMIME-CAPS OPTIONAL
} WITH SYNTAX {
    IDENTIFIER &id
    [PARAMS [TYPE &Params] ARE &paramPresence]
    [PUBLIC-KEYS &PublicKeySet]
    [SMIME-CAPS &smimeCaps]
}"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part30 : String := "--  KEY-AGREE
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part31 : String := "--  Describes the basic properties of a key agreement algorithm
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part32 : String := "--  &id - contains the OID identifying the key agreement algorithm
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--  &PublicKeySet - specifies which public keys are used with
--                        this algorithm
--  &Ukm - type of user keying material used
--  &ukmPresence - specifies the requirements to define the UKM field
--  &smimeCaps - contains the object describing how the S/MIME
--              capabilities are presented.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part33 : String := "--  Example:
--  kaa-dh-static-ephemeral KEY-AGREE ::= {
--      IDENTIFIER id-alg-ESDH
--      PARAMS TYPE KeyWrapAlgorithm ARE required
--      PUBLIC-KEYS {
--         {IDENTIFIER dh-public-number KEY DHPublicKey
--            PARAMS TYPE DHDomainParameters ARE inheritable }"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part34 : String := "--      }
--      - - UKM should be present but is not separately ASN.1-encoded
--      UKM ARE preferredPresent
--  }"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part35 : String := "KEY-AGREE ::= CLASS {
    &id             OBJECT IDENTIFIER UNIQUE,
    &Params         OPTIONAL,
    &paramPresence  ParamOptions DEFAULT absent,
    &PublicKeySet   PUBLIC-KEY OPTIONAL,
    &Ukm            OPTIONAL,
    &ukmPresence    ParamOptions DEFAULT absent,
    &smimeCaps      SMIME-CAPS OPTIONAL
} WITH SYNTAX {
    IDENTIFIER &id
    [PARAMS [TYPE &Params] ARE &paramPresence]
    [PUBLIC-KEYS &PublicKeySet]
    [UKM [TYPE &Ukm] ARE &ukmPresence]
    [SMIME-CAPS &smimeCaps]
}"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part36 : String := "--  KEY-WRAP
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part37 : String := "--  Describes the basic properties of a key wrap algorithm
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part38 : String := "--  &id - contains the OID identifying the key wrap algorithm
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--  &smimeCaps - contains the object describing how the S/MIME
--              capabilities are presented.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part39 : String := "--  Example:
--  kwa-cms3DESwrap KEY-WRAP ::= {
--      IDENTIFIER id-alg-CMS3DESwrap
--      PARAMS TYPE NULL ARE required
--  }"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part40 : String := "KEY-WRAP ::= CLASS {
    &id                OBJECT IDENTIFIER UNIQUE,
    &Params            OPTIONAL,
    &paramPresence     ParamOptions DEFAULT absent,
    &smimeCaps         SMIME-CAPS OPTIONAL
} WITH SYNTAX {
    IDENTIFIER &id
    [PARAMS [TYPE &Params] ARE &paramPresence]
    [SMIME-CAPS &smimeCaps]
}"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part41 : String := "--  KEY-DERIVATION
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part42 : String := "--  Describes the basic properties of a key derivation algorithm
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part43 : String := "--  &id - contains the OID identifying the key derivation algorithm
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--  &smimeCaps - contains the object describing how the S/MIME
--              capabilities are presented.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part44 : String := "--  Example:
--  kda-pbkdf2 KEY-DERIVATION ::= {
--      IDENTIFIER id-PBKDF2
--      PARAMS TYPE PBKDF2-params ARE required
--  }"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part45 : String := "KEY-DERIVATION ::= CLASS {
    &id                OBJECT IDENTIFIER UNIQUE,
    &Params            OPTIONAL,
    &paramPresence     ParamOptions DEFAULT absent,
    &smimeCaps         SMIME-CAPS OPTIONAL
} WITH SYNTAX {
    IDENTIFIER &id
    [PARAMS [TYPE &Params] ARE &paramPresence]
    [SMIME-CAPS &smimeCaps]
}"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part46 : String := "-- MAC-ALGORITHM
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part47 : String := "--  Describes the basic properties of a message
--      authentication code (MAC) algorithm
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part48 : String := "--  &id - contains the OID identifying the MAC algorithm
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--  &keyed - MAC algorithm is a keyed MAC algorithm
--  &smimeCaps - contains the object describing how the S/MIME
--              capabilities are presented.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part49 : String := "--  Some parameters that perhaps should have been added would be
--  fields with the minimum and maximum MAC lengths for
--  those MAC algorithms that allow truncations.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part50 : String := "--  Example:
--  maca-hmac-sha1 MAC-ALGORITHM ::= {
--      IDENTIFIER hMAC-SHA1"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part51 : String := "--      PARAMS TYPE NULL ARE preferredAbsent
--      IS KEYED MAC TRUE
--      SMIME-CAPS {IDENTIFIED BY hMAC-SHA1}
--  }"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part52 : String := "MAC-ALGORITHM ::= CLASS {
    &id                 OBJECT IDENTIFIER UNIQUE,
    &Params             OPTIONAL,
    &paramPresence      ParamOptions DEFAULT absent,
    &keyed              BOOLEAN,
    &smimeCaps          SMIME-CAPS OPTIONAL
} WITH SYNTAX {
    IDENTIFIER &id
    [PARAMS [TYPE &Params] ARE &paramPresence]
    IS-KEYED-MAC &keyed
    [SMIME-CAPS &smimeCaps]
}"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part53 : String := "--  CONTENT-ENCRYPTION
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part54 : String := "--  Describes the basic properties of a content encryption
--      algorithm
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part55 : String := "--  &id - contains the OID identifying the content
--        encryption algorithm
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--  &smimeCaps - contains the object describing how the S/MIME
--              capabilities are presented.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part56 : String := "--  Example:
--  cea-3DES-cbc CONTENT-ENCRYPTION ::= {
--      IDENTIFIER des-ede3-cbc
--      PARAMS TYPE IV ARE required
--      SMIME-CAPS { IDENTIFIED BY des-ede3-cbc }
--  }"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part57 : String := "CONTENT-ENCRYPTION ::= CLASS {
    &id                OBJECT IDENTIFIER UNIQUE,
    &Params            OPTIONAL,
    &paramPresence     ParamOptions DEFAULT absent,
    &smimeCaps         SMIME-CAPS OPTIONAL
} WITH SYNTAX {
    IDENTIFIER &id
    [PARAMS [TYPE &Params] ARE &paramPresence]
    [SMIME-CAPS &smimeCaps]
}"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part58 : String := "-- ALGORITHM
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part59 : String := "-- Describes a generic algorithm identifier
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part60 : String := "--  &id - contains the OID identifying the algorithm
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--  &smimeCaps - contains the object describing how the S/MIME
--              capabilities are presented.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part61 : String := "--  This would be used for cases where an algorithm of an unknown
--  type is used.  In general however, one should either define
--  a more complete algorithm structure (such as the one above)
--  or use the TYPE-IDENTIFIER class."

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part62 : String := "ALGORITHM ::= CLASS {
    &id OBJECT   IDENTIFIER UNIQUE,
    &Params      OPTIONAL,
    &paramPresence ParamOptions DEFAULT absent,
    &smimeCaps   SMIME-CAPS OPTIONAL
} WITH SYNTAX {
    IDENTIFIER &id
    [PARAMS [TYPE &Params] ARE &paramPresence]
    [SMIME-CAPS &smimeCaps]
}"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part63 : String := "-- AlgorithmIdentifier
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part64 : String := "-- Provides the generic structure that is used to encode algorithm
--    identification and the parameters associated with the
--    algorithm.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part65 : String := "-- The first parameter represents the type of the algorithm being
--    used.
-- The second parameter represents an object set containing the
--    algorithms that may occur in this situation.
--    The initial list of required algorithms should occur to the
--      left of an extension marker; all other algorithms should
--      occur to the right of an extension marker.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part66 : String := "-- The object class ALGORITHM can be used for generic unspecified
--     items.
-- If new ALGORITHM classes are defined, the fields &id and &Params
--     need to be present as fields in the object in order to use
--     this parameterized type.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part67 : String := "-- Example:"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part68 : String := "--    SignatureAlgorithmIdentifier ::=
--       AlgorithmIdentifier{SIGNATURE-ALGORITHM, {SignatureAlgSet}}"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part69 : String := "AlgorithmIdentifier{ALGORITHM-TYPE, ALGORITHM-TYPE:AlgorithmSet} ::=
        SEQUENCE {
            algorithm   ALGORITHM-TYPE.&id({AlgorithmSet}),
            parameters  ALGORITHM-TYPE.
                   &Params({AlgorithmSet}{@algorithm}) OPTIONAL
        }"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part70 : String := "--  S/MIME Capabilities
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part71 : String := "--  We have moved the SMIME-CAPS from the module for RFC 3851 to here
--  because it is used in RFC 4262 (X.509 Certificate Extension for
--  S/MIME Capabilities)
--
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part72 : String := "--  This class is used to represent an S/MIME capability.  S/MIME
--  capabilities are used to represent what algorithm capabilities
--  an individual has.  The classic example was the content encryption
--  algorithm RC2 where the algorithm id and the RC2 key lengths
--  supported needed to be advertised, but the IV used is not fixed.
--  Thus, for RC2 we used
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part73 : String := "--  cap-RC2CBC SMIME-CAPS ::= {
--      TYPE INTEGER ( 40 | 128 ) IDENTIFIED BY rc2-cbc }
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part74 : String := "--  where 40 and 128 represent the RC2 key length in number of bits.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part75 : String := "--  Another example where information needs to be shown is for
--  RSA-OAEP where only specific hash functions or mask generation
--  functions are supported, but the saltLength is specified by the
--  sender and not the recipient.  In this case, one can either
--  generate a number of capability items,
--  or a new S/MIME capability type could be generated where
--  multiple hash functions could be specified.
--
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part76 : String := "--  SMIME-CAP
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part77 : String := "--  This class is used to associate the type that describes the
--  capabilities with the object identifier.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part78 : String := "SMIME-CAPS ::= CLASS {
    &id         OBJECT IDENTIFIER UNIQUE,
    &Type       OPTIONAL
}
WITH SYNTAX { [TYPE &Type] IDENTIFIED BY &id }"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part79 : String := "--
--  Generic type - this is used for defining values.
--"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part80 : String := "--  Define a single S/MIME capability encoding"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part81 : String := "SMIMECapability{SMIME-CAPS:CapabilitySet} ::= SEQUENCE {
    capabilityID        SMIME-CAPS.&id({CapabilitySet}),
    parameters          SMIME-CAPS.&Type({CapabilitySet}
                            {@capabilityID}) OPTIONAL
}"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part82 : String := "--  Define a sequence of S/MIME capability values"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part83 : String := "SMIMECapabilities { SMIME-CAPS:CapabilitySet } ::=
        SEQUENCE SIZE (1..MAX) OF SMIMECapability{{CapabilitySet} }"

/-- (RFC 5912, 3) -/
def AlgorithmInformation_2009.part84 : String := "END"

/-- All of it. -/
def AlgorithmInformation_2009 : String := "\n\n".intercalate ([AlgorithmInformation_2009.part1, AlgorithmInformation_2009.part2, AlgorithmInformation_2009.part3, AlgorithmInformation_2009.part4, AlgorithmInformation_2009.part5, AlgorithmInformation_2009.part6, AlgorithmInformation_2009.part7, AlgorithmInformation_2009.part8, AlgorithmInformation_2009.part9, AlgorithmInformation_2009.part10, AlgorithmInformation_2009.part11, AlgorithmInformation_2009.part12, AlgorithmInformation_2009.part13, AlgorithmInformation_2009.part14, AlgorithmInformation_2009.part15, AlgorithmInformation_2009.part16, AlgorithmInformation_2009.part17, AlgorithmInformation_2009.part18, AlgorithmInformation_2009.part19, AlgorithmInformation_2009.part20, AlgorithmInformation_2009.part21, AlgorithmInformation_2009.part22, AlgorithmInformation_2009.part23, AlgorithmInformation_2009.part24, AlgorithmInformation_2009.part25, AlgorithmInformation_2009.part26, AlgorithmInformation_2009.part27, AlgorithmInformation_2009.part28, AlgorithmInformation_2009.part29, AlgorithmInformation_2009.part30, AlgorithmInformation_2009.part31, AlgorithmInformation_2009.part32, AlgorithmInformation_2009.part33, AlgorithmInformation_2009.part34, AlgorithmInformation_2009.part35, AlgorithmInformation_2009.part36, AlgorithmInformation_2009.part37, AlgorithmInformation_2009.part38, AlgorithmInformation_2009.part39, AlgorithmInformation_2009.part40, AlgorithmInformation_2009.part41, AlgorithmInformation_2009.part42, AlgorithmInformation_2009.part43, AlgorithmInformation_2009.part44, AlgorithmInformation_2009.part45, AlgorithmInformation_2009.part46, AlgorithmInformation_2009.part47, AlgorithmInformation_2009.part48, AlgorithmInformation_2009.part49, AlgorithmInformation_2009.part50] ++
  [AlgorithmInformation_2009.part51, AlgorithmInformation_2009.part52, AlgorithmInformation_2009.part53, AlgorithmInformation_2009.part54, AlgorithmInformation_2009.part55, AlgorithmInformation_2009.part56, AlgorithmInformation_2009.part57, AlgorithmInformation_2009.part58, AlgorithmInformation_2009.part59, AlgorithmInformation_2009.part60, AlgorithmInformation_2009.part61, AlgorithmInformation_2009.part62, AlgorithmInformation_2009.part63, AlgorithmInformation_2009.part64, AlgorithmInformation_2009.part65, AlgorithmInformation_2009.part66, AlgorithmInformation_2009.part67, AlgorithmInformation_2009.part68, AlgorithmInformation_2009.part69, AlgorithmInformation_2009.part70, AlgorithmInformation_2009.part71, AlgorithmInformation_2009.part72, AlgorithmInformation_2009.part73, AlgorithmInformation_2009.part74, AlgorithmInformation_2009.part75, AlgorithmInformation_2009.part76, AlgorithmInformation_2009.part77, AlgorithmInformation_2009.part78, AlgorithmInformation_2009.part79, AlgorithmInformation_2009.part80, AlgorithmInformation_2009.part81, AlgorithmInformation_2009.part82, AlgorithmInformation_2009.part83, AlgorithmInformation_2009.part84])

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part1 : String := "  OCSP-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-ocsp-02(48)}
  DEFINITIONS EXPLICIT TAGS ::=
  BEGIN
  IMPORTS"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part2 : String := "  Extensions{}, EXTENSION, ATTRIBUTE
  FROM PKIX-CommonTypes-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkixCommon-02(57)}"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part3 : String := "  AlgorithmIdentifier{}, DIGEST-ALGORITHM, SIGNATURE-ALGORITHM
  FROM AlgorithmInformation-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0)
      id-mod-algorithmInformation-02(58)}"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part4 : String := "  AuthorityInfoAccessSyntax, GeneralName, CrlEntryExtensions, CRLReason
  FROM PKIX1Implicit-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-implicit-02(59)}"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part5 : String := "  Name, CertificateSerialNumber, id-kp, id-ad-ocsp, Certificate
  FROM PKIX1Explicit-2009"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part6 : String := "      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-explicit-02(51)}"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part7 : String := "  sa-dsaWithSHA1, sa-rsaWithMD2, sa-rsaWithMD5, sa-rsaWithSHA1
  FROM PKIXAlgs-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0)
      id-mod-pkix1-algorithms2008-02(56)};"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part8 : String := "  OCSPRequest     ::=     SEQUENCE {
      tbsRequest                  TBSRequest,
      optionalSignature   [0]     EXPLICIT Signature OPTIONAL }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part9 : String := "  TBSRequest      ::=     SEQUENCE {
      version             [0] EXPLICIT Version DEFAULT v1,
      requestorName       [1] EXPLICIT GeneralName OPTIONAL,
      requestList             SEQUENCE OF Request,
      requestExtensions   [2] EXPLICIT Extensions {{re-ocsp-nonce |
                                  re-ocsp-response, ...}} OPTIONAL }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part10 : String := "  Signature       ::=     SEQUENCE {
      signatureAlgorithm   AlgorithmIdentifier
                               { SIGNATURE-ALGORITHM, {...}},
      signature            BIT STRING,
      certs            [0] EXPLICIT SEQUENCE OF Certificate OPTIONAL }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part11 : String := "  Version  ::=  INTEGER  {  v1(0) }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part12 : String := "  Request ::=     SEQUENCE {
      reqCert                    CertID,
      singleRequestExtensions    [0] EXPLICIT Extensions
                                         { {re-ocsp-service-locator,
                                                ...}} OPTIONAL }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part13 : String := "  CertID ::= SEQUENCE {
      hashAlgorithm            AlgorithmIdentifier
                                   {DIGEST-ALGORITHM, {...}},
      issuerNameHash     OCTET STRING, -- Hash of Issuer's DN
      issuerKeyHash      OCTET STRING, -- Hash of Issuer's public key
      serialNumber       CertificateSerialNumber }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part14 : String := "  OCSPResponse ::= SEQUENCE {
     responseStatus         OCSPResponseStatus,
     responseBytes          [0] EXPLICIT ResponseBytes OPTIONAL }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part15 : String := "  OCSPResponseStatus ::= ENUMERATED {
      successful            (0), --Response has valid confirmations
      malformedRequest      (1), --Illegal confirmation request
      internalError         (2), --Internal error in issuer
      tryLater              (3), --Try again later
                                 -- (4) is not used
      sigRequired           (5), --Must sign the request
      unauthorized          (6)  --Request unauthorized
  }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part16 : String := "  RESPONSE ::= TYPE-IDENTIFIER"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part17 : String := "  ResponseSet RESPONSE ::= {basicResponse, ...}"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part18 : String := "  ResponseBytes ::=       SEQUENCE {
      responseType        RESPONSE.
                              &id ({ResponseSet}),
      response            OCTET STRING (CONTAINING RESPONSE.
                              &Type({ResponseSet}{@responseType}))}"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part19 : String := "  basicResponse RESPONSE ::=
      { BasicOCSPResponse IDENTIFIED BY id-pkix-ocsp-basic }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part20 : String := "  BasicOCSPResponse       ::= SEQUENCE {
     tbsResponseData      ResponseData,
     signatureAlgorithm   AlgorithmIdentifier{SIGNATURE-ALGORITHM,
                              {sa-dsaWithSHA1 | sa-rsaWithSHA1 |
                                   sa-rsaWithMD5 | sa-rsaWithMD2, ...}},
     signature            BIT STRING,
     certs            [0] EXPLICIT SEQUENCE OF Certificate OPTIONAL }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part21 : String := "  ResponseData ::= SEQUENCE {
     version              [0] EXPLICIT Version DEFAULT v1,
     responderID              ResponderID,
     producedAt               GeneralizedTime,
     responses                SEQUENCE OF SingleResponse,
     responseExtensions   [1] EXPLICIT Extensions
                                  {{re-ocsp-nonce, ...}} OPTIONAL }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part22 : String := "  ResponderID ::= CHOICE {
     byName   [1] Name,
     byKey    [2] KeyHash }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part23 : String := "  KeyHash ::= OCTET STRING --SHA-1 hash of responder's public key
                           -- (excluding the tag and length fields)"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part24 : String := "  SingleResponse ::= SEQUENCE {
     certID                       CertID,
     certStatus                   CertStatus,
     thisUpdate                   GeneralizedTime,
     nextUpdate           [0]     EXPLICIT GeneralizedTime OPTIONAL,
     singleExtensions     [1]     EXPLICIT Extensions{{re-ocsp-crl |
                                               re-ocsp-archive-cutoff |
                                                CrlEntryExtensions, ...}
                                               } OPTIONAL }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part25 : String := "  CertStatus ::= CHOICE {
      good                [0]     IMPLICIT NULL,
      revoked             [1]     IMPLICIT RevokedInfo,
      unknown             [2]     IMPLICIT UnknownInfo }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part26 : String := "  RevokedInfo ::= SEQUENCE {
      revocationTime              GeneralizedTime,
      revocationReason    [0]     EXPLICIT CRLReason OPTIONAL }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part27 : String := "  UnknownInfo ::= NULL"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part28 : String := "  ArchiveCutoff ::= GeneralizedTime"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part29 : String := "  AcceptableResponses ::= SEQUENCE OF RESPONSE.&id({ResponseSet})"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part30 : String := "  ServiceLocator ::= SEQUENCE {
      issuer    Name,
      locator   AuthorityInfoAccessSyntax }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part31 : String := "  CrlID ::= SEQUENCE {
      crlUrl               [0]     EXPLICIT IA5String OPTIONAL,
      crlNum               [1]     EXPLICIT INTEGER OPTIONAL,
      crlTime              [2]     EXPLICIT GeneralizedTime OPTIONAL }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part32 : String := "  --  Request Extensions"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part33 : String := "  re-ocsp-nonce EXTENSION ::= { SYNTAX OCTET STRING IDENTIFIED
                                    BY id-pkix-ocsp-nonce }
  re-ocsp-response EXTENSION ::= { SYNTAX AcceptableResponses IDENTIFIED
                                       BY id-pkix-ocsp-response }
  re-ocsp-service-locator EXTENSION ::= { SYNTAX ServiceLocator
                                          IDENTIFIED BY
                                          id-pkix-ocsp-service-locator }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part34 : String := "  --  Response Extensions"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part35 : String := "  re-ocsp-crl EXTENSION ::= { SYNTAX CrlID IDENTIFIED BY
                                  id-pkix-ocsp-crl }
  re-ocsp-archive-cutoff EXTENSION ::= { SYNTAX ArchiveCutoff
                                         IDENTIFIED BY
                                         id-pkix-ocsp-archive-cutoff }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part36 : String := "  -- Object Identifiers"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part37 : String := "  id-kp-OCSPSigning            OBJECT IDENTIFIER ::= { id-kp 9 }
  id-pkix-ocsp                 OBJECT IDENTIFIER ::= id-ad-ocsp
  id-pkix-ocsp-basic           OBJECT IDENTIFIER ::= { id-pkix-ocsp 1 }
  id-pkix-ocsp-nonce           OBJECT IDENTIFIER ::= { id-pkix-ocsp 2 }
  id-pkix-ocsp-crl             OBJECT IDENTIFIER ::= { id-pkix-ocsp 3 }
  id-pkix-ocsp-response        OBJECT IDENTIFIER ::= { id-pkix-ocsp 4 }
  id-pkix-ocsp-nocheck         OBJECT IDENTIFIER ::= { id-pkix-ocsp 5 }
  id-pkix-ocsp-archive-cutoff  OBJECT IDENTIFIER ::= { id-pkix-ocsp 6 }
  id-pkix-ocsp-service-locator OBJECT IDENTIFIER ::= { id-pkix-ocsp 7 }"

/-- (RFC 5912, 4, erratum 3259) -/
def OCSP_2009.part38 : String := "  END"

/-- All of it. -/
def OCSP_2009 : String := "\n\n".intercalate ([OCSP_2009.part1, OCSP_2009.part2, OCSP_2009.part3, OCSP_2009.part4, OCSP_2009.part5, OCSP_2009.part6, OCSP_2009.part7, OCSP_2009.part8, OCSP_2009.part9, OCSP_2009.part10, OCSP_2009.part11, OCSP_2009.part12, OCSP_2009.part13, OCSP_2009.part14, OCSP_2009.part15, OCSP_2009.part16, OCSP_2009.part17, OCSP_2009.part18, OCSP_2009.part19, OCSP_2009.part20, OCSP_2009.part21, OCSP_2009.part22, OCSP_2009.part23, OCSP_2009.part24, OCSP_2009.part25, OCSP_2009.part26, OCSP_2009.part27, OCSP_2009.part28, OCSP_2009.part29, OCSP_2009.part30, OCSP_2009.part31, OCSP_2009.part32, OCSP_2009.part33, OCSP_2009.part34, OCSP_2009.part35, OCSP_2009.part36, OCSP_2009.part37, OCSP_2009.part38])

/-- (RFC 5912, 5) -/
def PKCS_10.part1 : String := "  PKCS-10
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
        mechanisms(5) pkix(7) id-mod(0) id-mod-pkcs10-2009(69)}
  DEFINITIONS IMPLICIT TAGS ::=
  BEGIN
  IMPORTS"

/-- (RFC 5912, 5) -/
def PKCS_10.part2 : String := "  AlgorithmIdentifier{}, DIGEST-ALGORITHM, SIGNATURE-ALGORITHM,
      PUBLIC-KEY
  FROM AlgorithmInformation-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0)
      id-mod-algorithmInformation-02(58)}"

/-- (RFC 5912, 5) -/
def PKCS_10.part3 : String := "  ATTRIBUTE, Name
  FROM PKIX1Explicit-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-explicit-02(51)};"

/-- (RFC 5912, 5) -/
def PKCS_10.part4 : String := "  -- Certificate requests
  CertificationRequestInfo ::= SEQUENCE {
      version       INTEGER { v1(0) } (v1, ... ),
      subject       Name,
      subjectPKInfo SubjectPublicKeyInfo{{ PKInfoAlgorithms }},
      attributes    [0] Attributes{{ CRIAttributes }}
  }"

/-- (RFC 5912, 5) -/
def PKCS_10.part5 : String := "  SubjectPublicKeyInfo {PUBLIC-KEY: IOSet} ::= SEQUENCE {
      algorithm        AlgorithmIdentifier {PUBLIC-KEY, {IOSet}},
      subjectPublicKey BIT STRING
  }
  PKInfoAlgorithms PUBLIC-KEY ::= {
      ... -- add any locally defined algorithms here -- }"

/-- (RFC 5912, 5) -/
def PKCS_10.part6 : String := "  Attributes { ATTRIBUTE:IOSet } ::= SET OF Attribute{{ IOSet }}"

/-- (RFC 5912, 5) -/
def PKCS_10.part7 : String := "  CRIAttributes  ATTRIBUTE  ::= {
      ... -- add any locally defined attributes here -- }"

/-- (RFC 5912, 5) -/
def PKCS_10.part8 : String := "  Attribute { ATTRIBUTE:IOSet } ::= SEQUENCE {
      type   ATTRIBUTE.&id({IOSet}),
      values SET SIZE(1..MAX) OF ATTRIBUTE.&Type({IOSet}{@type})
  }"

/-- (RFC 5912, 5) -/
def PKCS_10.part9 : String := "  CertificationRequest ::= SEQUENCE {
      certificationRequestInfo  CertificationRequestInfo,
      signatureAlgorithm        AlgorithmIdentifier{SIGNATURE-ALGORITHM,
                                    { SignatureAlgorithms }},
      signature                 BIT STRING
  }"

/-- (RFC 5912, 5) -/
def PKCS_10.part10 : String := "  SignatureAlgorithms SIGNATURE-ALGORITHM ::= {
      ... -- add any locally defined algorithms here -- }"

/-- (RFC 5912, 5) -/
def PKCS_10.part11 : String := "  END"

/-- All of it. -/
def PKCS_10 : String := "\n\n".intercalate ([PKCS_10.part1, PKCS_10.part2, PKCS_10.part3, PKCS_10.part4, PKCS_10.part5, PKCS_10.part6, PKCS_10.part7, PKCS_10.part8, PKCS_10.part9, PKCS_10.part10, PKCS_10.part11])

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part1 : String := "   PKIXAlgs-2009 { iso(1) identified-organization(3) dod(6)
     internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
     id-mod-pkix1-algorithms2008-02(56) }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part2 : String := "   DEFINITIONS EXPLICIT TAGS ::=
   BEGIN
   IMPORTS"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part3 : String := "   PUBLIC-KEY, SIGNATURE-ALGORITHM, DIGEST-ALGORITHM, SMIME-CAPS
   FROM AlgorithmInformation-2009
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0)
       id-mod-algorithmInformation-02(58)}"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part4 : String := "   mda-sha224, mda-sha256, mda-sha384, mda-sha512
   FROM PKIX1-PSS-OAEP-Algorithms-2009
       {iso(1) identified-organization(3) dod(6) internet(1)
       security(5) mechanisms(5) pkix(7) id-mod(0)
       id-mod-pkix1-rsa-pkalgs-02(54)} ;"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part5 : String := "   --
   -- Public Key (pk-) Algorithms
   --"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part6 : String := "   PublicKeys PUBLIC-KEY ::= {
    pk-rsa  |
    pk-dsa  |
    pk-dh   |
    pk-kea,
    ...,
    pk-ec   |
    pk-ecDH |
    pk-ecMQV
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part7 : String := "   --
   -- Signature Algorithms (sa-)
   --"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part8 : String := "   SignatureAlgs SIGNATURE-ALGORITHM ::= {
    sa-rsaWithMD2      |
    sa-rsaWithMD5      |
    sa-rsaWithSHA1     |
    sa-dsaWithSHA1     |
    sa-ecdsaWithSHA1,
    ..., -- Extensible
    sa-dsaWithSHA224   |
    sa-dsaWithSHA256   |
    sa-ecdsaWithSHA224 |
    sa-ecdsaWithSHA256 |
    sa-ecdsaWithSHA384 |
    sa-ecdsaWithSHA512
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part9 : String := "   --
   -- S/MIME CAPS for algorithms in this document
   --
   -- For all of the algorithms laid out in this document, the
   -- parameters field for the S/MIME capabilities is defined as
   -- ABSENT as there are no specific values that need to be known
   -- by the receiver for negotiation."

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part10 : String := "   --"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part11 : String := "   SMimeCaps SMIME-CAPS ::= {
    sa-rsaWithMD2.&smimeCaps      |
    sa-rsaWithMD5.&smimeCaps      |
    sa-rsaWithSHA1.&smimeCaps     |
    sa-dsaWithSHA1.&smimeCaps     |
    sa-dsaWithSHA224.&smimeCaps   |
    sa-dsaWithSHA256.&smimeCaps   |
    sa-ecdsaWithSHA1.&smimeCaps   |
    sa-ecdsaWithSHA224.&smimeCaps |
    sa-ecdsaWithSHA256.&smimeCaps |
    sa-ecdsaWithSHA384.&smimeCaps |
    sa-ecdsaWithSHA512.&smimeCaps,
    ... }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part12 : String := "   -- RSA PK Algorithm, Parameters, and Keys"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part13 : String := "   pk-rsa PUBLIC-KEY ::= {
    IDENTIFIER rsaEncryption
    KEY RSAPublicKey
    PARAMS TYPE NULL ARE required
    -- Private key format not in this module --
    CERT-KEY-USAGE {digitalSignature, nonRepudiation,
    keyEncipherment, dataEncipherment, keyCertSign, cRLSign}
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part14 : String := "   rsaEncryption OBJECT IDENTIFIER ::= {
    iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
    pkcs-1(1) 1 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part15 : String := "   RSAPublicKey ::= SEQUENCE {
    modulus         INTEGER, -- n
    publicExponent  INTEGER  -- e
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part16 : String := "   -- DSA PK Algorithm, Parameters, and Keys"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part17 : String := "   pk-dsa PUBLIC-KEY ::= {
    IDENTIFIER id-dsa
    KEY DSAPublicKey
    PARAMS TYPE DSA-Params ARE inheritable
    -- Private key format not in this module --
    CERT-KEY-USAGE { digitalSignature, nonRepudiation, keyCertSign,
                        cRLSign }
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part18 : String := "   id-dsa OBJECT IDENTIFIER ::= {
    iso(1) member-body(2) us(840) x9-57(10040) x9algorithm(4) 1 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part19 : String := "   DSA-Params ::= SEQUENCE {
    p  INTEGER,
    q  INTEGER,
    g  INTEGER
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part20 : String := "   DSAPublicKey ::= INTEGER --  public key, y"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part21 : String := "   -- Diffie-Hellman PK Algorithm, Parameters, and Keys"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part22 : String := "   pk-dh PUBLIC-KEY ::= {
    IDENTIFIER dhpublicnumber
    KEY DHPublicKey
    PARAMS TYPE DomainParameters ARE inheritable
    -- Private key format not in this module --
    CERT-KEY-USAGE {keyAgreement, encipherOnly, decipherOnly }
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part23 : String := "   dhpublicnumber OBJECT IDENTIFIER ::= {
    iso(1) member-body(2) us(840) ansi-x942(10046)
    number-type(2) 1 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part24 : String := "   DomainParameters ::= SEQUENCE {
    p                INTEGER,           -- odd prime, p=jq +1
    g                INTEGER,           -- generator, g
    q                INTEGER,           -- factor of p-1
    j                INTEGER OPTIONAL,  -- subgroup factor, j>= 2
    validationParams  ValidationParams OPTIONAL
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part25 : String := "   ValidationParams ::= SEQUENCE {
    seed         BIT STRING,
    pgenCounter  INTEGER
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part26 : String := "   DHPublicKey ::= INTEGER  -- public key, y = g^x mod p"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part27 : String := "   -- KEA PK Algorithm and Parameters"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part28 : String := "   pk-kea PUBLIC-KEY ::= {
    IDENTIFIER id-keyExchangeAlgorithm
    -- key is not encoded --
    PARAMS TYPE KEA-Params-Id ARE required
    -- Private key format not in this module --
    CERT-KEY-USAGE {keyAgreement, encipherOnly, decipherOnly }
   }
   id-keyExchangeAlgorithm OBJECT IDENTIFIER ::= {
       joint-iso-itu-t(2) country(16) us(840) organization(1)
       gov(101) dod(2) infosec(1) algorithms(1) 22 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part29 : String := "   KEA-Params-Id ::= OCTET STRING"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part30 : String := "   -- Elliptic Curve (EC) Signatures: Unrestricted Algorithms
   --  (Section 2.1.1 of RFC 5480)
   --"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part31 : String := "   -- EC Unrestricted Algorithm ID -- -- this is used for ECDSA"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part32 : String := "   pk-ec PUBLIC-KEY ::= {
    IDENTIFIER id-ecPublicKey
    KEY ECPoint
    PARAMS TYPE ECParameters ARE required
    -- Private key format not in this module --
    CERT-KEY-USAGE { digitalSignature, nonRepudiation, keyAgreement,
                         keyCertSign, cRLSign }
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part33 : String := "   ECPoint ::= OCTET STRING -- see RFC 5480 for syntax and restrictions"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part34 : String := "   id-ecPublicKey OBJECT IDENTIFIER ::= {
    iso(1) member-body(2) us(840) ansi-X9-62(10045) keyType(2) 1 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part35 : String := "   -- Elliptic Curve (EC) Signatures: Restricted Algorithms
   --  (Section 2.1.2 of RFC 5480)
   --"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part36 : String := "   -- EC Diffie-Hellman Algorithm ID"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part37 : String := "   pk-ecDH PUBLIC-KEY ::= {
    IDENTIFIER id-ecDH
    KEY ECPoint
    PARAMS TYPE ECParameters ARE required
    -- Private key format not in this module --
    CERT-KEY-USAGE { keyAgreement, encipherOnly, decipherOnly }
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part38 : String := "   id-ecDH OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) certicom(132) schemes(1)
    ecdh(12) }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part39 : String := "   -- EC Menezes-Qu-Vanstone Algorithm ID"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part40 : String := "   pk-ecMQV PUBLIC-KEY ::= {
    IDENTIFIER id-ecMQV
    KEY ECPoint
    PARAMS TYPE ECParameters ARE required
    -- Private key format not in this module --
    CERT-KEY-USAGE { keyAgreement, encipherOnly, decipherOnly }
   }
   id-ecMQV OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) certicom(132) schemes(1)
    ecmqv(13) }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part41 : String := "   -- Parameters and Keys for both Restricted and Unrestricted EC"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part42 : String := "   ECParameters ::= CHOICE {
    namedCurve      CURVE.&id({NamedCurve})"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part43 : String := "    -- implicitCurve   NULL
      -- implicitCurve MUST NOT be used in PKIX
    -- specifiedCurve  SpecifiedCurve
      -- specifiedCurve MUST NOT be used in PKIX
      -- Details for specifiedCurve can be found in [X9.62]
      -- Any future additions to this CHOICE should be coordinated
      -- with ANSI X.9.
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part44 : String := "   -- If you need to be able to decode ANSI X.9 parameter structures,
   -- uncomment the implicitCurve and specifiedCurve above, and also
   -- uncomment the following:
   --(WITH COMPONENTS {namedCurve PRESENT})"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part45 : String := "   -- Sec 2.1.1.1 Named Curve"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part46 : String := "   CURVE ::= CLASS { &id OBJECT IDENTIFIER UNIQUE }
    WITH SYNTAX { ID &id }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part47 : String := "   NamedCurve CURVE ::= {
   { ID secp192r1 } | { ID sect163k1 } | { ID sect163r2 } |
   { ID secp224r1 } | { ID sect233k1 } | { ID sect233r1 } |
   { ID secp256r1 } | { ID sect283k1 } | { ID sect283r1 } |
   { ID secp384r1 } | { ID sect409k1 } | { ID sect409r1 } |
   { ID secp521r1 } | { ID sect571k1 } | { ID sect571r1 },
   ... -- Extensible
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part48 : String := "   -- Note in [X9.62] the curves are referred to as 'ansiX9' as
   -- opposed to 'sec'.  For example, secp192r1 is the same curve as
   -- ansix9p192r1."

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part49 : String := "   -- Note that in [PKI-ALG] the secp192r1 curve was referred to as
   -- prime192v1 and the secp256r1 curve was referred to as
   -- prime256v1."

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part50 : String := "   -- Note that [FIPS186-3] refers to secp192r1 as P-192,
   -- secp224r1 as P-224, secp256r1 as P-256, secp384r1 as P-384,
   -- and secp521r1 as P-521."

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part51 : String := "   secp192r1 OBJECT IDENTIFIER ::= {"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part52 : String := "    iso(1) member-body(2) us(840) ansi-X9-62(10045) curves(3)
    prime(1) 1 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part53 : String := "   sect163k1 OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) certicom(132) curve(0) 1 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part54 : String := "   sect163r2 OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) certicom(132) curve(0) 15 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part55 : String := "   secp224r1 OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) certicom(132) curve(0) 33 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part56 : String := "   sect233k1 OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) certicom(132) curve(0) 26 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part57 : String := "   sect233r1 OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) certicom(132) curve(0) 27 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part58 : String := "   secp256r1 OBJECT IDENTIFIER ::= {
    iso(1) member-body(2) us(840) ansi-X9-62(10045) curves(3)
    prime(1) 7 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part59 : String := "   sect283k1 OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) certicom(132) curve(0) 16 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part60 : String := "   sect283r1 OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) certicom(132) curve(0) 17 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part61 : String := "   secp384r1 OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) certicom(132) curve(0) 34 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part62 : String := "   sect409k1 OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) certicom(132) curve(0) 36 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part63 : String := "   sect409r1 OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) certicom(132) curve(0) 37 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part64 : String := "   secp521r1 OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) certicom(132) curve(0) 35 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part65 : String := "   sect571k1 OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) certicom(132) curve(0) 38 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part66 : String := "   sect571r1 OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) certicom(132) curve(0) 39 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part67 : String := "   -- RSA with MD-2
   sa-rsaWithMD2 SIGNATURE-ALGORITHM ::= {
    IDENTIFIER md2WithRSAEncryption
    PARAMS TYPE NULL ARE required
    HASHES { mda-md2 }
    PUBLIC-KEYS { pk-rsa }
    SMIME-CAPS { IDENTIFIED BY md2WithRSAEncryption }
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part68 : String := "   md2WithRSAEncryption OBJECT IDENTIFIER ::= {
    iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
    pkcs-1(1) 2 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part69 : String := "   -- RSA with MD-5"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part70 : String := "   sa-rsaWithMD5 SIGNATURE-ALGORITHM ::= {
    IDENTIFIER md5WithRSAEncryption
    PARAMS TYPE NULL ARE required
    HASHES { mda-md5 }
    PUBLIC-KEYS { pk-rsa }
    SMIME-CAPS { IDENTIFIED BY md5WithRSAEncryption }
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part71 : String := "   md5WithRSAEncryption OBJECT IDENTIFIER ::= {
    iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
    pkcs-1(1) 4 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part72 : String := "   -- RSA with SHA-1"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part73 : String := "   sa-rsaWithSHA1 SIGNATURE-ALGORITHM ::= {
    IDENTIFIER sha1WithRSAEncryption
    PARAMS TYPE NULL ARE required
    HASHES { mda-sha1 }
    PUBLIC-KEYS { pk-rsa }
    SMIME-CAPS {IDENTIFIED BY sha1WithRSAEncryption }
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part74 : String := "   sha1WithRSAEncryption OBJECT IDENTIFIER ::= {
    iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
    pkcs-1(1) 5 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part75 : String := "   -- DSA with SHA-1"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part76 : String := "   sa-dsaWithSHA1 SIGNATURE-ALGORITHM ::= {
    IDENTIFIER dsa-with-sha1
    VALUE DSA-Sig-Value
    PARAMS TYPE NULL ARE absent
    HASHES { mda-sha1 }
    PUBLIC-KEYS { pk-dsa }
    SMIME-CAPS { IDENTIFIED BY dsa-with-sha1 }
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part77 : String := "   dsa-with-sha1 OBJECT IDENTIFIER ::=  {
    iso(1) member-body(2) us(840) x9-57(10040) x9algorithm(4) 3 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part78 : String := "   -- DSA with SHA-224"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part79 : String := "   sa-dsaWithSHA224 SIGNATURE-ALGORITHM ::= {
    IDENTIFIER dsa-with-sha224
    VALUE DSA-Sig-Value
    PARAMS TYPE NULL ARE absent
    HASHES { mda-sha224 }
    PUBLIC-KEYS { pk-dsa }
    SMIME-CAPS { IDENTIFIED BY dsa-with-sha224 }
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part80 : String := "   dsa-with-sha224 OBJECT IDENTIFIER  ::=  {
    joint-iso-ccitt(2) country(16) us(840) organization(1) gov(101)
    csor(3) algorithms(4) id-dsa-with-sha2(3) 1 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part81 : String := "   -- DSA with SHA-256"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part82 : String := "   sa-dsaWithSHA256 SIGNATURE-ALGORITHM ::= {
    IDENTIFIER dsa-with-sha256
    VALUE DSA-Sig-Value
    PARAMS TYPE NULL ARE absent
    HASHES { mda-sha256 }
    PUBLIC-KEYS { pk-dsa }
    SMIME-CAPS { IDENTIFIED BY dsa-with-sha256 }
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part83 : String := "   dsa-with-sha256 OBJECT IDENTIFIER  ::=  {
    joint-iso-ccitt(2) country(16) us(840) organization(1) gov(101)
    csor(3) algorithms(4) id-dsa-with-sha2(3) 2 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part84 : String := "   -- ECDSA with SHA-1"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part85 : String := "   sa-ecdsaWithSHA1 SIGNATURE-ALGORITHM ::= {
    IDENTIFIER ecdsa-with-SHA1
    VALUE ECDSA-Sig-Value
    PARAMS TYPE NULL ARE absent
    HASHES { mda-sha1 }
    PUBLIC-KEYS { pk-ec }
    SMIME-CAPS {IDENTIFIED BY ecdsa-with-SHA1 }
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part86 : String := "   ecdsa-with-SHA1 OBJECT IDENTIFIER ::= {"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part87 : String := "    iso(1) member-body(2) us(840) ansi-X9-62(10045)
    signatures(4) 1 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part88 : String := "   -- ECDSA with SHA-224"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part89 : String := "   sa-ecdsaWithSHA224 SIGNATURE-ALGORITHM ::= {
    IDENTIFIER ecdsa-with-SHA224
    VALUE ECDSA-Sig-Value
    PARAMS TYPE NULL ARE absent
    HASHES { mda-sha224 }
    PUBLIC-KEYS { pk-ec }
    SMIME-CAPS { IDENTIFIED BY ecdsa-with-SHA224 }
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part90 : String := "   ecdsa-with-SHA224 OBJECT IDENTIFIER ::= {
    iso(1) member-body(2) us(840) ansi-X9-62(10045) signatures(4)
    ecdsa-with-SHA2(3) 1 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part91 : String := "   -- ECDSA with SHA-256"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part92 : String := "   sa-ecdsaWithSHA256 SIGNATURE-ALGORITHM ::= {
    IDENTIFIER ecdsa-with-SHA256
    VALUE ECDSA-Sig-Value
    PARAMS TYPE NULL ARE absent
    HASHES { mda-sha256 }
    PUBLIC-KEYS { pk-ec }
    SMIME-CAPS { IDENTIFIED BY ecdsa-with-SHA256 }
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part93 : String := "   ecdsa-with-SHA256 OBJECT IDENTIFIER ::= {
    iso(1) member-body(2) us(840) ansi-X9-62(10045) signatures(4)
    ecdsa-with-SHA2(3) 2 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part94 : String := "   -- ECDSA with SHA-384"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part95 : String := "   sa-ecdsaWithSHA384 SIGNATURE-ALGORITHM ::= {
    IDENTIFIER ecdsa-with-SHA384
    VALUE ECDSA-Sig-Value
    PARAMS TYPE NULL ARE absent
    HASHES { mda-sha384 }
    PUBLIC-KEYS { pk-ec }
    SMIME-CAPS { IDENTIFIED BY ecdsa-with-SHA384 }
   }
   ecdsa-with-SHA384 OBJECT IDENTIFIER ::= {
    iso(1) member-body(2) us(840) ansi-X9-62(10045) signatures(4)
    ecdsa-with-SHA2(3) 3 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part96 : String := "   -- ECDSA with SHA-512
   sa-ecdsaWithSHA512 SIGNATURE-ALGORITHM ::= {
    IDENTIFIER ecdsa-with-SHA512
    VALUE ECDSA-Sig-Value
    PARAMS TYPE NULL ARE absent
    HASHES { mda-sha512 }
    PUBLIC-KEYS { pk-ec }
    SMIME-CAPS { IDENTIFIED BY ecdsa-with-SHA512 }
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part97 : String := "   ecdsa-with-SHA512 OBJECT IDENTIFIER ::= {
    iso(1) member-body(2) us(840) ansi-X9-62(10045) signatures(4)
    ecdsa-with-SHA2(3) 4 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part98 : String := "   --
   -- Signature Values
   --"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part99 : String := "   -- DSA"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part100 : String := "   DSA-Sig-Value ::= SEQUENCE {
    r  INTEGER,
    s  INTEGER
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part101 : String := "   -- ECDSA"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part102 : String := "   ECDSA-Sig-Value ::= SEQUENCE {
    r  INTEGER,
    s  INTEGER
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part103 : String := "   --
   -- Message Digest Algorithms (mda-)
   --"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part104 : String := "   HashAlgs DIGEST-ALGORITHM ::= {
    mda-md2    |
    mda-md5    |
    mda-sha1,
    ... -- Extensible
   }
   -- MD-2"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part105 : String := "   mda-md2 DIGEST-ALGORITHM ::= {
    IDENTIFIER id-md2
    PARAMS TYPE NULL ARE preferredAbsent
   }
   id-md2  OBJECT IDENTIFIER ::= {
    iso(1) member-body(2) us(840) rsadsi(113549)
    digestAlgorithm(2) 2 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part106 : String := "   -- MD-5"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part107 : String := "   mda-md5 DIGEST-ALGORITHM ::= {
    IDENTIFIER id-md5
    PARAMS TYPE NULL ARE preferredAbsent
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part108 : String := "   id-md5  OBJECT IDENTIFIER ::= {
    iso(1) member-body(2) us(840) rsadsi(113549)
    digestAlgorithm(2) 5 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part109 : String := "   -- SHA-1"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part110 : String := "   mda-sha1 DIGEST-ALGORITHM ::= {
    IDENTIFIER id-sha1
    PARAMS TYPE NULL ARE preferredAbsent
   }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part111 : String := "   id-sha1 OBJECT IDENTIFIER ::= {
    iso(1) identified-organization(3) oiw(14) secsig(3)
    algorithm(2) 26 }"

/-- (RFC 5912, 6, erratum 6806) -/
def PKIXAlgs_2009.part112 : String := "   END"

/-- All of it. -/
def PKIXAlgs_2009 : String := "\n\n".intercalate ([PKIXAlgs_2009.part1, PKIXAlgs_2009.part2, PKIXAlgs_2009.part3, PKIXAlgs_2009.part4, PKIXAlgs_2009.part5, PKIXAlgs_2009.part6, PKIXAlgs_2009.part7, PKIXAlgs_2009.part8, PKIXAlgs_2009.part9, PKIXAlgs_2009.part10, PKIXAlgs_2009.part11, PKIXAlgs_2009.part12, PKIXAlgs_2009.part13, PKIXAlgs_2009.part14, PKIXAlgs_2009.part15, PKIXAlgs_2009.part16, PKIXAlgs_2009.part17, PKIXAlgs_2009.part18, PKIXAlgs_2009.part19, PKIXAlgs_2009.part20, PKIXAlgs_2009.part21, PKIXAlgs_2009.part22, PKIXAlgs_2009.part23, PKIXAlgs_2009.part24, PKIXAlgs_2009.part25, PKIXAlgs_2009.part26, PKIXAlgs_2009.part27, PKIXAlgs_2009.part28, PKIXAlgs_2009.part29, PKIXAlgs_2009.part30, PKIXAlgs_2009.part31, PKIXAlgs_2009.part32, PKIXAlgs_2009.part33, PKIXAlgs_2009.part34, PKIXAlgs_2009.part35, PKIXAlgs_2009.part36, PKIXAlgs_2009.part37, PKIXAlgs_2009.part38, PKIXAlgs_2009.part39, PKIXAlgs_2009.part40, PKIXAlgs_2009.part41, PKIXAlgs_2009.part42, PKIXAlgs_2009.part43, PKIXAlgs_2009.part44, PKIXAlgs_2009.part45, PKIXAlgs_2009.part46, PKIXAlgs_2009.part47, PKIXAlgs_2009.part48, PKIXAlgs_2009.part49, PKIXAlgs_2009.part50] ++
  [PKIXAlgs_2009.part51, PKIXAlgs_2009.part52, PKIXAlgs_2009.part53, PKIXAlgs_2009.part54, PKIXAlgs_2009.part55, PKIXAlgs_2009.part56, PKIXAlgs_2009.part57, PKIXAlgs_2009.part58, PKIXAlgs_2009.part59, PKIXAlgs_2009.part60, PKIXAlgs_2009.part61, PKIXAlgs_2009.part62, PKIXAlgs_2009.part63, PKIXAlgs_2009.part64, PKIXAlgs_2009.part65, PKIXAlgs_2009.part66, PKIXAlgs_2009.part67, PKIXAlgs_2009.part68, PKIXAlgs_2009.part69, PKIXAlgs_2009.part70, PKIXAlgs_2009.part71, PKIXAlgs_2009.part72, PKIXAlgs_2009.part73, PKIXAlgs_2009.part74, PKIXAlgs_2009.part75, PKIXAlgs_2009.part76, PKIXAlgs_2009.part77, PKIXAlgs_2009.part78, PKIXAlgs_2009.part79, PKIXAlgs_2009.part80, PKIXAlgs_2009.part81, PKIXAlgs_2009.part82, PKIXAlgs_2009.part83, PKIXAlgs_2009.part84, PKIXAlgs_2009.part85, PKIXAlgs_2009.part86, PKIXAlgs_2009.part87, PKIXAlgs_2009.part88, PKIXAlgs_2009.part89, PKIXAlgs_2009.part90, PKIXAlgs_2009.part91, PKIXAlgs_2009.part92, PKIXAlgs_2009.part93, PKIXAlgs_2009.part94, PKIXAlgs_2009.part95, PKIXAlgs_2009.part96, PKIXAlgs_2009.part97, PKIXAlgs_2009.part98, PKIXAlgs_2009.part99, PKIXAlgs_2009.part100] ++
  [PKIXAlgs_2009.part101, PKIXAlgs_2009.part102, PKIXAlgs_2009.part103, PKIXAlgs_2009.part104, PKIXAlgs_2009.part105, PKIXAlgs_2009.part106, PKIXAlgs_2009.part107, PKIXAlgs_2009.part108, PKIXAlgs_2009.part109, PKIXAlgs_2009.part110, PKIXAlgs_2009.part111, PKIXAlgs_2009.part112])

/-- (RFC 5912, 7, erratum 2649) -/
def AttributeCertificateVersion1_2009.part1 : String := "  AttributeCertificateVersion1-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5) mechanisms(5) pkix(7) id-mod(0) id-mod-v1AttrCert-02(49)}
  DEFINITIONS EXPLICIT TAGS ::=
  BEGIN
  IMPORTS"

/-- (RFC 5912, 7, erratum 2649) -/
def AttributeCertificateVersion1_2009.part2 : String := "  SIGNATURE-ALGORITHM, ALGORITHM, AlgorithmIdentifier{}
  FROM AlgorithmInformation-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0)
      id-mod-algorithmInformation-02(58)}"

/-- (RFC 5912, 7, erratum 2649) -/
def AttributeCertificateVersion1_2009.part3 : String := "  AttributeSet{}, Extensions{}, EXTENSION, ATTRIBUTE
  FROM PKIX-CommonTypes-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkixCommon-02(57) }"

/-- (RFC 5912, 7, erratum 2649) -/
def AttributeCertificateVersion1_2009.part4 : String := "  CertificateSerialNumber, UniqueIdentifier, SIGNED{}
  FROM PKIX1Explicit-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-explicit-02(51) }"

/-- (RFC 5912, 7, erratum 2649) -/
def AttributeCertificateVersion1_2009.part5 : String := "  GeneralNames
  FROM PKIX1Implicit-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-implicit-02(59) }"

/-- (RFC 5912, 7, erratum 2649) -/
def AttributeCertificateVersion1_2009.part6 : String := "  AttCertValidityPeriod, IssuerSerial
  FROM PKIXAttributeCertificate-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-attribute-cert-02(47) } ;"

/-- (RFC 5912, 7, erratum 2649) -/
def AttributeCertificateVersion1_2009.part7 : String := "  -- Definition extracted from X.509-1997 [X.509-97], but
  -- different type names are used to avoid collisions."

/-- (RFC 5912, 7, erratum 2649) -/
def AttributeCertificateVersion1_2009.part8 : String := "  AttributeCertificateV1 ::= SIGNED{AttributeCertificateInfoV1}"

/-- (RFC 5912, 7, erratum 2649) -/
def AttributeCertificateVersion1_2009.part9 : String := "  AttributeCertificateInfoV1 ::= SEQUENCE {
     version AttCertVersionV1 DEFAULT v1,
     subject CHOICE {
        baseCertificateID [0] IssuerSerial,"

/-- (RFC 5912, 7, erratum 2649) -/
def AttributeCertificateVersion1_2009.part10 : String := "        -- associated with a Public Key Certificate
        subjectName [1] GeneralNames },"

/-- (RFC 5912, 7, erratum 2649) -/
def AttributeCertificateVersion1_2009.part11 : String := "     -- associated with a name
     issuer GeneralNames,
     signature AlgorithmIdentifier{SIGNATURE-ALGORITHM, {...}},
     serialNumber CertificateSerialNumber,
     attCertValidityPeriod AttCertValidityPeriod,
     attributes SEQUENCE OF AttributeSet{{AttrList}},
     issuerUniqueID UniqueIdentifier OPTIONAL,
     extensions Extensions{{AttributeCertExtensionsV1}} OPTIONAL }"

/-- (RFC 5912, 7, erratum 2649) -/
def AttributeCertificateVersion1_2009.part12 : String := "  AttCertVersionV1 ::= INTEGER { v1(0) }"

/-- (RFC 5912, 7, erratum 2649) -/
def AttributeCertificateVersion1_2009.part13 : String := "  AttrList ATTRIBUTE ::= {...}
  AttributeCertExtensionsV1 EXTENSION ::= {...}"

/-- (RFC 5912, 7, erratum 2649) -/
def AttributeCertificateVersion1_2009.part14 : String := "  END"

/-- All of it. -/
def AttributeCertificateVersion1_2009 : String := "\n\n".intercalate ([AttributeCertificateVersion1_2009.part1, AttributeCertificateVersion1_2009.part2, AttributeCertificateVersion1_2009.part3, AttributeCertificateVersion1_2009.part4, AttributeCertificateVersion1_2009.part5, AttributeCertificateVersion1_2009.part6, AttributeCertificateVersion1_2009.part7, AttributeCertificateVersion1_2009.part8, AttributeCertificateVersion1_2009.part9, AttributeCertificateVersion1_2009.part10, AttributeCertificateVersion1_2009.part11, AttributeCertificateVersion1_2009.part12, AttributeCertificateVersion1_2009.part13, AttributeCertificateVersion1_2009.part14])

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part1 : String := "   PKIX1-PSS-OAEP-Algorithms-2009
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-rsa-pkalgs-02(54)}
   DEFINITIONS EXPLICIT TAGS ::=
   BEGIN
   IMPORTS"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part2 : String := "   AlgorithmIdentifier{}, ALGORITHM, DIGEST-ALGORITHM, KEY-TRANSPORT,
       SIGNATURE-ALGORITHM, PUBLIC-KEY, SMIME-CAPS
   FROM AlgorithmInformation-2009
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0)
       id-mod-algorithmInformation-02(58)}"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part3 : String := "   id-sha1, mda-sha1, pk-rsa, RSAPublicKey
   FROM PKIXAlgs-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0)
      id-mod-pkix1-algorithms2008-02(56)};"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part4 : String := "   -- ============================
   --    Object Set exports
   -- ============================
   --"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part5 : String := "   --  Define top-level symbols with all of the objects defined for
   --  export to other modules.  These objects would be included as part
   --  of an Object Set to restrict the set of legal values.
   --"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part6 : String := "   PublicKeys PUBLIC-KEY ::= { pk-rsaSSA-PSS | pk-rsaES-OAEP, ... }
   SignatureAlgs SIGNATURE-ALGORITHM ::= { sa-rsaSSA-PSS, ...}
   KeyTransportAlgs KEY-TRANSPORT ::= { kta-rsaES-OAEP, ... }
   HashAlgs DIGEST-ALGORITHM ::= { mda-sha224 | mda-sha256 | mda-sha384
                                      | mda-sha512, ... }
   SMimeCaps SMIME-CAPS ::= {
       sa-rsaSSA-PSS.&smimeCaps |
       kta-rsaES-OAEP.&smimeCaps,
       ...
   }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part7 : String := "   -- =============================
   --    Algorithm Objects
   -- ============================="

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part8 : String := "   --
   -- Public key object for PSS signatures
   --"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part9 : String := "   pk-rsaSSA-PSS PUBLIC-KEY ::= {
       IDENTIFIER id-RSASSA-PSS
       KEY RSAPublicKey
       PARAMS TYPE RSASSA-PSS-params ARE optional
        -- Private key format not in this module --
       CERT-KEY-USAGE { nonRepudiation, digitalSignature,
                            keyCertSign, cRLSign }
   }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part10 : String := "   --
   --  Signature algorithm definition for PSS signatures
   --"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part11 : String := "   sa-rsaSSA-PSS SIGNATURE-ALGORITHM ::= {
       IDENTIFIER id-RSASSA-PSS
       PARAMS TYPE RSASSA-PSS-params ARE required
       HASHES { mda-sha1 | mda-sha224 | mda-sha256 | mda-sha384
                    | mda-sha512 }
       PUBLIC-KEYS { pk-rsa | pk-rsaSSA-PSS }
       SMIME-CAPS { IDENTIFIED BY id-RSASSA-PSS }
   }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part12 : String := "   --
   --  Signature algorithm definitions for PKCS v1.5 signatures
   --"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part13 : String := "   sa-sha224WithRSAEncryption SIGNATURE-ALGORITHM ::= {
       IDENTIFIER sha224WithRSAEncryption
       PARAMS TYPE NULL ARE required
       HASHES { mda-sha224 }
       PUBLIC-KEYS { pk-rsa }
       SMIME-CAPS { IDENTIFIED BY sha224WithRSAEncryption }
   }
   sha224WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 14 }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part14 : String := "   sa-sha256WithRSAEncryption SIGNATURE-ALGORITHM ::= {
       IDENTIFIER sha256WithRSAEncryption
       PARAMS TYPE NULL ARE required
       HASHES { mda-sha256 }
       PUBLIC-KEYS { pk-rsa }
       SMIME-CAPS { IDENTIFIED BY sha256WithRSAEncryption }
   }
   sha256WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 11 }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part15 : String := "   sa-sha384WithRSAEncryption SIGNATURE-ALGORITHM ::= {
       IDENTIFIER sha384WithRSAEncryption
       PARAMS TYPE NULL ARE required
       HASHES { mda-sha384 }
       PUBLIC-KEYS { pk-rsa }
       SMIME-CAPS { IDENTIFIED BY sha384WithRSAEncryption }
   }
   sha384WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 12 }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part16 : String := "   sa-sha512WithRSAEncryption SIGNATURE-ALGORITHM ::= {
       IDENTIFIER sha512WithRSAEncryption
       PARAMS TYPE NULL ARE required
       HASHES { mda-sha512 }
       PUBLIC-KEYS { pk-rsa }
       SMIME-CAPS { IDENTIFIED BY sha512WithRSAEncryption }
   }
   sha512WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 13 }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part17 : String := "   --
   --  Public key definition for OAEP encryption
   --"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part18 : String := "   pk-rsaES-OAEP PUBLIC-KEY ::= {
       IDENTIFIER id-RSAES-OAEP
       KEY RSAPublicKey
       PARAMS TYPE RSAES-OAEP-params ARE optional
        -- Private key format not in this module --
       CERT-KEY-USAGE {keyEncipherment, dataEncipherment}
   }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part19 : String := "   --
   --  Key transport key lock definition for OAEP encryption
   --"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part20 : String := "   kta-rsaES-OAEP KEY-TRANSPORT ::= {
       IDENTIFIER id-RSAES-OAEP
       PARAMS TYPE RSAES-OAEP-params ARE required
       PUBLIC-KEYS { pk-rsa | pk-rsaES-OAEP }
       SMIME-CAPS { TYPE RSAES-OAEP-params IDENTIFIED BY id-RSAES-OAEP}
   }
   -- ============================
   --   Basic object identifiers
   -- ============================"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part21 : String := "   pkcs-1  OBJECT IDENTIFIER  ::=
       { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) 1 }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part22 : String := "   -- When rsaEncryption is used in an AlgorithmIdentifier, the
   -- parameters MUST be present and MUST be NULL."

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part23 : String := "   -- rsaEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 1 }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part24 : String := "   -- When id-RSAES-OAEP is used in an AlgorithmIdentifier,
   -- and the parameters field is present, it MUST be
   -- RSAES-OAEP-params."

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part25 : String := "   id-RSAES-OAEP  OBJECT IDENTIFIER  ::=  { pkcs-1 7 }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part26 : String := "   -- When id-mgf1 is used in an AlgorithmIdentifier, the parameters
   -- MUST be present and MUST be a HashAlgorithm."

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part27 : String := "   id-mgf1  OBJECT IDENTIFIER  ::=  { pkcs-1 8 }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part28 : String := "   -- When id-pSpecified is used in an AlgorithmIdentifier, the
   -- parameters MUST be an OCTET STRING."

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part29 : String := "   id-pSpecified  OBJECT IDENTIFIER  ::=  { pkcs-1 9 }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part30 : String := "   -- When id-RSASSA-PSS is used in an AlgorithmIdentifier, and the
   -- parameters field is present, it MUST be RSASSA-PSS-params."

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part31 : String := "   id-RSASSA-PSS  OBJECT IDENTIFIER  ::=  { pkcs-1 10 }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part32 : String := "   -- When the following OIDs are used in an AlgorithmIdentifier, the
   -- parameters SHOULD be absent, but if the parameters are present,
   -- they MUST be NULL."

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part33 : String := "   --
   -- id-sha1 is imported from RFC 3279.  Additionally, the v1.5
   -- signature algorithms (i.e., rsaWithSHA256) are now solely placed
   -- in that module.
   --"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part34 : String := "   id-sha224  OBJECT IDENTIFIER  ::=
       { joint-iso-itu-t(2) country(16) us(840) organization(1) gov(101)
       csor(3) nistAlgorithms(4) hashalgs(2) 4 }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part35 : String := "   mda-sha224 DIGEST-ALGORITHM ::= {
       IDENTIFIER id-sha224
       PARAMS TYPE NULL ARE preferredAbsent
   }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part36 : String := "   id-sha256  OBJECT IDENTIFIER  ::=
       { joint-iso-itu-t(2) country(16) us(840) organization(1) gov(101)
       csor(3) nistAlgorithms(4) hashalgs(2) 1 }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part37 : String := "   mda-sha256 DIGEST-ALGORITHM ::= {
       IDENTIFIER id-sha256
       PARAMS TYPE NULL ARE preferredAbsent
   }
   id-sha384  OBJECT IDENTIFIER  ::=
       { joint-iso-itu-t(2) country(16) us(840) organization(1) gov(101)
       csor(3) nistAlgorithms(4) hashalgs(2) 2 }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part38 : String := "   mda-sha384 DIGEST-ALGORITHM ::= {
       IDENTIFIER id-sha384
       PARAMS TYPE NULL ARE preferredAbsent
   }
   id-sha512  OBJECT IDENTIFIER  ::=
       { joint-iso-itu-t(2) country(16) us(840) organization(1) gov(101)
       csor(3) nistAlgorithms(4) hashalgs(2) 3 }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part39 : String := "   mda-sha512 DIGEST-ALGORITHM ::= {
       IDENTIFIER id-sha512
       PARAMS TYPE NULL ARE preferredAbsent
   }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part40 : String := "   -- =============
   --   Constants
   -- ============="

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part41 : String := "   EncodingParameters ::= OCTET STRING(SIZE(0..MAX))"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part42 : String := "   nullOctetString  EncodingParameters  ::=  ''H"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part43 : String := "   nullParameters NULL  ::=  NULL"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part44 : String := "   -- =========================
   --   Algorithm Identifiers
   -- ========================="

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part45 : String := "   HashAlgorithm  ::=  AlgorithmIdentifier{DIGEST-ALGORITHM,
                           {HashAlgorithms}}"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part46 : String := "   HashAlgorithms DIGEST-ALGORITHM ::=  {
       { IDENTIFIER id-sha1 PARAMS TYPE NULL ARE preferredPresent } |
       { IDENTIFIER id-sha224 PARAMS TYPE NULL ARE preferredPresent } |
       { IDENTIFIER id-sha256 PARAMS TYPE NULL ARE preferredPresent } |
       { IDENTIFIER id-sha384 PARAMS TYPE NULL ARE preferredPresent } |
       { IDENTIFIER id-sha512 PARAMS TYPE NULL ARE preferredPresent }
   }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part47 : String := "   sha1Identifier HashAlgorithm ::= {
       algorithm id-sha1,
       parameters NULL : NULL
   }
   --
   --  We have a default algorithm - create the value here
   --"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part48 : String := "   MaskGenAlgorithm ::= AlgorithmIdentifier{ALGORITHM,
                           {PKCS1MGFAlgorithms}}"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part49 : String := "   mgf1SHA1 MaskGenAlgorithm ::= {
       algorithm id-mgf1,
       parameters HashAlgorithm : sha1Identifier
   }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part50 : String := "   --
   --  Define the set of mask generation functions
   --
   --  If the identifier is id-mgf1, any of the listed hash
   --    algorithms may be used.
   --"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part51 : String := "   PKCS1MGFAlgorithms ALGORITHM ::= {
       { IDENTIFIER id-mgf1 PARAMS TYPE HashAlgorithm ARE required },
       ...
   }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part52 : String := "   --
   -- Define the set of known source algorithms for PSS
   --"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part53 : String := "   PSourceAlgorithm ::= AlgorithmIdentifier{ALGORITHM,
                                                {PSS-SourceAlgorithms}}"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part54 : String := "   PSS-SourceAlgorithms ALGORITHM ::= {
       { IDENTIFIER id-pSpecified PARAMS TYPE EncodingParameters
             ARE required },
       ...
   }
   pSpecifiedEmpty PSourceAlgorithm ::=  {
       algorithm id-pSpecified,
       parameters EncodingParameters : nullOctetString
   }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part55 : String := "   -- ===================
   --   Main structures
   -- ==================="

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part56 : String := "   -- AlgorithmIdentifier parameters for id-RSASSA-PSS.
   -- Note that the tags in this Sequence are explicit.
   -- Note: The hash algorithm in hashAlgorithm and in"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part57 : String := "   -- maskGenAlgorithm should be the same."

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part58 : String := "   RSASSA-PSS-params  ::=  SEQUENCE  {
       hashAlgorithm     [0] HashAlgorithm DEFAULT sha1Identifier,
       maskGenAlgorithm  [1] MaskGenAlgorithm DEFAULT mgf1SHA1,
       saltLength        [2] INTEGER DEFAULT 20,
       trailerField      [3] INTEGER DEFAULT 1
   }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part59 : String := "   -- AlgorithmIdentifier parameters for id-RSAES-OAEP.
   -- Note that the tags in this Sequence are explicit.
   -- Note: The hash algorithm in hashFunc and in
   -- maskGenFunc should be the same."

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part60 : String := "   RSAES-OAEP-params  ::=  SEQUENCE  {
       hashFunc          [0] HashAlgorithm DEFAULT sha1Identifier,
       maskGenFunc       [1] MaskGenAlgorithm DEFAULT mgf1SHA1,
       pSourceFunc       [2] PSourceAlgorithm DEFAULT
                                 pSpecifiedEmpty
   }"

/-- (RFC 5912, 8) -/
def PKIX1_PSS_OAEP_Algorithms_2009.part61 : String := "   END"

/-- All of it. -/
def PKIX1_PSS_OAEP_Algorithms_2009 : String := "\n\n".intercalate ([PKIX1_PSS_OAEP_Algorithms_2009.part1, PKIX1_PSS_OAEP_Algorithms_2009.part2, PKIX1_PSS_OAEP_Algorithms_2009.part3, PKIX1_PSS_OAEP_Algorithms_2009.part4, PKIX1_PSS_OAEP_Algorithms_2009.part5, PKIX1_PSS_OAEP_Algorithms_2009.part6, PKIX1_PSS_OAEP_Algorithms_2009.part7, PKIX1_PSS_OAEP_Algorithms_2009.part8, PKIX1_PSS_OAEP_Algorithms_2009.part9, PKIX1_PSS_OAEP_Algorithms_2009.part10, PKIX1_PSS_OAEP_Algorithms_2009.part11, PKIX1_PSS_OAEP_Algorithms_2009.part12, PKIX1_PSS_OAEP_Algorithms_2009.part13, PKIX1_PSS_OAEP_Algorithms_2009.part14, PKIX1_PSS_OAEP_Algorithms_2009.part15, PKIX1_PSS_OAEP_Algorithms_2009.part16, PKIX1_PSS_OAEP_Algorithms_2009.part17, PKIX1_PSS_OAEP_Algorithms_2009.part18, PKIX1_PSS_OAEP_Algorithms_2009.part19, PKIX1_PSS_OAEP_Algorithms_2009.part20, PKIX1_PSS_OAEP_Algorithms_2009.part21, PKIX1_PSS_OAEP_Algorithms_2009.part22, PKIX1_PSS_OAEP_Algorithms_2009.part23, PKIX1_PSS_OAEP_Algorithms_2009.part24, PKIX1_PSS_OAEP_Algorithms_2009.part25, PKIX1_PSS_OAEP_Algorithms_2009.part26, PKIX1_PSS_OAEP_Algorithms_2009.part27, PKIX1_PSS_OAEP_Algorithms_2009.part28, PKIX1_PSS_OAEP_Algorithms_2009.part29, PKIX1_PSS_OAEP_Algorithms_2009.part30, PKIX1_PSS_OAEP_Algorithms_2009.part31, PKIX1_PSS_OAEP_Algorithms_2009.part32, PKIX1_PSS_OAEP_Algorithms_2009.part33, PKIX1_PSS_OAEP_Algorithms_2009.part34, PKIX1_PSS_OAEP_Algorithms_2009.part35, PKIX1_PSS_OAEP_Algorithms_2009.part36, PKIX1_PSS_OAEP_Algorithms_2009.part37, PKIX1_PSS_OAEP_Algorithms_2009.part38, PKIX1_PSS_OAEP_Algorithms_2009.part39, PKIX1_PSS_OAEP_Algorithms_2009.part40, PKIX1_PSS_OAEP_Algorithms_2009.part41, PKIX1_PSS_OAEP_Algorithms_2009.part42, PKIX1_PSS_OAEP_Algorithms_2009.part43, PKIX1_PSS_OAEP_Algorithms_2009.part44, PKIX1_PSS_OAEP_Algorithms_2009.part45, PKIX1_PSS_OAEP_Algorithms_2009.part46, PKIX1_PSS_OAEP_Algorithms_2009.part47, PKIX1_PSS_OAEP_Algorithms_2009.part48, PKIX1_PSS_OAEP_Algorithms_2009.part49, PKIX1_PSS_OAEP_Algorithms_2009.part50] ++
  [PKIX1_PSS_OAEP_Algorithms_2009.part51, PKIX1_PSS_OAEP_Algorithms_2009.part52, PKIX1_PSS_OAEP_Algorithms_2009.part53, PKIX1_PSS_OAEP_Algorithms_2009.part54, PKIX1_PSS_OAEP_Algorithms_2009.part55, PKIX1_PSS_OAEP_Algorithms_2009.part56, PKIX1_PSS_OAEP_Algorithms_2009.part57, PKIX1_PSS_OAEP_Algorithms_2009.part58, PKIX1_PSS_OAEP_Algorithms_2009.part59, PKIX1_PSS_OAEP_Algorithms_2009.part60, PKIX1_PSS_OAEP_Algorithms_2009.part61])

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part1 : String := " PKIXCMP-2009
     { iso(1) identified-organization(3) dod(6) internet(1) security(5)
     mechanisms(5) pkix(7) id-mod(0) id-mod-cmp2000-02(50) }
 DEFINITIONS EXPLICIT TAGS ::=
 BEGIN
 IMPORTS"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part2 : String := " AttributeSet{}, Extensions{}, EXTENSION, ATTRIBUTE
 FROM PKIX-CommonTypes-2009
     {iso(1) identified-organization(3) dod(6) internet(1) security(5)
     mechanisms(5) pkix(7) id-mod(0) id-mod-pkixCommon-02(57)}"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part3 : String := " AlgorithmIdentifier{}, SIGNATURE-ALGORITHM, ALGORITHM,
     DIGEST-ALGORITHM, MAC-ALGORITHM
 FROM AlgorithmInformation-2009
     {iso(1) identified-organization(3) dod(6) internet(1) security(5)
     mechanisms(5) pkix(7) id-mod(0)
     id-mod-algorithmInformation-02(58)}"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part4 : String := " Certificate, CertificateList
 FROM PKIX1Explicit-2009
     {iso(1) identified-organization(3) dod(6) internet(1) security(5)
     mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-explicit-02(51)}"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part5 : String := " GeneralName, KeyIdentifier
 FROM PKIX1Implicit-2009
     {iso(1) identified-organization(3) dod(6) internet(1) security(5)
     mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-implicit-02(59)}"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part6 : String := " CertTemplate, PKIPublicationInfo, EncryptedValue, CertId,
     CertReqMessages
 FROM PKIXCRMF-2009
     { iso(1) identified-organization(3) dod(6) internet(1) security(5)
     mechanisms(5) pkix(7) id-mod(0) id-mod-crmf2005-02(55) }
 -- see also the behavioral clarifications to CRMF codified in
 -- Appendix C of this specification"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part7 : String := " CertificationRequest
 FROM PKCS-10
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0) id-mod-pkcs10-2009(69)}
 -- (specified in RFC 2986 with 1993 ASN.1 syntax and IMPLICIT
 -- tags).  Alternatively, implementers may directly include
 -- the [PKCS10] syntax in this module
 ;"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part8 : String := " -- the rest of the module contains locally defined OIDs and
 -- constructs"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part9 : String := " CMPCertificate ::= CHOICE { x509v3PKCert Certificate, ... }
 -- This syntax, while bits-on-the-wire compatible with the
 -- standard X.509 definition of \"Certificate\", allows the
 -- possibility of future certificate types (such as X.509
 -- attribute certificates, WAP WTLS certificates, or other kinds
 -- of certificates) within this certificate management protocol,
 -- should a need ever arise to support such generality.  Those
 -- implementations that do not foresee a need to ever support
 -- other certificate types MAY, if they wish, comment out the
 -- above structure and \"uncomment\" the following one prior to
 -- compiling this ASN.1 module.  (Note that interoperability
 -- with implementations that don't do this will be unaffected by
 -- this change.)"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part10 : String := " -- CMPCertificate ::= Certificate"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part11 : String := " PKIMessage ::= SEQUENCE {
     header           PKIHeader,
     body             PKIBody,
     protection   [0] PKIProtection OPTIONAL,
     extraCerts   [1] SEQUENCE SIZE (1..MAX) OF CMPCertificate
                   OPTIONAL }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part12 : String := " PKIMessages ::= SEQUENCE SIZE (1..MAX) OF PKIMessage"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part13 : String := " PKIHeader ::= SEQUENCE {
     pvno                INTEGER     { cmp1999(1), cmp2000(2) },
     sender              GeneralName,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part14 : String := "     -- identifies the sender
     recipient           GeneralName,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part15 : String := "     -- identifies the intended recipient
     messageTime     [0] GeneralizedTime         OPTIONAL,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part16 : String := "     -- time of production of this message (used when sender
     -- believes that the transport will be \"suitable\"; i.e.,
     -- that the time will still be meaningful upon receipt)
     protectionAlg   [1] AlgorithmIdentifier{ALGORITHM, {...}}
                             OPTIONAL,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part17 : String := "     -- algorithm used for calculation of protection bits
     senderKID       [2] KeyIdentifier           OPTIONAL,
     recipKID        [3] KeyIdentifier           OPTIONAL,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part18 : String := "     -- to identify specific keys used for protection
     transactionID   [4] OCTET STRING            OPTIONAL,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part19 : String := "     -- identifies the transaction; i.e., this will be the same in
     -- corresponding request, response, certConf, and PKIConf
     -- messages
     senderNonce     [5] OCTET STRING            OPTIONAL,
     recipNonce      [6] OCTET STRING            OPTIONAL,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part20 : String := "     -- nonces used to provide replay protection, senderNonce
     -- is inserted by the creator of this message; recipNonce
     -- is a nonce previously inserted in a related message by
     -- the intended recipient of this message
     freeText        [7] PKIFreeText             OPTIONAL,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part21 : String := "     -- this may be used to indicate context-specific instructions
     -- (this field is intended for human consumption)
     generalInfo     [8] SEQUENCE SIZE (1..MAX) OF
                         InfoTypeAndValue     OPTIONAL"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part22 : String := "     -- this may be used to convey context-specific information
     -- (this field not primarily intended for human consumption)
 }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part23 : String := " PKIFreeText ::= SEQUENCE SIZE (1..MAX) OF UTF8String
     -- text encoded as UTF-8 String [RFC3629] (note: each
     -- UTF8String MAY include an [RFC3066] language tag
     -- to indicate the language of the contained text;
     -- see [RFC2482] for details)"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part24 : String := " PKIBody ::= CHOICE {       -- message-specific body elements
     ir       [0]  CertReqMessages,        --Initialization Request
     ip       [1]  CertRepMessage,         --Initialization Response
     cr       [2]  CertReqMessages,        --Certification Request
     cp       [3]  CertRepMessage,         --Certification Response
     p10cr    [4]  CertificationRequest,   --imported from [PKCS10]
     popdecc  [5]  POPODecKeyChallContent, --pop Challenge
     popdecr  [6]  POPODecKeyRespContent,  --pop Response
     kur      [7]  CertReqMessages,        --Key Update Request
     kup      [8]  CertRepMessage,         --Key Update Response
     krr      [9]  CertReqMessages,        --Key Recovery Request
     krp      [10] KeyRecRepContent,       --Key Recovery Response
     rr       [11] RevReqContent,          --Revocation Request
     rp       [12] RevRepContent,          --Revocation Response
     ccr      [13] CertReqMessages,        --Cross-Cert. Request
     ccp      [14] CertRepMessage,         --Cross-Cert. Response
     ckuann   [15] CAKeyUpdAnnContent,     --CA Key Update Ann.
     cann     [16] CertAnnContent,         --Certificate Ann.
     rann     [17] RevAnnContent,          --Revocation Ann.
     crlann   [18] CRLAnnContent,          --CRL Announcement
     pkiconf  [19] PKIConfirmContent,      --Confirmation
     nested   [20] NestedMessageContent,   --Nested Message
     genm     [21] GenMsgContent,          --General Message
     genp     [22] GenRepContent,          --General Response
     error    [23] ErrorMsgContent,        --Error Message
     certConf [24] CertConfirmContent,     --Certificate confirm
     pollReq  [25] PollReqContent,         --Polling request
     pollRep  [26] PollRepContent          --Polling response
 }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part25 : String := " PKIProtection ::= BIT STRING"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part26 : String := " ProtectedPart ::= SEQUENCE {
     header    PKIHeader,
     body      PKIBody }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part27 : String := " id-PasswordBasedMac OBJECT IDENTIFIER ::= { iso(1) member-body(2)
     usa(840) nt(113533) nsn(7) algorithms(66) 13 }
 PBMParameter ::= SEQUENCE {
     salt                OCTET STRING,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part28 : String := "     -- note:  implementations MAY wish to limit acceptable sizes
     -- of this string to values appropriate for their environment
     -- in order to reduce the risk of denial-of-service attacks
     owf                 AlgorithmIdentifier{DIGEST-ALGORITHM, {...}},"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part29 : String := "     -- AlgId for a One-Way Function (SHA-1 recommended)
     iterationCount      INTEGER,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part30 : String := "     -- number of times the OWF is applied
     -- note:  implementations MAY wish to limit acceptable sizes
     -- of this integer to values appropriate for their environment
     -- in order to reduce the risk of denial-of-service attacks
     mac                 AlgorithmIdentifier{MAC-ALGORITHM, {...}}"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part31 : String := "     -- the MAC AlgId (e.g., DES-MAC, Triple-DES-MAC [PKCS11],
     -- or HMAC [RFC2104, RFC2202])"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part32 : String := " }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part33 : String := " id-DHBasedMac OBJECT IDENTIFIER ::= { iso(1) member-body(2)
     usa(840) nt(113533) nsn(7) algorithms(66) 30 }
 DHBMParameter ::= SEQUENCE {
     owf                 AlgorithmIdentifier{DIGEST-ALGORITHM, {...}},"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part34 : String := "     -- AlgId for a One-Way Function (SHA-1 recommended)
     mac                 AlgorithmIdentifier{MAC-ALGORITHM, {...}}"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part35 : String := "     -- the MAC AlgId (e.g., DES-MAC, Triple-DES-MAC [PKCS11],
     -- or HMAC [RFC2104, RFC2202])
 }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part36 : String := " PKIStatus ::= INTEGER {
     accepted               (0),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part37 : String := "     -- you got exactly what you asked for
     grantedWithMods        (1),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part38 : String := "     -- you got something like what you asked for; the
     -- requester is responsible for ascertaining the differences
     rejection              (2),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part39 : String := "     -- you don't get it, more information elsewhere in the message
     waiting                (3),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part40 : String := "     -- the request body part has not yet been processed; expect to
     -- hear more later (note: proper handling of this status
     -- response MAY use the polling req/rep PKIMessages specified
     -- in Section 5.3.22; alternatively, polling in the underlying
     -- transport layer MAY have some utility in this regard)
     revocationWarning      (4),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part41 : String := "     -- this message contains a warning that a revocation is
     -- imminent
     revocationNotification (5),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part42 : String := "     -- notification that a revocation has occurred
     keyUpdateWarning       (6)"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part43 : String := "     -- update already done for the oldCertId specified in
     -- CertReqMsg
 }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part44 : String := " PKIFailureInfo ::= BIT STRING {
 -- since we can fail in more than one way!
 -- More codes may be added in the future if/when required.
     badAlg              (0),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part45 : String := "     -- unrecognized or unsupported Algorithm Identifier
     badMessageCheck     (1),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part46 : String := "     -- integrity check failed (e.g., signature did not verify)
     badRequest          (2),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part47 : String := "     -- transaction not permitted or supported
     badTime             (3),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part48 : String := "     -- messageTime was not sufficiently close to the system time,
     -- as defined by local policy
     badCertId           (4),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part49 : String := "     -- no certificate could be found matching the provided criteria
     badDataFormat       (5),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part50 : String := "     -- the data submitted has the wrong format
     wrongAuthority      (6),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part51 : String := "     -- the authority indicated in the request is different from the
     -- one creating the response token
     incorrectData       (7),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part52 : String := "     -- the requester's data is incorrect (for notary services)
     missingTimeStamp    (8),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part53 : String := "     -- when the timestamp is missing but should be there
     -- (by policy)
     badPOP              (9),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part54 : String := "     -- the proof-of-possession failed
     certRevoked         (10),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part55 : String := "     -- the certificate has already been revoked
     certConfirmed       (11),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part56 : String := "     -- the certificate has already been confirmed
     wrongIntegrity      (12),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part57 : String := "     -- invalid integrity, password based instead of signature or
     -- vice versa
     badRecipientNonce   (13),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part58 : String := "     -- invalid recipient nonce, either missing or wrong value
     timeNotAvailable    (14),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part59 : String := "     -- the TSA's time source is not available
     unacceptedPolicy    (15),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part60 : String := "     -- the requested TSA policy is not supported by the TSA
     unacceptedExtension (16),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part61 : String := "     -- the requested extension is not supported by the TSA
     addInfoNotAvailable (17),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part62 : String := "     -- the additional information requested could not be
     -- understood or is not available
     badSenderNonce      (18),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part63 : String := "     -- invalid sender nonce, either missing or wrong size
     badCertTemplate     (19),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part64 : String := "     -- invalid cert. template or missing mandatory information
     signerNotTrusted    (20),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part65 : String := "     -- signer of the message unknown or not trusted
     transactionIdInUse  (21),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part66 : String := "     -- the transaction identifier is already in use
     unsupportedVersion  (22),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part67 : String := "     -- the version of the message is not supported
     notAuthorized       (23),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part68 : String := "     -- the sender was not authorized to make the preceding
     -- request or perform the preceding action
     systemUnavail       (24),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part69 : String := "     -- the request cannot be handled due to system unavailability
     systemFailure       (25),"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part70 : String := "     -- the request cannot be handled due to system failure
     duplicateCertReq    (26)"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part71 : String := "     -- certificate cannot be issued because a duplicate
     -- certificate already exists
 }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part72 : String := " PKIStatusInfo ::= SEQUENCE {
     status        PKIStatus,
     statusString  PKIFreeText     OPTIONAL,
     failInfo      PKIFailureInfo  OPTIONAL }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part73 : String := " OOBCert ::= CMPCertificate"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part74 : String := " OOBCertHash ::= SEQUENCE {
     hashAlg     [0] AlgorithmIdentifier{DIGEST-ALGORITHM, {...}}
                         OPTIONAL,
     certId      [1] CertId                  OPTIONAL,
     hashVal         BIT STRING
     -- hashVal is calculated over the DER encoding of the
     -- self-signed certificate with the identifier certID.
 }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part75 : String := " POPODecKeyChallContent ::= SEQUENCE OF Challenge
 -- One Challenge per encryption key certification request (in the
 -- same order as these requests appear in CertReqMessages)."

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part76 : String := " Challenge ::= SEQUENCE {
     owf                 AlgorithmIdentifier{DIGEST-ALGORITHM, {...}}
                             OPTIONAL,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part77 : String := "     -- MUST be present in the first Challenge; MAY be omitted in
     -- any subsequent Challenge in POPODecKeyChallContent (if
     -- omitted, then the owf used in the immediately preceding
     -- Challenge is to be used).
     witness             OCTET STRING,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part78 : String := "     -- the result of applying the one-way function (owf) to a
     -- randomly-generated INTEGER, A.  [Note that a different
     -- INTEGER MUST be used for each Challenge.]
     challenge           OCTET STRING"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part79 : String := "     -- the encryption (under the public key for which the cert.
     -- request is being made) of Rand, where Rand is specified as
     --   Rand ::= SEQUENCE {
     --      int      INTEGER,
     --       - the randomly-generated INTEGER A (above)
     --      sender   GeneralName
     --       - the sender's name (as included in PKIHeader)
     --   }
 }
 POPODecKeyRespContent ::= SEQUENCE OF INTEGER"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part80 : String := " -- One INTEGER per encryption key certification request (in the
 -- same order as these requests appear in CertReqMessages).  The
 -- retrieved INTEGER A (above) is returned to the sender of the
 -- corresponding Challenge."

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part81 : String := " CertRepMessage ::= SEQUENCE {
     caPubs       [1] SEQUENCE SIZE (1..MAX) OF CMPCertificate
                   OPTIONAL,
     response         SEQUENCE OF CertResponse }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part82 : String := " CertResponse ::= SEQUENCE {
     certReqId           INTEGER,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part83 : String := "     -- to match this response with the corresponding request (a value
     -- of -1 is to be used if certReqId is not specified in the
     -- corresponding request)
     status              PKIStatusInfo,
     certifiedKeyPair    CertifiedKeyPair    OPTIONAL,
     rspInfo             OCTET STRING        OPTIONAL"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part84 : String := "     -- analogous to the id-regInfo-utf8Pairs string defined
     -- for regInfo in CertReqMsg [RFC4211]
 }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part85 : String := " CertifiedKeyPair ::= SEQUENCE {
     certOrEncCert       CertOrEncCert,
     privateKey      [0] EncryptedValue      OPTIONAL,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part86 : String := "     -- see [RFC4211] for comment on encoding
     publicationInfo [1] PKIPublicationInfo  OPTIONAL }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part87 : String := " CertOrEncCert ::= CHOICE {
     certificate     [0] CMPCertificate,
     encryptedCert   [1] EncryptedValue }
 KeyRecRepContent ::= SEQUENCE {
     status                  PKIStatusInfo,
     newSigCert          [0] CMPCertificate OPTIONAL,
     caCerts             [1] SEQUENCE SIZE (1..MAX) OF
                                      CMPCertificate OPTIONAL,
     keyPairHist         [2] SEQUENCE SIZE (1..MAX) OF
                                      CertifiedKeyPair OPTIONAL }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part88 : String := " RevReqContent ::= SEQUENCE OF RevDetails"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part89 : String := " RevDetails ::= SEQUENCE {
     certDetails         CertTemplate,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part90 : String := "     -- allows requester to specify as much as they can about
     -- the cert. for which revocation is requested
     -- (e.g., for cases in which serialNumber is not available)
     crlEntryDetails     Extensions{{...}}    OPTIONAL"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part91 : String := "     -- requested crlEntryExtensions
 }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part92 : String := " RevRepContent ::= SEQUENCE {
     status       SEQUENCE SIZE (1..MAX) OF PKIStatusInfo,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part93 : String := "     -- in same order as was sent in RevReqContent
     revCerts [0] SEQUENCE SIZE (1..MAX) OF CertId OPTIONAL,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part94 : String := "     -- IDs for which revocation was requested
     -- (same order as status)
     crls     [1] SEQUENCE SIZE (1..MAX) OF CertificateList OPTIONAL"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part95 : String := "     -- the resulting CRLs (there may be more than one)
 }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part96 : String := " CAKeyUpdAnnContent ::= SEQUENCE {
     oldWithNew   CMPCertificate, -- old pub signed with new priv
     newWithOld   CMPCertificate, -- new pub signed with old priv
     newWithNew   CMPCertificate  -- new pub signed with new priv
 }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part97 : String := " CertAnnContent ::= CMPCertificate"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part98 : String := " RevAnnContent ::= SEQUENCE {
     status              PKIStatus,
     certId              CertId,
     willBeRevokedAt     GeneralizedTime,
     badSinceDate        GeneralizedTime,
     crlDetails          Extensions{{...}}  OPTIONAL
     -- extra CRL details (e.g., crl number, reason, location, etc.)
 }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part99 : String := " CRLAnnContent ::= SEQUENCE OF CertificateList
 PKIConfirmContent ::= NULL"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part100 : String := " NestedMessageContent ::= PKIMessages"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part101 : String := " INFO-TYPE-AND-VALUE ::= TYPE-IDENTIFIER"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part102 : String := " InfoTypeAndValue ::= SEQUENCE {
     infoType    INFO-TYPE-AND-VALUE.
                     &id({SupportedInfoSet}),
     infoValue   INFO-TYPE-AND-VALUE.
                     &Type({SupportedInfoSet}{@infoType}) }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part103 : String := " SupportedInfoSet INFO-TYPE-AND-VALUE ::= { ... }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part104 : String := " -- Example InfoTypeAndValue contents include, but are not limited
 -- to, the following (uncomment in this ASN.1 module and use as
 -- appropriate for a given environment):"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part105 : String := " --
 --   id-it-caProtEncCert    OBJECT IDENTIFIER ::= {id-it 1}
 --      CAProtEncCertValue      ::= CMPCertificate
 --   id-it-signKeyPairTypes OBJECT IDENTIFIER ::= {id-it 2}
 --      SignKeyPairTypesValue   ::= SEQUENCE OF
 --                                      AlgorithmIdentifier{{...}}
 --   id-it-encKeyPairTypes  OBJECT IDENTIFIER ::= {id-it 3}
 --      EncKeyPairTypesValue    ::= SEQUENCE OF
 --                                      AlgorithmIdentifier{{...}}
 --   id-it-preferredSymmAlg OBJECT IDENTIFIER ::= {id-it 4}
 --      PreferredSymmAlgValue   ::= AlgorithmIdentifier{{...}}
 --   id-it-caKeyUpdateInfo  OBJECT IDENTIFIER ::= {id-it 5}
 --      CAKeyUpdateInfoValue    ::= CAKeyUpdAnnContent
 --   id-it-currentCRL       OBJECT IDENTIFIER ::= {id-it 6}
 --      CurrentCRLValue         ::= CertificateList
 --   id-it-unsupportedOIDs  OBJECT IDENTIFIER ::= {id-it 7}
 --      UnsupportedOIDsValue    ::= SEQUENCE OF OBJECT IDENTIFIER
 --   id-it-keyPairParamReq  OBJECT IDENTIFIER ::= {id-it 10}
 --      KeyPairParamReqValue    ::= OBJECT IDENTIFIER
 --   id-it-keyPairParamRep  OBJECT IDENTIFIER ::= {id-it 11}
 --      KeyPairParamRepValue    ::= AlgorithmIdentifer
 --   id-it-revPassphrase    OBJECT IDENTIFIER ::= {id-it 12}
 --      RevPassphraseValue      ::= EncryptedValue
 --   id-it-implicitConfirm  OBJECT IDENTIFIER ::= {id-it 13}
 --      ImplicitConfirmValue    ::= NULL
 --   id-it-confirmWaitTime  OBJECT IDENTIFIER ::= {id-it 14}
 --      ConfirmWaitTimeValue    ::= GeneralizedTime
 --   id-it-origPKIMessage   OBJECT IDENTIFIER ::= {id-it 15}
 --      OrigPKIMessageValue     ::= PKIMessages
 --   id-it-suppLangTags     OBJECT IDENTIFIER ::= {id-it 16}
 --      SuppLangTagsValue       ::= SEQUENCE OF UTF8String
 --
 -- where
 --
 --   id-pkix OBJECT IDENTIFIER ::= {
 --      iso(1) identified-organization(3)
 --      dod(6) internet(1) security(5) mechanisms(5) pkix(7)}
 -- and
 --   id-it   OBJECT IDENTIFIER ::= {id-pkix 4}
 --
 --
 -- This construct MAY also be used to define new PKIX Certificate
 -- Management Protocol request and response messages, or general-
 -- purpose (e.g., announcement) messages for future needs or for
 -- specific environments."

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part106 : String := " GenMsgContent ::= SEQUENCE OF InfoTypeAndValue"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part107 : String := " -- May be sent by EE, RA, or CA (depending on message content).
 -- The OPTIONAL infoValue parameter of InfoTypeAndValue will
 -- typically be omitted for some of the examples given above.
 -- The receiver is free to ignore any contained OBJECT IDs that it
 -- does not recognize.  If sent from EE to CA, the empty set
 -- indicates that the CA may send
 -- any/all information that it wishes."

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part108 : String := " GenRepContent ::= SEQUENCE OF InfoTypeAndValue
 -- Receiver MAY ignore any contained OIDs that it does not
 -- recognize."

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part109 : String := " ErrorMsgContent ::= SEQUENCE {
     pKIStatusInfo          PKIStatusInfo,
     errorCode              INTEGER           OPTIONAL,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part110 : String := "     -- implementation-specific error codes
     errorDetails           PKIFreeText       OPTIONAL"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part111 : String := "     -- implementation-specific error details
 }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part112 : String := " CertConfirmContent ::= SEQUENCE OF CertStatus"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part113 : String := " CertStatus ::= SEQUENCE {
     certHash    OCTET STRING,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part114 : String := "     -- the hash of the certificate, using the same hash algorithm
     -- as is used to create and verify the certificate signature
     certReqId   INTEGER,"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part115 : String := "     -- to match this confirmation with the corresponding req/rep
     statusInfo  PKIStatusInfo OPTIONAL }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part116 : String := " PollReqContent ::= SEQUENCE OF SEQUENCE {
     certReqId              INTEGER }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part117 : String := " PollRepContent ::= SEQUENCE OF SEQUENCE {
     certReqId              INTEGER,
     checkAfter             INTEGER,  -- time in seconds
     reason                 PKIFreeText OPTIONAL }"

/-- (RFC 5912, 9) -/
def PKIXCMP_2009.part118 : String := " END"

/-- All of it. -/
def PKIXCMP_2009 : String := "\n\n".intercalate ([PKIXCMP_2009.part1, PKIXCMP_2009.part2, PKIXCMP_2009.part3, PKIXCMP_2009.part4, PKIXCMP_2009.part5, PKIXCMP_2009.part6, PKIXCMP_2009.part7, PKIXCMP_2009.part8, PKIXCMP_2009.part9, PKIXCMP_2009.part10, PKIXCMP_2009.part11, PKIXCMP_2009.part12, PKIXCMP_2009.part13, PKIXCMP_2009.part14, PKIXCMP_2009.part15, PKIXCMP_2009.part16, PKIXCMP_2009.part17, PKIXCMP_2009.part18, PKIXCMP_2009.part19, PKIXCMP_2009.part20, PKIXCMP_2009.part21, PKIXCMP_2009.part22, PKIXCMP_2009.part23, PKIXCMP_2009.part24, PKIXCMP_2009.part25, PKIXCMP_2009.part26, PKIXCMP_2009.part27, PKIXCMP_2009.part28, PKIXCMP_2009.part29, PKIXCMP_2009.part30, PKIXCMP_2009.part31, PKIXCMP_2009.part32, PKIXCMP_2009.part33, PKIXCMP_2009.part34, PKIXCMP_2009.part35, PKIXCMP_2009.part36, PKIXCMP_2009.part37, PKIXCMP_2009.part38, PKIXCMP_2009.part39, PKIXCMP_2009.part40, PKIXCMP_2009.part41, PKIXCMP_2009.part42, PKIXCMP_2009.part43, PKIXCMP_2009.part44, PKIXCMP_2009.part45, PKIXCMP_2009.part46, PKIXCMP_2009.part47, PKIXCMP_2009.part48, PKIXCMP_2009.part49, PKIXCMP_2009.part50] ++
  [PKIXCMP_2009.part51, PKIXCMP_2009.part52, PKIXCMP_2009.part53, PKIXCMP_2009.part54, PKIXCMP_2009.part55, PKIXCMP_2009.part56, PKIXCMP_2009.part57, PKIXCMP_2009.part58, PKIXCMP_2009.part59, PKIXCMP_2009.part60, PKIXCMP_2009.part61, PKIXCMP_2009.part62, PKIXCMP_2009.part63, PKIXCMP_2009.part64, PKIXCMP_2009.part65, PKIXCMP_2009.part66, PKIXCMP_2009.part67, PKIXCMP_2009.part68, PKIXCMP_2009.part69, PKIXCMP_2009.part70, PKIXCMP_2009.part71, PKIXCMP_2009.part72, PKIXCMP_2009.part73, PKIXCMP_2009.part74, PKIXCMP_2009.part75, PKIXCMP_2009.part76, PKIXCMP_2009.part77, PKIXCMP_2009.part78, PKIXCMP_2009.part79, PKIXCMP_2009.part80, PKIXCMP_2009.part81, PKIXCMP_2009.part82, PKIXCMP_2009.part83, PKIXCMP_2009.part84, PKIXCMP_2009.part85, PKIXCMP_2009.part86, PKIXCMP_2009.part87, PKIXCMP_2009.part88, PKIXCMP_2009.part89, PKIXCMP_2009.part90, PKIXCMP_2009.part91, PKIXCMP_2009.part92, PKIXCMP_2009.part93, PKIXCMP_2009.part94, PKIXCMP_2009.part95, PKIXCMP_2009.part96, PKIXCMP_2009.part97, PKIXCMP_2009.part98, PKIXCMP_2009.part99, PKIXCMP_2009.part100] ++
  [PKIXCMP_2009.part101, PKIXCMP_2009.part102, PKIXCMP_2009.part103, PKIXCMP_2009.part104, PKIXCMP_2009.part105, PKIXCMP_2009.part106, PKIXCMP_2009.part107, PKIXCMP_2009.part108, PKIXCMP_2009.part109, PKIXCMP_2009.part110, PKIXCMP_2009.part111, PKIXCMP_2009.part112, PKIXCMP_2009.part113, PKIXCMP_2009.part114, PKIXCMP_2009.part115, PKIXCMP_2009.part116, PKIXCMP_2009.part117, PKIXCMP_2009.part118])

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part1 : String := "  PKIXCRMF-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-crmf2005-02(55)}
  DEFINITIONS IMPLICIT TAGS ::=
  BEGIN
  IMPORTS"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part2 : String := "  AttributeSet{}, Extensions{}, EXTENSION, ATTRIBUTE,
      SingleAttribute{}
  FROM PKIX-CommonTypes-2009
      {iso(1) identified-organization(3) dod(6) internet(1)
      security(5) mechanisms(5) pkix(7) id-mod(0)
      id-mod-pkixCommon-02(57) }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part3 : String := "  AlgorithmIdentifier{}, SIGNATURE-ALGORITHM, ALGORITHM,
      DIGEST-ALGORITHM, MAC-ALGORITHM, PUBLIC-KEY
  FROM AlgorithmInformation-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0)
      id-mod-algorithmInformation-02(58)}"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part4 : String := "  Version, Name, Time, SubjectPublicKeyInfo, UniqueIdentifier, id-pkix,
      SignatureAlgorithms
  FROM PKIX1Explicit-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-explicit-02(51)}"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part5 : String := "  GeneralName, CertExtensions
  FROM PKIX1Implicit-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-implicit-02(59)}"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part6 : String := "  EnvelopedData, CONTENT-TYPE
  FROM CryptographicMessageSyntax-2009
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) modules(0) id-mod-cms-2004-02(41)}
  maca-hMAC-SHA1
  FROM CryptographicMessageSyntaxAlgorithms-2009
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) modules(0) id-mod-cmsalg-2001-02(37) }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part7 : String := "  mda-sha1
  FROM PKIXAlgs-2009
      { iso(1) identified-organization(3) dod(6)
      internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
      id-mod-pkix1-algorithms2008-02(56) } ;"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part8 : String := "  -- arc for Internet X.509 PKI protocols and their components"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part9 : String := "  id-pkip  OBJECT IDENTIFIER ::= { id-pkix 5 }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part10 : String := "  id-smime OBJECT IDENTIFIER ::= { iso(1) member-body(2)
       us(840) rsadsi(113549) pkcs(1) pkcs9(9) 16 }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part11 : String := "  id-ct   OBJECT IDENTIFIER ::= { id-smime  1 }  -- content types"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part12 : String := "  -- Core definitions for this module"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part13 : String := "  CertReqMessages ::= SEQUENCE SIZE (1..MAX) OF CertReqMsg"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part14 : String := "  CertReqMsg ::= SEQUENCE {
      certReq   CertRequest,
      popo       ProofOfPossession  OPTIONAL,"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part15 : String := "      -- content depends upon key type
      regInfo   SEQUENCE SIZE(1..MAX) OF
          SingleAttribute{{RegInfoSet}} OPTIONAL }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part16 : String := "  CertRequest ::= SEQUENCE {
      certReqId     INTEGER,"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part17 : String := "      -- ID for matching request and reply
      certTemplate  CertTemplate,"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part18 : String := "      -- Selected fields of cert to be issued
      controls      Controls OPTIONAL }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part19 : String := "      -- Attributes affecting issuance"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part20 : String := "  CertTemplate ::= SEQUENCE {
      version      [0] Version               OPTIONAL,
      serialNumber [1] INTEGER               OPTIONAL,
      signingAlg   [2] AlgorithmIdentifier{SIGNATURE-ALGORITHM,
                           {SignatureAlgorithms}}   OPTIONAL,
      issuer       [3] Name                  OPTIONAL,
      validity     [4] OptionalValidity      OPTIONAL,
      subject      [5] Name                  OPTIONAL,
      publicKey    [6] SubjectPublicKeyInfo  OPTIONAL,
      issuerUID    [7] UniqueIdentifier      OPTIONAL,
      subjectUID   [8] UniqueIdentifier      OPTIONAL,
      extensions   [9] Extensions{{CertExtensions}}  OPTIONAL }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part21 : String := "  OptionalValidity ::= SEQUENCE {
      notBefore  [0] Time OPTIONAL,
      notAfter   [1] Time OPTIONAL } -- at least one MUST be present"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part22 : String := "  Controls  ::= SEQUENCE SIZE(1..MAX) OF SingleAttribute
                    {{RegControlSet}}"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part23 : String := "  ProofOfPossession ::= CHOICE {
      raVerified        [0] NULL,"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part24 : String := "      -- used if the RA has already verified that the requester is in
      -- possession of the private key
      signature         [1] POPOSigningKey,
      keyEncipherment   [2] POPOPrivKey,
      keyAgreement      [3] POPOPrivKey }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part25 : String := "  POPOSigningKey ::= SEQUENCE {
      poposkInput           [0] POPOSigningKeyInput OPTIONAL,
      algorithmIdentifier   AlgorithmIdentifier{SIGNATURE-ALGORITHM,
                                {SignatureAlgorithms}},
      signature             BIT STRING }
      -- The signature (using \"algorithmIdentifier\") is on the
      -- DER-encoded value of poposkInput.  NOTE: If the CertReqMsg
      -- certReq CertTemplate contains the subject and publicKey values,
      -- then poposkInput MUST be omitted and the signature MUST be
      -- computed over the DER-encoded value of CertReqMsg certReq.  If
      -- the CertReqMsg certReq CertTemplate does not contain both the
      -- public key and subject values (i.e., if it contains only one
      -- of these, or neither), then poposkInput MUST be present and
      -- MUST be signed."

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part26 : String := "  POPOSigningKeyInput ::= SEQUENCE {
      authInfo            CHOICE {
       sender              [0] GeneralName,"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part27 : String := "       -- used only if an authenticated identity has been
       -- established for the sender (e.g., a DN from a
       -- previously-issued and currently-valid certificate)
       publicKeyMAC        PKMACValue },"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part28 : String := "       -- used if no authenticated GeneralName currently exists for
       -- the sender; publicKeyMAC contains a password-based MAC
       -- on the DER-encoded value of publicKey
      publicKey           SubjectPublicKeyInfo }  -- from CertTemplate"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part29 : String := "  PKMACValue ::= SEQUENCE {
      algId  AlgorithmIdentifier{MAC-ALGORITHM,
                 {Password-MACAlgorithms}},
      value  BIT STRING }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part30 : String := "  --
  --  Define the currently only acceptable MAC algorithm to be used
  --  for the PKMACValue structure
  --"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part31 : String := "  id-PasswordBasedMac OBJECT IDENTIFIER ::= { iso(1) member-body(2)
      usa(840) nt(113533) nsn(7) algorithms(66) 13 }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part32 : String := "  Password-MACAlgorithms MAC-ALGORITHM ::= {
      {IDENTIFIER id-PasswordBasedMac
       PARAMS TYPE PBMParameter ARE required
       IS-KEYED-MAC TRUE
      }, ...
  }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part33 : String := "  PBMParameter ::= SEQUENCE {
     salt                OCTET STRING,
     owf                 AlgorithmIdentifier{DIGEST-ALGORITHM,
                             {DigestAlgorithms}},"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part34 : String := "     -- AlgId for a One-Way Function (SHA-1 recommended)
     iterationCount      INTEGER,"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part35 : String := "     -- number of times the OWF is applied
     mac                 AlgorithmIdentifier{MAC-ALGORITHM,
                             {MACAlgorithms}}"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part36 : String := "     -- the MAC AlgId (e.g., DES-MAC, Triple-DES-MAC, or HMAC
  }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part37 : String := "  DigestAlgorithms DIGEST-ALGORITHM ::= {
     mda-sha1, ...
  }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part38 : String := "  MACAlgorithms MAC-ALGORITHM ::= {
      -- The modules containing the ASN.1 for the DES and 3DES MAC
      -- algorithms have not been updated at the time that this is
      -- being published.  Users of this module should define the
      -- appropriate MAC-ALGORITHM objects and uncomment the
      -- following lines if they support these MAC algorithms.
      -- maca-des-mac | maca-3des-mac --
      maca-hMAC-SHA1,
      ...
  }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part39 : String := "  POPOPrivKey ::= CHOICE {
      thisMessage       [0] BIT STRING,         -- Deprecated
      -- possession is proven in this message (which contains
      -- the private key itself (encrypted for the CA))
      subsequentMessage [1] SubsequentMessage,"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part40 : String := "      -- possession will be proven in a subsequent message
      dhMAC             [2] BIT STRING,         -- Deprecated
      agreeMAC          [3] PKMACValue,
      encryptedKey      [4] EnvelopedData }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part41 : String := "      -- for keyAgreement (only), possession is proven in this message
      -- (which contains a MAC (over the DER-encoded value of the
      -- certReq parameter in CertReqMsg, which MUST include both
      -- subject and publicKey) based on a key derived from the end
      -- entity's private DH key and the CA's public DH key);"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part42 : String := "  SubsequentMessage ::= INTEGER {
      encrCert (0),"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part43 : String := "      -- requests that resulting certificate be encrypted for the
      -- end entity (following which, POP will be proven in a
      -- confirmation message)
      challengeResp (1) }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part44 : String := "      -- requests that CA engage in challenge-response exchange with
      -- end entity in order to prove private key possession"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part45 : String := "  --
  -- id-ct-encKeyWithID content type used as the content type for the
  -- EnvelopedData in POPOPrivKey.
  -- It contains both a private key and an identifier for key escrow
  -- agents to check against recovery requestors.
  --"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part46 : String := "  ct-encKeyWithID CONTENT-TYPE ::=
      { TYPE EncKeyWithID IDENTIFIED BY id-ct-encKeyWithID }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part47 : String := "  id-ct-encKeyWithID OBJECT IDENTIFIER ::= {id-ct 21}"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part48 : String := "  EncKeyWithID ::= SEQUENCE {
      privateKey           PrivateKeyInfo,
      identifier CHOICE {
          string             UTF8String,
          generalName        GeneralName
      } OPTIONAL
  }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part49 : String := "  PrivateKeyInfo ::= SEQUENCE {
     version                   INTEGER,
     privateKeyAlgorithm       AlgorithmIdentifier{PUBLIC-KEY, {...}},
     privateKey                OCTET STRING,"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part50 : String := "               --  Structure of public key is in PUBLIC-KEY.&PrivateKey
     attributes                [0] IMPLICIT Attributes OPTIONAL
  }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part51 : String := "  Attributes ::= SET OF AttributeSet{{PrivateKeyAttributes}}
  PrivateKeyAttributes ATTRIBUTE ::= {...}"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part52 : String := "  --
  -- 6.  Registration Controls in CRMF
  --"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part53 : String := "  id-regCtrl OBJECT IDENTIFIER ::= { id-pkip 1 }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part54 : String := "  RegControlSet ATTRIBUTE ::= {
      regCtrl-regToken | regCtrl-authenticator |
      regCtrl-pkiPublicationInfo | regCtrl-pkiArchiveOptions |
      regCtrl-oldCertID | regCtrl-protocolEncrKey, ... }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part55 : String := "  --
  --  6.1.  Registration Token Control
  --"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part56 : String := "  regCtrl-regToken ATTRIBUTE ::=
      { TYPE RegToken IDENTIFIED BY id-regCtrl-regToken }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part57 : String := "  id-regCtrl-regToken OBJECT IDENTIFIER ::= { id-regCtrl 1 }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part58 : String := "  RegToken ::= UTF8String"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part59 : String := "  --
  --  6.2.  Authenticator Control
  --"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part60 : String := "  regCtrl-authenticator ATTRIBUTE ::=
      { TYPE Authenticator IDENTIFIED BY id-regCtrl-authenticator }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part61 : String := "  id-regCtrl-authenticator OBJECT IDENTIFIER ::= { id-regCtrl 2 }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part62 : String := "  Authenticator ::= UTF8String"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part63 : String := "  --
  --  6.3.  Publication Information Control
  --"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part64 : String := "  regCtrl-pkiPublicationInfo ATTRIBUTE ::=
      { TYPE PKIPublicationInfo IDENTIFIED BY
          id-regCtrl-pkiPublicationInfo }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part65 : String := "  id-regCtrl-pkiPublicationInfo OBJECT IDENTIFIER ::= { id-regCtrl 3 }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part66 : String := "  PKIPublicationInfo ::= SEQUENCE {
      action     INTEGER {
                     dontPublish (0),
                     pleasePublish (1) },
      pubInfos  SEQUENCE SIZE (1..MAX) OF SinglePubInfo OPTIONAL }
      -- pubInfos MUST NOT be present if action is \"dontPublish\"
      -- (if action is \"pleasePublish\" and pubInfos is omitted,
      -- \"dontCare\" is assumed)"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part67 : String := "  SinglePubInfo ::= SEQUENCE {
      pubMethod    INTEGER {
          dontCare    (0),
          x500        (1),
          web         (2),
          ldap        (3) },
      pubLocation  GeneralName OPTIONAL }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part68 : String := "  --
  --  6.4.  Archive Options Control
  --"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part69 : String := "  regCtrl-pkiArchiveOptions ATTRIBUTE ::=
      { TYPE PKIArchiveOptions IDENTIFIED BY
          id-regCtrl-pkiArchiveOptions }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part70 : String := "  id-regCtrl-pkiArchiveOptions OBJECT IDENTIFIER ::= { id-regCtrl 4 }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part71 : String := "  PKIArchiveOptions ::= CHOICE {
      encryptedPrivKey     [0] EncryptedKey,"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part72 : String := "      -- the actual value of the private key
      keyGenParameters     [1] KeyGenParameters,"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part73 : String := "      -- parameters that allow the private key to be re-generated
      archiveRemGenPrivKey [2] BOOLEAN }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part74 : String := "      -- set to TRUE if sender wishes receiver to archive the private
      -- key of a key pair that the receiver generates in response to
      -- this request; set to FALSE if no archive is desired."

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part75 : String := "  EncryptedKey ::= CHOICE {
      encryptedValue        EncryptedValue,   -- Deprecated
      envelopedData     [0] EnvelopedData }
      -- The encrypted private key MUST be placed in the envelopedData
      -- encryptedContentInfo encryptedContent OCTET STRING."

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part76 : String := "  --
  --  We skipped doing the full constraints here since this structure
  --      has been deprecated in favor of EnvelopedData
  --"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part77 : String := "  EncryptedValue ::= SEQUENCE {
      intendedAlg   [0] AlgorithmIdentifier{ALGORITHM, {...}}  OPTIONAL,"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part78 : String := "      -- the intended algorithm for which the value will be used
      symmAlg       [1] AlgorithmIdentifier{ALGORITHM, {...}}  OPTIONAL,"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part79 : String := "      -- the symmetric algorithm used to encrypt the value
      encSymmKey    [2] BIT STRING           OPTIONAL,"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part80 : String := "      -- the (encrypted) symmetric key used to encrypt the value
      keyAlg        [3] AlgorithmIdentifier{ALGORITHM, {...}}  OPTIONAL,"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part81 : String := "      -- algorithm used to encrypt the symmetric key
      valueHint     [4] OCTET STRING         OPTIONAL,"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part82 : String := "      -- a brief description or identifier of the encValue content
      -- (may be meaningful only to the sending entity, and used only
      -- if EncryptedValue might be re-examined by the sending entity"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part83 : String := "      -- in the future)
      encValue       BIT STRING }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part84 : String := "      -- the encrypted value itself
  -- When EncryptedValue is used to carry a private key (as opposed to
  -- a certificate), implementations MUST support the encValue field
  -- containing an encrypted PrivateKeyInfo as defined in [PKCS11],
  -- section 12.11.  If encValue contains some other format/encoding
  -- for the private key, the first octet of valueHint MAY be used
  -- to indicate the format/encoding (but note that the possible values
  -- of this octet are not specified at this time).  In all cases, the
  -- intendedAlg field MUST be used to indicate at least the OID of
  -- the intended algorithm of the private key, unless this information
  -- is known a priori to both sender and receiver by some other means."

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part85 : String := "  KeyGenParameters ::= OCTET STRING"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part86 : String := "  --
  --  6.5.  OldCert ID Control
  --"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part87 : String := "  regCtrl-oldCertID ATTRIBUTE ::=
      { TYPE OldCertId IDENTIFIED BY id-regCtrl-oldCertID }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part88 : String := "  id-regCtrl-oldCertID  OBJECT IDENTIFIER ::= { id-regCtrl 5 }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part89 : String := "  OldCertId ::= CertId"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part90 : String := "  CertId ::= SEQUENCE {
      issuer           GeneralName,
      serialNumber     INTEGER }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part91 : String := "  --
  -- 6.6.  Protocol Encryption Key Control
  --"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part92 : String := "  regCtrl-protocolEncrKey ATTRIBUTE ::=
      { TYPE ProtocolEncrKey IDENTIFIED BY id-regCtrl-protocolEncrKey }
  id-regCtrl-protocolEncrKey    OBJECT IDENTIFIER ::= { id-regCtrl 6 }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part93 : String := "  ProtocolEncrKey ::= SubjectPublicKeyInfo"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part94 : String := "  --
  -- 7.  Registration Info in CRMF
  --"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part95 : String := "  id-regInfo OBJECT IDENTIFIER ::= { id-pkip 2 }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part96 : String := "  RegInfoSet ATTRIBUTE ::="

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part97 : String := "      { regInfo-utf8Pairs | regInfo-certReq }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part98 : String := "  --
  -- 7.1.  utf8Pairs RegInfo Control
  --"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part99 : String := "  regInfo-utf8Pairs ATTRIBUTE ::=
      { TYPE UTF8Pairs IDENTIFIED BY id-regInfo-utf8Pairs }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part100 : String := "  id-regInfo-utf8Pairs    OBJECT IDENTIFIER ::= { id-regInfo 1 }
  --with syntax
  UTF8Pairs ::= UTF8String"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part101 : String := "  --
  --  7.2.  certReq RegInfo Control
  --"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part102 : String := "  regInfo-certReq ATTRIBUTE ::=
      { TYPE CertReq IDENTIFIED BY id-regInfo-certReq }"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part103 : String := "  id-regInfo-certReq       OBJECT IDENTIFIER ::= { id-regInfo 2 }
  --with syntax
  CertReq ::= CertRequest"

/-- (RFC 5912, 10, erratum 3130) -/
def PKIXCRMF_2009.part104 : String := "  END"

/-- All of it. -/
def PKIXCRMF_2009 : String := "\n\n".intercalate ([PKIXCRMF_2009.part1, PKIXCRMF_2009.part2, PKIXCRMF_2009.part3, PKIXCRMF_2009.part4, PKIXCRMF_2009.part5, PKIXCRMF_2009.part6, PKIXCRMF_2009.part7, PKIXCRMF_2009.part8, PKIXCRMF_2009.part9, PKIXCRMF_2009.part10, PKIXCRMF_2009.part11, PKIXCRMF_2009.part12, PKIXCRMF_2009.part13, PKIXCRMF_2009.part14, PKIXCRMF_2009.part15, PKIXCRMF_2009.part16, PKIXCRMF_2009.part17, PKIXCRMF_2009.part18, PKIXCRMF_2009.part19, PKIXCRMF_2009.part20, PKIXCRMF_2009.part21, PKIXCRMF_2009.part22, PKIXCRMF_2009.part23, PKIXCRMF_2009.part24, PKIXCRMF_2009.part25, PKIXCRMF_2009.part26, PKIXCRMF_2009.part27, PKIXCRMF_2009.part28, PKIXCRMF_2009.part29, PKIXCRMF_2009.part30, PKIXCRMF_2009.part31, PKIXCRMF_2009.part32, PKIXCRMF_2009.part33, PKIXCRMF_2009.part34, PKIXCRMF_2009.part35, PKIXCRMF_2009.part36, PKIXCRMF_2009.part37, PKIXCRMF_2009.part38, PKIXCRMF_2009.part39, PKIXCRMF_2009.part40, PKIXCRMF_2009.part41, PKIXCRMF_2009.part42, PKIXCRMF_2009.part43, PKIXCRMF_2009.part44, PKIXCRMF_2009.part45, PKIXCRMF_2009.part46, PKIXCRMF_2009.part47, PKIXCRMF_2009.part48, PKIXCRMF_2009.part49, PKIXCRMF_2009.part50] ++
  [PKIXCRMF_2009.part51, PKIXCRMF_2009.part52, PKIXCRMF_2009.part53, PKIXCRMF_2009.part54, PKIXCRMF_2009.part55, PKIXCRMF_2009.part56, PKIXCRMF_2009.part57, PKIXCRMF_2009.part58, PKIXCRMF_2009.part59, PKIXCRMF_2009.part60, PKIXCRMF_2009.part61, PKIXCRMF_2009.part62, PKIXCRMF_2009.part63, PKIXCRMF_2009.part64, PKIXCRMF_2009.part65, PKIXCRMF_2009.part66, PKIXCRMF_2009.part67, PKIXCRMF_2009.part68, PKIXCRMF_2009.part69, PKIXCRMF_2009.part70, PKIXCRMF_2009.part71, PKIXCRMF_2009.part72, PKIXCRMF_2009.part73, PKIXCRMF_2009.part74, PKIXCRMF_2009.part75, PKIXCRMF_2009.part76, PKIXCRMF_2009.part77, PKIXCRMF_2009.part78, PKIXCRMF_2009.part79, PKIXCRMF_2009.part80, PKIXCRMF_2009.part81, PKIXCRMF_2009.part82, PKIXCRMF_2009.part83, PKIXCRMF_2009.part84, PKIXCRMF_2009.part85, PKIXCRMF_2009.part86, PKIXCRMF_2009.part87, PKIXCRMF_2009.part88, PKIXCRMF_2009.part89, PKIXCRMF_2009.part90, PKIXCRMF_2009.part91, PKIXCRMF_2009.part92, PKIXCRMF_2009.part93, PKIXCRMF_2009.part94, PKIXCRMF_2009.part95, PKIXCRMF_2009.part96, PKIXCRMF_2009.part97, PKIXCRMF_2009.part98, PKIXCRMF_2009.part99, PKIXCRMF_2009.part100] ++
  [PKIXCRMF_2009.part101, PKIXCRMF_2009.part102, PKIXCRMF_2009.part103, PKIXCRMF_2009.part104])

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part1 : String := "  SCVP-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-scvp-02(52) }
  DEFINITIONS IMPLICIT TAGS ::=
  BEGIN
  IMPORTS"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part2 : String := "  Extensions{}, EXTENSION, ATTRIBUTE
  FROM PKIX-CommonTypes-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkixCommon-02(57) }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part3 : String := "  AlgorithmIdentifier{}, SIGNATURE-ALGORITHM, PUBLIC-KEY, KEY-AGREE,
      DIGEST-ALGORITHM, KEY-DERIVATION, MAC-ALGORITHM
  FROM AlgorithmInformation-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0)
      id-mod-algorithmInformation-02(58)}"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part4 : String := "  Certificate, CertificateList, CertificateSerialNumber,"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part5 : String := "      SignatureAlgorithms, SubjectPublicKeyInfo
  FROM PKIX1Explicit-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-explicit-02(51) }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part6 : String := "  GeneralNames, GeneralName, KeyUsage, KeyPurposeId
  FROM PKIX1Implicit-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-implicit-02(59) }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part7 : String := "  AttributeCertificate
  FROM PKIXAttributeCertificate-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-attribute-cert-02(47) }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part8 : String := "  OCSPResponse
  FROM OCSP-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-ocsp-02(48) }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part9 : String := "  ContentInfo, CONTENT-TYPE
  FROM CryptographicMessageSyntax-2009
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) modules(0) id-mod-cms-2004-02(41) }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part10 : String := "  mda-sha1
  FROM PKIXAlgs-2009
      { iso(1) identified-organization(3) dod(6)
      internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
      id-mod-pkix1-algorithms2008-02(56) } ;"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part11 : String := "  ContentTypes CONTENT-TYPE ::= {ct-scvp-certValRequest |
      ct-scvp-certValResponse | ct-scvp-valPolRequest |
      ct-scvp-valPolResponse, ... }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part12 : String := "  id-ct OBJECT IDENTIFIER ::=
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
      id-smime(16) 1 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part13 : String := "  ct-scvp-certValRequest CONTENT-TYPE ::=
      { TYPE CVRequest IDENTIFIED BY id-ct-scvp-certValRequest }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part14 : String := "  id-ct-scvp-certValRequest OBJECT IDENTIFIER ::= { id-ct 10 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part15 : String := "  -- SCVP Certificate Validation Request"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part16 : String := "  CVRequest ::= SEQUENCE {
      cvRequestVersion           INTEGER DEFAULT 1,
      query                      Query,
      requestorRef           [0] GeneralNames OPTIONAL,
      requestNonce           [1] OCTET STRING OPTIONAL,
      requestorName          [2] GeneralName OPTIONAL,
      responderName          [3] GeneralName OPTIONAL,
      requestExtensions      [4] Extensions{{RequestExtensions}}
                                     OPTIONAL,
      signatureAlg           [5] AlgorithmIdentifier
                                     {SIGNATURE-ALGORITHM,
                                         {SignatureAlgorithms}}
                                     OPTIONAL,
      hashAlg                [6] OBJECT IDENTIFIER OPTIONAL,
      requestorText          [7] UTF8String (SIZE (1..256)) OPTIONAL
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part17 : String := "  -- Set of signature algorithms is coming from RFC 5280
  -- SignatureAlgorithms SIGNATURE-ALGORITHM ::= {...}"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part18 : String := "  -- Add supported request extensions here; all new items should
  --      be added after the extension marker"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part19 : String := "  RequestExtensions EXTENSION ::= {...}"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part20 : String := "  Query ::= SEQUENCE {
      queriedCerts             CertReferences,
      checks                   CertChecks,
      wantBack             [1] WantBack OPTIONAL,
      validationPolicy         ValidationPolicy,
      responseFlags            ResponseFlags OPTIONAL,
      serverContextInfo    [2] OCTET STRING OPTIONAL,
      validationTime       [3] GeneralizedTime OPTIONAL,
      intermediateCerts    [4] CertBundle OPTIONAL,
      revInfos             [5] RevocationInfos OPTIONAL,
      producedAt           [6] GeneralizedTime OPTIONAL,
      queryExtensions      [7] Extensions{{QueryExtensions}} OPTIONAL
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part21 : String := "  -- Add supported query extensions here; all new items should be added
  --      after the extension marker"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part22 : String := "  QueryExtensions EXTENSION ::= {...}"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part23 : String := "  CertReferences ::= CHOICE {
      pkcRefs       [0] SEQUENCE SIZE (1..MAX) OF PKCReference,
      acRefs        [1] SEQUENCE SIZE (1..MAX) OF ACReference
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part24 : String := "  CertReference::= CHOICE {"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part25 : String := "      pkc               PKCReference,
      ac                ACReference
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part26 : String := "  PKCReference ::= CHOICE {
      cert          [0] Certificate,
      pkcRef        [1] SCVPCertID
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part27 : String := "  ACReference ::= CHOICE {
      attrCert      [2] AttributeCertificate,
      acRef         [3] SCVPCertID
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part28 : String := "  HashAlgorithm ::= AlgorithmIdentifier{DIGEST-ALGORITHM,
                        {mda-sha1, ...}}"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part29 : String := "  SCVPCertID ::= SEQUENCE {
     certHash        OCTET STRING,
     issuerSerial    SCVPIssuerSerial,
     hashAlgorithm   HashAlgorithm
                         DEFAULT { algorithm mda-sha1.&id }
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part30 : String := "  SCVPIssuerSerial ::= SEQUENCE {
      issuer         GeneralNames,
      serialNumber   CertificateSerialNumber
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part31 : String := "  ValidationPolicy ::= SEQUENCE {
      validationPolRef           ValidationPolRef,
      validationAlg          [0] ValidationAlg OPTIONAL,
      userPolicySet          [1] SEQUENCE SIZE (1..MAX) OF OBJECT
                                IDENTIFIER OPTIONAL,
      inhibitPolicyMapping   [2] BOOLEAN OPTIONAL,
      requireExplicitPolicy  [3] BOOLEAN OPTIONAL,
      inhibitAnyPolicy       [4] BOOLEAN OPTIONAL,
      trustAnchors           [5] TrustAnchors OPTIONAL,
      keyUsages              [6] SEQUENCE OF KeyUsage OPTIONAL,
      extendedKeyUsages      [7] SEQUENCE OF KeyPurposeId OPTIONAL,
      specifiedKeyUsages     [8] SEQUENCE OF KeyPurposeId OPTIONAL
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part32 : String := "  CertChecks ::= SEQUENCE SIZE (1..MAX) OF
      OBJECT IDENTIFIER (CertCheckSet | ACertCheckSet, ... )"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part33 : String := "  WantBack ::= SEQUENCE SIZE (1..MAX) OF
      WANT-BACK.&id ({AllWantBacks})"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part34 : String := "  POLICY ::= ATTRIBUTE"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part35 : String := "  ValidationPolRefSet POLICY ::= {
      svp-defaultValPolicy, ...
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part36 : String := "  ValidationPolRef ::= SEQUENCE {
     valPolId             POLICY.&id,
     valPolParams         POLICY.&Type OPTIONAL
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part37 : String := "  ValidationAlgSet POLICY ::= {
          svp-basicValAlg, ...
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part38 : String := "  ValidationAlg ::= SEQUENCE {
      valAlgId               POLICY.&id,
      parameters             POLICY.&Type OPTIONAL
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part39 : String := "  NameValidationAlgSet POLICY ::= {
      svp-nameValAlg, ...
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part40 : String := "  NameValidationAlgParams ::= SEQUENCE {
      nameCompAlgId          OBJECT IDENTIFIER (NameCompAlgSet, ... ),
      validationNames        GeneralNames
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part41 : String := "  TrustAnchors ::= SEQUENCE SIZE (1..MAX) OF PKCReference
  KeyAgreePublicKey ::= SEQUENCE {
      algorithm           AlgorithmIdentifier{KEY-AGREE,
                              {SupportedKeyAgreePublicKeys}},
      publicKey           BIT STRING,
      macAlgorithm        AlgorithmIdentifier{MAC-ALGORITHM,
                              {SupportedMACAlgorithms}},
      kDF                 AlgorithmIdentifier{KEY-DERIVATION,
                              {SupportedKeyDerivationFunctions}}
                              OPTIONAL
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part42 : String := "  SupportedKeyAgreePublicKeys KEY-AGREE ::= {...}
  SupportedMACAlgorithms MAC-ALGORITHM ::= {...}
  SupportedKeyDerivationFunctions KEY-DERIVATION ::= {...}"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part43 : String := "  ResponseFlags ::= SEQUENCE {
      fullRequestInResponse      [0] BOOLEAN DEFAULT FALSE,
      responseValidationPolByRef [1] BOOLEAN DEFAULT TRUE,
      protectResponse            [2] BOOLEAN DEFAULT TRUE,
      cachedResponse             [3] BOOLEAN DEFAULT TRUE
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part44 : String := "  CertBundle ::= SEQUENCE SIZE (1..MAX) OF Certificate"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part45 : String := "  RevocationInfos ::= SEQUENCE SIZE (1..MAX) OF RevocationInfo"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part46 : String := "  RevocationInfo ::= CHOICE {
      crl                    [0] CertificateList,
      delta-crl              [1] CertificateList,
      ocsp                   [2] OCSPResponse,
      other                  [3] OtherRevInfo
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part47 : String := "  REV-INFO ::= TYPE-IDENTIFIER"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part48 : String := "  OtherRevInfo ::= SEQUENCE {
      riType                     REV-INFO.&id,
      riValue                    REV-INFO.&Type
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part49 : String := "  -- SCVP Certificate Validation Response"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part50 : String := "  ct-scvp-certValResponse CONTENT-TYPE ::=
      { TYPE CVResponse IDENTIFIED BY id-ct-scvp-certValResponse }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part51 : String := "  id-ct-scvp-certValResponse OBJECT IDENTIFIER ::= { id-ct 11 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part52 : String := "  CVResponse ::= SEQUENCE {
      cvResponseVersion          INTEGER,
      serverConfigurationID      INTEGER,
      producedAt                 GeneralizedTime,
      responseStatus             ResponseStatus,
      respValidationPolicy   [0] RespValidationPolicy OPTIONAL,
      requestRef             [1] RequestReference OPTIONAL,
      requestorRef           [2] GeneralNames OPTIONAL,
      requestorName          [3] GeneralNames OPTIONAL,
      replyObjects           [4] ReplyObjects OPTIONAL,
      respNonce              [5] OCTET STRING OPTIONAL,
      serverContextInfo      [6] OCTET STRING OPTIONAL,
      cvResponseExtensions   [7] Extensions{{CVResponseExtensions}}
                                     OPTIONAL,
      requestorText          [8] UTF8String (SIZE (1..256)) OPTIONAL
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part53 : String := "  --  This document defines no extensions
  CVResponseExtensions EXTENSION ::= {...}
  ResponseStatus ::= SEQUENCE {
     statusCode               CVStatusCode DEFAULT  okay,
     errorMessage             UTF8String OPTIONAL
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part54 : String := "  CVStatusCode ::= ENUMERATED {
     okay                               (0),
     skipUnrecognizedItems              (1),
     tooBusy                           (10),
     invalidRequest                    (11),
     internalError                     (12),
     badStructure                      (20),
     unsupportedVersion                (21),
     abortUnrecognizedItems            (22),
     unrecognizedSigKey                (23),
     badSignatureOrMAC                 (24),
     unableToDecode                    (25),
     notAuthorized                     (26),
     unsupportedChecks                 (27),
     unsupportedWantBacks              (28),
     unsupportedSignatureOrMAC         (29),
     invalidSignatureOrMAC             (30),
     protectedResponseUnsupported      (31),
     unrecognizedResponderName         (32),
     relayingLoop                      (40),
     unrecognizedValPol                (50),
     unrecognizedValAlg                (51),
     fullRequestInResponseUnsupported  (52),
     fullPolResponseUnsupported        (53),
     inhibitPolicyMappingUnsupported   (54),
     requireExplicitPolicyUnsupported  (55),
     inhibitAnyPolicyUnsupported       (56),
     validationTimeUnsupported         (57),
     unrecognizedCritQueryExt          (63),
     unrecognizedCritRequestExt        (64),
     ...
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part55 : String := "  RespValidationPolicy ::= ValidationPolicy"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part56 : String := "  RequestReference ::= CHOICE {
      requestHash   [0] HashValue, -- hash of CVRequest
      fullRequest   [1] CVRequest }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part57 : String := "  HashValue ::= SEQUENCE {
      algorithm         HashAlgorithm
                            DEFAULT { algorithm mda-sha1.&id },
      value             OCTET STRING }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part58 : String := "  ReplyObjects ::= SEQUENCE SIZE (1..MAX) OF CertReply"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part59 : String := "  CertReply ::= SEQUENCE {
      cert                       CertReference,
      replyStatus                ReplyStatus DEFAULT success,
      replyValTime               GeneralizedTime,
      replyChecks                ReplyChecks,
      replyWantBacks             ReplyWantBacks,
      validationErrors       [0] SEQUENCE SIZE (1..MAX) OF
          OBJECT IDENTIFIER ( BasicValidationErrorSet |
                              NameValidationErrorSet,
                              ... ) OPTIONAL,
      nextUpdate             [1] GeneralizedTime OPTIONAL,
      certReplyExtensions    [2] Extensions{{...}} OPTIONAL
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part60 : String := "  ReplyStatus ::= ENUMERATED {
      success                    (0),
      malformedPKC               (1),
      malformedAC                (2),
      unavailableValidationTime  (3),
      referenceCertHashFail      (4),
      certPathConstructFail      (5),
      certPathNotValid           (6),
      certPathNotValidNow        (7),
      wantBackUnsatisfied        (8)
  }
  ReplyChecks ::= SEQUENCE OF ReplyCheck"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part61 : String := "  ReplyCheck ::= SEQUENCE {
      check    OBJECT IDENTIFIER (CertCheckSet | ACertCheckSet, ... ),
      status   INTEGER DEFAULT 0
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part62 : String := "  ReplyWantBacks ::= SEQUENCE OF ReplyWantBack"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part63 : String := "  ReplyWantBack::= SEQUENCE {
      wb     WANT-BACK.&id({AllWantBacks}),
      value  OCTET STRING
                 (CONTAINING WANT-BACK.&Type({AllWantBacks}{@wb}))
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part64 : String := "  WANT-BACK ::= TYPE-IDENTIFIER"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part65 : String := "  AllWantBacks WANT-BACK ::= {
      WantBackSet | ACertWantBackSet | AnyWantBackSet, ...
  }
  CertBundles ::= SEQUENCE SIZE (1..MAX) OF CertBundle"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part66 : String := "  RevInfoWantBack ::= SEQUENCE {
      revocationInfo             RevocationInfos,
      extraCerts                 CertBundle OPTIONAL
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part67 : String := "  SCVPResponses ::= SEQUENCE OF ContentInfo"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part68 : String := "  -- SCVP Validation Policies Request"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part69 : String := "  ct-scvp-valPolRequest CONTENT-TYPE ::=
      { TYPE ValPolRequest IDENTIFIED BY id-ct-scvp-valPolRequest }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part70 : String := "  id-ct-scvp-valPolRequest OBJECT IDENTIFIER ::= { id-ct 12 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part71 : String := "  ValPolRequest ::= SEQUENCE {
      vpRequestVersion           INTEGER DEFAULT 1,
      requestNonce               OCTET STRING
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part72 : String := "  -- SCVP Validation Policies Response"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part73 : String := "  ct-scvp-valPolResponse CONTENT-TYPE ::=
      { TYPE ValPolResponse IDENTIFIED BY id-ct-scvp-valPolResponse }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part74 : String := "  id-ct-scvp-valPolResponse OBJECT IDENTIFIER ::= { id-ct 13 }
  ValPolResponse ::= SEQUENCE {
      vpResponseVersion       INTEGER,
      maxCVRequestVersion     INTEGER,
      maxVPRequestVersion     INTEGER,
      serverConfigurationID   INTEGER,
      thisUpdate              GeneralizedTime,
      nextUpdate              GeneralizedTime OPTIONAL,
      supportedChecks         CertChecks,
      supportedWantBacks      WantBack,
      validationPolicies      SEQUENCE OF OBJECT IDENTIFIER,
      validationAlgs          SEQUENCE OF OBJECT IDENTIFIER,
      authPolicies            SEQUENCE OF AuthPolicy,
      responseTypes           ResponseTypes,
      defaultPolicyValues     RespValidationPolicy,
      revocationInfoTypes     RevocationInfoTypes,
      signatureGeneration     SEQUENCE OF AlgorithmIdentifier
                                  {SIGNATURE-ALGORITHM,
                                      {SignatureAlgorithms}},
      signatureVerification   SEQUENCE OF AlgorithmIdentifier
                                  {SIGNATURE-ALGORITHM,
                                      {SignatureAlgorithms}},"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part75 : String := "      hashAlgorithms          SEQUENCE SIZE (1..MAX) OF
                                 OBJECT IDENTIFIER,
      serverPublicKeys        SEQUENCE OF KeyAgreePublicKey
                                 OPTIONAL,
      clockSkew               INTEGER DEFAULT 10,
      requestNonce            OCTET STRING OPTIONAL
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part76 : String := "  ResponseTypes  ::= ENUMERATED {
      cached-only                (0),
      non-cached-only            (1),
      cached-and-non-cached      (2)
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part77 : String := "  RevocationInfoTypes ::= BIT STRING {
      fullCRLs                   (0),
      deltaCRLs                  (1),
      indirectCRLs               (2),
      oCSPResponses              (3)
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part78 : String := "  AuthPolicy ::= OBJECT IDENTIFIER"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part79 : String := "  -- SCVP Check Identifiers"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part80 : String := "  id-stc OBJECT IDENTIFIER ::=
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) 17 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part81 : String := "  CertCheckSet OBJECT IDENTIFIER ::= {
      id-stc-build-pkc-path | id-stc-build-valid-pkc-path |
      id-stc-build-status-checked-pkc-path, ... }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part82 : String := "  id-stc-build-pkc-path        OBJECT IDENTIFIER ::= { id-stc 1 }
  id-stc-build-valid-pkc-path  OBJECT IDENTIFIER ::= { id-stc 2 }
  id-stc-build-status-checked-pkc-path
                              OBJECT IDENTIFIER ::= { id-stc 3 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part83 : String := "  ACertCheckSet OBJECT IDENTIFIER ::= {
      id-stc-build-aa-path | id-stc-build-valid-aa-path |
      id-stc-build-status-checked-aa-path |
      id-stc-status-check-ac-and-build-status-checked-aa-path
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part84 : String := "  id-stc-build-aa-path         OBJECT IDENTIFIER ::= { id-stc 4 }
  id-stc-build-valid-aa-path   OBJECT IDENTIFIER ::= { id-stc 5 }
  id-stc-build-status-checked-aa-path
                              OBJECT IDENTIFIER ::= { id-stc 6 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part85 : String := "  id-stc-status-check-ac-and-build-status-checked-aa-path
                              OBJECT IDENTIFIER ::= { id-stc 7 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part86 : String := "  -- SCVP WantBack Identifiers"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part87 : String := "  id-swb OBJECT IDENTIFIER ::=
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) 18 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part88 : String := "  WantBackSet WANT-BACK ::= {
      swb-pkc-cert | swb-pkc-best-cert-path |
      swb-pkc-revocation-info | swb-pkc-public-key-info |
      swb-pkc-all-cert-paths | swb-pkc-ee-revocation-info |
      swb-pkc-CAs-revocation-info
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part89 : String := "  ACertWantBackSet WANT-BACK ::= {
      swb-ac-cert | swb-aa-cert-path |
      swb-aa-revocation-info | swb-ac-revocation-info
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part90 : String := "  AnyWantBackSet WANT-BACK ::= { swb-relayed-responses }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part91 : String := "  swb-pkc-best-cert-path WANT-BACK ::=
      { CertBundle IDENTIFIED BY id-swb-pkc-best-cert-path }
  id-swb-pkc-best-cert-path       OBJECT IDENTIFIER ::= { id-swb 1 }
  swb-pkc-revocation-info WANT-BACK ::=
      { RevInfoWantBack IDENTIFIED BY id-swb-pkc-revocation-info }
  id-swb-pkc-revocation-info      OBJECT IDENTIFIER ::= { id-swb 2 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part92 : String := "  swb-pkc-public-key-info WANT-BACK ::=
      { SubjectPublicKeyInfo IDENTIFIED BY id-swb-pkc-public-key-info }
  id-swb-pkc-public-key-info      OBJECT IDENTIFIER ::= { id-swb 4 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part93 : String := "  swb-aa-cert-path WANT-BACK ::=
      {CertBundle IDENTIFIED BY id-swb-aa-cert-path }
  id-swb-aa-cert-path             OBJECT IDENTIFIER ::= { id-swb 5 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part94 : String := "  swb-aa-revocation-info WANT-BACK ::=
      { RevInfoWantBack IDENTIFIED BY id-swb-aa-revocation-info }
  id-swb-aa-revocation-info       OBJECT IDENTIFIER ::= { id-swb 6 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part95 : String := "  swb-ac-revocation-info WANT-BACK ::=
      { RevInfoWantBack IDENTIFIED BY id-swb-ac-revocation-info }
  id-swb-ac-revocation-info       OBJECT IDENTIFIER ::= { id-swb 7 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part96 : String := "  swb-relayed-responses WANT-BACK ::=
      {SCVPResponses IDENTIFIED BY id-swb-relayed-responses }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part97 : String := "  id-swb-relayed-responses        OBJECT IDENTIFIER ::= { id-swb 9 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part98 : String := "  swb-pkc-all-cert-paths WANT-BACK ::=
      {CertBundles IDENTIFIED BY id-swb-pkc-all-cert-paths }
  id-swb-pkc-all-cert-paths       OBJECT IDENTIFIER ::= { id-swb 12}"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part99 : String := "  swb-pkc-ee-revocation-info WANT-BACK ::=
      { RevInfoWantBack IDENTIFIED BY id-swb-pkc-ee-revocation-info }
  id-swb-pkc-ee-revocation-info   OBJECT IDENTIFIER ::= { id-swb 13}"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part100 : String := "  swb-pkc-CAs-revocation-info WANT-BACK ::=
      { RevInfoWantBack IDENTIFIED BY id-swb-pkc-CAs-revocation-info }
  id-swb-pkc-CAs-revocation-info  OBJECT IDENTIFIER ::= { id-swb 14}"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part101 : String := "  swb-pkc-cert WANT-BACK ::=
      { Certificate IDENTIFIED BY id-swb-pkc-cert }
  id-swb-pkc-cert OBJECT IDENTIFIER ::= { id-swb 10}"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part102 : String := "  swb-ac-cert WANT-BACK ::=
      { AttributeCertificate IDENTIFIED BY id-swb-ac-cert }
  id-swb-ac-cert OBJECT IDENTIFIER ::= { id-swb 11}"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part103 : String := "  -- SCVP Validation Policy and Algorithm Identifiers"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part104 : String := "  id-svp OBJECT IDENTIFIER ::=
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) 19 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part105 : String := "  svp-defaultValPolicy POLICY ::=
      { IDENTIFIED BY id-svp-defaultValPolicy }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part106 : String := "  id-svp-defaultValPolicy OBJECT IDENTIFIER ::= { id-svp 1 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part107 : String := "  -- SCVP Basic Validation Algorithm Identifier"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part108 : String := "  svp-basicValAlg POLICY ::= {IDENTIFIED BY id-svp-basicValAlg }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part109 : String := "  id-svp-basicValAlg OBJECT IDENTIFIER ::= { id-svp 3 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part110 : String := "  -- SCVP Basic Validation Algorithm Errors"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part111 : String := "  id-bvae OBJECT IDENTIFIER ::= id-svp-basicValAlg"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part112 : String := "  BasicValidationErrorSet OBJECT IDENTIFIER ::= {
      id-bvae-expired | id-bvae-not-yet-valid |
      id-bvae-wrongTrustAnchor | id-bvae-noValidCertPath |
      id-bvae-revoked | id-bvae-invalidKeyPurpose |
      id-bvae-invalidKeyUsage | id-bvae-invalidCertPolicy"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part113 : String := "  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part114 : String := "  id-bvae-expired              OBJECT IDENTIFIER ::= { id-bvae 1 }
  id-bvae-not-yet-valid        OBJECT IDENTIFIER ::= { id-bvae 2 }
  id-bvae-wrongTrustAnchor     OBJECT IDENTIFIER ::= { id-bvae 3 }
  id-bvae-noValidCertPath      OBJECT IDENTIFIER ::= { id-bvae 4 }
  id-bvae-revoked              OBJECT IDENTIFIER ::= { id-bvae 5 }
  id-bvae-invalidKeyPurpose    OBJECT IDENTIFIER ::= { id-bvae 9 }
  id-bvae-invalidKeyUsage      OBJECT IDENTIFIER ::= { id-bvae 10 }
  id-bvae-invalidCertPolicy    OBJECT IDENTIFIER ::= { id-bvae 11 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part115 : String := "  -- SCVP Name Validation Algorithm Identifier"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part116 : String := "  svp-nameValAlg POLICY ::=
      {TYPE NameValidationAlgParams IDENTIFIED BY id-svp-nameValAlg }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part117 : String := "  id-svp-nameValAlg OBJECT IDENTIFIER ::= { id-svp 2 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part118 : String := "  -- SCVP Name Validation Algorithm DN comparison algorithm"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part119 : String := "  NameCompAlgSet OBJECT IDENTIFIER ::= {
      id-nva-dnCompAlg
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part120 : String := "  id-nva-dnCompAlg   OBJECT IDENTIFIER ::= { id-svp 4 }
  -- SCVP Name Validation Algorithm Errors"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part121 : String := "  id-nvae OBJECT IDENTIFIER ::= id-svp-nameValAlg"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part122 : String := "  NameValidationErrorSet OBJECT IDENTIFIER ::= {
      id-nvae-name-mismatch | id-nvae-no-name | id-nvae-unknown-alg |
      id-nvae-bad-name | id-nvae-bad-name-type | id-nvae-mixed-names
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part123 : String := "  id-nvae-name-mismatch   OBJECT IDENTIFIER ::= { id-nvae 1 }
  id-nvae-no-name         OBJECT IDENTIFIER ::= { id-nvae 2 }
  id-nvae-unknown-alg     OBJECT IDENTIFIER ::= { id-nvae 3 }
  id-nvae-bad-name        OBJECT IDENTIFIER ::= { id-nvae 4 }
  id-nvae-bad-name-type   OBJECT IDENTIFIER ::= { id-nvae 5 }
  id-nvae-mixed-names     OBJECT IDENTIFIER ::= { id-nvae 6 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part124 : String := "  -- SCVP Extended Key Usage Key Purpose Identifiers"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part125 : String := "  id-kp OBJECT IDENTIFIER ::=
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) 3 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part126 : String := "  SvcpExtKeyUsageSet OBJECT IDENTIFIER ::= {"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part127 : String := "      id-kp-scvpServer | id-kp-scvpClient
  }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part128 : String := "  id-kp-scvpServer   OBJECT IDENTIFIER ::= { id-kp 15 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part129 : String := "  id-kp-scvpClient   OBJECT IDENTIFIER ::= { id-kp 16 }"

/-- (RFC 5912, 11, erratum 3130) -/
def SCVP_2009.part130 : String := "  END"

/-- All of it. -/
def SCVP_2009 : String := "\n\n".intercalate ([SCVP_2009.part1, SCVP_2009.part2, SCVP_2009.part3, SCVP_2009.part4, SCVP_2009.part5, SCVP_2009.part6, SCVP_2009.part7, SCVP_2009.part8, SCVP_2009.part9, SCVP_2009.part10, SCVP_2009.part11, SCVP_2009.part12, SCVP_2009.part13, SCVP_2009.part14, SCVP_2009.part15, SCVP_2009.part16, SCVP_2009.part17, SCVP_2009.part18, SCVP_2009.part19, SCVP_2009.part20, SCVP_2009.part21, SCVP_2009.part22, SCVP_2009.part23, SCVP_2009.part24, SCVP_2009.part25, SCVP_2009.part26, SCVP_2009.part27, SCVP_2009.part28, SCVP_2009.part29, SCVP_2009.part30, SCVP_2009.part31, SCVP_2009.part32, SCVP_2009.part33, SCVP_2009.part34, SCVP_2009.part35, SCVP_2009.part36, SCVP_2009.part37, SCVP_2009.part38, SCVP_2009.part39, SCVP_2009.part40, SCVP_2009.part41, SCVP_2009.part42, SCVP_2009.part43, SCVP_2009.part44, SCVP_2009.part45, SCVP_2009.part46, SCVP_2009.part47, SCVP_2009.part48, SCVP_2009.part49, SCVP_2009.part50] ++
  [SCVP_2009.part51, SCVP_2009.part52, SCVP_2009.part53, SCVP_2009.part54, SCVP_2009.part55, SCVP_2009.part56, SCVP_2009.part57, SCVP_2009.part58, SCVP_2009.part59, SCVP_2009.part60, SCVP_2009.part61, SCVP_2009.part62, SCVP_2009.part63, SCVP_2009.part64, SCVP_2009.part65, SCVP_2009.part66, SCVP_2009.part67, SCVP_2009.part68, SCVP_2009.part69, SCVP_2009.part70, SCVP_2009.part71, SCVP_2009.part72, SCVP_2009.part73, SCVP_2009.part74, SCVP_2009.part75, SCVP_2009.part76, SCVP_2009.part77, SCVP_2009.part78, SCVP_2009.part79, SCVP_2009.part80, SCVP_2009.part81, SCVP_2009.part82, SCVP_2009.part83, SCVP_2009.part84, SCVP_2009.part85, SCVP_2009.part86, SCVP_2009.part87, SCVP_2009.part88, SCVP_2009.part89, SCVP_2009.part90, SCVP_2009.part91, SCVP_2009.part92, SCVP_2009.part93, SCVP_2009.part94, SCVP_2009.part95, SCVP_2009.part96, SCVP_2009.part97, SCVP_2009.part98, SCVP_2009.part99, SCVP_2009.part100] ++
  [SCVP_2009.part101, SCVP_2009.part102, SCVP_2009.part103, SCVP_2009.part104, SCVP_2009.part105, SCVP_2009.part106, SCVP_2009.part107, SCVP_2009.part108, SCVP_2009.part109, SCVP_2009.part110, SCVP_2009.part111, SCVP_2009.part112, SCVP_2009.part113, SCVP_2009.part114, SCVP_2009.part115, SCVP_2009.part116, SCVP_2009.part117, SCVP_2009.part118, SCVP_2009.part119, SCVP_2009.part120, SCVP_2009.part121, SCVP_2009.part122, SCVP_2009.part123, SCVP_2009.part124, SCVP_2009.part125, SCVP_2009.part126, SCVP_2009.part127, SCVP_2009.part128, SCVP_2009.part129, SCVP_2009.part130])

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part1 : String := "  EnrollmentMessageSyntax-2009
      {iso(1) identified-organization(3) dod(6) internet(1)
      security(5) mechanisms(5) pkix(7) id-mod(0) id-mod-cmc2002-02(53)}
  DEFINITIONS IMPLICIT TAGS ::=
  BEGIN
  EXPORTS ALL;
  IMPORTS"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part2 : String := "  AttributeSet{}, Extension{}, EXTENSION, ATTRIBUTE
  FROM PKIX-CommonTypes-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkixCommon-02(57)}
  AlgorithmIdentifier{}, DIGEST-ALGORITHM, KEY-WRAP, KEY-DERIVATION,
      MAC-ALGORITHM, SIGNATURE-ALGORITHM, PUBLIC-KEY
  FROM AlgorithmInformation-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0)
      id-mod-algorithmInformation-02(58)}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part3 : String := "  CertificateSerialNumber, GeneralName, CRLReason, ReasonFlags,
      CertExtensions
  FROM PKIX1Implicit-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-implicit-02(59)}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part4 : String := "  Name, id-pkix, PublicKeyAlgorithms, SignatureAlgorithms
  FROM PKIX1Explicit-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-explicit-02(51)}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part5 : String := "  ContentInfo, IssuerAndSerialNumber, CONTENT-TYPE
  FROM CryptographicMessageSyntax-2009
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) modules(0) id-mod-cms-2004-02(41)}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part6 : String := "  CertReqMsg, PKIPublicationInfo, CertTemplate
  FROM PKIXCRMF-2009"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part7 : String := "      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-crmf2005-02(55)}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part8 : String := "  mda-sha1
  FROM PKIXAlgs-2009
       { iso(1) identified-organization(3) dod(6)
       internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
       id-mod-pkix1-algorithms2008-02(56)}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part9 : String := "  kda-PBKDF2, maca-hMAC-SHA1
  FROM CryptographicMessageSyntaxAlgorithms-2009
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) modules(0) id-mod-cmsalg-2001-02(37) }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part10 : String := "  mda-sha256
  FROM PKIX1-PSS-OAEP-Algorithms-2009
       { iso(1) identified-organization(3) dod(6)
         internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
         id-mod-pkix1-rsa-pkalgs-02(54) } ;"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part11 : String := "  --  CMS Content types defined in this document
  CMC-ContentTypes CONTENT-TYPE ::= { ct-PKIData | ct-PKIResponse, ... }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part12 : String := "  --  Signature Algorithms defined in this document"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part13 : String := "  SignatureAlgs SIGNATURE-ALGORITHM ::= { sa-noSignature }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part14 : String := "  --  CMS Unsigned Attributes"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part15 : String := "  CMC-UnsignedAtts ATTRIBUTE ::= { aa-cmc-unsignedData }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part16 : String := "  --
  --"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part17 : String := "  id-cmc OBJECT IDENTIFIER ::= {id-pkix 7}   -- CMC controls
  id-cct OBJECT IDENTIFIER ::= {id-pkix 12}  -- CMC content types"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part18 : String := "  -- This is the content type for a request message in the protocol"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part19 : String := "  ct-PKIData CONTENT-TYPE ::=
      { TYPE PKIData IDENTIFIED BY id-cct-PKIData }
  id-cct-PKIData OBJECT IDENTIFIER ::= { id-cct 2 }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part20 : String := "  PKIData ::= SEQUENCE {
      controlSequence    SEQUENCE SIZE(0..MAX) OF TaggedAttribute,
      reqSequence        SEQUENCE SIZE(0..MAX) OF TaggedRequest,
      cmsSequence        SEQUENCE SIZE(0..MAX) OF TaggedContentInfo,
      otherMsgSequence   SEQUENCE SIZE(0..MAX) OF OtherMsg"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part21 : String := "  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part22 : String := "  BodyPartID ::= INTEGER(0..4294967295)"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part23 : String := "  TaggedAttribute ::= SEQUENCE {
      bodyPartID         BodyPartID,
      attrType           CMC-CONTROL.&id({Cmc-Control-Set}),
      attrValues         SET OF CMC-CONTROL.
                             &Type({Cmc-Control-Set}{@attrType})
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part24 : String := "  Cmc-Control-Set CMC-CONTROL ::= {
      cmc-identityProof | cmc-dataReturn | cmc-regInfo |
      cmc-responseInfo | cmc-queryPending | cmc-popLinkRandom |
      cmc-popLinkWitness | cmc-identification | cmc-transactionId |
      cmc-senderNonce | cmc-recipientNonce | cmc-statusInfo |
      cmc-addExtensions | cmc-encryptedPOP | cmc-decryptedPOP |
      cmc-lraPOPWitness | cmc-getCert | cmc-getCRL |
      cmc-revokeRequest | cmc-confirmCertAcceptance |
      cmc-statusInfoV2 | cmc-trustedAnchors | cmc-authData |
      cmc-batchRequests | cmc-batchResponses | cmc-publishCert |
      cmc-modCertTemplate | cmc-controlProcessed |
      cmc-identityProofV2 | cmc-popLinkWitnessV2, ... }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part25 : String := "  OTHER-REQUEST ::= TYPE-IDENTIFIER"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part26 : String := "  --  We do not define any other requests in this document;
  --     examples might be attribute certification requests"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part27 : String := "  OtherRequests OTHER-REQUEST ::= {...}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part28 : String := "  TaggedRequest ::= CHOICE {
      tcr               [0] TaggedCertificationRequest,
      crm               [1] CertReqMsg,
      orm               [2] SEQUENCE {
          bodyPartID            BodyPartID,
          requestMessageType    OTHER-REQUEST.&id({OtherRequests}),
          requestMessageValue   OTHER-REQUEST.&Type({OtherRequests}
                                    {@.requestMessageType})
      }
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part29 : String := "  TaggedCertificationRequest ::= SEQUENCE {
      bodyPartID            BodyPartID,
      certificationRequest  CertificationRequest
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part30 : String := "  AttributeList ATTRIBUTE ::= {at-extension-req, ...}
  CertificationRequest ::= SEQUENCE {
     certificationRequestInfo  SEQUENCE {
         version                   INTEGER,
         subject                   Name,
         subjectPublicKeyInfo      SEQUENCE {
             algorithm                 AlgorithmIdentifier{PUBLIC-KEY,
                                           {PublicKeyAlgorithms}},
             subjectPublicKey          BIT STRING
         },
         attributes                [0] IMPLICIT SET OF
                                       AttributeSet{{AttributeList}}
      },
      signatureAlgorithm        AlgorithmIdentifier
                                    {SIGNATURE-ALGORITHM,
                                        {SignatureAlgorithms}},
      signature                 BIT STRING
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part31 : String := "  TaggedContentInfo ::= SEQUENCE {
      bodyPartID              BodyPartID,
      contentInfo             ContentInfo
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part32 : String := "  OTHER-MSG ::= TYPE-IDENTIFIER"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part33 : String := "  --  No other messages currently defined"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part34 : String := "  OtherMsgSet OTHER-MSG ::= {...}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part35 : String := "  OtherMsg ::= SEQUENCE {
      bodyPartID        BodyPartID,
      otherMsgType      OTHER-MSG.&id({OtherMsgSet}),
      otherMsgValue     OTHER-MSG.&Type({OtherMsgSet}{@otherMsgType}) }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part36 : String := "  --  This defines the response message in the protocol"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part37 : String := "  ct-PKIResponse CONTENT-TYPE ::=
      { TYPE PKIResponse IDENTIFIED BY id-cct-PKIResponse }
  id-cct-PKIResponse OBJECT IDENTIFIER ::= { id-cct 3 }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part38 : String := "  ResponseBody ::= PKIResponse"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part39 : String := "  PKIResponse ::= SEQUENCE {
      controlSequence   SEQUENCE SIZE(0..MAX) OF TaggedAttribute,
      cmsSequence       SEQUENCE SIZE(0..MAX) OF TaggedContentInfo,
      otherMsgSequence  SEQUENCE SIZE(0..MAX) OF OtherMsg
  }
  CMC-CONTROL ::= TYPE-IDENTIFIER"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part40 : String := "  -- The following controls have the type OCTET STRING"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part41 : String := "  cmc-identityProof CMC-CONTROL ::=
      { OCTET STRING IDENTIFIED BY id-cmc-identityProof }
  id-cmc-identityProof OBJECT IDENTIFIER ::= {id-cmc 3}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part42 : String := "  cmc-dataReturn CMC-CONTROL ::=
      { OCTET STRING IDENTIFIED BY id-cmc-dataReturn }
  id-cmc-dataReturn OBJECT IDENTIFIER ::= {id-cmc 4}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part43 : String := "  cmc-regInfo CMC-CONTROL ::=
      { OCTET STRING IDENTIFIED BY id-cmc-regInfo }
  id-cmc-regInfo OBJECT IDENTIFIER ::= {id-cmc 18}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part44 : String := "  cmc-responseInfo CMC-CONTROL ::=
      { OCTET STRING IDENTIFIED BY id-cmc-responseInfo }
  id-cmc-responseInfo OBJECT IDENTIFIER ::= {id-cmc 19}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part45 : String := "  cmc-queryPending CMC-CONTROL ::=
      { OCTET STRING IDENTIFIED BY id-cmc-queryPending }
  id-cmc-queryPending OBJECT IDENTIFIER ::= {id-cmc 21}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part46 : String := "  cmc-popLinkRandom CMC-CONTROL ::=
      { OCTET STRING IDENTIFIED BY id-cmc-popLinkRandom }
  id-cmc-popLinkRandom OBJECT IDENTIFIER ::= {id-cmc 22}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part47 : String := "  cmc-popLinkWitness CMC-CONTROL ::=
      { OCTET STRING IDENTIFIED BY id-cmc-popLinkWitness }
  id-cmc-popLinkWitness OBJECT IDENTIFIER ::= {id-cmc 23}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part48 : String := "  -- The following controls have the type UTF8String"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part49 : String := "  cmc-identification CMC-CONTROL ::=
      { UTF8String IDENTIFIED BY id-cmc-identification }
  id-cmc-identification OBJECT IDENTIFIER ::= {id-cmc 2}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part50 : String := "  -- The following controls have the type INTEGER"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part51 : String := "  cmc-transactionId CMC-CONTROL ::=
      { INTEGER IDENTIFIED BY id-cmc-transactionId }
  id-cmc-transactionId OBJECT IDENTIFIER ::= {id-cmc 5}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part52 : String := "  -- The following controls have the type OCTET STRING"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part53 : String := "  cmc-senderNonce CMC-CONTROL ::=
      { OCTET STRING IDENTIFIED BY id-cmc-senderNonce }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part54 : String := "  id-cmc-senderNonce OBJECT IDENTIFIER ::= {id-cmc 6}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part55 : String := "  cmc-recipientNonce CMC-CONTROL ::=
      { OCTET STRING IDENTIFIED BY id-cmc-recipientNonce }
  id-cmc-recipientNonce OBJECT IDENTIFIER ::= {id-cmc 7}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part56 : String := "  -- Used to return status in a response"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part57 : String := "  cmc-statusInfo CMC-CONTROL ::=
      { CMCStatusInfo IDENTIFIED BY id-cmc-statusInfo }
  id-cmc-statusInfo OBJECT IDENTIFIER ::= {id-cmc 1}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part58 : String := "  CMCStatusInfo ::= SEQUENCE {
      cMCStatus       CMCStatus,
      bodyList        SEQUENCE SIZE (1..MAX) OF BodyPartID,
      statusString    UTF8String OPTIONAL,
      otherInfo       CHOICE {
         failInfo         CMCFailInfo,
         pendInfo         PendInfo
      } OPTIONAL
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part59 : String := "  PendInfo ::= SEQUENCE {
      pendToken        OCTET STRING,
      pendTime         GeneralizedTime
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part60 : String := "  CMCStatus ::= INTEGER {
      success         (0),
      failed          (2),
      pending         (3),
      noSupport       (4),
      confirmRequired (5),
      popRequired     (6),
      partial         (7)
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part61 : String := "  -- Note:
  -- The spelling of unsupportedExt is corrected in this version.
  -- In RFC 2797, it was unsuportedExt."

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part62 : String := "  CMCFailInfo ::= INTEGER {
      badAlg          (0),
      badMessageCheck (1),
      badRequest      (2),
      badTime         (3),
      badCertId       (4),
      unsuportedExt   (5),
      mustArchiveKeys (6),
      badIdentity     (7),
      popRequired     (8),
      popFailed       (9),
      noKeyReuse      (10),
      internalCAError (11),
      tryLater        (12),
      authDataFail    (13)
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part63 : String := "  -- Used for RAs to add extensions to certification requests"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part64 : String := "  cmc-addExtensions CMC-CONTROL ::=
      { AddExtensions IDENTIFIED BY id-cmc-addExtensions }
  id-cmc-addExtensions OBJECT IDENTIFIER ::= {id-cmc 8}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part65 : String := "  AddExtensions ::= SEQUENCE {
      pkiDataReference    BodyPartID,
      certReferences      SEQUENCE OF BodyPartID,
      extensions          SEQUENCE OF Extension{{CertExtensions}}
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part66 : String := "  cmc-encryptedPOP CMC-CONTROL ::=
      { EncryptedPOP IDENTIFIED BY id-cmc-encryptedPOP }
  cmc-decryptedPOP CMC-CONTROL ::=
      { DecryptedPOP IDENTIFIED BY id-cmc-decryptedPOP }
  id-cmc-encryptedPOP OBJECT IDENTIFIER ::= {id-cmc 9}
  id-cmc-decryptedPOP OBJECT IDENTIFIER ::= {id-cmc 10}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part67 : String := "  EncryptedPOP ::= SEQUENCE {
      request       TaggedRequest,
      cms             ContentInfo,
      thePOPAlgID     AlgorithmIdentifier{MAC-ALGORITHM, {POPAlgs}},
      witnessAlgID    AlgorithmIdentifier{DIGEST-ALGORITHM,
                          {WitnessAlgs}},
      witness         OCTET STRING
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part68 : String := "  POPAlgs MAC-ALGORITHM ::= {maca-hMAC-SHA1, ...}
  WitnessAlgs DIGEST-ALGORITHM ::= {mda-sha1, ...}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part69 : String := "  DecryptedPOP ::= SEQUENCE {
      bodyPartID      BodyPartID,
      thePOPAlgID     AlgorithmIdentifier{MAC-ALGORITHM, {POPAlgs}},
      thePOP          OCTET STRING
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part70 : String := "  cmc-lraPOPWitness CMC-CONTROL ::="

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part71 : String := "      { LraPopWitness IDENTIFIED BY id-cmc-lraPOPWitness }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part72 : String := "  id-cmc-lraPOPWitness OBJECT IDENTIFIER ::= {id-cmc 11}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part73 : String := "  LraPopWitness ::= SEQUENCE {
      pkiDataBodyid   BodyPartID,
      bodyIds         SEQUENCE OF BodyPartID
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part74 : String := "  --"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part75 : String := "  cmc-getCert CMC-CONTROL ::=
      { GetCert IDENTIFIED BY id-cmc-getCert }
  id-cmc-getCert OBJECT IDENTIFIER ::= {id-cmc 15}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part76 : String := "  GetCert ::= SEQUENCE {
      issuerName      GeneralName,
      serialNumber    INTEGER }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part77 : String := "  cmc-getCRL CMC-CONTROL ::=
      { GetCRL IDENTIFIED BY id-cmc-getCRL }
  id-cmc-getCRL OBJECT IDENTIFIER ::= {id-cmc 16}
  GetCRL ::= SEQUENCE {
      issuerName    Name,
      cRLName       GeneralName OPTIONAL,
      time          GeneralizedTime OPTIONAL,
      reasons       ReasonFlags OPTIONAL }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part78 : String := "  cmc-revokeRequest CMC-CONTROL ::=
      { RevokeRequest IDENTIFIED BY id-cmc-revokeRequest}
  id-cmc-revokeRequest OBJECT IDENTIFIER ::= {id-cmc 17}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part79 : String := "  RevokeRequest ::= SEQUENCE {
      issuerName            Name,
      serialNumber          INTEGER,
      reason                CRLReason,
      invalidityDate         GeneralizedTime OPTIONAL,
      passphrase            OCTET STRING OPTIONAL,
      comment               UTF8String OPTIONAL }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part80 : String := "  cmc-confirmCertAcceptance CMC-CONTROL ::=
      { CMCCertId IDENTIFIED BY id-cmc-confirmCertAcceptance }
  id-cmc-confirmCertAcceptance OBJECT IDENTIFIER ::= {id-cmc 24}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part81 : String := "  CMCCertId ::= IssuerAndSerialNumber"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part82 : String := "  -- The following is used to request v3 extensions be added
  --     to a certificate
  at-extension-req ATTRIBUTE ::=
      { TYPE ExtensionReq IDENTIFIED BY id-ExtensionReq }
  id-ExtensionReq OBJECT IDENTIFIER ::= {iso(1) member-body(2) us(840)
      rsadsi(113549) pkcs(1) pkcs-9(9) 14}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part83 : String := "  ExtensionReq ::= SEQUENCE SIZE (1..MAX) OF
      Extension{{CertExtensions}}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part84 : String := "  -- The following allows Diffie-Hellman Certification Request
  --     Messages to be well-formed"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part85 : String := "  sa-noSignature SIGNATURE-ALGORITHM ::= {
      IDENTIFIER id-alg-noSignature
      VALUE NoSignatureValue
      PARAMS TYPE NULL ARE required
      HASHES { mda-sha1 }
  }
  id-alg-noSignature OBJECT IDENTIFIER ::= {id-pkix id-alg(6) 2}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part86 : String := "  NoSignatureValue ::= OCTET STRING
  --  Unauthenticated attribute to carry removable data."

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part87 : String := "  id-aa OBJECT IDENTIFIER ::= { iso(1) member-body(2) us(840)
      rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) id-aa(2)}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part88 : String := "  aa-cmc-unsignedData ATTRIBUTE ::=
      { TYPE CMCUnsignedData IDENTIFIED BY id-aa-cmc-unsignedData }
  id-aa-cmc-unsignedData OBJECT IDENTIFIER ::= {id-aa 34}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part89 : String := "  CMCUnsignedData ::= SEQUENCE {
      bodyPartPath        BodyPartPath,
      identifier          TYPE-IDENTIFIER.&id,
      content             TYPE-IDENTIFIER.&Type
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part90 : String := "  --  Replaces CMC Status Info
  --"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part91 : String := "  cmc-statusInfoV2 CMC-CONTROL ::=
      { CMCStatusInfoV2 IDENTIFIED BY id-cmc-statusInfoV2 }
  id-cmc-statusInfoV2 OBJECT IDENTIFIER ::= {id-cmc 25}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part92 : String := "  EXTENDED-FAILURE-INFO ::= TYPE-IDENTIFIER"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part93 : String := "  ExtendedFailures EXTENDED-FAILURE-INFO ::= {...}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part94 : String := "  CMCStatusInfoV2 ::= SEQUENCE {
     cMCStatus             CMCStatus,
     bodyList              SEQUENCE SIZE (1..MAX) OF
                                    BodyPartReference,
     statusString          UTF8String OPTIONAL,
     otherInfo             CHOICE {
         failInfo               CMCFailInfo,
         pendInfo               PendInfo,
         extendedFailInfo       [1] SEQUENCE {
            failInfoOID            TYPE-IDENTIFIER.&id
                                       ({ExtendedFailures}),
            failInfoValue          TYPE-IDENTIFIER.&Type
                                       ({ExtendedFailures}
                                           {@.failInfoOID})
         }
      } OPTIONAL
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part95 : String := "  BodyPartReference ::= CHOICE {
     bodyPartID           BodyPartID,
     bodyPartPath         BodyPartPath
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part96 : String := "  BodyPartPath ::= SEQUENCE SIZE (1..MAX) OF BodyPartID"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part97 : String := "  --  Allow for distribution of trust anchors
  --"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part98 : String := "  cmc-trustedAnchors CMC-CONTROL ::=
      { PublishTrustAnchors IDENTIFIED BY id-cmc-trustedAnchors }
  id-cmc-trustedAnchors OBJECT IDENTIFIER ::= {id-cmc 26}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part99 : String := "  PublishTrustAnchors ::= SEQUENCE {
      seqNumber      INTEGER,
      hashAlgorithm  AlgorithmIdentifier{DIGEST-ALGORITHM,
                         {HashAlgorithms}},
      anchorHashes   SEQUENCE OF OCTET STRING
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part100 : String := "  HashAlgorithms DIGEST-ALGORITHM ::= {
     mda-sha1 | mda-sha256, ...
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part101 : String := "  cmc-authData CMC-CONTROL ::=
      { AuthPublish IDENTIFIED BY id-cmc-authData }
  id-cmc-authData OBJECT IDENTIFIER ::= {id-cmc 27}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part102 : String := "  AuthPublish ::= BodyPartID"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part103 : String := "  --   These two items use BodyPartList
  cmc-batchRequests CMC-CONTROL ::=
      { BodyPartList IDENTIFIED BY id-cmc-batchRequests }
  id-cmc-batchRequests OBJECT IDENTIFIER ::= {id-cmc 28}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part104 : String := "  cmc-batchResponses CMC-CONTROL ::=
      { BodyPartList IDENTIFIED BY id-cmc-batchResponses }
  id-cmc-batchResponses OBJECT IDENTIFIER ::= {id-cmc 29}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part105 : String := "  BodyPartList ::= SEQUENCE SIZE (1..MAX) OF BodyPartID"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part106 : String := "  cmc-publishCert CMC-CONTROL ::=
      { CMCPublicationInfo IDENTIFIED BY id-cmc-publishCert }
  id-cmc-publishCert OBJECT IDENTIFIER ::= {id-cmc 30}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part107 : String := "  CMCPublicationInfo ::= SEQUENCE {
      hashAlg        AlgorithmIdentifier{DIGEST-ALGORITHM,
                           {HashAlgorithms}},
      certHashes     SEQUENCE OF OCTET STRING,
      pubInfo        PKIPublicationInfo
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part108 : String := "  cmc-modCertTemplate CMC-CONTROL ::=
      { ModCertTemplate IDENTIFIED BY id-cmc-modCertTemplate }
  id-cmc-modCertTemplate OBJECT IDENTIFIER ::= {id-cmc 31}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part109 : String := "  ModCertTemplate ::= SEQUENCE {
      pkiDataReference             BodyPartPath,
      certReferences               BodyPartList,
      replace                      BOOLEAN DEFAULT TRUE,
      certTemplate                 CertTemplate
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part110 : String := "  -- Inform follow-on servers that one or more controls have
  --     already been processed"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part111 : String := "  cmc-controlProcessed CMC-CONTROL ::=
      { ControlsProcessed IDENTIFIED BY id-cmc-controlProcessed }
  id-cmc-controlProcessed OBJECT IDENTIFIER ::= {id-cmc 32}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part112 : String := "  ControlsProcessed ::= SEQUENCE {
      bodyList              SEQUENCE SIZE(1..MAX) OF BodyPartReference
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part113 : String := "  --  Identity Proof control w/ algorithm agility"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part114 : String := "  cmc-identityProofV2 CMC-CONTROL ::=
      { IdentityProofV2 IDENTIFIED BY id-cmc-identityProofV2 }
  id-cmc-identityProofV2 OBJECT IDENTIFIER ::= { id-cmc 33 }
  IdentityProofV2 ::= SEQUENCE {
      proofAlgID       AlgorithmIdentifier{DIGEST-ALGORITHM,
                           {WitnessAlgs}},
      macAlgId         AlgorithmIdentifier{MAC-ALGORITHM, {POPAlgs}},
      witness          OCTET STRING
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part115 : String := "  cmc-popLinkWitnessV2 CMC-CONTROL ::=
      { PopLinkWitnessV2 IDENTIFIED BY id-cmc-popLinkWitnessV2 }
  id-cmc-popLinkWitnessV2 OBJECT IDENTIFIER ::= { id-cmc 34 }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part116 : String := "  PopLinkWitnessV2 ::= SEQUENCE {
      keyGenAlgorithm   AlgorithmIdentifier{KEY-DERIVATION,
                            {KeyDevAlgs}},
      macAlgorithm      AlgorithmIdentifier{MAC-ALGORITHM, {POPAlgs}},
      witness           OCTET STRING
  }"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part117 : String := "  KeyDevAlgs KEY-DERIVATION ::= {kda-PBKDF2, ...}"

/-- (RFC 5912, 12, erratum 3130) -/
def EnrollmentMessageSyntax_2009.part118 : String := "  END"

/-- All of it. -/
def EnrollmentMessageSyntax_2009 : String := "\n\n".intercalate ([EnrollmentMessageSyntax_2009.part1, EnrollmentMessageSyntax_2009.part2, EnrollmentMessageSyntax_2009.part3, EnrollmentMessageSyntax_2009.part4, EnrollmentMessageSyntax_2009.part5, EnrollmentMessageSyntax_2009.part6, EnrollmentMessageSyntax_2009.part7, EnrollmentMessageSyntax_2009.part8, EnrollmentMessageSyntax_2009.part9, EnrollmentMessageSyntax_2009.part10, EnrollmentMessageSyntax_2009.part11, EnrollmentMessageSyntax_2009.part12, EnrollmentMessageSyntax_2009.part13, EnrollmentMessageSyntax_2009.part14, EnrollmentMessageSyntax_2009.part15, EnrollmentMessageSyntax_2009.part16, EnrollmentMessageSyntax_2009.part17, EnrollmentMessageSyntax_2009.part18, EnrollmentMessageSyntax_2009.part19, EnrollmentMessageSyntax_2009.part20, EnrollmentMessageSyntax_2009.part21, EnrollmentMessageSyntax_2009.part22, EnrollmentMessageSyntax_2009.part23, EnrollmentMessageSyntax_2009.part24, EnrollmentMessageSyntax_2009.part25, EnrollmentMessageSyntax_2009.part26, EnrollmentMessageSyntax_2009.part27, EnrollmentMessageSyntax_2009.part28, EnrollmentMessageSyntax_2009.part29, EnrollmentMessageSyntax_2009.part30, EnrollmentMessageSyntax_2009.part31, EnrollmentMessageSyntax_2009.part32, EnrollmentMessageSyntax_2009.part33, EnrollmentMessageSyntax_2009.part34, EnrollmentMessageSyntax_2009.part35, EnrollmentMessageSyntax_2009.part36, EnrollmentMessageSyntax_2009.part37, EnrollmentMessageSyntax_2009.part38, EnrollmentMessageSyntax_2009.part39, EnrollmentMessageSyntax_2009.part40, EnrollmentMessageSyntax_2009.part41, EnrollmentMessageSyntax_2009.part42, EnrollmentMessageSyntax_2009.part43, EnrollmentMessageSyntax_2009.part44, EnrollmentMessageSyntax_2009.part45, EnrollmentMessageSyntax_2009.part46, EnrollmentMessageSyntax_2009.part47, EnrollmentMessageSyntax_2009.part48, EnrollmentMessageSyntax_2009.part49, EnrollmentMessageSyntax_2009.part50] ++
  [EnrollmentMessageSyntax_2009.part51, EnrollmentMessageSyntax_2009.part52, EnrollmentMessageSyntax_2009.part53, EnrollmentMessageSyntax_2009.part54, EnrollmentMessageSyntax_2009.part55, EnrollmentMessageSyntax_2009.part56, EnrollmentMessageSyntax_2009.part57, EnrollmentMessageSyntax_2009.part58, EnrollmentMessageSyntax_2009.part59, EnrollmentMessageSyntax_2009.part60, EnrollmentMessageSyntax_2009.part61, EnrollmentMessageSyntax_2009.part62, EnrollmentMessageSyntax_2009.part63, EnrollmentMessageSyntax_2009.part64, EnrollmentMessageSyntax_2009.part65, EnrollmentMessageSyntax_2009.part66, EnrollmentMessageSyntax_2009.part67, EnrollmentMessageSyntax_2009.part68, EnrollmentMessageSyntax_2009.part69, EnrollmentMessageSyntax_2009.part70, EnrollmentMessageSyntax_2009.part71, EnrollmentMessageSyntax_2009.part72, EnrollmentMessageSyntax_2009.part73, EnrollmentMessageSyntax_2009.part74, EnrollmentMessageSyntax_2009.part75, EnrollmentMessageSyntax_2009.part76, EnrollmentMessageSyntax_2009.part77, EnrollmentMessageSyntax_2009.part78, EnrollmentMessageSyntax_2009.part79, EnrollmentMessageSyntax_2009.part80, EnrollmentMessageSyntax_2009.part81, EnrollmentMessageSyntax_2009.part82, EnrollmentMessageSyntax_2009.part83, EnrollmentMessageSyntax_2009.part84, EnrollmentMessageSyntax_2009.part85, EnrollmentMessageSyntax_2009.part86, EnrollmentMessageSyntax_2009.part87, EnrollmentMessageSyntax_2009.part88, EnrollmentMessageSyntax_2009.part89, EnrollmentMessageSyntax_2009.part90, EnrollmentMessageSyntax_2009.part91, EnrollmentMessageSyntax_2009.part92, EnrollmentMessageSyntax_2009.part93, EnrollmentMessageSyntax_2009.part94, EnrollmentMessageSyntax_2009.part95, EnrollmentMessageSyntax_2009.part96, EnrollmentMessageSyntax_2009.part97, EnrollmentMessageSyntax_2009.part98, EnrollmentMessageSyntax_2009.part99, EnrollmentMessageSyntax_2009.part100] ++
  [EnrollmentMessageSyntax_2009.part101, EnrollmentMessageSyntax_2009.part102, EnrollmentMessageSyntax_2009.part103, EnrollmentMessageSyntax_2009.part104, EnrollmentMessageSyntax_2009.part105, EnrollmentMessageSyntax_2009.part106, EnrollmentMessageSyntax_2009.part107, EnrollmentMessageSyntax_2009.part108, EnrollmentMessageSyntax_2009.part109, EnrollmentMessageSyntax_2009.part110, EnrollmentMessageSyntax_2009.part111, EnrollmentMessageSyntax_2009.part112, EnrollmentMessageSyntax_2009.part113, EnrollmentMessageSyntax_2009.part114, EnrollmentMessageSyntax_2009.part115, EnrollmentMessageSyntax_2009.part116, EnrollmentMessageSyntax_2009.part117, EnrollmentMessageSyntax_2009.part118])

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part1 : String := "   PKIXAttributeCertificate-2009
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0) id-mod-attribute-cert-02(47)}
   DEFINITIONS IMPLICIT TAGS ::=
   BEGIN
   IMPORTS"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part2 : String := "   AttributeSet{}, Extensions{}, SecurityCategory{},
           EXTENSION, ATTRIBUTE, SECURITY-CATEGORY
   FROM PKIX-CommonTypes-2009
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0) id-mod-pkixCommon-02(57) }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part3 : String := "   AlgorithmIdentifier{}, SIGNATURE-ALGORITHM, DIGEST-ALGORITHM
   FROM AlgorithmInformation-2009
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0)
       id-mod-algorithmInformation-02(58)}"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part4 : String := "      -- IMPORTed module OIDs MAY change if [PKIXPROF] changes
      -- PKIX Certificate Extensions"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part5 : String := "   CertificateSerialNumber, UniqueIdentifier, id-pkix, id-pe, id-kp,
       id-ad, id-at, SIGNED{}, SignatureAlgorithms"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part6 : String := "   FROM PKIX1Explicit-2009
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-explicit-02(51)}"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part7 : String := "   GeneralName, GeneralNames, id-ce, ext-AuthorityKeyIdentifier,
       ext-AuthorityInfoAccess, ext-CRLDistributionPoints
   FROM PKIX1Implicit-2009
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-implicit-02(59)}"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part8 : String := "   ContentInfo
     FROM CryptographicMessageSyntax-2009
       { iso(1) member-body(2) us(840) rsadsi(113549)
       pkcs(1) pkcs-9(9) smime(16) modules(0) id-mod-cms-2004-02(41) };"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part9 : String := "   --  Define the set of extensions that can appear.
   --  Some of these are imported from PKIX Cert"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part10 : String := "   AttributeCertExtensions EXTENSION ::= {
       ext-auditIdentity | ext-targetInformation |
       ext-AuthorityKeyIdentifier | ext-AuthorityInfoAccess |
       ext-CRLDistributionPoints | ext-noRevAvail | ext-ac-proxying |
       ext-aaControls, ... }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part11 : String := "   ext-auditIdentity EXTENSION ::= { SYNTAX
       OCTET STRING IDENTIFIED BY id-pe-ac-auditIdentity}"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part12 : String := "   ext-targetInformation EXTENSION ::= { SYNTAX
       Targets IDENTIFIED BY id-ce-targetInformation }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part13 : String := "   ext-noRevAvail EXTENSION ::= { SYNTAX
       NULL IDENTIFIED BY id-ce-noRevAvail}"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part14 : String := "   ext-ac-proxying EXTENSION ::= { SYNTAX
       ProxyInfo IDENTIFIED BY id-pe-ac-proxying}"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part15 : String := "   ext-aaControls EXTENSION ::= { SYNTAX
       AAControls IDENTIFIED BY id-pe-aaControls}"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part16 : String := "   -- Define the set of attributes used here"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part17 : String := "   AttributesDefined ATTRIBUTE ::= {  at-authenticationInfo |
        at-accesIdentity | at-chargingIdentity | at-group |
        at-role | at-clearance | at-encAttrs, ...}"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part18 : String := "   at-authenticationInfo ATTRIBUTE ::= { TYPE SvceAuthInfo
       IDENTIFIED BY id-aca-authenticationInfo}"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part19 : String := "   at-accesIdentity ATTRIBUTE ::= { TYPE SvceAuthInfo"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part20 : String := "       IDENTIFIED BY id-aca-accessIdentity}"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part21 : String := "   at-chargingIdentity ATTRIBUTE ::= { TYPE IetfAttrSyntax
       IDENTIFIED BY id-aca-chargingIdentity}"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part22 : String := "   at-group ATTRIBUTE ::= { TYPE IetfAttrSyntax
       IDENTIFIED BY id-aca-group}"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part23 : String := "   at-role ATTRIBUTE ::= { TYPE RoleSyntax
       IDENTIFIED BY id-at-role}"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part24 : String := "   at-clearance ATTRIBUTE ::= { TYPE Clearance
       IDENTIFIED BY id-at-clearance}
   at-clearance-RFC3281 ATTRIBUTE ::= {TYPE Clearance-rfc3281
       IDENTIFIED BY id-at-clearance-rfc3281 }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part25 : String := "   at-encAttrs ATTRIBUTE ::= { TYPE ContentInfo
       IDENTIFIED BY id-aca-encAttrs}"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part26 : String := "   --
   --  OIDs used by Attribute Certificate Extensions
   --"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part27 : String := "   id-pe-ac-auditIdentity       OBJECT IDENTIFIER ::= { id-pe 4 }
   id-pe-aaControls             OBJECT IDENTIFIER ::= { id-pe 6 }
   id-pe-ac-proxying            OBJECT IDENTIFIER ::= { id-pe 10 }
   id-ce-targetInformation      OBJECT IDENTIFIER ::= { id-ce 55 }
   id-ce-noRevAvail             OBJECT IDENTIFIER ::= { id-ce 56 }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part28 : String := "   --
   --  OIDs used by Attribute Certificate Attributes
   --"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part29 : String := "   id-aca                       OBJECT IDENTIFIER ::= { id-pkix 10 }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part30 : String := "   id-aca-authenticationInfo    OBJECT IDENTIFIER ::= { id-aca 1 }
   id-aca-accessIdentity        OBJECT IDENTIFIER ::= { id-aca 2 }
   id-aca-chargingIdentity      OBJECT IDENTIFIER ::= { id-aca 3 }
   id-aca-group                 OBJECT IDENTIFIER ::= { id-aca 4 }
   -- { id-aca 5 } is reserved
   id-aca-encAttrs              OBJECT IDENTIFIER ::= { id-aca 6 }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part31 : String := "   id-at-role                   OBJECT IDENTIFIER ::= { id-at 72}
   id-at-clearance              OBJECT IDENTIFIER ::= {
        joint-iso-ccitt(2) ds(5) attributeType(4) clearance (55) }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part32 : String := "   -- Uncomment the following declaration and comment the above line if
   -- using the id-at-clearance attribute as defined in [RFC3281]"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part33 : String := "   -- id-at-clearance ::= id-at-clearance-3281"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part34 : String := "   id-at-clearance-rfc3281              OBJECT IDENTIFIER ::= {
       joint-iso-ccitt(2) ds(5) module(1) selected-attribute-types(5)
       clearance (55) }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part35 : String := "   --
   --  The syntax of an Attribute Certificate
   --"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part36 : String := "   AttributeCertificate ::= SIGNED{AttributeCertificateInfo}"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part37 : String := "   AttributeCertificateInfo ::= SEQUENCE {
       version        AttCertVersion,  -- version is v2
       holder         Holder,
       issuer         AttCertIssuer,
       signature      AlgorithmIdentifier{SIGNATURE-ALGORITHM,
                          {SignatureAlgorithms}},
       serialNumber   CertificateSerialNumber,
       attrCertValidityPeriod   AttCertValidityPeriod,
       attributes     SEQUENCE OF
                          AttributeSet{{AttributesDefined}},
       issuerUniqueID UniqueIdentifier OPTIONAL,
       extensions     Extensions{{AttributeCertExtensions}} OPTIONAL
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part38 : String := "   AttCertVersion ::= INTEGER { v2(1) }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part39 : String := "   Holder ::= SEQUENCE {
       baseCertificateID   [0] IssuerSerial OPTIONAL,"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part40 : String := "                 -- the issuer and serial number of
                 -- the holder's Public Key Certificate
       entityName          [1] GeneralNames OPTIONAL,"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part41 : String := "                 -- the name of the claimant or role
       objectDigestInfo    [2] ObjectDigestInfo OPTIONAL"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part42 : String := "                 -- used to directly authenticate the
                 -- holder, for example, an executable
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part43 : String := "   ObjectDigestInfo    ::= SEQUENCE {
       digestedObjectType  ENUMERATED {
            publicKey            (0),
            publicKeyCert        (1),
            otherObjectTypes     (2) },"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part44 : String := "               -- otherObjectTypes MUST NOT
               -- be used in this profile
       otherObjectTypeID   OBJECT IDENTIFIER  OPTIONAL,
       digestAlgorithm     AlgorithmIdentifier{DIGEST-ALGORITHM, {...}},
       objectDigest        BIT STRING
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part45 : String := "   AttCertIssuer ::= CHOICE {
       v1Form   GeneralNames,  -- MUST NOT be used in this
                               -- profile
       v2Form   [0] V2Form     -- v2 only
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part46 : String := "   V2Form ::= SEQUENCE {
       issuerName            GeneralNames  OPTIONAL,
       baseCertificateID     [0] IssuerSerial  OPTIONAL,
       objectDigestInfo      [1] ObjectDigestInfo  OPTIONAL
          -- issuerName MUST be present in this profile
          -- baseCertificateID and objectDigestInfo MUST
          -- NOT be present in this profile
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part47 : String := "   IssuerSerial  ::=  SEQUENCE {
       issuer         GeneralNames,
       serial         CertificateSerialNumber,
       issuerUID      UniqueIdentifier OPTIONAL
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part48 : String := "   AttCertValidityPeriod  ::= SEQUENCE {
       notBeforeTime  GeneralizedTime,
       notAfterTime   GeneralizedTime
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part49 : String := "   --
   -- Syntax used by Attribute Certificate Extensions
   --"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part50 : String := "   Targets ::= SEQUENCE OF Target"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part51 : String := "   Target  ::= CHOICE {
       targetName     [0] GeneralName,
       targetGroup    [1] GeneralName,
       targetCert     [2] TargetCert
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part52 : String := "   TargetCert  ::= SEQUENCE {
       targetCertificate  IssuerSerial,
       targetName         GeneralName OPTIONAL,
       certDigestInfo     ObjectDigestInfo OPTIONAL
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part53 : String := "   AAControls ::= SEQUENCE {"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part54 : String := "       pathLenConstraint INTEGER (0..MAX) OPTIONAL,
       permittedAttrs    [0] AttrSpec OPTIONAL,
       excludedAttrs     [1] AttrSpec OPTIONAL,
       permitUnSpecified BOOLEAN DEFAULT TRUE
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part55 : String := "   AttrSpec::= SEQUENCE OF OBJECT IDENTIFIER"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part56 : String := "   ProxyInfo ::= SEQUENCE OF Targets"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part57 : String := "   --
   --  Syntax used by Attribute Certificate Attributes
   --
   IetfAttrSyntax ::= SEQUENCE {
      policyAuthority[0] GeneralNames    OPTIONAL,
      values         SEQUENCE OF CHOICE {
                     octets    OCTET STRING,
                     oid       OBJECT IDENTIFIER,
                     string    UTF8String
     }
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part58 : String := "   SvceAuthInfo ::=    SEQUENCE {
       service       GeneralName,
       ident         GeneralName,
       authInfo      OCTET STRING OPTIONAL
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part59 : String := "   RoleSyntax ::= SEQUENCE {
       roleAuthority  [0] GeneralNames OPTIONAL,
       roleName       [1] GeneralName
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part60 : String := "   Clearance ::= SEQUENCE {
       policyId            OBJECT IDENTIFIER,
       classList           ClassList DEFAULT {unclassified},
       securityCategories  SET OF SecurityCategory
                                {{SupportedSecurityCategories}} OPTIONAL
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part61 : String := "   -- Uncomment the following lines to support deprecated clearance
   -- syntax and comment out previous Clearance."

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part62 : String := "   -- Clearance ::= Clearance-rfc3281"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part63 : String := "   Clearance-rfc3281  ::=  SEQUENCE {
       policyId       [0] OBJECT IDENTIFIER,
       classList      [1] ClassList DEFAULT {unclassified},
       securityCategories [2] SET OF SecurityCategory-rfc3281
                              {{SupportedSecurityCategories}} OPTIONAL
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part64 : String := "   ClassList  ::=  BIT STRING {
       unmarked       (0),
       unclassified   (1),
       restricted     (2),
       confidential   (3),
       secret         (4),
       topSecret      (5)
   }
   SupportedSecurityCategories SECURITY-CATEGORY ::= { ... }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part65 : String := "   SecurityCategory-rfc3281{SECURITY-CATEGORY:Supported} ::= SEQUENCE {
       type      [0]  IMPLICIT SECURITY-CATEGORY.
               &id({Supported}),
       value     [1]  EXPLICIT SECURITY-CATEGORY.
               &Type({Supported}{@type})
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part66 : String := "   ACClearAttrs ::= SEQUENCE {
       acIssuer          GeneralName,
       acSerial          INTEGER,
       attrs             SEQUENCE OF AttributeSet{{AttributesDefined}}
   }"

/-- (RFC 5912, 13) -/
def PKIXAttributeCertificate_2009.part67 : String := "   END"

/-- All of it. -/
def PKIXAttributeCertificate_2009 : String := "\n\n".intercalate ([PKIXAttributeCertificate_2009.part1, PKIXAttributeCertificate_2009.part2, PKIXAttributeCertificate_2009.part3, PKIXAttributeCertificate_2009.part4, PKIXAttributeCertificate_2009.part5, PKIXAttributeCertificate_2009.part6, PKIXAttributeCertificate_2009.part7, PKIXAttributeCertificate_2009.part8, PKIXAttributeCertificate_2009.part9, PKIXAttributeCertificate_2009.part10, PKIXAttributeCertificate_2009.part11, PKIXAttributeCertificate_2009.part12, PKIXAttributeCertificate_2009.part13, PKIXAttributeCertificate_2009.part14, PKIXAttributeCertificate_2009.part15, PKIXAttributeCertificate_2009.part16, PKIXAttributeCertificate_2009.part17, PKIXAttributeCertificate_2009.part18, PKIXAttributeCertificate_2009.part19, PKIXAttributeCertificate_2009.part20, PKIXAttributeCertificate_2009.part21, PKIXAttributeCertificate_2009.part22, PKIXAttributeCertificate_2009.part23, PKIXAttributeCertificate_2009.part24, PKIXAttributeCertificate_2009.part25, PKIXAttributeCertificate_2009.part26, PKIXAttributeCertificate_2009.part27, PKIXAttributeCertificate_2009.part28, PKIXAttributeCertificate_2009.part29, PKIXAttributeCertificate_2009.part30, PKIXAttributeCertificate_2009.part31, PKIXAttributeCertificate_2009.part32, PKIXAttributeCertificate_2009.part33, PKIXAttributeCertificate_2009.part34, PKIXAttributeCertificate_2009.part35, PKIXAttributeCertificate_2009.part36, PKIXAttributeCertificate_2009.part37, PKIXAttributeCertificate_2009.part38, PKIXAttributeCertificate_2009.part39, PKIXAttributeCertificate_2009.part40, PKIXAttributeCertificate_2009.part41, PKIXAttributeCertificate_2009.part42, PKIXAttributeCertificate_2009.part43, PKIXAttributeCertificate_2009.part44, PKIXAttributeCertificate_2009.part45, PKIXAttributeCertificate_2009.part46, PKIXAttributeCertificate_2009.part47, PKIXAttributeCertificate_2009.part48, PKIXAttributeCertificate_2009.part49, PKIXAttributeCertificate_2009.part50] ++
  [PKIXAttributeCertificate_2009.part51, PKIXAttributeCertificate_2009.part52, PKIXAttributeCertificate_2009.part53, PKIXAttributeCertificate_2009.part54, PKIXAttributeCertificate_2009.part55, PKIXAttributeCertificate_2009.part56, PKIXAttributeCertificate_2009.part57, PKIXAttributeCertificate_2009.part58, PKIXAttributeCertificate_2009.part59, PKIXAttributeCertificate_2009.part60, PKIXAttributeCertificate_2009.part61, PKIXAttributeCertificate_2009.part62, PKIXAttributeCertificate_2009.part63, PKIXAttributeCertificate_2009.part64, PKIXAttributeCertificate_2009.part65, PKIXAttributeCertificate_2009.part66, PKIXAttributeCertificate_2009.part67])

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part1 : String := "  PKIX1Explicit-2009
      {iso(1) identified-organization(3) dod(6) internet(1)
      security(5) mechanisms(5) pkix(7) id-mod(0)
      id-mod-pkix1-explicit-02(51)}
  DEFINITIONS EXPLICIT TAGS ::=
  BEGIN"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part2 : String := "  IMPORTS"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part3 : String := "  Extensions{}, EXTENSION, ATTRIBUTE, SingleAttribute{}
  FROM PKIX-CommonTypes-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkixCommon-02(57)}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part4 : String := "  AlgorithmIdentifier{}, PUBLIC-KEY, SIGNATURE-ALGORITHM
  FROM AlgorithmInformation-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0)
      id-mod-algorithmInformation-02(58)}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part5 : String := "  CertExtensions, CrlExtensions, CrlEntryExtensions
  FROM PKIX1Implicit-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-implicit-02(59)}
  SignatureAlgs, PublicKeys
  FROM PKIXAlgs-2009
      {iso(1) identified-organization(3) dod(6)
      internet(1) security(5) mechanisms(5) pkix(7) id-mod(0) 56}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part6 : String := "  SignatureAlgs, PublicKeys
  FROM PKIX1-PSS-OAEP-Algorithms-2009
      {iso(1) identified-organization(3) dod(6)
      internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
      id-mod-pkix1-rsa-pkalgs-02(54)}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part7 : String := "  ORAddress
  FROM PKIX-X400Address-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-x400address-02(60)};"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part8 : String := "  id-pkix  OBJECT IDENTIFIER  ::=
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7)}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part9 : String := "  -- PKIX arcs"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part10 : String := "  id-pe OBJECT IDENTIFIER  ::=  { id-pkix 1 }
      -- arc for private certificate extensions
  id-qt OBJECT IDENTIFIER ::= { id-pkix 2 }
      -- arc for policy qualifier types
  id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }
      -- arc for extended key purpose OIDs
  id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }
      -- arc for access descriptors"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part11 : String := "  -- policyQualifierIds for Internet policy qualifiers"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part12 : String := "  id-qt-cps      OBJECT IDENTIFIER ::=  { id-qt 1 }
      -- OID for CPS qualifier
  id-qt-unotice  OBJECT IDENTIFIER ::=  { id-qt 2 }
      -- OID for user notice qualifier"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part13 : String := "  -- access descriptor definitions"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part14 : String := "  id-ad-ocsp         OBJECT IDENTIFIER ::= { id-ad 1 }
  id-ad-caIssuers    OBJECT IDENTIFIER ::= { id-ad 2 }
  id-ad-timeStamping OBJECT IDENTIFIER ::= { id-ad 3 }
  id-ad-caRepository OBJECT IDENTIFIER ::= { id-ad 5 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part15 : String := "  -- attribute data types
  AttributeType           ::=  ATTRIBUTE.&id"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part16 : String := "  --  Replaced by SingleAttribute{}
  --"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part17 : String := "  -- AttributeTypeAndValue   ::=  SEQUENCE {
  --    type    ATTRIBUTE.&id({SupportedAttributes}),
  --    value   ATTRIBUTE.&Type({SupportedAttributes}{@type}) }
  --"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part18 : String := "  -- Suggested naming attributes: Definition of the following
  --   information object set may be augmented to meet local
  --   requirements.  Note that deleting members of the set may
  --   prevent interoperability with conforming implementations.
  -- All attributes are presented in pairs: the AttributeType
  --   followed by the type definition for the corresponding
  --   AttributeValue."

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part19 : String := "  -- Arc for standard naming attributes"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part20 : String := "  id-at OBJECT IDENTIFIER ::= { joint-iso-ccitt(2) ds(5) 4 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part21 : String := "  -- Naming attributes of type X520name"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part22 : String := "  id-at-name              AttributeType ::= { id-at 41 }
  at-name ATTRIBUTE ::= { TYPE X520name IDENTIFIED BY id-at-name }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part23 : String := "  id-at-surname           AttributeType ::= { id-at 4 }
  at-surname ATTRIBUTE ::= { TYPE X520name IDENTIFIED BY id-at-surname }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part24 : String := "  id-at-givenName         AttributeType ::= { id-at 42 }
  at-givenName ATTRIBUTE ::=
      { TYPE X520name IDENTIFIED BY id-at-givenName }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part25 : String := "  id-at-initials          AttributeType ::= { id-at 43 }
  at-initials ATTRIBUTE ::=
      { TYPE X520name IDENTIFIED BY id-at-initials }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part26 : String := "  id-at-generationQualifier AttributeType ::= { id-at 44 }
  at-generationQualifier ATTRIBUTE ::=
      { TYPE X520name IDENTIFIED BY id-at-generationQualifier }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part27 : String := "  -- Directory string type --"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part28 : String := "  DirectoryString{INTEGER:maxSize} ::= CHOICE {
      teletexString    TeletexString(SIZE (1..maxSize)),
      printableString  PrintableString(SIZE (1..maxSize)),
      bmpString        BMPString(SIZE (1..maxSize)),
      universalString  UniversalString(SIZE (1..maxSize)),
      uTF8String       UTF8String(SIZE (1..maxSize))
  }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part29 : String := "  X520name ::= DirectoryString {ub-name}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part30 : String := "  -- Naming attributes of type X520CommonName"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part31 : String := "  id-at-commonName        AttributeType ::= { id-at 3 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part32 : String := "  at-x520CommonName ATTRIBUTE ::=
      {TYPE X520CommonName IDENTIFIED BY id-at-commonName }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part33 : String := "  X520CommonName ::= DirectoryString {ub-common-name}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part34 : String := "  -- Naming attributes of type X520LocalityName"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part35 : String := "  id-at-localityName      AttributeType ::= { id-at 7 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part36 : String := "  at-x520LocalityName ATTRIBUTE ::=
      { TYPE X520LocalityName IDENTIFIED BY id-at-localityName }
  X520LocalityName ::= DirectoryString {ub-locality-name}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part37 : String := "  -- Naming attributes of type X520StateOrProvinceName"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part38 : String := "  id-at-stateOrProvinceName AttributeType ::= { id-at 8 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part39 : String := "  at-x520StateOrProvinceName ATTRIBUTE ::=
      { TYPE X520StateOrProvinceName
          IDENTIFIED BY id-at-stateOrProvinceName }
  X520StateOrProvinceName ::= DirectoryString {ub-state-name}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part40 : String := "  -- Naming attributes of type X520OrganizationName"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part41 : String := "  id-at-organizationName  AttributeType ::= { id-at 10 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part42 : String := "  at-x520OrganizationName ATTRIBUTE ::=
      { TYPE X520OrganizationName
          IDENTIFIED BY id-at-organizationName }
  X520OrganizationName ::= DirectoryString {ub-organization-name}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part43 : String := "  -- Naming attributes of type X520OrganizationalUnitName
  id-at-organizationalUnitName AttributeType ::= { id-at 11 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part44 : String := "  at-x520OrganizationalUnitName ATTRIBUTE ::=
      { TYPE X520OrganizationalUnitName
          IDENTIFIED BY id-at-organizationalUnitName }
  X520OrganizationalUnitName ::= DirectoryString
                                     {ub-organizational-unit-name}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part45 : String := "  -- Naming attributes of type X520Title"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part46 : String := "  id-at-title             AttributeType ::= { id-at 12 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part47 : String := "  at-x520Title ATTRIBUTE ::= { TYPE DirectoryString { ub-title }
      IDENTIFIED BY id-at-title }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part48 : String := "  -- Naming attributes of type X520dnQualifier"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part49 : String := "  id-at-dnQualifier       AttributeType ::= { id-at 46 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part50 : String := "  at-x520dnQualifier ATTRIBUTE ::= { TYPE PrintableString
      IDENTIFIED BY id-at-dnQualifier }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part51 : String := "  -- Naming attributes of type X520countryName (digraph from IS 3166)"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part52 : String := "  id-at-countryName       AttributeType ::= { id-at 6 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part53 : String := "  at-x520countryName ATTRIBUTE ::=  { TYPE PrintableString (SIZE (2))
      IDENTIFIED BY id-at-countryName }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part54 : String := "  -- Naming attributes of type X520SerialNumber"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part55 : String := "  id-at-serialNumber      AttributeType ::= { id-at 5 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part56 : String := "  at-x520SerialNumber ATTRIBUTE ::=  {TYPE PrintableString
      (SIZE (1..ub-serial-number)) IDENTIFIED BY id-at-serialNumber }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part57 : String := "  -- Naming attributes of type X520Pseudonym"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part58 : String := "  id-at-pseudonym         AttributeType ::= { id-at 65 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part59 : String := "  at-x520Pseudonym ATTRIBUTE ::= { TYPE DirectoryString {ub-pseudonym}
      IDENTIFIED BY id-at-pseudonym }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part60 : String := "  -- Naming attributes of type DomainComponent (from RFC 2247)"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part61 : String := "  id-domainComponent      AttributeType ::=
       { itu-t(0) data(9) pss(2342) ucl(19200300) pilot(100)
       pilotAttributeType(1) 25 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part62 : String := "  at-domainComponent ATTRIBUTE ::= {TYPE IA5String
      IDENTIFIED BY id-domainComponent }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part63 : String := "  -- Legacy attributes"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part64 : String := "  pkcs-9 OBJECT IDENTIFIER ::=
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) 9 }
  id-emailAddress          AttributeType ::= { pkcs-9 1 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part65 : String := "  at-emailAddress ATTRIBUTE ::= {TYPE IA5String
      (SIZE (1..ub-emailaddress-length)) IDENTIFIED BY
      id-emailAddress }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part66 : String := "  -- naming data types --"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part67 : String := "  Name ::= CHOICE { -- only one possibility for now --
      rdnSequence  RDNSequence }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part68 : String := "  RDNSequence ::= SEQUENCE OF RelativeDistinguishedName"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part69 : String := "  DistinguishedName ::=   RDNSequence"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part70 : String := "  RelativeDistinguishedName  ::=
      SET SIZE (1 .. MAX) OF SingleAttribute { {SupportedAttributes} }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part71 : String := "  --  These are the known name elements for a DN"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part72 : String := "  SupportedAttributes ATTRIBUTE ::= {
      at-name | at-surname | at-givenName | at-initials |
      at-generationQualifier | at-x520CommonName |
      at-x520LocalityName | at-x520StateOrProvinceName |
      at-x520OrganizationName | at-x520OrganizationalUnitName |
      at-x520Title | at-x520dnQualifier | at-x520countryName |
      at-x520SerialNumber | at-x520Pseudonym | at-domainComponent |
      at-emailAddress, ... }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part73 : String := "  --
  -- Certificate- and CRL-specific structures begin here
  --"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part74 : String := "  Certificate  ::=  SIGNED{TBSCertificate}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part75 : String := "  TBSCertificate  ::=  SEQUENCE  {
      version         [0]  Version DEFAULT v1,
      serialNumber         CertificateSerialNumber,
      signature            AlgorithmIdentifier{SIGNATURE-ALGORITHM,
                                {SignatureAlgorithms}},
      issuer               Name,
      validity             Validity,
      subject              Name,
      subjectPublicKeyInfo SubjectPublicKeyInfo,
      ... ,
      [[2:               -- If present, version MUST be v2
      issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
      subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL
      ]],
      [[3:               -- If present, version MUST be v3 --
      extensions      [3]  Extensions{{CertExtensions}} OPTIONAL
      ]], ... }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part76 : String := "  Version  ::=  INTEGER  {  v1(0), v2(1), v3(2)  }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part77 : String := "  CertificateSerialNumber  ::=  INTEGER"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part78 : String := "  Validity ::= SEQUENCE {
      notBefore      Time,
      notAfter       Time  }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part79 : String := "  Time ::= CHOICE {
      utcTime        UTCTime,
      generalTime    GeneralizedTime }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part80 : String := "  UniqueIdentifier  ::=  BIT STRING"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part81 : String := "  SubjectPublicKeyInfo  ::=  SEQUENCE  {
      algorithm            AlgorithmIdentifier{PUBLIC-KEY,
                               {PublicKeyAlgorithms}},
      subjectPublicKey     BIT STRING  }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part82 : String := "  -- CRL structures"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part83 : String := "  CertificateList  ::=  SIGNED{TBSCertList}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part84 : String := "  TBSCertList  ::=  SEQUENCE  {
      version              Version OPTIONAL,"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part85 : String := "                                 -- if present, MUST be v2
      signature            AlgorithmIdentifier{SIGNATURE-ALGORITHM,
                               {SignatureAlgorithms}},
      issuer               Name,
      thisUpdate           Time,
      nextUpdate           Time OPTIONAL,
      revokedCertificates  SEQUENCE SIZE (1..MAX) OF SEQUENCE {
          userCertificate  CertificateSerialNumber,
          revocationDate   Time,
          ... ,
          [[2:                  -- if present, version MUST be v2
          crlEntryExtensions  Extensions{{CrlEntryExtensions}}
                                  OPTIONAL
          ]], ...
      } OPTIONAL,
      ... ,
      [[2:                       -- if present, version MUST be v2
      crlExtensions       [0] Extensions{{CrlExtensions}}
                                  OPTIONAL
      ]], ... }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part86 : String := "  -- Version, Time, CertificateSerialNumber, and Extensions were
  -- defined earlier for use in the certificate structure"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part87 : String := "  --
  --  The two object sets below should be expanded to include
  --  those algorithms which are supported by the system.
  --
  --  For example:
  --  SignatureAlgorithms SIGNATURE-ALGORITHM ::= {
  --    PKIXAlgs-2008.SignatureAlgs, ...,
  --        - - RFC 3279 provides the base set
  --    PKIX1-PSS-OAEP-ALGORITHMS.SignatureAlgs |
  --        - - RFC 4055 provides extension algs
  --    OtherModule.SignatureAlgs
  --        - - RFC XXXX provides additional extension algs
  --  }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part88 : String := "  SignatureAlgorithms SIGNATURE-ALGORITHM ::= {
      PKIXAlgs-2009.SignatureAlgs, ...,
      PKIX1-PSS-OAEP-Algorithms-2009.SignatureAlgs }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part89 : String := "  PublicKeyAlgorithms PUBLIC-KEY ::= {
      PKIXAlgs-2009.PublicKeys, ...,
      PKIX1-PSS-OAEP-Algorithms-2009.PublicKeys}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part90 : String := "  -- Upper Bounds"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part91 : String := "  ub-state-name INTEGER ::= 128
  ub-organization-name INTEGER ::= 64
  ub-organizational-unit-name INTEGER ::= 64
  ub-title INTEGER ::= 64
  ub-serial-number INTEGER ::= 64
  ub-pseudonym INTEGER ::= 128
  ub-emailaddress-length INTEGER ::= 255
  ub-locality-name INTEGER ::= 128
  ub-common-name INTEGER ::= 64
  ub-name INTEGER ::= 32768"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part92 : String := "  -- Note - upper bounds on string types, such as TeletexString, are
  -- measured in characters.  Excepting PrintableString or IA5String, a
  -- significantly greater number of octets will be required to hold
  -- such a value.  As a minimum, 16 octets or twice the specified
  -- upper bound, whichever is the larger, should be allowed for
  -- TeletexString.  For UTF8String or UniversalString, at least four
  -- times the upper bound should be allowed."

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part93 : String := "  -- Information object classes used in the definition
  -- of certificates and CRLs"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part94 : String := "  -- Parameterized Type SIGNED
  --"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part95 : String := "  -- Three different versions of doing SIGNED:
  --  1.  Simple and close to the previous version
  --"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part96 : String := "  --  SIGNED{ToBeSigned} ::= SEQUENCE {
  --    toBeSigned  ToBeSigned,
  --    algorithm   AlgorithmIdentifier{SIGNATURE-ALGORITHM,
  --                    {SignatureAlgorithms}},
  --    signature   BIT STRING
  --  }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part97 : String := "  --  2.  From Authenticated Framework
  --"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part98 : String := "  --  SIGNED{ToBeSigned} ::= SEQUENCE {
  --    toBeSigned        ToBeSigned,
  --    COMPONENTS OF SIGNATURE{ToBeSigned}
  --  }
  --  SIGNATURE{ToBeSigned} ::= SEQUENCE {
  --    algorithmIdentifier   AlgorithmIdentifier,
  --    encrypted             ENCRYPTED-HASH{ToBeSigned}
  --  }
  --  ENCRYPTED-HASH{ToBeSigned} ::=
  --    BIT STRING
  --      (CONSTRAINED BY {
  --        shall be the result of applying a hashing procedure to
  --        the DER-encoded (see 4.1) octets of a value of
  --        ToBeSigned and then applying an encipherment procedure
  --        to those octets
  --      })
  --
  --"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part99 : String := "  --  3.  A more complex version, but one that automatically ties
  --      together both the signature algorithm and the
  --      signature value for automatic decoding.
  --
  SIGNED{ToBeSigned} ::= SEQUENCE {"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part100 : String := "     toBeSigned           ToBeSigned,
     algorithmIdentifier  SEQUENCE {
         algorithm        SIGNATURE-ALGORITHM.
                            &id({SignatureAlgorithms}),
         parameters       SIGNATURE-ALGORITHM.
                            &Params({SignatureAlgorithms}
                              {@algorithmIdentifier.algorithm}) OPTIONAL
     },
     signature BIT STRING (CONTAINING SIGNATURE-ALGORITHM.&Value(
                              {SignatureAlgorithms}
                              {@algorithmIdentifier.algorithm}))
  }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Explicit_2009.part101 : String := "  END"

/-- All of it. -/
def PKIX1Explicit_2009 : String := "\n\n".intercalate ([PKIX1Explicit_2009.part1, PKIX1Explicit_2009.part2, PKIX1Explicit_2009.part3, PKIX1Explicit_2009.part4, PKIX1Explicit_2009.part5, PKIX1Explicit_2009.part6, PKIX1Explicit_2009.part7, PKIX1Explicit_2009.part8, PKIX1Explicit_2009.part9, PKIX1Explicit_2009.part10, PKIX1Explicit_2009.part11, PKIX1Explicit_2009.part12, PKIX1Explicit_2009.part13, PKIX1Explicit_2009.part14, PKIX1Explicit_2009.part15, PKIX1Explicit_2009.part16, PKIX1Explicit_2009.part17, PKIX1Explicit_2009.part18, PKIX1Explicit_2009.part19, PKIX1Explicit_2009.part20, PKIX1Explicit_2009.part21, PKIX1Explicit_2009.part22, PKIX1Explicit_2009.part23, PKIX1Explicit_2009.part24, PKIX1Explicit_2009.part25, PKIX1Explicit_2009.part26, PKIX1Explicit_2009.part27, PKIX1Explicit_2009.part28, PKIX1Explicit_2009.part29, PKIX1Explicit_2009.part30, PKIX1Explicit_2009.part31, PKIX1Explicit_2009.part32, PKIX1Explicit_2009.part33, PKIX1Explicit_2009.part34, PKIX1Explicit_2009.part35, PKIX1Explicit_2009.part36, PKIX1Explicit_2009.part37, PKIX1Explicit_2009.part38, PKIX1Explicit_2009.part39, PKIX1Explicit_2009.part40, PKIX1Explicit_2009.part41, PKIX1Explicit_2009.part42, PKIX1Explicit_2009.part43, PKIX1Explicit_2009.part44, PKIX1Explicit_2009.part45, PKIX1Explicit_2009.part46, PKIX1Explicit_2009.part47, PKIX1Explicit_2009.part48, PKIX1Explicit_2009.part49, PKIX1Explicit_2009.part50] ++
  [PKIX1Explicit_2009.part51, PKIX1Explicit_2009.part52, PKIX1Explicit_2009.part53, PKIX1Explicit_2009.part54, PKIX1Explicit_2009.part55, PKIX1Explicit_2009.part56, PKIX1Explicit_2009.part57, PKIX1Explicit_2009.part58, PKIX1Explicit_2009.part59, PKIX1Explicit_2009.part60, PKIX1Explicit_2009.part61, PKIX1Explicit_2009.part62, PKIX1Explicit_2009.part63, PKIX1Explicit_2009.part64, PKIX1Explicit_2009.part65, PKIX1Explicit_2009.part66, PKIX1Explicit_2009.part67, PKIX1Explicit_2009.part68, PKIX1Explicit_2009.part69, PKIX1Explicit_2009.part70, PKIX1Explicit_2009.part71, PKIX1Explicit_2009.part72, PKIX1Explicit_2009.part73, PKIX1Explicit_2009.part74, PKIX1Explicit_2009.part75, PKIX1Explicit_2009.part76, PKIX1Explicit_2009.part77, PKIX1Explicit_2009.part78, PKIX1Explicit_2009.part79, PKIX1Explicit_2009.part80, PKIX1Explicit_2009.part81, PKIX1Explicit_2009.part82, PKIX1Explicit_2009.part83, PKIX1Explicit_2009.part84, PKIX1Explicit_2009.part85, PKIX1Explicit_2009.part86, PKIX1Explicit_2009.part87, PKIX1Explicit_2009.part88, PKIX1Explicit_2009.part89, PKIX1Explicit_2009.part90, PKIX1Explicit_2009.part91, PKIX1Explicit_2009.part92, PKIX1Explicit_2009.part93, PKIX1Explicit_2009.part94, PKIX1Explicit_2009.part95, PKIX1Explicit_2009.part96, PKIX1Explicit_2009.part97, PKIX1Explicit_2009.part98, PKIX1Explicit_2009.part99, PKIX1Explicit_2009.part100] ++
  [PKIX1Explicit_2009.part101])

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part1 : String := "   PKIX1Implicit-2009
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-implicit-02(59)}
   DEFINITIONS IMPLICIT TAGS ::=
   BEGIN
   IMPORTS"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part2 : String := "   AttributeSet{}, EXTENSION, ATTRIBUTE
   FROM PKIX-CommonTypes-2009
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0) id-mod-pkixCommon-02(57) }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part3 : String := "   id-pe, id-kp, id-qt-unotice, id-qt-cps, ORAddress, Name,
       RelativeDistinguishedName, CertificateSerialNumber,
       DirectoryString{}, SupportedAttributes
   FROM PKIX1Explicit-2009
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-explicit-02(51) };"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part4 : String := "   CertExtensions EXTENSION ::= {
           ext-AuthorityKeyIdentifier | ext-SubjectKeyIdentifier |
           ext-KeyUsage | ext-PrivateKeyUsagePeriod |
           ext-CertificatePolicies | ext-PolicyMappings |
           ext-SubjectAltName | ext-IssuerAltName |
           ext-SubjectDirectoryAttributes |
           ext-BasicConstraints | ext-NameConstraints |
           ext-PolicyConstraints | ext-ExtKeyUsage |
           ext-CRLDistributionPoints | ext-InhibitAnyPolicy |
           ext-FreshestCRL | ext-AuthorityInfoAccess |
           ext-SubjectInfoAccessSyntax, ... }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part5 : String := "   CrlExtensions EXTENSION ::= {"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part6 : String := "           ext-AuthorityKeyIdentifier | ext-IssuerAltName |
           ext-CRLNumber | ext-DeltaCRLIndicator |
           ext-IssuingDistributionPoint |  ext-FreshestCRL | ext-AuthorityInfoAccess, ... }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part7 : String := "   CrlEntryExtensions EXTENSION ::= {
           ext-CRLReason | ext-CertificateIssuer |
           ext-HoldInstructionCode | ext-InvalidityDate, ... }
   -- Shared arc for standard certificate and CRL extensions"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part8 : String := "   id-ce OBJECT IDENTIFIER  ::=  { joint-iso-ccitt(2) ds(5) 29 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part9 : String := "   -- authority key identifier OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part10 : String := "   ext-AuthorityKeyIdentifier EXTENSION ::= { SYNTAX
       AuthorityKeyIdentifier IDENTIFIED BY
       id-ce-authorityKeyIdentifier }
   id-ce-authorityKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 35 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part11 : String := "   AuthorityKeyIdentifier ::= SEQUENCE {
       keyIdentifier             [0] KeyIdentifier            OPTIONAL,
       authorityCertIssuer       [1] GeneralNames             OPTIONAL,
       authorityCertSerialNumber [2] CertificateSerialNumber  OPTIONAL }
   (WITH COMPONENTS {
      ...,
      authorityCertIssuer        PRESENT,
      authorityCertSerialNumber  PRESENT
    } |
    WITH COMPONENTS {
      ...,
      authorityCertIssuer        ABSENT,
      authorityCertSerialNumber  ABSENT
    })"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part12 : String := "   KeyIdentifier ::= OCTET STRING"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part13 : String := "   -- subject key identifier OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part14 : String := "   ext-SubjectKeyIdentifier EXTENSION ::= { SYNTAX
       KeyIdentifier IDENTIFIED BY id-ce-subjectKeyIdentifier }
   id-ce-subjectKeyIdentifier OBJECT IDENTIFIER ::=  { id-ce 14 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part15 : String := "   -- key usage extension OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part16 : String := "   ext-KeyUsage EXTENSION ::= { SYNTAX
       KeyUsage IDENTIFIED BY id-ce-keyUsage }
   id-ce-keyUsage OBJECT IDENTIFIER ::=  { id-ce 15 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part17 : String := "   KeyUsage ::= BIT STRING {"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part18 : String := "        digitalSignature        (0),
        nonRepudiation          (1), --  recent editions of X.509 have
                                     --  renamed this bit to
                                     --  contentCommitment
        keyEncipherment         (2),
        dataEncipherment        (3),
        keyAgreement            (4),
        keyCertSign             (5),
        cRLSign                 (6),
        encipherOnly            (7),
        decipherOnly            (8)
    }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part19 : String := "   -- private key usage period extension OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part20 : String := "   ext-PrivateKeyUsagePeriod EXTENSION ::= { SYNTAX
       PrivateKeyUsagePeriod IDENTIFIED BY id-ce-privateKeyUsagePeriod }
   id-ce-privateKeyUsagePeriod OBJECT IDENTIFIER ::=  { id-ce 16 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part21 : String := "   PrivateKeyUsagePeriod ::= SEQUENCE {
        notBefore       [0]     GeneralizedTime OPTIONAL,
        notAfter        [1]     GeneralizedTime OPTIONAL }
   (WITH COMPONENTS {..., notBefore  PRESENT } |
    WITH COMPONENTS {..., notAfter  PRESENT })"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part22 : String := "   -- certificate policies extension OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part23 : String := "   ext-CertificatePolicies EXTENSION ::= { SYNTAX
       CertificatePolicies IDENTIFIED BY id-ce-certificatePolicies}
   id-ce-certificatePolicies OBJECT IDENTIFIER ::=  { id-ce 32 } anyPolicy OBJECT IDENTIFIER ::= { id-ce-certificatePolicies 0 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part24 : String := "   CertificatePolicies ::= SEQUENCE SIZE (1..MAX) OF PolicyInformation"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part25 : String := "   PolicyInformation ::= SEQUENCE {
        policyIdentifier   CertPolicyId,
        policyQualifiers   SEQUENCE SIZE (1..MAX) OF
                PolicyQualifierInfo OPTIONAL }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part26 : String := "   CertPolicyId ::= OBJECT IDENTIFIER"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part27 : String := "   CERT-POLICY-QUALIFIER ::= TYPE-IDENTIFIER"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part28 : String := "   PolicyQualifierInfo ::= SEQUENCE {
          policyQualifierId  CERT-POLICY-QUALIFIER.
               &id({PolicyQualifierId}),
          qualifier          CERT-POLICY-QUALIFIER.
               &Type({PolicyQualifierId}{@policyQualifierId})}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part29 : String := "   -- Implementations that recognize additional policy qualifiers MUST
   -- augment the following definition for PolicyQualifierId"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part30 : String := "   PolicyQualifierId CERT-POLICY-QUALIFIER ::=
       { pqid-cps | pqid-unotice, ... }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part31 : String := "   pqid-cps CERT-POLICY-QUALIFIER ::= { CPSuri IDENTIFIED BY id-qt-cps }
   pqid-unotice CERT-POLICY-QUALIFIER ::= { UserNotice
       IDENTIFIED BY id-qt-unotice }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part32 : String := "   -- CPS pointer qualifier"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part33 : String := "   CPSuri ::= IA5String"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part34 : String := "   -- user notice qualifier"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part35 : String := "   UserNotice ::= SEQUENCE {
        noticeRef        NoticeReference OPTIONAL,
        explicitText     DisplayText OPTIONAL}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part36 : String := "   --
   --  This is not made explicit in the text
   --
   -- {WITH COMPONENTS {..., noticeRef PRESENT} |
   --  WITH COMPONENTS {..., DisplayText PRESENT }}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part37 : String := "   NoticeReference ::= SEQUENCE {
        organization     DisplayText,
        noticeNumbers    SEQUENCE OF INTEGER }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part38 : String := "   DisplayText ::= CHOICE {
        ia5String        IA5String      (SIZE (1..200)),
        visibleString    VisibleString  (SIZE (1..200)),
        bmpString        BMPString      (SIZE (1..200)),
        utf8String       UTF8String     (SIZE (1..200)) }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part39 : String := "   -- policy mapping extension OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part40 : String := "   ext-PolicyMappings EXTENSION ::= { SYNTAX
       PolicyMappings IDENTIFIED BY id-ce-policyMappings }
   id-ce-policyMappings OBJECT IDENTIFIER ::=  { id-ce 33 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part41 : String := "   PolicyMappings ::= SEQUENCE SIZE (1..MAX) OF SEQUENCE {
       issuerDomainPolicy      CertPolicyId,
       subjectDomainPolicy     CertPolicyId
   }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part42 : String := "   -- subject alternative name extension OID and syntax
   ext-SubjectAltName EXTENSION ::= { SYNTAX
       GeneralNames IDENTIFIED BY id-ce-subjectAltName }
   id-ce-subjectAltName OBJECT IDENTIFIER ::=  { id-ce 17 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part43 : String := "   GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part44 : String := "   GeneralName ::= CHOICE {
        otherName                   [0]  INSTANCE OF OTHER-NAME,
        rfc822Name                  [1]  IA5String,
        dNSName                     [2]  IA5String,
        x400Address                 [3]  ORAddress,
        directoryName               [4]  Name,
        ediPartyName                [5]  EDIPartyName,
        uniformResourceIdentifier   [6]  IA5String,
        iPAddress                   [7]  OCTET STRING,
        registeredID                [8]  OBJECT IDENTIFIER
   }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part45 : String := "   -- AnotherName replaces OTHER-NAME ::= TYPE-IDENTIFIER, as
   -- TYPE-IDENTIFIER is not supported in the '88 ASN.1 syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part46 : String := "   OTHER-NAME ::= TYPE-IDENTIFIER"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part47 : String := "   EDIPartyName ::= SEQUENCE {
       nameAssigner    [0] DirectoryString {ubMax} OPTIONAL,
       partyName       [1] DirectoryString {ubMax}
   }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part48 : String := "   -- issuer alternative name extension OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part49 : String := "   ext-IssuerAltName EXTENSION ::= { SYNTAX
       GeneralNames IDENTIFIED BY id-ce-issuerAltName }
   id-ce-issuerAltName OBJECT IDENTIFIER ::=  { id-ce 18 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part50 : String := "   ext-SubjectDirectoryAttributes EXTENSION ::= { SYNTAX
       SubjectDirectoryAttributes IDENTIFIED BY
       id-ce-subjectDirectoryAttributes }
   id-ce-subjectDirectoryAttributes OBJECT IDENTIFIER ::=  { id-ce 9 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part51 : String := "   SubjectDirectoryAttributes ::= SEQUENCE SIZE (1..MAX) OF
       AttributeSet{{SupportedAttributes}}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part52 : String := "   -- basic constraints extension OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part53 : String := "   ext-BasicConstraints EXTENSION ::= { SYNTAX
       BasicConstraints IDENTIFIED BY id-ce-basicConstraints }
   id-ce-basicConstraints OBJECT IDENTIFIER ::=  { id-ce 19 }
   BasicConstraints ::= SEQUENCE {
        cA                      BOOLEAN DEFAULT FALSE,
        pathLenConstraint       INTEGER (0..MAX) OPTIONAL
   }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part54 : String := "   -- name constraints extension OID and syntax
   ext-NameConstraints EXTENSION ::= { SYNTAX
       NameConstraints IDENTIFIED BY id-ce-nameConstraints }
   id-ce-nameConstraints OBJECT IDENTIFIER ::=  { id-ce 30 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part55 : String := "   NameConstraints ::= SEQUENCE {
        permittedSubtrees       [0] GeneralSubtrees OPTIONAL,
        excludedSubtrees        [1] GeneralSubtrees OPTIONAL
   }
   --
   --  This is a constraint in the issued certificates by CAs, but is
   --  not a requirement on EEs.
   --
   -- (WITH COMPONENTS { ..., permittedSubtrees PRESENT} |
   --  WITH COMPONENTS { ..., excludedSubtrees PRESENT }}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part56 : String := "   GeneralSubtrees ::= SEQUENCE SIZE (1..MAX) OF GeneralSubtree"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part57 : String := "   GeneralSubtree ::= SEQUENCE {
        base                GeneralName,
        minimum         [0] BaseDistance DEFAULT 0,
        maximum         [1] BaseDistance OPTIONAL
   }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part58 : String := "   BaseDistance ::= INTEGER (0..MAX)"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part59 : String := "   -- policy constraints extension OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part60 : String := "   ext-PolicyConstraints EXTENSION ::= { SYNTAX
       PolicyConstraints IDENTIFIED BY id-ce-policyConstraints }
   id-ce-policyConstraints OBJECT IDENTIFIER ::=  { id-ce 36 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part61 : String := "   PolicyConstraints ::= SEQUENCE {
        requireExplicitPolicy           [0] SkipCerts OPTIONAL,
        inhibitPolicyMapping            [1] SkipCerts OPTIONAL }
   --
   --  This is a constraint in the issued certificates by CAs,
   --  but is not a requirement for EEs
   --
   -- (WITH COMPONENTS { ..., requireExplicitPolicy PRESENT} |
   --  WITH COMPONENTS { ..., inhibitPolicyMapping PRESENT})"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part62 : String := "   SkipCerts ::= INTEGER (0..MAX)"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part63 : String := "   -- CRL distribution points extension OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part64 : String := "   ext-CRLDistributionPoints EXTENSION ::= { SYNTAX
       CRLDistributionPoints IDENTIFIED BY id-ce-cRLDistributionPoints}
   id-ce-cRLDistributionPoints     OBJECT IDENTIFIER  ::=  {id-ce 31}
   CRLDistributionPoints ::= SEQUENCE SIZE (1..MAX) OF DistributionPoint"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part65 : String := "   DistributionPoint ::= SEQUENCE {
        distributionPoint       [0] DistributionPointName OPTIONAL,
        reasons                 [1] ReasonFlags OPTIONAL,
        cRLIssuer               [2] GeneralNames OPTIONAL
   }
   --
   --  This is not a requirement in the text, but it seems as if it
   --      should be
   --
   --(WITH COMPONENTS {..., distributionPoint PRESENT} |
   -- WITH COMPONENTS {..., cRLIssuer PRESENT})"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part66 : String := "   DistributionPointName ::= CHOICE {
        fullName                [0] GeneralNames,
        nameRelativeToCRLIssuer [1] RelativeDistinguishedName
   }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part67 : String := "   ReasonFlags ::= BIT STRING {
        unused                  (0),
        keyCompromise           (1),
        cACompromise            (2),
        affiliationChanged      (3),
        superseded              (4),
        cessationOfOperation    (5),
        certificateHold         (6),
        privilegeWithdrawn      (7),
        aACompromise            (8)
    }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part68 : String := "   -- extended key usage extension OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part69 : String := "   ext-ExtKeyUsage EXTENSION ::= { SYNTAX
       ExtKeyUsageSyntax IDENTIFIED BY id-ce-extKeyUsage }
   id-ce-extKeyUsage OBJECT IDENTIFIER ::= {id-ce 37}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part70 : String := "   ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part71 : String := "   KeyPurposeId ::= OBJECT IDENTIFIER"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part72 : String := "   -- permit unspecified key uses
   anyExtendedKeyUsage OBJECT IDENTIFIER ::= { id-ce-extKeyUsage 0 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part73 : String := "   -- extended key purpose OIDs"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part74 : String := "   id-kp-serverAuth       OBJECT IDENTIFIER ::= { id-kp 1 }
   id-kp-clientAuth       OBJECT IDENTIFIER ::= { id-kp 2 }
   id-kp-codeSigning      OBJECT IDENTIFIER ::= { id-kp 3 }
   id-kp-emailProtection  OBJECT IDENTIFIER ::= { id-kp 4 }
   id-kp-timeStamping     OBJECT IDENTIFIER ::= { id-kp 8 }
   id-kp-OCSPSigning      OBJECT IDENTIFIER ::= { id-kp 9 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part75 : String := "   -- inhibit any policy OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part76 : String := "   ext-InhibitAnyPolicy EXTENSION  ::= {SYNTAX
       SkipCerts IDENTIFIED BY id-ce-inhibitAnyPolicy }
   id-ce-inhibitAnyPolicy OBJECT IDENTIFIER ::=  { id-ce 54 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part77 : String := "   -- freshest (delta)CRL extension OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part78 : String := "   ext-FreshestCRL EXTENSION ::= {SYNTAX
       CRLDistributionPoints IDENTIFIED BY id-ce-freshestCRL }
   id-ce-freshestCRL OBJECT IDENTIFIER ::=  { id-ce 46 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part79 : String := "   -- authority info access"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part80 : String := "   ext-AuthorityInfoAccess EXTENSION ::= { SYNTAX
       AuthorityInfoAccessSyntax IDENTIFIED BY
       id-pe-authorityInfoAccess }
   id-pe-authorityInfoAccess OBJECT IDENTIFIER ::= { id-pe 1 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part81 : String := "   AuthorityInfoAccessSyntax  ::=
           SEQUENCE SIZE (1..MAX) OF AccessDescription"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part82 : String := "   AccessDescription  ::=  SEQUENCE {
           accessMethod          OBJECT IDENTIFIER,
           accessLocation        GeneralName  }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part83 : String := "   -- subject info access"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part84 : String := "   ext-SubjectInfoAccessSyntax EXTENSION ::= { SYNTAX
       SubjectInfoAccessSyntax IDENTIFIED BY id-pe-subjectInfoAccess }
   id-pe-subjectInfoAccess OBJECT IDENTIFIER ::= { id-pe 11 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part85 : String := "   SubjectInfoAccessSyntax  ::=
           SEQUENCE SIZE (1..MAX) OF AccessDescription"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part86 : String := "   -- CRL number extension OID and syntax
   CRLNumber ::= INTEGER  (0..MAX)
   ext-CRLNumber EXTENSION ::= {SYNTAX
       CRLNumber IDENTIFIED BY id-ce-cRLNumber }
   id-ce-cRLNumber OBJECT IDENTIFIER ::= { id-ce 20 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part87 : String := "   -- issuing distribution point extension OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part88 : String := "   ext-IssuingDistributionPoint EXTENSION ::= { SYNTAX
       IssuingDistributionPoint IDENTIFIED BY
       id-ce-issuingDistributionPoint }
   id-ce-issuingDistributionPoint OBJECT IDENTIFIER ::= { id-ce 28 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part89 : String := "   IssuingDistributionPoint ::= SEQUENCE {
        distributionPoint          [0] DistributionPointName OPTIONAL,
        onlyContainsUserCerts      [1] BOOLEAN DEFAULT FALSE,
        onlyContainsCACerts        [2] BOOLEAN DEFAULT FALSE,
        onlySomeReasons            [3] ReasonFlags OPTIONAL,
        indirectCRL                [4] BOOLEAN DEFAULT FALSE,
        onlyContainsAttributeCerts [5] BOOLEAN DEFAULT FALSE
   }
           -- at most one of onlyContainsUserCerts, onlyContainsCACerts,
           -- or onlyContainsAttributeCerts may be set to TRUE."

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part90 : String := "   ext-DeltaCRLIndicator EXTENSION ::= { SYNTAX
       CRLNumber IDENTIFIED BY id-ce-deltaCRLIndicator }
   id-ce-deltaCRLIndicator OBJECT IDENTIFIER ::= { id-ce 27 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part91 : String := "   -- CRL reasons extension OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part92 : String := "   ext-CRLReason EXTENSION ::= { SYNTAX
       CRLReason IDENTIFIED BY id-ce-cRLReasons }
   id-ce-cRLReasons OBJECT IDENTIFIER ::= { id-ce 21 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part93 : String := "   CRLReason ::= ENUMERATED {
        unspecified             (0),
        keyCompromise           (1),
        cACompromise            (2),
        affiliationChanged      (3),
        superseded              (4),
        cessationOfOperation    (5),
        certificateHold         (6),
        removeFromCRL           (8),
        privilegeWithdrawn      (9),
        aACompromise           (10)
   }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part94 : String := "   -- certificate issuer CRL entry extension OID and syntax
   ext-CertificateIssuer EXTENSION ::= { SYNTAX
       GeneralNames IDENTIFIED BY id-ce-certificateIssuer }
   id-ce-certificateIssuer OBJECT IDENTIFIER ::= { id-ce 29 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part95 : String := "   -- hold instruction extension OID and syntax
   ext-HoldInstructionCode EXTENSION ::= { SYNTAX
       OBJECT IDENTIFIER IDENTIFIED BY id-ce-holdInstructionCode }
   id-ce-holdInstructionCode OBJECT IDENTIFIER ::= { id-ce 23 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part96 : String := "   -- ANSI x9 holdinstructions"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part97 : String := "   holdInstruction OBJECT IDENTIFIER ::=
             {joint-iso-itu-t(2) member-body(2) us(840) x9cm(10040) 2}
   id-holdinstruction-none OBJECT IDENTIFIER  ::=
                   {holdInstruction 1} -- deprecated
   id-holdinstruction-callissuer OBJECT IDENTIFIER ::=
                   {holdInstruction 2}
   id-holdinstruction-reject OBJECT IDENTIFIER ::=
                   {holdInstruction 3}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part98 : String := "   -- invalidity date CRL entry extension OID and syntax"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part99 : String := "   ext-InvalidityDate EXTENSION  ::=  { SYNTAX
       GeneralizedTime IDENTIFIED BY id-ce-invalidityDate }
   id-ce-invalidityDate OBJECT IDENTIFIER ::= { id-ce 24 }
   -- Upper bounds
   ubMax INTEGER ::= 32768"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX1Implicit_2009.part100 : String := "   END"

/-- All of it. -/
def PKIX1Implicit_2009 : String := "\n\n".intercalate ([PKIX1Implicit_2009.part1, PKIX1Implicit_2009.part2, PKIX1Implicit_2009.part3, PKIX1Implicit_2009.part4, PKIX1Implicit_2009.part5, PKIX1Implicit_2009.part6, PKIX1Implicit_2009.part7, PKIX1Implicit_2009.part8, PKIX1Implicit_2009.part9, PKIX1Implicit_2009.part10, PKIX1Implicit_2009.part11, PKIX1Implicit_2009.part12, PKIX1Implicit_2009.part13, PKIX1Implicit_2009.part14, PKIX1Implicit_2009.part15, PKIX1Implicit_2009.part16, PKIX1Implicit_2009.part17, PKIX1Implicit_2009.part18, PKIX1Implicit_2009.part19, PKIX1Implicit_2009.part20, PKIX1Implicit_2009.part21, PKIX1Implicit_2009.part22, PKIX1Implicit_2009.part23, PKIX1Implicit_2009.part24, PKIX1Implicit_2009.part25, PKIX1Implicit_2009.part26, PKIX1Implicit_2009.part27, PKIX1Implicit_2009.part28, PKIX1Implicit_2009.part29, PKIX1Implicit_2009.part30, PKIX1Implicit_2009.part31, PKIX1Implicit_2009.part32, PKIX1Implicit_2009.part33, PKIX1Implicit_2009.part34, PKIX1Implicit_2009.part35, PKIX1Implicit_2009.part36, PKIX1Implicit_2009.part37, PKIX1Implicit_2009.part38, PKIX1Implicit_2009.part39, PKIX1Implicit_2009.part40, PKIX1Implicit_2009.part41, PKIX1Implicit_2009.part42, PKIX1Implicit_2009.part43, PKIX1Implicit_2009.part44, PKIX1Implicit_2009.part45, PKIX1Implicit_2009.part46, PKIX1Implicit_2009.part47, PKIX1Implicit_2009.part48, PKIX1Implicit_2009.part49, PKIX1Implicit_2009.part50] ++
  [PKIX1Implicit_2009.part51, PKIX1Implicit_2009.part52, PKIX1Implicit_2009.part53, PKIX1Implicit_2009.part54, PKIX1Implicit_2009.part55, PKIX1Implicit_2009.part56, PKIX1Implicit_2009.part57, PKIX1Implicit_2009.part58, PKIX1Implicit_2009.part59, PKIX1Implicit_2009.part60, PKIX1Implicit_2009.part61, PKIX1Implicit_2009.part62, PKIX1Implicit_2009.part63, PKIX1Implicit_2009.part64, PKIX1Implicit_2009.part65, PKIX1Implicit_2009.part66, PKIX1Implicit_2009.part67, PKIX1Implicit_2009.part68, PKIX1Implicit_2009.part69, PKIX1Implicit_2009.part70, PKIX1Implicit_2009.part71, PKIX1Implicit_2009.part72, PKIX1Implicit_2009.part73, PKIX1Implicit_2009.part74, PKIX1Implicit_2009.part75, PKIX1Implicit_2009.part76, PKIX1Implicit_2009.part77, PKIX1Implicit_2009.part78, PKIX1Implicit_2009.part79, PKIX1Implicit_2009.part80, PKIX1Implicit_2009.part81, PKIX1Implicit_2009.part82, PKIX1Implicit_2009.part83, PKIX1Implicit_2009.part84, PKIX1Implicit_2009.part85, PKIX1Implicit_2009.part86, PKIX1Implicit_2009.part87, PKIX1Implicit_2009.part88, PKIX1Implicit_2009.part89, PKIX1Implicit_2009.part90, PKIX1Implicit_2009.part91, PKIX1Implicit_2009.part92, PKIX1Implicit_2009.part93, PKIX1Implicit_2009.part94, PKIX1Implicit_2009.part95, PKIX1Implicit_2009.part96, PKIX1Implicit_2009.part97, PKIX1Implicit_2009.part98, PKIX1Implicit_2009.part99, PKIX1Implicit_2009.part100])

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part1 : String := "  PKIX-X400Address-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-x400address-02(60) }
  DEFINITIONS EXPLICIT TAGS ::=
  BEGIN"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part2 : String := "  -- X.400 address syntax starts here"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part3 : String := "  ORAddress ::= SEQUENCE {
     built-in-standard-attributes BuiltInStandardAttributes,
     built-in-domain-defined-attributes
                     BuiltInDomainDefinedAttributes OPTIONAL,"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part4 : String := "     -- see also teletex-domain-defined-attributes
     extension-attributes ExtensionAttributes OPTIONAL }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part5 : String := "  -- Built-in Standard Attributes"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part6 : String := "  BuiltInStandardAttributes ::= SEQUENCE {
     country-name                  CountryName OPTIONAL,
     administration-domain-name    AdministrationDomainName OPTIONAL,
     network-address           [0] IMPLICIT NetworkAddress OPTIONAL,"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part7 : String := "       -- see also extended-network-address
     terminal-identifier       [1] IMPLICIT TerminalIdentifier OPTIONAL,
     private-domain-name       [2] PrivateDomainName OPTIONAL,
     organization-name         [3] IMPLICIT OrganizationName OPTIONAL,"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part8 : String := "       -- see also teletex-organization-name
     numeric-user-identifier   [4] IMPLICIT NumericUserIdentifier
                                   OPTIONAL,
     personal-name             [5] IMPLICIT PersonalName OPTIONAL,"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part9 : String := "       -- see also teletex-personal-name
     organizational-unit-names [6] IMPLICIT OrganizationalUnitNames
                                   OPTIONAL }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part10 : String := "       -- see also teletex-organizational-unit-names"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part11 : String := "  CountryName ::= [APPLICATION 1] CHOICE {
     x121-dcc-code         NumericString
                             (SIZE (ub-country-name-numeric-length)),
     iso-3166-alpha2-code  PrintableString
                             (SIZE (ub-country-name-alpha-length)) }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part12 : String := "  AdministrationDomainName ::= [APPLICATION 2] CHOICE {
     numeric   NumericString   (SIZE (0..ub-domain-name-length)),
     printable PrintableString (SIZE (0..ub-domain-name-length)) }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part13 : String := "  NetworkAddress ::= X121Address  -- see also extended-network-address"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part14 : String := "  X121Address ::= NumericString (SIZE (1..ub-x121-address-length))"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part15 : String := "  TerminalIdentifier ::= PrintableString (SIZE
  (1..ub-terminal-id-length))"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part16 : String := "  PrivateDomainName ::= CHOICE {
     numeric   NumericString   (SIZE (1..ub-domain-name-length)),
     printable PrintableString (SIZE (1..ub-domain-name-length)) }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part17 : String := "  OrganizationName ::= PrintableString
                              (SIZE (1..ub-organization-name-length))"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part18 : String := "    -- see also teletex-organization-name"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part19 : String := "  NumericUserIdentifier ::= NumericString"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part20 : String := "                              (SIZE (1..ub-numeric-user-id-length))"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part21 : String := "  PersonalName ::= SET {
     surname     [0] IMPLICIT PrintableString
                      (SIZE (1..ub-surname-length)),
     given-name  [1] IMPLICIT PrintableString
                      (SIZE (1..ub-given-name-length)) OPTIONAL,
     initials    [2] IMPLICIT PrintableString
                      (SIZE (1..ub-initials-length)) OPTIONAL,
     generation-qualifier [3] IMPLICIT PrintableString
                      (SIZE (1..ub-generation-qualifier-length))
                      OPTIONAL }
    -- see also teletex-personal-name"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part22 : String := "  OrganizationalUnitNames ::= SEQUENCE SIZE (1..ub-organizational-units)
                               OF OrganizationalUnitName
    -- see also teletex-organizational-unit-names"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part23 : String := "  OrganizationalUnitName ::= PrintableString (SIZE
                      (1..ub-organizational-unit-name-length))"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part24 : String := "  -- Built-in Domain-defined Attributes"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part25 : String := "  BuiltInDomainDefinedAttributes ::= SEQUENCE SIZE
                      (1..ub-domain-defined-attributes) OF
                      BuiltInDomainDefinedAttribute"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part26 : String := "  BuiltInDomainDefinedAttribute ::= SEQUENCE {
     type PrintableString (SIZE
                     (1..ub-domain-defined-attribute-type-length)),
     value PrintableString (SIZE
                     (1..ub-domain-defined-attribute-value-length)) }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part27 : String := "  -- Extension Attributes"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part28 : String := "  ExtensionAttributes ::= SET SIZE (1..ub-extension-attributes) OF
                 ExtensionAttribute"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part29 : String := "  EXTENSION-ATTRIBUTE ::= CLASS {
      &id             INTEGER (0..ub-extension-attributes) UNIQUE,
      &Type
  } WITH SYNTAX { &Type IDENTIFIED BY &id }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part30 : String := "  ExtensionAttribute ::=  SEQUENCE {
     extension-attribute-type [0] IMPLICIT EXTENSION-ATTRIBUTE.
          &id({SupportedExtensionAttributes}),
     extension-attribute-value [1] EXTENSION-ATTRIBUTE.
          &Type({SupportedExtensionAttributes}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part31 : String := "              {@extension-attribute-type})}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part32 : String := "  SupportedExtensionAttributes EXTENSION-ATTRIBUTE ::= {
      ea-commonName | ea-teletexCommonName | ea-teletexOrganizationName
      | ea-teletexPersonalName | ea-teletexOrganizationalUnitNames |
      ea-pDSName | ea-physicalDeliveryCountryName | ea-postalCode |
      ea-physicalDeliveryOfficeName | ea-physicalDeliveryOfficeNumber |
      ea-extensionORAddressComponents | ea-physicalDeliveryPersonalName
      | ea-physicalDeliveryOrganizationName |
      ea-extensionPhysicalDeliveryAddressComponents |
      ea-unformattedPostalAddress | ea-streetAddress |
      ea-postOfficeBoxAddress | ea-posteRestanteAddress |
      ea-uniquePostalName | ea-localPostalAttributes |
      ea-extendedNetworkAddress | ea-terminalType |
      ea-teletexDomainDefinedAttributes, ... }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part33 : String := "  -- Extension types and attribute values"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part34 : String := "  ea-commonName EXTENSION-ATTRIBUTE ::= { PrintableString
      (SIZE (1..ub-common-name-length)) IDENTIFIED BY 1 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part35 : String := "  ea-teletexCommonName EXTENSION-ATTRIBUTE ::= {TeletexString
      (SIZE (1..ub-common-name-length)) IDENTIFIED BY 2 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part36 : String := "  ea-teletexOrganizationName EXTENSION-ATTRIBUTE::= { TeletexString
      (SIZE (1..ub-organization-name-length)) IDENTIFIED BY 3 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part37 : String := "  ea-teletexPersonalName EXTENSION-ATTRIBUTE ::= {SET {
     surname     [0] IMPLICIT TeletexString
                      (SIZE (1..ub-surname-length)),
     given-name  [1] IMPLICIT TeletexString
                      (SIZE (1..ub-given-name-length)) OPTIONAL,
     initials    [2] IMPLICIT TeletexString
                      (SIZE (1..ub-initials-length)) OPTIONAL,
     generation-qualifier [3] IMPLICIT TeletexString
                      (SIZE (1..ub-generation-qualifier-length))
                      OPTIONAL } IDENTIFIED BY 4 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part38 : String := "  ea-teletexOrganizationalUnitNames EXTENSION-ATTRIBUTE ::=
      { SEQUENCE SIZE (1..ub-organizational-units) OF
            TeletexOrganizationalUnitName IDENTIFIED BY 5 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part39 : String := "  TeletexOrganizationalUnitName ::= TeletexString
      (SIZE (1..ub-organizational-unit-name-length))"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part40 : String := "  ea-pDSName EXTENSION-ATTRIBUTE ::= {PrintableString
      (SIZE (1..ub-pds-name-length)) IDENTIFIED BY 7 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part41 : String := "  ea-physicalDeliveryCountryName EXTENSION-ATTRIBUTE ::= { CHOICE {
       x121-dcc-code NumericString (SIZE
          (ub-country-name-numeric-length)),
       iso-3166-alpha2-code PrintableString
          (SIZE (ub-country-name-alpha-length)) }
       IDENTIFIED BY 8 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part42 : String := "  ea-postalCode EXTENSION-ATTRIBUTE ::= { CHOICE {
     numeric-code NumericString (SIZE (1..ub-postal-code-length)),
     printable-code PrintableString (SIZE (1..ub-postal-code-length)) }
     IDENTIFIED BY 9 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part43 : String := "  ea-physicalDeliveryOfficeName EXTENSION-ATTRIBUTE ::=
      { PDSParameter IDENTIFIED BY 10 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part44 : String := "  ea-physicalDeliveryOfficeNumber EXTENSION-ATTRIBUTE ::=
      {PDSParameter IDENTIFIED BY 11 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part45 : String := "  ea-extensionORAddressComponents EXTENSION-ATTRIBUTE ::=
      {PDSParameter IDENTIFIED BY 12 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part46 : String := "  ea-physicalDeliveryPersonalName EXTENSION-ATTRIBUTE ::=
      {PDSParameter IDENTIFIED BY 13}"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part47 : String := "  ea-physicalDeliveryOrganizationName EXTENSION-ATTRIBUTE ::=
      {PDSParameter IDENTIFIED BY 14 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part48 : String := "  ea-extensionPhysicalDeliveryAddressComponents EXTENSION-ATTRIBUTE ::=
      {PDSParameter IDENTIFIED BY 15 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part49 : String := "  ea-unformattedPostalAddress EXTENSION-ATTRIBUTE ::= { SET {
     printable-address SEQUENCE SIZE (1..ub-pds-physical-address-lines)
           OF PrintableString (SIZE (1..ub-pds-parameter-length))
           OPTIONAL,
     teletex-string TeletexString
           (SIZE (1..ub-unformatted-address-length)) OPTIONAL }
     IDENTIFIED BY 16 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part50 : String := "  ea-streetAddress EXTENSION-ATTRIBUTE ::=
      {PDSParameter IDENTIFIED BY 17 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part51 : String := "  ea-postOfficeBoxAddress EXTENSION-ATTRIBUTE ::=
      {PDSParameter IDENTIFIED BY 18 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part52 : String := "  ea-posteRestanteAddress EXTENSION-ATTRIBUTE ::=
      {PDSParameter IDENTIFIED BY 19 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part53 : String := "  ea-uniquePostalName EXTENSION-ATTRIBUTE ::="

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part54 : String := "      { PDSParameter IDENTIFIED BY 20 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part55 : String := "  ea-localPostalAttributes EXTENSION-ATTRIBUTE ::=
      {PDSParameter IDENTIFIED BY 21 }
  PDSParameter ::= SET {
     printable-string PrintableString
                  (SIZE(1..ub-pds-parameter-length)) OPTIONAL,
     teletex-string TeletexString
                  (SIZE(1..ub-pds-parameter-length)) OPTIONAL }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part56 : String := "  ea-extendedNetworkAddress EXTENSION-ATTRIBUTE ::= {
     CHOICE {
         e163-4-address SEQUENCE {
             number      [0] IMPLICIT NumericString
                   (SIZE (1..ub-e163-4-number-length)),
             sub-address [1] IMPLICIT NumericString
                   (SIZE (1..ub-e163-4-sub-address-length)) OPTIONAL
         },
         psap-address [0] IMPLICIT PresentationAddress
     } IDENTIFIED BY 22
  }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part57 : String := "  PresentationAddress ::= SEQUENCE {
      pSelector     [0] EXPLICIT OCTET STRING OPTIONAL,
      sSelector     [1] EXPLICIT OCTET STRING OPTIONAL,
      tSelector     [2] EXPLICIT OCTET STRING OPTIONAL,
      nAddresses    [3] EXPLICIT SET SIZE (1..MAX) OF OCTET STRING }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part58 : String := "  ea-terminalType EXTENSION-ATTRIBUTE ::= {INTEGER {
     telex (3),
     teletex (4),
     g3-facsimile (5),
     g4-facsimile (6),
     ia5-terminal (7),
     videotex (8) } (0..ub-integer-options)
     IDENTIFIED BY 23 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part59 : String := "  -- Extension Domain-defined Attributes"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part60 : String := "  ea-teletexDomainDefinedAttributes EXTENSION-ATTRIBUTE ::=
      { SEQUENCE SIZE (1..ub-domain-defined-attributes) OF
           TeletexDomainDefinedAttribute IDENTIFIED BY 6 }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part61 : String := "  TeletexDomainDefinedAttribute ::= SEQUENCE {
      type TeletexString
          (SIZE (1..ub-domain-defined-attribute-type-length)),
      value TeletexString
          (SIZE (1..ub-domain-defined-attribute-value-length)) }"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part62 : String := "  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds
  -- Upper Bounds
  ub-match INTEGER ::= 128
  ub-common-name-length INTEGER ::= 64
  ub-country-name-alpha-length INTEGER ::= 2
  ub-country-name-numeric-length INTEGER ::= 3
  ub-domain-defined-attributes INTEGER ::= 4
  ub-domain-defined-attribute-type-length INTEGER ::= 8
  ub-domain-defined-attribute-value-length INTEGER ::= 128
  ub-domain-name-length INTEGER ::= 16
  ub-extension-attributes INTEGER ::= 256
  ub-e163-4-number-length INTEGER ::= 15
  ub-e163-4-sub-address-length INTEGER ::= 40
  ub-generation-qualifier-length INTEGER ::= 3
  ub-given-name-length INTEGER ::= 16
  ub-initials-length INTEGER ::= 5
  ub-integer-options INTEGER ::= 256
  ub-numeric-user-id-length INTEGER ::= 32
  ub-organization-name-length INTEGER ::= 64
  ub-organizational-unit-name-length INTEGER ::= 32
  ub-organizational-units INTEGER ::= 4
  ub-pds-name-length INTEGER ::= 16
  ub-pds-parameter-length INTEGER ::= 30
  ub-pds-physical-address-lines INTEGER ::= 6
  ub-postal-code-length INTEGER ::= 16
  ub-surname-length INTEGER ::= 40
  ub-terminal-id-length INTEGER ::= 24
  ub-unformatted-address-length INTEGER ::= 180
  ub-x121-address-length INTEGER ::= 16"

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part63 : String := "  -- Note - upper bounds on string types, such as TeletexString, are
  -- measured in characters.  Excepting PrintableString or IA5String, a
  -- significantly greater number of octets will be required to hold
  -- such a value.  As a minimum, 16 octets or twice the specified
  -- upper bound, whichever is the larger, should be allowed for
  -- TeletexString.  For UTF8String or UniversalString, at least four
  -- times the upper bound should be allowed."

/-- (RFC 5912, 14, erratum 3626, erratum 2839, erratum 3692, erratum 4244) -/
def PKIX_X400Address_2009.part64 : String := "  END"

/-- All of it. -/
def PKIX_X400Address_2009 : String := "\n\n".intercalate ([PKIX_X400Address_2009.part1, PKIX_X400Address_2009.part2, PKIX_X400Address_2009.part3, PKIX_X400Address_2009.part4, PKIX_X400Address_2009.part5, PKIX_X400Address_2009.part6, PKIX_X400Address_2009.part7, PKIX_X400Address_2009.part8, PKIX_X400Address_2009.part9, PKIX_X400Address_2009.part10, PKIX_X400Address_2009.part11, PKIX_X400Address_2009.part12, PKIX_X400Address_2009.part13, PKIX_X400Address_2009.part14, PKIX_X400Address_2009.part15, PKIX_X400Address_2009.part16, PKIX_X400Address_2009.part17, PKIX_X400Address_2009.part18, PKIX_X400Address_2009.part19, PKIX_X400Address_2009.part20, PKIX_X400Address_2009.part21, PKIX_X400Address_2009.part22, PKIX_X400Address_2009.part23, PKIX_X400Address_2009.part24, PKIX_X400Address_2009.part25, PKIX_X400Address_2009.part26, PKIX_X400Address_2009.part27, PKIX_X400Address_2009.part28, PKIX_X400Address_2009.part29, PKIX_X400Address_2009.part30, PKIX_X400Address_2009.part31, PKIX_X400Address_2009.part32, PKIX_X400Address_2009.part33, PKIX_X400Address_2009.part34, PKIX_X400Address_2009.part35, PKIX_X400Address_2009.part36, PKIX_X400Address_2009.part37, PKIX_X400Address_2009.part38, PKIX_X400Address_2009.part39, PKIX_X400Address_2009.part40, PKIX_X400Address_2009.part41, PKIX_X400Address_2009.part42, PKIX_X400Address_2009.part43, PKIX_X400Address_2009.part44, PKIX_X400Address_2009.part45, PKIX_X400Address_2009.part46, PKIX_X400Address_2009.part47, PKIX_X400Address_2009.part48, PKIX_X400Address_2009.part49, PKIX_X400Address_2009.part50] ++
  [PKIX_X400Address_2009.part51, PKIX_X400Address_2009.part52, PKIX_X400Address_2009.part53, PKIX_X400Address_2009.part54, PKIX_X400Address_2009.part55, PKIX_X400Address_2009.part56, PKIX_X400Address_2009.part57, PKIX_X400Address_2009.part58, PKIX_X400Address_2009.part59, PKIX_X400Address_2009.part60, PKIX_X400Address_2009.part61, PKIX_X400Address_2009.part62, PKIX_X400Address_2009.part63, PKIX_X400Address_2009.part64])

end Crypto.Modules.Rfc5912
