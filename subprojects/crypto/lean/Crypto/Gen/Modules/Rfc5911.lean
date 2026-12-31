/-!
# The modules of RFC 5911

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc5911

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part1 : String := "AlgorithmInformation-2009
    {iso(1) identified-organization(3) dod(6) internet(1) security(5)
    mechanisms(5) pkix(7) id-mod(0)
    id-mod-algorithmInformation-02(58)}"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part2 : String := "DEFINITIONS EXPLICIT TAGS ::=
BEGIN
EXPORTS ALL;
IMPORTS"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part3 : String := "KeyUsage
FROM PKIX1Implicit-2009
    {iso(1) identified-organization(3) dod(6) internet(1)
    security(5) mechanisms(5) pkix(7) id-mod(0)
    id-mod-pkix1-implicit-02(59)} ;"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part4 : String := "--  Suggested prefixes for algorithm objects are:
--"

/-- (RFC 5911, 2) -/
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

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part6 : String := "ParamOptions ::= ENUMERATED {
   required,         -- Parameters MUST be encoded in structure
   preferredPresent, -- Parameters SHOULD be encoded in structure
   preferredAbsent,  -- Parameters SHOULD NOT be encoded in structure
   absent,           -- Parameters MUST NOT be encoded in structure
   inheritable,      -- Parameters are inherited if not present
   optional,         -- Parameters MAY be encoded in the structure
   ...
}"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part7 : String := "--  DIGEST-ALGORITHM
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part8 : String := "--  Describes the basic information for ASN.1 and a digest
--      algorithm.
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part9 : String := "--  &id - contains the OID identifying the digest algorithm
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part10 : String := "--  Additional information such as the length of the hash could have
--      been encoded.  Without a clear understanding of what information
--      is needed by applications, such extraneous information was not
--      considered to be of sufficient importance."

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part11 : String := "--
--  Example:
--  mda-sha1 DIGEST-ALGORITHM ::= {
--      IDENTIFIER id-sha1
--      PARAMS TYPE NULL ARE preferredAbsent
--  }"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part12 : String := "DIGEST-ALGORITHM ::= CLASS {
    &id                 OBJECT IDENTIFIER UNIQUE,
    &Params             OPTIONAL,
    &paramPresence      ParamOptions DEFAULT absent
} WITH SYNTAX {
    IDENTIFIER &id
    [PARAMS [TYPE &Params] ARE &paramPresence ]
}"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part13 : String := "--  SIGNATURE-ALGORITHM
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part14 : String := "--  Describes the basic properties of a signature algorithm
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part15 : String := "--  &id - contains the OID identifying the signature algorithm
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

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part16 : String := "--  Example:
--  sig-RSA-PSS SIGNATURE-ALGORITHM ::= {
--     IDENTIFIER id-RSASSA-PSS
--     PARAMS TYPE RSASSA-PSS-params ARE required
--     HASHES { mda-sha1 | mda-md5, ... }
--     PUBLIC-KEYS { pk-rsa | pk-rsa-pss }
-- }"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part17 : String := "SIGNATURE-ALGORITHM ::= CLASS {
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

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part18 : String := "--  PUBLIC-KEY
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part19 : String := "--  Describes the basic properties of a public key
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part20 : String := "--  &id - contains the OID identifying the public key
--  &KeyValue - contains the type for the key value
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--  &keyUsage - contains the set of bits that are legal for this
--              key type.  Note that it does not make any statement
--              about how bits may be paired.
--  &PrivateKey - contains a type structure for encoding the private
--              key information.
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part21 : String := "--  Example:
--  pk-rsa-pss PUBLIC-KEY ::= {
--      IDENTIFIER id-RSASSA-PSS
--      KEY RSAPublicKey
--      PARAMS TYPE RSASSA-PSS-params ARE optional
--      CERT-KEY-USAGE { .... }
--  }"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part22 : String := "PUBLIC-KEY ::= CLASS {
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

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part23 : String := "--  KEY-TRANSPORT
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part24 : String := "--  Describes the basic properties of a key transport algorithm
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part25 : String := "--  &id - contains the OID identifying the key transport algorithm
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--  &PublicKeySet - specifies which public keys are used with
--                       this algorithm
--  &smimeCaps - contains the object describing how the S/MIME
--              capabilities are presented.
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part26 : String := "--  Example:
--  kta-rsaTransport KEY-TRANSPORT ::= {
--      IDENTIFIER &id
--      PARAMS TYPE NULL ARE required
--      PUBLIC-KEYS  { pk-rsa | pk-rsa-pss }
--  }"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part27 : String := "KEY-TRANSPORT ::= CLASS {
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

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part28 : String := "--  KEY-AGREE
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part29 : String := "--  Describes the basic properties of a key agreement algorithm
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part30 : String := "--  &id - contains the OID identifying the key agreement algorithm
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

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part31 : String := "--  Example:
--  kaa-dh-static-ephemeral KEY-AGREE ::= {
--      IDENTIFIER id-alg-ESDH
--      PARAMS TYPE KeyWrapAlgorithm ARE required
--      PUBLIC-KEYS {
--         {IDENTIFIER dh-public-number KEY DHPublicKey
--            PARAMS TYPE DHDomainParameters ARE inheritable }
--      }
--      - - UKM should be present but is not separately ASN.1-encoded
--      UKM ARE preferredPresent
--  }"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part32 : String := "KEY-AGREE ::= CLASS {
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

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part33 : String := "--  KEY-WRAP
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part34 : String := "--  Describes the basic properties of a key wrap algorithm
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part35 : String := "--  &id - contains the OID identifying the key wrap algorithm
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--  &smimeCaps - contains the object describing how the S/MIME
--              capabilities are presented.
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part36 : String := "--  Example:
--  kwa-cms3DESwrap KEY-WRAP ::= {
--      IDENTIFIER id-alg-CMS3DESwrap
--      PARAMS TYPE NULL ARE required
--  }"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part37 : String := "KEY-WRAP ::= CLASS {
    &id                OBJECT IDENTIFIER UNIQUE,
    &Params            OPTIONAL,
    &paramPresence     ParamOptions DEFAULT absent,
    &smimeCaps         SMIME-CAPS OPTIONAL
} WITH SYNTAX {
    IDENTIFIER &id
    [PARAMS [TYPE &Params] ARE &paramPresence]
    [SMIME-CAPS &smimeCaps]
}"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part38 : String := "--  KEY-DERIVATION
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part39 : String := "--  Describes the basic properties of a key derivation algorithm
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part40 : String := "--  &id - contains the OID identifying the key derivation algorithm
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--  &smimeCaps - contains the object describing how the S/MIME
--              capabilities are presented.
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part41 : String := "--  Example:
--  kda-pbkdf2 KEY-DERIVATION ::= {
--      IDENTIFIER id-PBKDF2
--      PARAMS TYPE PBKDF2-params ARE required
--  }"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part42 : String := "KEY-DERIVATION ::= CLASS {
    &id                OBJECT IDENTIFIER UNIQUE,
    &Params            OPTIONAL,
    &paramPresence     ParamOptions DEFAULT absent,
    &smimeCaps         SMIME-CAPS OPTIONAL
} WITH SYNTAX {
    IDENTIFIER &id
    [PARAMS [TYPE &Params] ARE &paramPresence]
    [SMIME-CAPS &smimeCaps]
}"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part43 : String := "-- MAC-ALGORITHM
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part44 : String := "--  Describes the basic properties of a message
--      authentication code (MAC) algorithm
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part45 : String := "--  &id - contains the OID identifying the MAC algorithm
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--  &keyed - MAC algorithm is a keyed MAC algorithm
--  &smimeCaps - contains the object describing how the S/MIME
--              capabilities are presented."

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part46 : String := "--
--  Some parameters that perhaps should have been added would be
--  fields with the minimum and maximum MAC lengths for
--  those MAC algorithms that allow truncations.
--
--  Example:
--  maca-hmac-sha1 MAC-ALGORITHM ::= {
--      IDENTIFIER hMAC-SHA1
--      PARAMS TYPE NULL ARE preferredAbsent
--      IS KEYED MAC TRUE
--      SMIME-CAPS {IDENTIFIED BY hMAC-SHA1}
--  }"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part47 : String := "MAC-ALGORITHM ::= CLASS {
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

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part48 : String := "--  CONTENT-ENCRYPTION
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part49 : String := "--  Describes the basic properties of a content encryption
--      algorithm
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part50 : String := "--  &id - contains the OID identifying the content
--        encryption algorithm
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--  &smimeCaps - contains the object describing how the S/MIME
--              capabilities are presented.
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part51 : String := "--  Example:
--  cea-3DES-cbc CONTENT-ENCRYPTION ::= {
--      IDENTIFIER des-ede3-cbc
--      PARAMS TYPE IV ARE required
--      SMIME-CAPS { IDENTIFIED BY des-ede3-cbc }
--  }"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part52 : String := "CONTENT-ENCRYPTION ::= CLASS {
    &id                OBJECT IDENTIFIER UNIQUE,
    &Params            OPTIONAL,
    &paramPresence     ParamOptions DEFAULT absent,
    &smimeCaps         SMIME-CAPS OPTIONAL
} WITH SYNTAX {
    IDENTIFIER &id
    [PARAMS [TYPE &Params] ARE &paramPresence]
    [SMIME-CAPS &smimeCaps]
}"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part53 : String := "-- ALGORITHM
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part54 : String := "-- Describes a generic algorithm identifier
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part55 : String := "--  &id - contains the OID identifying the algorithm
--  &Params - if present, contains the type for the algorithm
--               parameters; if absent, implies no parameters
--  &paramPresence - parameter presence requirement
--  &smimeCaps - contains the object describing how the S/MIME
--              capabilities are presented.
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part56 : String := "--  This would be used for cases where an algorithm of an unknown
--  type is used.  In general however, one should either define
--  a more complete algorithm structure (such as the one above)
--  or use the TYPE-IDENTIFIER class."

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part57 : String := "ALGORITHM ::= CLASS {
    &id OBJECT   IDENTIFIER UNIQUE,
    &Params      OPTIONAL,
    &paramPresence ParamOptions DEFAULT absent,
    &smimeCaps   SMIME-CAPS OPTIONAL
} WITH SYNTAX {
    IDENTIFIER &id
    [PARAMS [TYPE &Params] ARE &paramPresence]
    [SMIME-CAPS &smimeCaps]
}"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part58 : String := "-- AlgorithmIdentifier
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part59 : String := "-- Provides the generic structure that is used to encode algorithm
--    identification and the parameters associated with the
--    algorithm.
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part60 : String := "-- The first parameter represents the type of the algorithm being
--    used.
-- The second parameter represents an object set containing the
--    algorithms that may occur in this situation.
--    The initial list of required algorithms should occur to the
--      left of an extension marker; all other algorithms should"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part61 : String := "--      occur to the right of an extension marker.
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part62 : String := "-- The object class ALGORITHM can be used for generic unspecified
--     items.
-- If new ALGORITHM classes are defined, the fields &id and &Params
--     need to be present as fields in the object in order to use
--     this parameterized type.
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part63 : String := "-- Example:
--    SignatureAlgorithmIdentifier ::=
--       AlgorithmIdentifier{SIGNATURE-ALGORITHM, {SignatureAlgSet}}"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part64 : String := "AlgorithmIdentifier{ALGORITHM-TYPE, ALGORITHM-TYPE:AlgorithmSet} ::=
        SEQUENCE {
            algorithm   ALGORITHM-TYPE.&id({AlgorithmSet}),
            parameters  ALGORITHM-TYPE.
                   &Params({AlgorithmSet}{@algorithm}) OPTIONAL
        }"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part65 : String := "--  S/MIME Capabilities
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part66 : String := "--  We have moved the SMIME-CAPS from the module for RFC 3851 to here
--  because it is used in RFC 4262 (X.509 Certificate Extension for
--  S/MIME Capabilities)
--
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part67 : String := "--  This class is used to represent an S/MIME capability.  S/MIME
--  capabilities are used to represent what algorithm capabilities
--  an individual has.  The classic example was the content encryption
--  algorithm RC2 where the algorithm id and the RC2 key lengths
--  supported needed to be advertised, but the IV used is not fixed.
--  Thus, for RC2 we used
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part68 : String := "--  cap-RC2CBC SMIME-CAPS ::= {
--      TYPE INTEGER ( 40 | 128 ) IDENTIFIED BY rc2-cbc }
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part69 : String := "--  where 40 and 128 represent the RC2 key length in number of bits.
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part70 : String := "--  Another example where information needs to be shown is for
--  RSA-OAEP where only specific hash functions or mask generation
--  functions are supported, but the saltLength is specified by the
--  sender and not the recipient.  In this case, one can either
--  generate a number of capability items,
--  or a new S/MIME capability type could be generated where
--  multiple hash functions could be specified.
--
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part71 : String := "--  SMIME-CAP
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part72 : String := "--  This class is used to associate the type that describes the
--  capabilities with the object identifier.
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part73 : String := "SMIME-CAPS ::= CLASS {
    &id         OBJECT IDENTIFIER UNIQUE,
    &Type       OPTIONAL
}
WITH SYNTAX { [TYPE &Type] IDENTIFIED BY &id }"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part74 : String := "--
--  Generic type - this is used for defining values.
--"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part75 : String := "--  Define a single S/MIME capability encoding"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part76 : String := "SMIMECapability{SMIME-CAPS:CapabilitySet} ::= SEQUENCE {
    capabilityID        SMIME-CAPS.&id({CapabilitySet}),
    parameters          SMIME-CAPS.&Type({CapabilitySet}
                            {@capabilityID}) OPTIONAL
}"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part77 : String := "--  Define a sequence of S/MIME capability values"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part78 : String := "SMIMECapabilities { SMIME-CAPS:CapabilitySet } ::=
        SEQUENCE SIZE (1..MAX) OF SMIMECapability{{CapabilitySet} }"

/-- (RFC 5911, 2) -/
def AlgorithmInformation_2009.part79 : String := "END"

/-- All of it. -/
def AlgorithmInformation_2009 : String := "\n\n".intercalate ([AlgorithmInformation_2009.part1, AlgorithmInformation_2009.part2, AlgorithmInformation_2009.part3, AlgorithmInformation_2009.part4, AlgorithmInformation_2009.part5, AlgorithmInformation_2009.part6, AlgorithmInformation_2009.part7, AlgorithmInformation_2009.part8, AlgorithmInformation_2009.part9, AlgorithmInformation_2009.part10, AlgorithmInformation_2009.part11, AlgorithmInformation_2009.part12, AlgorithmInformation_2009.part13, AlgorithmInformation_2009.part14, AlgorithmInformation_2009.part15, AlgorithmInformation_2009.part16, AlgorithmInformation_2009.part17, AlgorithmInformation_2009.part18, AlgorithmInformation_2009.part19, AlgorithmInformation_2009.part20, AlgorithmInformation_2009.part21, AlgorithmInformation_2009.part22, AlgorithmInformation_2009.part23, AlgorithmInformation_2009.part24, AlgorithmInformation_2009.part25, AlgorithmInformation_2009.part26, AlgorithmInformation_2009.part27, AlgorithmInformation_2009.part28, AlgorithmInformation_2009.part29, AlgorithmInformation_2009.part30, AlgorithmInformation_2009.part31, AlgorithmInformation_2009.part32, AlgorithmInformation_2009.part33, AlgorithmInformation_2009.part34, AlgorithmInformation_2009.part35, AlgorithmInformation_2009.part36, AlgorithmInformation_2009.part37, AlgorithmInformation_2009.part38, AlgorithmInformation_2009.part39, AlgorithmInformation_2009.part40, AlgorithmInformation_2009.part41, AlgorithmInformation_2009.part42, AlgorithmInformation_2009.part43, AlgorithmInformation_2009.part44, AlgorithmInformation_2009.part45, AlgorithmInformation_2009.part46, AlgorithmInformation_2009.part47, AlgorithmInformation_2009.part48, AlgorithmInformation_2009.part49, AlgorithmInformation_2009.part50] ++
  [AlgorithmInformation_2009.part51, AlgorithmInformation_2009.part52, AlgorithmInformation_2009.part53, AlgorithmInformation_2009.part54, AlgorithmInformation_2009.part55, AlgorithmInformation_2009.part56, AlgorithmInformation_2009.part57, AlgorithmInformation_2009.part58, AlgorithmInformation_2009.part59, AlgorithmInformation_2009.part60, AlgorithmInformation_2009.part61, AlgorithmInformation_2009.part62, AlgorithmInformation_2009.part63, AlgorithmInformation_2009.part64, AlgorithmInformation_2009.part65, AlgorithmInformation_2009.part66, AlgorithmInformation_2009.part67, AlgorithmInformation_2009.part68, AlgorithmInformation_2009.part69, AlgorithmInformation_2009.part70, AlgorithmInformation_2009.part71, AlgorithmInformation_2009.part72, AlgorithmInformation_2009.part73, AlgorithmInformation_2009.part74, AlgorithmInformation_2009.part75, AlgorithmInformation_2009.part76, AlgorithmInformation_2009.part77, AlgorithmInformation_2009.part78, AlgorithmInformation_2009.part79])

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part1 : String := "   CryptographicMessageSyntaxAlgorithms-2009
       { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
       smime(16) modules(0) id-mod-cmsalg-2001-02(37) }
   DEFINITIONS IMPLICIT TAGS ::=
   BEGIN
   IMPORTS"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part2 : String := "   ParamOptions, DIGEST-ALGORITHM, SIGNATURE-ALGORITHM,
      PUBLIC-KEY, KEY-DERIVATION, KEY-WRAP, MAC-ALGORITHM,
      KEY-AGREE, KEY-TRANSPORT, CONTENT-ENCRYPTION, ALGORITHM,
      AlgorithmIdentifier{}, SMIME-CAPS
   FROM AlgorithmInformation-2009
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0)
       id-mod-algorithmInformation-02(58)}"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part3 : String := "   pk-rsa, pk-dh, pk-dsa, rsaEncryption, DHPublicKey, dhpublicnumber
   FROM PKIXAlgs-2009
        {iso(1) identified-organization(3) dod(6)
        internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
        id-mod-pkix1-algorithms2008-02(56)}"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part4 : String := "   cap-RC2CBC
   FROM SecureMimeMessageV3dot1-2009
        {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
        smime(16) modules(0) id-mod-msg-v3dot1-02(39)};"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part5 : String := "   --  2. Hash algorithms in this document"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part6 : String := "   MessageDigestAlgs DIGEST-ALGORITHM ::= {
   --   mda-md5 | mda-sha1,
        ... }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part7 : String := "   --  3. Signature algorithms in this document"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part8 : String := "   SignatureAlgs SIGNATURE-ALGORITHM ::= {
   --  See RFC 3279
   --  sa-dsaWithSHA1 |  sa-rsaWithMD5 | sa-rsaWithSHA1,
       ... }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part9 : String := "   --  4.  Key Management Algorithms
   --  4.1 Key Agreement Algorithms"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part10 : String := "   KeyAgreementAlgs KEY-AGREE ::= { kaa-esdh | kaa-ssdh, ...}
   KeyAgreePublicKeys PUBLIC-KEY ::= { pk-dh, ...}"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part11 : String := "   --  4.2  Key Transport Algorithms"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part12 : String := "   KeyTransportAlgs KEY-TRANSPORT ::= { kt-rsa, ... }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part13 : String := "   --  4.3  Symmetric Key-Encryption Key Algorithms"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part14 : String := "   KeyWrapAlgs KEY-WRAP ::= { kwa-3DESWrap | kwa-RC2Wrap, ... }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part15 : String := "   --  4.4  Key Derivation Algorithms"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part16 : String := "   KeyDerivationAlgs KEY-DERIVATION ::= { kda-PBKDF2, ... }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part17 : String := "   --  5.  Content Encryption Algorithms"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part18 : String := "   ContentEncryptionAlgs CONTENT-ENCRYPTION ::=
       { cea-3DES-cbc | cea-RC2-cbc, ... }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part19 : String := "   --  6.  Message Authentication Code Algorithms
   MessageAuthAlgs MAC-ALGORITHM ::= { maca-hMAC-SHA1, ... }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part20 : String := "   --  S/MIME Capabilities for these items"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part21 : String := "   SMimeCaps SMIME-CAPS ::= {
       kaa-esdh.&smimeCaps         |
       kaa-ssdh.&smimeCaps         |
       kt-rsa.&smimeCaps           |
       kwa-3DESWrap.&smimeCaps     |
       kwa-RC2Wrap.&smimeCaps      |
       cea-3DES-cbc.&smimeCaps     |
       cea-RC2-cbc.&smimeCaps      |
       maca-hMAC-SHA1.&smimeCaps,
       ...}"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part22 : String := "   --
   --
   --"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part23 : String := "   -- Algorithm Identifiers"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part24 : String := "   -- rsaEncryption OBJECT IDENTIFIER ::= { iso(1) member-body(2)
   --    us(840) rsadsi(113549) pkcs(1) pkcs-1(1) 1 }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part25 : String := "   id-alg-ESDH OBJECT IDENTIFIER ::= { iso(1) member-body(2) us(840)
      rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) alg(3) 5 }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part26 : String := "   id-alg-SSDH OBJECT IDENTIFIER ::= { iso(1) member-body(2) us(840)
      rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) alg(3) 10 }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part27 : String := "   id-alg-CMS3DESwrap OBJECT IDENTIFIER ::= { iso(1) member-body(2)
      us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) alg(3) 6 }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part28 : String := "   id-alg-CMSRC2wrap OBJECT IDENTIFIER ::= { iso(1) member-body(2)
      us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) alg(3) 7 }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part29 : String := "   des-ede3-cbc OBJECT IDENTIFIER ::= { iso(1) member-body(2)
      us(840) rsadsi(113549) encryptionAlgorithm(3) 7 }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part30 : String := "   rc2-cbc OBJECT IDENTIFIER ::= { iso(1) member-body(2) us(840)
      rsadsi(113549) encryptionAlgorithm(3) 2 }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part31 : String := "   hMAC-SHA1 OBJECT IDENTIFIER ::= { iso(1) identified-organization(3)
      dod(6) internet(1) security(5) mechanisms(5) 8 1 2 }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part32 : String := "   id-PBKDF2 OBJECT IDENTIFIER ::= { iso(1) member-body(2) us(840)
      rsadsi(113549) pkcs(1) pkcs-5(5) 12 }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part33 : String := "   -- Algorithm Identifier Parameter Types"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part34 : String := "   KeyWrapAlgorithm ::=
       AlgorithmIdentifier {KEY-WRAP, {KeyWrapAlgs }}"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part35 : String := "   RC2wrapParameter ::= RC2ParameterVersion
   RC2ParameterVersion ::= INTEGER"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part36 : String := "   CBCParameter ::= IV"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part37 : String := "   IV ::= OCTET STRING  -- exactly 8 octets"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part38 : String := "   RC2CBCParameter ::= SEQUENCE {
       rc2ParameterVersion INTEGER (1..256),
       iv OCTET STRING  }  -- exactly 8 octets"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part39 : String := "   maca-hMAC-SHA1 MAC-ALGORITHM ::= {
       IDENTIFIER hMAC-SHA1
       PARAMS TYPE NULL ARE preferredAbsent
       IS-KEYED-MAC TRUE
       SMIME-CAPS {IDENTIFIED BY hMAC-SHA1}
   }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part40 : String := "   PBKDF2-PRFsAlgorithmIdentifier ::= AlgorithmIdentifier{ ALGORITHM,
                                          {PBKDF2-PRFs} }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part41 : String := "   alg-hMAC-SHA1 ALGORITHM ::=
       { IDENTIFIER hMAC-SHA1 PARAMS TYPE NULL ARE required }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part42 : String := "   PBKDF2-PRFs ALGORITHM ::= { alg-hMAC-SHA1, ... }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part43 : String := "   PBKDF2-SaltSources ALGORITHM ::= { ... }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part44 : String := "   PBKDF2-SaltSourcesAlgorithmIdentifier ::=
       AlgorithmIdentifier {ALGORITHM, {PBKDF2-SaltSources}}"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part45 : String := "   defaultPBKDF2 PBKDF2-PRFsAlgorithmIdentifier ::=
       { algorithm alg-hMAC-SHA1.&id, parameters NULL:NULL }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part46 : String := "   PBKDF2-params ::= SEQUENCE {
       salt CHOICE {
           specified OCTET STRING,
           otherSource PBKDF2-SaltSourcesAlgorithmIdentifier },
       iterationCount INTEGER (1..MAX),
       keyLength INTEGER (1..MAX) OPTIONAL,
       prf PBKDF2-PRFsAlgorithmIdentifier DEFAULT
               defaultPBKDF2
           }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part47 : String := "   --
   --  This object is included for completeness.  It should not be used
   --      for encoding of signatures, but was sometimes used in older
   --      versions of CMS for encoding of RSA signatures.
   --
   --
   -- sa-rsa SIGNATURE-ALGORITHM ::= {
   --         IDENTIFIER rsaEncryption
   --         - - value is not ASN.1 encoded
   --         PARAMS TYPE NULL ARE required
   --         HASHES {mda-sha1 | mda-md5, ...}
   --         PUBLIC-KEYS { pk-rsa}
   -- }
   --
   -- No ASN.1 encoding is applied to the signature value
   --    for these items"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part48 : String := "   kaa-esdh KEY-AGREE ::= {
        IDENTIFIER id-alg-ESDH
        PARAMS TYPE KeyWrapAlgorithm ARE required
        PUBLIC-KEYS { pk-dh }
        -- UKM is not ASN.1 encoded
        UKM ARE optional
        SMIME-CAPS {TYPE KeyWrapAlgorithm IDENTIFIED BY id-alg-ESDH}
   }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part49 : String := "   kaa-ssdh KEY-AGREE ::= {
        IDENTIFIER id-alg-SSDH
        PARAMS TYPE KeyWrapAlgorithm ARE required
        PUBLIC-KEYS {pk-dh}
        -- UKM is not ASN.1 encoded
        UKM ARE optional
        SMIME-CAPS {TYPE KeyWrapAlgorithm IDENTIFIED BY id-alg-SSDH}
   }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part50 : String := "   dh-public-number OBJECT IDENTIFIER ::= dhpublicnumber"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part51 : String := "   pk-originator-dh PUBLIC-KEY ::= {
       IDENTIFIER dh-public-number
       KEY DHPublicKey
       PARAMS ARE absent
       CERT-KEY-USAGE {keyAgreement, encipherOnly, decipherOnly}
   }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part52 : String := "   kwa-3DESWrap KEY-WRAP ::= {
        IDENTIFIER id-alg-CMS3DESwrap
        PARAMS TYPE NULL ARE required
        SMIME-CAPS {IDENTIFIED BY id-alg-CMS3DESwrap}"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part53 : String := "   }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part54 : String := "   kwa-RC2Wrap KEY-WRAP ::= {
        IDENTIFIER id-alg-CMSRC2wrap
        PARAMS TYPE RC2wrapParameter ARE required
        SMIME-CAPS { IDENTIFIED BY id-alg-CMSRC2wrap }
   }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part55 : String := "   kda-PBKDF2 KEY-DERIVATION ::= {
       IDENTIFIER id-PBKDF2
       PARAMS TYPE PBKDF2-params ARE required
       -- No S/MIME caps defined
   }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part56 : String := "   cea-3DES-cbc CONTENT-ENCRYPTION ::= {
       IDENTIFIER des-ede3-cbc
       PARAMS TYPE IV ARE required
       SMIME-CAPS { IDENTIFIED BY des-ede3-cbc }
   }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part57 : String := "   cea-RC2-cbc CONTENT-ENCRYPTION ::= {
       IDENTIFIER rc2-cbc
       PARAMS TYPE RC2CBCParameter ARE required
       SMIME-CAPS cap-RC2CBC
   }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part58 : String := "   kt-rsa KEY-TRANSPORT ::= {
       IDENTIFIER rsaEncryption
       PARAMS TYPE NULL ARE required
       PUBLIC-KEYS { pk-rsa }
       SMIME-CAPS {IDENTIFIED BY rsaEncryption}
   }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part59 : String := "   --  S/MIME Capabilities - most have no label."

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part60 : String := "   cap-3DESwrap SMIME-CAPS ::= { IDENTIFIED BY id-alg-CMS3DESwrap }"

/-- (RFC 5911, 3) -/
def CryptographicMessageSyntaxAlgorithms_2009.part61 : String := "   END"

/-- All of it. -/
def CryptographicMessageSyntaxAlgorithms_2009 : String := "\n\n".intercalate ([CryptographicMessageSyntaxAlgorithms_2009.part1, CryptographicMessageSyntaxAlgorithms_2009.part2, CryptographicMessageSyntaxAlgorithms_2009.part3, CryptographicMessageSyntaxAlgorithms_2009.part4, CryptographicMessageSyntaxAlgorithms_2009.part5, CryptographicMessageSyntaxAlgorithms_2009.part6, CryptographicMessageSyntaxAlgorithms_2009.part7, CryptographicMessageSyntaxAlgorithms_2009.part8, CryptographicMessageSyntaxAlgorithms_2009.part9, CryptographicMessageSyntaxAlgorithms_2009.part10, CryptographicMessageSyntaxAlgorithms_2009.part11, CryptographicMessageSyntaxAlgorithms_2009.part12, CryptographicMessageSyntaxAlgorithms_2009.part13, CryptographicMessageSyntaxAlgorithms_2009.part14, CryptographicMessageSyntaxAlgorithms_2009.part15, CryptographicMessageSyntaxAlgorithms_2009.part16, CryptographicMessageSyntaxAlgorithms_2009.part17, CryptographicMessageSyntaxAlgorithms_2009.part18, CryptographicMessageSyntaxAlgorithms_2009.part19, CryptographicMessageSyntaxAlgorithms_2009.part20, CryptographicMessageSyntaxAlgorithms_2009.part21, CryptographicMessageSyntaxAlgorithms_2009.part22, CryptographicMessageSyntaxAlgorithms_2009.part23, CryptographicMessageSyntaxAlgorithms_2009.part24, CryptographicMessageSyntaxAlgorithms_2009.part25, CryptographicMessageSyntaxAlgorithms_2009.part26, CryptographicMessageSyntaxAlgorithms_2009.part27, CryptographicMessageSyntaxAlgorithms_2009.part28, CryptographicMessageSyntaxAlgorithms_2009.part29, CryptographicMessageSyntaxAlgorithms_2009.part30, CryptographicMessageSyntaxAlgorithms_2009.part31, CryptographicMessageSyntaxAlgorithms_2009.part32, CryptographicMessageSyntaxAlgorithms_2009.part33, CryptographicMessageSyntaxAlgorithms_2009.part34, CryptographicMessageSyntaxAlgorithms_2009.part35, CryptographicMessageSyntaxAlgorithms_2009.part36, CryptographicMessageSyntaxAlgorithms_2009.part37, CryptographicMessageSyntaxAlgorithms_2009.part38, CryptographicMessageSyntaxAlgorithms_2009.part39, CryptographicMessageSyntaxAlgorithms_2009.part40, CryptographicMessageSyntaxAlgorithms_2009.part41, CryptographicMessageSyntaxAlgorithms_2009.part42, CryptographicMessageSyntaxAlgorithms_2009.part43, CryptographicMessageSyntaxAlgorithms_2009.part44, CryptographicMessageSyntaxAlgorithms_2009.part45, CryptographicMessageSyntaxAlgorithms_2009.part46, CryptographicMessageSyntaxAlgorithms_2009.part47, CryptographicMessageSyntaxAlgorithms_2009.part48, CryptographicMessageSyntaxAlgorithms_2009.part49, CryptographicMessageSyntaxAlgorithms_2009.part50] ++
  [CryptographicMessageSyntaxAlgorithms_2009.part51, CryptographicMessageSyntaxAlgorithms_2009.part52, CryptographicMessageSyntaxAlgorithms_2009.part53, CryptographicMessageSyntaxAlgorithms_2009.part54, CryptographicMessageSyntaxAlgorithms_2009.part55, CryptographicMessageSyntaxAlgorithms_2009.part56, CryptographicMessageSyntaxAlgorithms_2009.part57, CryptographicMessageSyntaxAlgorithms_2009.part58, CryptographicMessageSyntaxAlgorithms_2009.part59, CryptographicMessageSyntaxAlgorithms_2009.part60, CryptographicMessageSyntaxAlgorithms_2009.part61])

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part1 : String := "   CMSAesRsaesOaep-2009 {iso(1) member-body(2) us(840) rsadsi(113549)
       pkcs(1) pkcs-9(9) smime(16) modules(0) id-mod-cms-aes-02(38)}
   DEFINITIONS IMPLICIT TAGS ::=
   BEGIN
   IMPORTS"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part2 : String := "   CONTENT-ENCRYPTION, KEY-WRAP, SMIME-CAPS
   FROM AlgorithmInformation-2009
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0)
       id-mod-algorithmInformation-02(58)};"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part3 : String := "   AES-ContentEncryption CONTENT-ENCRYPTION ::= {
       cea-aes128-cbc | cea-aes192-cbc | cea-aes256-cbc, ...
   }"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part4 : String := "   AES-KeyWrap KEY-WRAP ::= {
       kwa-aes128-wrap | kwa-aes192-wrap | kwa-aes256-wrap, ...
   }"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part5 : String := "   SMimeCaps SMIME-CAPS ::= {
      cea-aes128-cbc.&smimeCaps |
      cea-aes192-cbc.&smimeCaps |
      cea-aes256-cbc.&smimeCaps |
      kwa-aes128-wrap.&smimeCaps |
      kwa-aes192-wrap.&smimeCaps |
      kwa-aes256-wrap.&smimeCaps, ...
   }"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part6 : String := "   -- AES information object identifiers --"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part7 : String := "   aes OBJECT IDENTIFIER ::=
       { joint-iso-itu-t(2) country(16) us(840) organization(1) gov(101)
       csor(3) nistAlgorithms(4)  1 }"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part8 : String := "   -- AES using CBC mode for key sizes of 128, 192, 256"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part9 : String := "   cea-aes128-cbc CONTENT-ENCRYPTION ::= {
       IDENTIFIER id-aes128-CBC
       PARAMS TYPE AES-IV ARE required
       SMIME-CAPS { IDENTIFIED BY id-aes128-CBC }
   }
   id-aes128-CBC OBJECT IDENTIFIER ::= { aes 2 }"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part10 : String := "   cea-aes192-cbc CONTENT-ENCRYPTION ::= {
       IDENTIFIER id-aes192-CBC
       PARAMS TYPE AES-IV ARE required
       SMIME-CAPS { IDENTIFIED BY id-aes192-CBC }
   }
   id-aes192-CBC OBJECT IDENTIFIER ::= { aes 22 }"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part11 : String := "   cea-aes256-cbc CONTENT-ENCRYPTION ::= {
       IDENTIFIER id-aes256-CBC
       PARAMS TYPE AES-IV ARE required
       SMIME-CAPS { IDENTIFIED BY id-aes256-CBC }
   }
   id-aes256-CBC OBJECT IDENTIFIER ::= { aes 42 }"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part12 : String := "   -- AES-IV is the parameter for all the above object identifiers."

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part13 : String := "   AES-IV ::= OCTET STRING (SIZE(16))"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part14 : String := "   -- AES Key Wrap Algorithm Identifiers  - Parameter is absent"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part15 : String := "   kwa-aes128-wrap KEY-WRAP ::= {
       IDENTIFIER id-aes128-wrap
       PARAMS ARE absent
       SMIME-CAPS { IDENTIFIED BY id-aes128-wrap }
   }
   id-aes128-wrap OBJECT IDENTIFIER ::= { aes 5 }"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part16 : String := "   kwa-aes192-wrap KEY-WRAP ::= {
       IDENTIFIER id-aes192-wrap
       PARAMS ARE absent
       SMIME-CAPS { IDENTIFIED BY id-aes192-wrap }
   }
   id-aes192-wrap OBJECT IDENTIFIER ::= { aes 25 }"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part17 : String := "   kwa-aes256-wrap KEY-WRAP ::= {
       IDENTIFIER id-aes256-wrap
       PARAMS ARE absent
       SMIME-CAPS { IDENTIFIED BY id-aes256-wrap }
   }
   id-aes256-wrap OBJECT IDENTIFIER ::= { aes 45 }"

/-- (see RFC 5911, 4) -/
def CMSAesRsaesOaep_2009.part18 : String := "   END"

/-- All of it. -/
def CMSAesRsaesOaep_2009 : String := "\n\n".intercalate ([CMSAesRsaesOaep_2009.part1, CMSAesRsaesOaep_2009.part2, CMSAesRsaesOaep_2009.part3, CMSAesRsaesOaep_2009.part4, CMSAesRsaesOaep_2009.part5, CMSAesRsaesOaep_2009.part6, CMSAesRsaesOaep_2009.part7, CMSAesRsaesOaep_2009.part8, CMSAesRsaesOaep_2009.part9, CMSAesRsaesOaep_2009.part10, CMSAesRsaesOaep_2009.part11, CMSAesRsaesOaep_2009.part12, CMSAesRsaesOaep_2009.part13, CMSAesRsaesOaep_2009.part14, CMSAesRsaesOaep_2009.part15, CMSAesRsaesOaep_2009.part16, CMSAesRsaesOaep_2009.part17, CMSAesRsaesOaep_2009.part18])

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part1 : String := " SecureMimeMessageV3dot1-2009
       {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
       smime(16) modules(0) id-mod-msg-v3dot1-02(39)}
 DEFINITIONS IMPLICIT TAGS ::=
 BEGIN
 IMPORTS"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part2 : String := " SMIME-CAPS, SMIMECapabilities{}
 FROM AlgorithmInformation-2009
     {iso(1) identified-organization(3) dod(6) internet(1) security(5)
     mechanisms(5) pkix(7) id-mod(0)
     id-mod-algorithmInformation-02(58)}"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part3 : String := " ATTRIBUTE
 FROM PKIX-CommonTypes-2009
     {iso(1) identified-organization(3) dod(6) internet(1) security(5)
     mechanisms(5) pkix(7) id-mod(0) id-mod-pkixCommon-02(57)}"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part4 : String := " SubjectKeyIdentifier, IssuerAndSerialNumber, RecipientKeyIdentifier
 FROM CryptographicMessageSyntax-2009
     {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
     smime(16) modules(0) id-mod-cms-2004-02(41)}"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part5 : String := " rc2-cbc, SMimeCaps
 FROM CryptographicMessageSyntaxAlgorithms-2009
     {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
     smime(16) modules(0) id-mod-cmsalg-2001-02(37)}"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part6 : String := " SMimeCaps
 FROM PKIXAlgs-2009
     {iso(1) identified-organization(3) dod(6) internet(1) security(5)
     mechanisms(5) pkix(7) id-mod(0)
     id-mod-pkix1-algorithms2008-02(56)}"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part7 : String := " SMimeCaps
 FROM PKIX1-PSS-OAEP-Algorithms-2009
      {iso(1) identified-organization(3) dod(6) internet(1)
      security(5) mechanisms(5) pkix(7) id-mod(0)
      id-mod-pkix1-rsa-pkalgs-02(54)};"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part8 : String := " SMimeAttributeSet ATTRIBUTE ::=
     { aa-smimeCapabilities | aa-encrypKeyPref, ... }"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part9 : String := " --  id-aa is the arc with all new authenticated and unauthenticated
 --  attributes produced by the S/MIME Working Group
 id-aa OBJECT IDENTIFIER ::=
     { iso(1) member-body(2) usa(840) rsadsi(113549) pkcs(1) pkcs-9(9)
     smime(16) attributes(2)}"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part10 : String := " -- The S/MIME Capabilities attribute provides a method of broadcasting
 -- the symmetric capabilities understood.  Algorithms SHOULD be ordered
 -- by preference and grouped by type"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part11 : String := " aa-smimeCapabilities ATTRIBUTE ::=
     { TYPE SMIMECapabilities{{SMimeCapsSet}} IDENTIFIED BY
           smimeCapabilities }
 smimeCapabilities OBJECT IDENTIFIER ::=
     { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
     15 }"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part12 : String := " SMimeCapsSet SMIME-CAPS ::=
     { cap-preferBinaryInside | cap-RC2CBC |
     PKIXAlgs-2009.SMimeCaps |
     CryptographicMessageSyntaxAlgorithms-2009.SMimeCaps |
     PKIX1-PSS-OAEP-Algorithms-2009.SMimeCaps, ... }"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part13 : String := " -- Encryption Key Preference provides a method of broadcasting the
 -- preferred encryption certificate."

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part14 : String := " aa-encrypKeyPref ATTRIBUTE ::=
     { TYPE SMIMEEncryptionKeyPreference
         IDENTIFIED BY id-aa-encrypKeyPref }"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part15 : String := " id-aa-encrypKeyPref OBJECT IDENTIFIER ::= {id-aa 11}"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part16 : String := " SMIMEEncryptionKeyPreference ::= CHOICE {
    issuerAndSerialNumber   [0] IssuerAndSerialNumber,
    receipentKeyId          [1] RecipientKeyIdentifier,
    subjectAltKeyIdentifier [2] SubjectKeyIdentifier
 }"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part17 : String := " -- receipentKeyId is spelt incorrectly, but kept for historical
 -- reasons."

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part18 : String := " id-smime OBJECT IDENTIFIER ::= { iso(1) member-body(2)
    us(840) rsadsi(113549) pkcs(1) pkcs9(9) 16 }"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part19 : String := " id-cap  OBJECT IDENTIFIER ::= { id-smime 11 }"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part20 : String := " -- The preferBinaryInside indicates an ability to receive messages
 -- with binary encoding inside the CMS wrapper"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part21 : String := " cap-preferBinaryInside SMIME-CAPS ::="

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part22 : String := "     { -- No value -- IDENTIFIED BY id-cap-preferBinaryInside }"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part23 : String := " id-cap-preferBinaryInside  OBJECT IDENTIFIER ::= { id-cap 1 }"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part24 : String := " --  The following list OIDs to be used with S/MIME V3"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part25 : String := " -- Signature Algorithms Not Found in [RFC3370]
 --"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part26 : String := " -- md2WithRSAEncryption OBJECT IDENTIFIER ::=
 --    {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-1(1)
 --     2}
 --"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part27 : String := " -- Other Signed Attributes
 --"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part28 : String := " -- signingTime OBJECT IDENTIFIER ::=
 --    {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
 --     5}
 --    See [RFC5652] for a description of how to encode the attribute
 --    value."

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part29 : String := " cap-RC2CBC SMIME-CAPS ::=
     { TYPE SMIMECapabilitiesParametersForRC2CBC
         IDENTIFIED BY rc2-cbc}"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part30 : String := " SMIMECapabilitiesParametersForRC2CBC ::= INTEGER (40 | 128, ...)"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part31 : String := " --    (RC2 Key Length (number of bits))"

/-- (RFC 5911, 5) -/
def SecureMimeMessageV3dot1_2009.part32 : String := " END"

/-- All of it. -/
def SecureMimeMessageV3dot1_2009 : String := "\n\n".intercalate ([SecureMimeMessageV3dot1_2009.part1, SecureMimeMessageV3dot1_2009.part2, SecureMimeMessageV3dot1_2009.part3, SecureMimeMessageV3dot1_2009.part4, SecureMimeMessageV3dot1_2009.part5, SecureMimeMessageV3dot1_2009.part6, SecureMimeMessageV3dot1_2009.part7, SecureMimeMessageV3dot1_2009.part8, SecureMimeMessageV3dot1_2009.part9, SecureMimeMessageV3dot1_2009.part10, SecureMimeMessageV3dot1_2009.part11, SecureMimeMessageV3dot1_2009.part12, SecureMimeMessageV3dot1_2009.part13, SecureMimeMessageV3dot1_2009.part14, SecureMimeMessageV3dot1_2009.part15, SecureMimeMessageV3dot1_2009.part16, SecureMimeMessageV3dot1_2009.part17, SecureMimeMessageV3dot1_2009.part18, SecureMimeMessageV3dot1_2009.part19, SecureMimeMessageV3dot1_2009.part20, SecureMimeMessageV3dot1_2009.part21, SecureMimeMessageV3dot1_2009.part22, SecureMimeMessageV3dot1_2009.part23, SecureMimeMessageV3dot1_2009.part24, SecureMimeMessageV3dot1_2009.part25, SecureMimeMessageV3dot1_2009.part26, SecureMimeMessageV3dot1_2009.part27, SecureMimeMessageV3dot1_2009.part28, SecureMimeMessageV3dot1_2009.part29, SecureMimeMessageV3dot1_2009.part30, SecureMimeMessageV3dot1_2009.part31, SecureMimeMessageV3dot1_2009.part32])

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part1 : String := "  CryptographicMessageSyntax-2009
      { iso(1) member-body(2) us(840) rsadsi(113549)
      pkcs(1) pkcs-9(9) smime(16) modules(0) id-mod-cms-2004-02(41) }
  DEFINITIONS IMPLICIT TAGS ::=
  BEGIN
  IMPORTS"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part2 : String := "  ParamOptions, DIGEST-ALGORITHM, SIGNATURE-ALGORITHM,
      PUBLIC-KEY, KEY-DERIVATION, KEY-WRAP, MAC-ALGORITHM,
      KEY-AGREE, KEY-TRANSPORT, CONTENT-ENCRYPTION, ALGORITHM,
      AlgorithmIdentifier
  FROM AlgorithmInformation-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0)
      id-mod-algorithmInformation-02(58)}
  SignatureAlgs, MessageDigestAlgs, KeyAgreementAlgs,
      MessageAuthAlgs, KeyWrapAlgs, ContentEncryptionAlgs,
      KeyTransportAlgs, KeyDerivationAlgs, KeyAgreePublicKeys
  FROM CryptographicMessageSyntaxAlgorithms-2009
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) modules(0) id-mod-cmsalg-2001-02(37) }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part3 : String := "  Certificate, CertificateList, CertificateSerialNumber,
      Name, ATTRIBUTE
  FROM PKIX1Explicit-2009
      { iso(1) identified-organization(3) dod(6) internet(1)
      security(5) mechanisms(5) pkix(7) id-mod(0)
      id-mod-pkix1-explicit-02(51) }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part4 : String := "  AttributeCertificate
  FROM PKIXAttributeCertificate-2009
      { iso(1) identified-organization(3) dod(6) internet(1)
      security(5) mechanisms(5) pkix(7) id-mod(0)
      id-mod-attribute-cert-02(47) }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part5 : String := "  AttributeCertificateV1
  FROM AttributeCertificateVersion1-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5) mechanisms(5) pkix(7) id-mod(0) id-mod-v1AttrCert-02(49) } ;"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part6 : String := "  -- Cryptographic Message Syntax"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part7 : String := "  -- The following are used for version numbers using the ASN.1
  --   idiom \"[[n:\"
  --   Version 1 = PKCS #7
  --   Version 2 = S/MIME V2
  --   Version 3 = RFC 2630
  --   Version 4 = RFC 3369
  --   Version 5 = RFC 3852"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part8 : String := "  CONTENT-TYPE ::= CLASS { &id OBJECT IDENTIFIER UNIQUE, &Type OPTIONAL } WITH SYNTAX { [TYPE &Type] IDENTIFIED BY &id }
  ContentType ::= CONTENT-TYPE.&id
  ContentInfo ::= SEQUENCE {
      contentType        CONTENT-TYPE.
                      &id({ContentSet}),
      content            [0] EXPLICIT CONTENT-TYPE.
                      &Type({ContentSet}{@contentType})}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part9 : String := "  ContentSet CONTENT-TYPE ::= {
      --  Define the set of content types to be recognized.
      ct-Data | ct-SignedData | ct-EncryptedData | ct-EnvelopedData |
      ct-AuthenticatedData | ct-DigestedData, ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part10 : String := "  SignedData ::= SEQUENCE {
      version CMSVersion,
      digestAlgorithms SET OF DigestAlgorithmIdentifier,
      encapContentInfo EncapsulatedContentInfo,
      certificates [0] IMPLICIT CertificateSet OPTIONAL,
      crls [1] IMPLICIT RevocationInfoChoices OPTIONAL,
      signerInfos SignerInfos }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part11 : String := "  SignerInfos ::= SET OF SignerInfo"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part12 : String := "  EncapsulatedContentInfo ::= SEQUENCE {
      eContentType       CONTENT-TYPE.&id({ContentSet}),
      eContent           [0] EXPLICIT OCTET STRING
              ( CONTAINING CONTENT-TYPE.
                  &Type({ContentSet}{@eContentType})) OPTIONAL }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part13 : String := "  SignerInfo ::= SEQUENCE {
      version CMSVersion,
      sid SignerIdentifier,
      digestAlgorithm DigestAlgorithmIdentifier,
      signedAttrs [0] IMPLICIT SignedAttributes OPTIONAL,
      signatureAlgorithm SignatureAlgorithmIdentifier,
      signature SignatureValue,
      unsignedAttrs [1] IMPLICIT Attributes
          {{UnsignedAttributes}} OPTIONAL }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part14 : String := "  SignedAttributes ::= Attributes {{ SignedAttributesSet }}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part15 : String := "  SignerIdentifier ::= CHOICE {
      issuerAndSerialNumber IssuerAndSerialNumber,
      ...,
      [[3: subjectKeyIdentifier [0] SubjectKeyIdentifier ]] }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part16 : String := "  SignedAttributesSet ATTRIBUTE ::=
      { aa-signingTime | aa-messageDigest | aa-contentType, ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part17 : String := "  UnsignedAttributes ATTRIBUTE ::= { aa-countersignature, ... }
  SignatureValue ::= OCTET STRING"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part18 : String := "  EnvelopedData ::= SEQUENCE {
      version CMSVersion,
      originatorInfo [0] IMPLICIT OriginatorInfo OPTIONAL,
      recipientInfos RecipientInfos,
      encryptedContentInfo EncryptedContentInfo,
      ...,
      [[2: unprotectedAttrs [1] IMPLICIT Attributes
          {{ UnprotectedAttributes }} OPTIONAL ]] }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part19 : String := "  OriginatorInfo ::= SEQUENCE {
      certs [0] IMPLICIT CertificateSet OPTIONAL,
      crls [1] IMPLICIT RevocationInfoChoices OPTIONAL }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part20 : String := "  RecipientInfos ::= SET SIZE (1..MAX) OF RecipientInfo"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part21 : String := "  EncryptedContentInfo ::= SEQUENCE {
      contentType        CONTENT-TYPE.&id({ContentSet}),
      contentEncryptionAlgorithm ContentEncryptionAlgorithmIdentifier,
      encryptedContent   [0] IMPLICIT OCTET STRING OPTIONAL }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part22 : String := "  -- If you want to do constraints, you might use:
  -- EncryptedContentInfo ::= SEQUENCE {
  --  contentType        CONTENT-TYPE.&id({ContentSet}),
  --  contentEncryptionAlgorithm ContentEncryptionAlgorithmIdentifier,
  --  encryptedContent   [0] IMPLICIT ENCRYPTED {CONTENT-TYPE.
  --      &Type({ContentSet}{@contentType}) OPTIONAL }
  -- ENCRYPTED {ToBeEncrypted} ::= OCTET STRING ( CONSTRAINED BY
  --        { ToBeEncrypted } )"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part23 : String := "  UnprotectedAttributes ATTRIBUTE ::=  { ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part24 : String := "  RecipientInfo ::= CHOICE {
      ktri           KeyTransRecipientInfo,
      ...,
      [[3: kari  [1] KeyAgreeRecipientInfo ]],
      [[4: kekri [2] KEKRecipientInfo]],
      [[5: pwri  [3] PasswordRecipientInfo,
           ori   [4] OtherRecipientInfo ]] }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part25 : String := "  EncryptedKey ::= OCTET STRING"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part26 : String := "  KeyTransRecipientInfo ::= SEQUENCE {
      version CMSVersion,  -- always set to 0 or 2
      rid RecipientIdentifier,
      keyEncryptionAlgorithm AlgorithmIdentifier
          {KEY-TRANSPORT, {KeyTransportAlgorithmSet}},"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part27 : String := "      encryptedKey EncryptedKey }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part28 : String := "  KeyTransportAlgorithmSet KEY-TRANSPORT ::= { KeyTransportAlgs, ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part29 : String := "  RecipientIdentifier ::= CHOICE {
      issuerAndSerialNumber IssuerAndSerialNumber,
      ...,
      [[2: subjectKeyIdentifier [0] SubjectKeyIdentifier ]] }
  KeyAgreeRecipientInfo ::= SEQUENCE {
      version CMSVersion,  -- always set to 3
      originator [0] EXPLICIT OriginatorIdentifierOrKey,
      ukm [1] EXPLICIT UserKeyingMaterial OPTIONAL,
      keyEncryptionAlgorithm AlgorithmIdentifier
          {KEY-AGREE, {KeyAgreementAlgorithmSet}},
      recipientEncryptedKeys RecipientEncryptedKeys }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part30 : String := "  KeyAgreementAlgorithmSet KEY-AGREE ::= { KeyAgreementAlgs, ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part31 : String := "  OriginatorIdentifierOrKey ::= CHOICE {
      issuerAndSerialNumber IssuerAndSerialNumber,
      subjectKeyIdentifier [0] SubjectKeyIdentifier,
      originatorKey [1] OriginatorPublicKey }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part32 : String := "  OriginatorPublicKey ::= SEQUENCE {
      algorithm AlgorithmIdentifier {PUBLIC-KEY, {OriginatorKeySet}},
      publicKey BIT STRING }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part33 : String := "  OriginatorKeySet PUBLIC-KEY ::= { KeyAgreePublicKeys, ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part34 : String := "  RecipientEncryptedKeys ::= SEQUENCE OF RecipientEncryptedKey"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part35 : String := "  RecipientEncryptedKey ::= SEQUENCE {
      rid KeyAgreeRecipientIdentifier,
      encryptedKey EncryptedKey }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part36 : String := "  KeyAgreeRecipientIdentifier ::= CHOICE {
      issuerAndSerialNumber IssuerAndSerialNumber,
      rKeyId [0] IMPLICIT RecipientKeyIdentifier }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part37 : String := "  RecipientKeyIdentifier ::= SEQUENCE {
      subjectKeyIdentifier SubjectKeyIdentifier,
      date GeneralizedTime OPTIONAL,
      other OtherKeyAttribute OPTIONAL }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part38 : String := "  SubjectKeyIdentifier ::= OCTET STRING"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part39 : String := "  KEKRecipientInfo ::= SEQUENCE {
      version CMSVersion,  -- always set to 4
      kekid KEKIdentifier,
      keyEncryptionAlgorithm KeyEncryptionAlgorithmIdentifier,
      encryptedKey EncryptedKey }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part40 : String := "  KEKIdentifier ::= SEQUENCE {
      keyIdentifier OCTET STRING,
      date GeneralizedTime OPTIONAL,
      other OtherKeyAttribute OPTIONAL }
  PasswordRecipientInfo ::= SEQUENCE {
      version CMSVersion,   -- always set to 0
      keyDerivationAlgorithm [0] KeyDerivationAlgorithmIdentifier
                              OPTIONAL,
      keyEncryptionAlgorithm KeyEncryptionAlgorithmIdentifier,
      encryptedKey EncryptedKey }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part41 : String := "  OTHER-RECIPIENT ::= TYPE-IDENTIFIER"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part42 : String := "  OtherRecipientInfo ::= SEQUENCE {
      oriType    OTHER-RECIPIENT.
              &id({SupportedOtherRecipInfo}),
      oriValue   OTHER-RECIPIENT.
              &Type({SupportedOtherRecipInfo}{@oriType})}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part43 : String := "  SupportedOtherRecipInfo OTHER-RECIPIENT ::= { ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part44 : String := "  DigestedData ::= SEQUENCE {
      version CMSVersion,
      digestAlgorithm DigestAlgorithmIdentifier,
      encapContentInfo EncapsulatedContentInfo,
      digest Digest, ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part45 : String := "  Digest ::= OCTET STRING"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part46 : String := "  EncryptedData ::= SEQUENCE {
      version CMSVersion,
      encryptedContentInfo EncryptedContentInfo,
      ...,
      [[2: unprotectedAttrs [1] IMPLICIT Attributes
          {{UnprotectedAttributes}} OPTIONAL ]] }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part47 : String := "  AuthenticatedData ::= SEQUENCE {
      version CMSVersion,
      originatorInfo [0] IMPLICIT OriginatorInfo OPTIONAL,
      recipientInfos RecipientInfos,
      macAlgorithm MessageAuthenticationCodeAlgorithm,
      digestAlgorithm [1] DigestAlgorithmIdentifier OPTIONAL,
      encapContentInfo EncapsulatedContentInfo,
      authAttrs [2] IMPLICIT AuthAttributes OPTIONAL,
      mac MessageAuthenticationCode,
      unauthAttrs [3] IMPLICIT UnauthAttributes OPTIONAL }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part48 : String := "  AuthAttributes ::= SET SIZE (1..MAX) OF Attribute
      {{AuthAttributeSet}}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part49 : String := "  AuthAttributeSet ATTRIBUTE ::= { aa-contentType | aa-messageDigest
                                       | aa-signingTime, ...}
  MessageAuthenticationCode ::= OCTET STRING"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part50 : String := "  UnauthAttributes ::= SET SIZE (1..MAX) OF Attribute
      {{UnauthAttributeSet}}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part51 : String := "  UnauthAttributeSet ATTRIBUTE ::= {...}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part52 : String := "  --
  --  General algorithm definitions
  --"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part53 : String := "  DigestAlgorithmIdentifier ::= AlgorithmIdentifier
      {DIGEST-ALGORITHM, {DigestAlgorithmSet}}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part54 : String := "  DigestAlgorithmSet DIGEST-ALGORITHM ::= {
      CryptographicMessageSyntaxAlgorithms-2009.MessageDigestAlgs, ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part55 : String := "  SignatureAlgorithmIdentifier ::= AlgorithmIdentifier
      {SIGNATURE-ALGORITHM, {SignatureAlgorithmSet}}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part56 : String := "  SignatureAlgorithmSet SIGNATURE-ALGORITHM ::=
      { SignatureAlgs, ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part57 : String := "  KeyEncryptionAlgorithmIdentifier ::= AlgorithmIdentifier
      {KEY-WRAP, {KeyEncryptionAlgorithmSet}}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part58 : String := "  KeyEncryptionAlgorithmSet KEY-WRAP ::= { KeyWrapAlgs, ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part59 : String := "  ContentEncryptionAlgorithmIdentifier ::= AlgorithmIdentifier
      {CONTENT-ENCRYPTION, {ContentEncryptionAlgorithmSet}}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part60 : String := "  ContentEncryptionAlgorithmSet CONTENT-ENCRYPTION ::=
      { ContentEncryptionAlgs, ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part61 : String := "  MessageAuthenticationCodeAlgorithm ::= AlgorithmIdentifier
      {MAC-ALGORITHM, {MessageAuthenticationCodeAlgorithmSet}}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part62 : String := "  MessageAuthenticationCodeAlgorithmSet MAC-ALGORITHM ::=
      { MessageAuthAlgs, ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part63 : String := "  KeyDerivationAlgorithmIdentifier ::= AlgorithmIdentifier
      {KEY-DERIVATION, {KeyDerivationAlgs, ...}}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part64 : String := "  RevocationInfoChoices ::= SET OF RevocationInfoChoice"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part65 : String := "  RevocationInfoChoice ::= CHOICE {
      crl CertificateList,
      ...,
      [[5: other [1] IMPLICIT OtherRevocationInfoFormat ]] }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part66 : String := "  OTHER-REVOK-INFO ::= TYPE-IDENTIFIER"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part67 : String := "  OtherRevocationInfoFormat ::= SEQUENCE {
      otherRevInfoFormat    OTHER-REVOK-INFO.
              &id({SupportedOtherRevokInfo}),
      otherRevInfo          OTHER-REVOK-INFO.
              &Type({SupportedOtherRevokInfo}{@otherRevInfoFormat})}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part68 : String := "  SupportedOtherRevokInfo OTHER-REVOK-INFO ::= { ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part69 : String := "  CertificateChoices ::= CHOICE {
      certificate Certificate,
      extendedCertificate [0] IMPLICIT ExtendedCertificate,"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part70 : String := "           -- Obsolete
      ...,
      [[3: v1AttrCert [1] IMPLICIT AttributeCertificateV1]],"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part71 : String := "           -- Obsolete
      [[4: v2AttrCert [2] IMPLICIT AttributeCertificateV2]],
      [[5: other      [3] IMPLICIT OtherCertificateFormat]] }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part72 : String := "  AttributeCertificateV2 ::= AttributeCertificate"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part73 : String := "  OTHER-CERT-FMT ::= TYPE-IDENTIFIER"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part74 : String := "  OtherCertificateFormat ::= SEQUENCE {
      otherCertFormat OTHER-CERT-FMT.
              &id({SupportedCertFormats}),
      otherCert       OTHER-CERT-FMT.
              &Type({SupportedCertFormats}{@otherCertFormat})}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part75 : String := "  SupportedCertFormats OTHER-CERT-FMT ::= { ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part76 : String := "  CertificateSet ::= SET OF CertificateChoices"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part77 : String := "  IssuerAndSerialNumber ::= SEQUENCE {
      issuer Name,
      serialNumber CertificateSerialNumber }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part78 : String := "  CMSVersion ::= INTEGER  { v0(0), v1(1), v2(2), v3(3), v4(4), v5(5) }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part79 : String := "  UserKeyingMaterial ::= OCTET STRING"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part80 : String := "  KEY-ATTRIBUTE ::= TYPE-IDENTIFIER"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part81 : String := "  OtherKeyAttribute ::= SEQUENCE {
      keyAttrId  KEY-ATTRIBUTE."

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part82 : String := "              &id({SupportedKeyAttributes}),
      keyAttr    KEY-ATTRIBUTE.
              &Type({SupportedKeyAttributes}{@keyAttrId})}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part83 : String := "  SupportedKeyAttributes KEY-ATTRIBUTE ::= { ... }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part84 : String := "  -- Content Type Object Identifiers"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part85 : String := "  id-ct-contentInfo OBJECT IDENTIFIER ::= { iso(1) member-body(2)
     us(840) rsadsi(113549) pkcs(1) pkcs9(9) smime(16) ct(1) 6 }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part86 : String := "  ct-Data CONTENT-TYPE ::= {IDENTIFIED BY id-data}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part87 : String := "  id-data OBJECT IDENTIFIER ::= { iso(1) member-body(2)
     us(840) rsadsi(113549) pkcs(1) pkcs7(7) 1 }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part88 : String := "  ct-SignedData CONTENT-TYPE ::=
      { TYPE SignedData IDENTIFIED BY id-signedData}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part89 : String := "  id-signedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
     us(840) rsadsi(113549) pkcs(1) pkcs7(7) 2 }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part90 : String := "  ct-EnvelopedData CONTENT-TYPE ::=
      { TYPE EnvelopedData IDENTIFIED BY id-envelopedData}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part91 : String := "  id-envelopedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
     us(840) rsadsi(113549) pkcs(1) pkcs7(7) 3 }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part92 : String := "  ct-DigestedData CONTENT-TYPE ::=
      { TYPE DigestedData IDENTIFIED BY id-digestedData}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part93 : String := "  id-digestedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
     us(840) rsadsi(113549) pkcs(1) pkcs7(7) 5 }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part94 : String := "  ct-EncryptedData CONTENT-TYPE ::=
      { TYPE EncryptedData IDENTIFIED BY id-encryptedData}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part95 : String := "  id-encryptedData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
     us(840) rsadsi(113549) pkcs(1) pkcs7(7) 6 }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part96 : String := "  ct-AuthenticatedData CONTENT-TYPE ::=
      { TYPE AuthenticatedData IDENTIFIED BY id-ct-authData}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part97 : String := "  id-ct-authData OBJECT IDENTIFIER ::= { iso(1) member-body(2)
     us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) ct(1) 2 }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part98 : String := "  --
  -- The CMS Attributes
  --"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part99 : String := "  MessageDigest ::= OCTET STRING"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part100 : String := "  SigningTime  ::= Time"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part101 : String := "  Time ::= CHOICE {
      utcTime UTCTime,
      generalTime GeneralizedTime }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part102 : String := "  Countersignature ::= SignerInfo"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part103 : String := "  -- Attribute Object Identifiers"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part104 : String := "  aa-contentType ATTRIBUTE ::=
      { TYPE ContentType IDENTIFIED BY id-contentType }
  id-contentType OBJECT IDENTIFIER ::= { iso(1) member-body(2)
     us(840) rsadsi(113549) pkcs(1) pkcs9(9) 3 }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part105 : String := "  aa-messageDigest ATTRIBUTE ::=
      { TYPE MessageDigest IDENTIFIED BY id-messageDigest}
  id-messageDigest OBJECT IDENTIFIER ::= { iso(1) member-body(2)
     us(840) rsadsi(113549) pkcs(1) pkcs9(9) 4 }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part106 : String := "  aa-signingTime ATTRIBUTE ::=
      { TYPE SigningTime IDENTIFIED BY id-signingTime }
  id-signingTime OBJECT IDENTIFIER ::= { iso(1) member-body(2)
     us(840) rsadsi(113549) pkcs(1) pkcs9(9) 5 }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part107 : String := "  aa-countersignature ATTRIBUTE ::=
      { TYPE Countersignature IDENTIFIED BY id-countersignature }
  id-countersignature OBJECT IDENTIFIER ::= { iso(1) member-body(2)
     us(840) rsadsi(113549) pkcs(1) pkcs9(9) 6 }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part108 : String := "  --
  -- Obsolete Extended Certificate syntax from PKCS#6
  --"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part109 : String := "  ExtendedCertificateOrCertificate ::= CHOICE {
      certificate Certificate,
      extendedCertificate [0] IMPLICIT ExtendedCertificate }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part110 : String := "  ExtendedCertificate ::= SEQUENCE {
      extendedCertificateInfo ExtendedCertificateInfo,
      signatureAlgorithm SignatureAlgorithmIdentifier,
      signature Signature }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part111 : String := "  ExtendedCertificateInfo ::= SEQUENCE {
      version CMSVersion,
      certificate Certificate,
      attributes UnauthAttributes }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part112 : String := "  Signature ::= BIT STRING"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part113 : String := "  Attribute{ ATTRIBUTE:AttrList } ::= SEQUENCE {
      attrType           ATTRIBUTE.
              &id({AttrList}),
      attrValues         SET OF ATTRIBUTE.
              &Type({AttrList}{@attrType})  }"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part114 : String := "  Attributes { ATTRIBUTE:AttrList } ::=
      SET SIZE (1..MAX) OF Attribute {{ AttrList }}"

/-- (RFC 5911, 6, erratum 2612, erratum 2648, erratum 2665) -/
def CryptographicMessageSyntax_2009.part115 : String := "  END"

/-- All of it. -/
def CryptographicMessageSyntax_2009 : String := "\n\n".intercalate ([CryptographicMessageSyntax_2009.part1, CryptographicMessageSyntax_2009.part2, CryptographicMessageSyntax_2009.part3, CryptographicMessageSyntax_2009.part4, CryptographicMessageSyntax_2009.part5, CryptographicMessageSyntax_2009.part6, CryptographicMessageSyntax_2009.part7, CryptographicMessageSyntax_2009.part8, CryptographicMessageSyntax_2009.part9, CryptographicMessageSyntax_2009.part10, CryptographicMessageSyntax_2009.part11, CryptographicMessageSyntax_2009.part12, CryptographicMessageSyntax_2009.part13, CryptographicMessageSyntax_2009.part14, CryptographicMessageSyntax_2009.part15, CryptographicMessageSyntax_2009.part16, CryptographicMessageSyntax_2009.part17, CryptographicMessageSyntax_2009.part18, CryptographicMessageSyntax_2009.part19, CryptographicMessageSyntax_2009.part20, CryptographicMessageSyntax_2009.part21, CryptographicMessageSyntax_2009.part22, CryptographicMessageSyntax_2009.part23, CryptographicMessageSyntax_2009.part24, CryptographicMessageSyntax_2009.part25, CryptographicMessageSyntax_2009.part26, CryptographicMessageSyntax_2009.part27, CryptographicMessageSyntax_2009.part28, CryptographicMessageSyntax_2009.part29, CryptographicMessageSyntax_2009.part30, CryptographicMessageSyntax_2009.part31, CryptographicMessageSyntax_2009.part32, CryptographicMessageSyntax_2009.part33, CryptographicMessageSyntax_2009.part34, CryptographicMessageSyntax_2009.part35, CryptographicMessageSyntax_2009.part36, CryptographicMessageSyntax_2009.part37, CryptographicMessageSyntax_2009.part38, CryptographicMessageSyntax_2009.part39, CryptographicMessageSyntax_2009.part40, CryptographicMessageSyntax_2009.part41, CryptographicMessageSyntax_2009.part42, CryptographicMessageSyntax_2009.part43, CryptographicMessageSyntax_2009.part44, CryptographicMessageSyntax_2009.part45, CryptographicMessageSyntax_2009.part46, CryptographicMessageSyntax_2009.part47, CryptographicMessageSyntax_2009.part48, CryptographicMessageSyntax_2009.part49, CryptographicMessageSyntax_2009.part50] ++
  [CryptographicMessageSyntax_2009.part51, CryptographicMessageSyntax_2009.part52, CryptographicMessageSyntax_2009.part53, CryptographicMessageSyntax_2009.part54, CryptographicMessageSyntax_2009.part55, CryptographicMessageSyntax_2009.part56, CryptographicMessageSyntax_2009.part57, CryptographicMessageSyntax_2009.part58, CryptographicMessageSyntax_2009.part59, CryptographicMessageSyntax_2009.part60, CryptographicMessageSyntax_2009.part61, CryptographicMessageSyntax_2009.part62, CryptographicMessageSyntax_2009.part63, CryptographicMessageSyntax_2009.part64, CryptographicMessageSyntax_2009.part65, CryptographicMessageSyntax_2009.part66, CryptographicMessageSyntax_2009.part67, CryptographicMessageSyntax_2009.part68, CryptographicMessageSyntax_2009.part69, CryptographicMessageSyntax_2009.part70, CryptographicMessageSyntax_2009.part71, CryptographicMessageSyntax_2009.part72, CryptographicMessageSyntax_2009.part73, CryptographicMessageSyntax_2009.part74, CryptographicMessageSyntax_2009.part75, CryptographicMessageSyntax_2009.part76, CryptographicMessageSyntax_2009.part77, CryptographicMessageSyntax_2009.part78, CryptographicMessageSyntax_2009.part79, CryptographicMessageSyntax_2009.part80, CryptographicMessageSyntax_2009.part81, CryptographicMessageSyntax_2009.part82, CryptographicMessageSyntax_2009.part83, CryptographicMessageSyntax_2009.part84, CryptographicMessageSyntax_2009.part85, CryptographicMessageSyntax_2009.part86, CryptographicMessageSyntax_2009.part87, CryptographicMessageSyntax_2009.part88, CryptographicMessageSyntax_2009.part89, CryptographicMessageSyntax_2009.part90, CryptographicMessageSyntax_2009.part91, CryptographicMessageSyntax_2009.part92, CryptographicMessageSyntax_2009.part93, CryptographicMessageSyntax_2009.part94, CryptographicMessageSyntax_2009.part95, CryptographicMessageSyntax_2009.part96, CryptographicMessageSyntax_2009.part97, CryptographicMessageSyntax_2009.part98, CryptographicMessageSyntax_2009.part99, CryptographicMessageSyntax_2009.part100] ++
  [CryptographicMessageSyntax_2009.part101, CryptographicMessageSyntax_2009.part102, CryptographicMessageSyntax_2009.part103, CryptographicMessageSyntax_2009.part104, CryptographicMessageSyntax_2009.part105, CryptographicMessageSyntax_2009.part106, CryptographicMessageSyntax_2009.part107, CryptographicMessageSyntax_2009.part108, CryptographicMessageSyntax_2009.part109, CryptographicMessageSyntax_2009.part110, CryptographicMessageSyntax_2009.part111, CryptographicMessageSyntax_2009.part112, CryptographicMessageSyntax_2009.part113, CryptographicMessageSyntax_2009.part114, CryptographicMessageSyntax_2009.part115])

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part1 : String := "  CMSFirmwareWrapper-2009
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) modules(0) id-mod-cms-firmware-wrap-02(40) }
  DEFINITIONS IMPLICIT TAGS ::=
  BEGIN
  IMPORTS"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part2 : String := "  OTHER-NAME
  FROM PKIX1Implicit-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-implicit-02(59) }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part3 : String := "  EnvelopedData, CONTENT-TYPE, ATTRIBUTE
  FROM CryptographicMessageSyntax-2009
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) modules(0) id-mod-cms-2004-02(41) };"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part4 : String := "  FirmwareContentTypes CONTENT-TYPE ::= {
          ct-firmwarePackage | ct-firmwareLoadReceipt |
          ct-firmwareLoadError,... }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part5 : String := "  FirmwareSignedAttrs ATTRIBUTE ::= {
          aa-firmwarePackageID | aa-targetHardwareIDs |
          aa-decryptKeyID | aa-implCryptoAlgs | aa-implCompressAlgs |
          aa-communityIdentifiers | aa-firmwarePackageInfo,... }
  FirmwareUnsignedAttrs ATTRIBUTE ::= {
          aa-wrappedFirmwareKey, ... }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part6 : String := "  FirmwareOtherNames OTHER-NAME ::= {
          on-hardwareModuleName, ... }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part7 : String := "  -- Firmware Package Content Type and Object Identifier"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part8 : String := "  ct-firmwarePackage CONTENT-TYPE ::=
          { TYPE FirmwarePkgData IDENTIFIED BY id-ct-firmwarePackage }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part9 : String := "  id-ct-firmwarePackage OBJECT IDENTIFIER ::= {
      iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
      smime(16) ct(1) 16 }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part10 : String := "  FirmwarePkgData ::= OCTET STRING"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part11 : String := "  -- Firmware Package Signed Attributes and Object Identifiers"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part12 : String := "  aa-firmwarePackageID ATTRIBUTE ::=
      { TYPE FirmwarePackageIdentifier IDENTIFIED BY
          id-aa-firmwarePackageID }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part13 : String := "  id-aa-firmwarePackageID OBJECT IDENTIFIER ::= {
      iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
      smime(16) aa(2) 35 }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part14 : String := "  FirmwarePackageIdentifier ::= SEQUENCE {
      name PreferredOrLegacyPackageIdentifier,
      stale PreferredOrLegacyStalePackageIdentifier OPTIONAL }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part15 : String := "  PreferredOrLegacyPackageIdentifier ::= CHOICE {
      preferred PreferredPackageIdentifier,
      legacy OCTET STRING }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part16 : String := "  PreferredPackageIdentifier ::= SEQUENCE {
      fwPkgID OBJECT IDENTIFIER,
      verNum INTEGER (0..MAX) }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part17 : String := "  PreferredOrLegacyStalePackageIdentifier ::= CHOICE {
      preferredStaleVerNum INTEGER (0..MAX),
      legacyStaleVersion OCTET STRING }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part18 : String := "  aa-targetHardwareIDs ATTRIBUTE ::="

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part19 : String := "      { TYPE TargetHardwareIdentifiers IDENTIFIED BY
          id-aa-targetHardwareIDs }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part20 : String := "  id-aa-targetHardwareIDs OBJECT IDENTIFIER ::= {
      iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
      smime(16) aa(2) 36 }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part21 : String := "  TargetHardwareIdentifiers ::= SEQUENCE OF OBJECT IDENTIFIER"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part22 : String := "  aa-decryptKeyID ATTRIBUTE ::=
          { TYPE DecryptKeyIdentifier IDENTIFIED BY id-aa-decryptKeyID}"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part23 : String := "  id-aa-decryptKeyID OBJECT IDENTIFIER ::= {
      iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
      smime(16) aa(2) 37 }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part24 : String := "  DecryptKeyIdentifier ::= OCTET STRING"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part25 : String := "  aa-implCryptoAlgs ATTRIBUTE ::=
      { TYPE ImplementedCryptoAlgorithms IDENTIFIED BY
          id-aa-implCryptoAlgs }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part26 : String := "  id-aa-implCryptoAlgs OBJECT IDENTIFIER ::= {
      iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
      smime(16) aa(2) 38 }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part27 : String := "  ImplementedCryptoAlgorithms ::= SEQUENCE OF OBJECT IDENTIFIER"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part28 : String := "  aa-implCompressAlgs ATTRIBUTE ::=
      { TYPE ImplementedCompressAlgorithms IDENTIFIED BY
          id-aa-implCompressAlgs }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part29 : String := "  id-aa-implCompressAlgs OBJECT IDENTIFIER ::= {
      iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
      smime(16) aa(2) 43 }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part30 : String := "  ImplementedCompressAlgorithms ::= SEQUENCE OF OBJECT IDENTIFIER"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part31 : String := "  aa-communityIdentifiers ATTRIBUTE ::=
      { TYPE CommunityIdentifiers IDENTIFIED BY
          id-aa-communityIdentifiers }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part32 : String := "  id-aa-communityIdentifiers OBJECT IDENTIFIER ::= {
      iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
      smime(16) aa(2) 40 }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part33 : String := "  CommunityIdentifiers ::= SEQUENCE OF CommunityIdentifier
  CommunityIdentifier ::= CHOICE {
      communityOID OBJECT IDENTIFIER,
      hwModuleList HardwareModules }
  HardwareModules ::= SEQUENCE {
      hwType OBJECT IDENTIFIER,
      hwSerialEntries SEQUENCE OF HardwareSerialEntry }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part34 : String := "  HardwareSerialEntry ::= CHOICE {
      all NULL,
      single OCTET STRING,
      block SEQUENCE {
          low OCTET STRING,
          high OCTET STRING
      }
  }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part35 : String := "  aa-firmwarePackageInfo ATTRIBUTE ::=
      { TYPE FirmwarePackageInfo IDENTIFIED BY
          id-aa-firmwarePackageInfo }
  id-aa-firmwarePackageInfo OBJECT IDENTIFIER ::= {
      iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
      smime(16) aa(2) 42 }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part36 : String := "  FirmwarePackageInfo ::= SEQUENCE {
      fwPkgType INTEGER OPTIONAL,
      dependencies SEQUENCE OF
      PreferredOrLegacyPackageIdentifier OPTIONAL }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part37 : String := "  -- Firmware Package Unsigned Attributes and Object Identifiers"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part38 : String := "  aa-wrappedFirmwareKey ATTRIBUTE ::=
      { TYPE WrappedFirmwareKey IDENTIFIED BY
          id-aa-wrappedFirmwareKey }
  id-aa-wrappedFirmwareKey OBJECT IDENTIFIER ::= {
      iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
      smime(16) aa(2) 39 }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part39 : String := "  WrappedFirmwareKey ::= EnvelopedData"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part40 : String := "  -- Firmware Package Load Receipt Content Type and Object Identifier"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part41 : String := "  ct-firmwareLoadReceipt CONTENT-TYPE ::=
      { TYPE FirmwarePackageLoadReceipt IDENTIFIED BY
          id-ct-firmwareLoadReceipt }
  id-ct-firmwareLoadReceipt OBJECT IDENTIFIER ::= {
      iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
      smime(16) ct(1) 17 }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part42 : String := "  FirmwarePackageLoadReceipt ::= SEQUENCE {
      version FWReceiptVersion DEFAULT v1,
      hwType OBJECT IDENTIFIER,
      hwSerialNum OCTET STRING,
      fwPkgName PreferredOrLegacyPackageIdentifier,
      trustAnchorKeyID OCTET STRING OPTIONAL,
      decryptKeyID [1] OCTET STRING OPTIONAL }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part43 : String := "  FWReceiptVersion ::= INTEGER { v1(1) }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part44 : String := "  -- Firmware Package Load Error Report Content Type
  -- and Object Identifier"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part45 : String := "  ct-firmwareLoadError CONTENT-TYPE ::=
      { TYPE FirmwarePackageLoadError
          IDENTIFIED BY id-ct-firmwareLoadError }
  id-ct-firmwareLoadError OBJECT IDENTIFIER ::= {
      iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
      smime(16) ct(1) 18 }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part46 : String := "  FirmwarePackageLoadError ::= SEQUENCE {
      version FWErrorVersion DEFAULT v1,
      hwType OBJECT IDENTIFIER,
      hwSerialNum OCTET STRING,
      errorCode FirmwarePackageLoadErrorCode,
      vendorErrorCode VendorLoadErrorCode OPTIONAL,
      fwPkgName PreferredOrLegacyPackageIdentifier OPTIONAL,
      config [1] SEQUENCE OF CurrentFWConfig OPTIONAL }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part47 : String := "  FWErrorVersion ::= INTEGER { v1(1) }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part48 : String := "  CurrentFWConfig ::= SEQUENCE {
      fwPkgType INTEGER OPTIONAL,
      fwPkgName PreferredOrLegacyPackageIdentifier }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part49 : String := "  FirmwarePackageLoadErrorCode ::= ENUMERATED {
      decodeFailure                (1),
      badContentInfo               (2),
      badSignedData                (3),
      badEncapContent              (4),
      badCertificate               (5),
      badSignerInfo                (6),
      badSignedAttrs               (7),
      badUnsignedAttrs             (8),
      missingContent               (9),
      noTrustAnchor               (10),
      notAuthorized               (11),
      badDigestAlgorithm          (12),
      badSignatureAlgorithm       (13),
      unsupportedKeySize          (14),
      signatureFailure            (15),
      contentTypeMismatch         (16),
      badEncryptedData            (17),
      unprotectedAttrsPresent     (18),
      badEncryptContent           (19),
      badEncryptAlgorithm         (20),
      missingCiphertext           (21),
      noDecryptKey                (22),
      decryptFailure              (23),
      badCompressAlgorithm        (24),
      missingCompressedContent    (25),
      decompressFailure           (26),
      wrongHardware               (27),
      stalePackage                (28),
      notInCommunity              (29),
      unsupportedPackageType      (30),
      missingDependency           (31),
      wrongDependencyVersion      (32),
      insufficientMemory          (33),
      badFirmware                 (34),
      unsupportedParameters       (35),
      breaksDependency            (36),
      otherError                  (99) }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part50 : String := "  VendorLoadErrorCode ::= INTEGER"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part51 : String := "  -- Other Name syntax for Hardware Module Name"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part52 : String := "  on-hardwareModuleName OTHER-NAME ::=
          { HardwareModuleName IDENTIFIED BY id-on-hardwareModuleName }
  id-on-hardwareModuleName OBJECT IDENTIFIER ::= {
      iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) on(8) 4 }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part53 : String := "  HardwareModuleName ::= SEQUENCE {
      hwType OBJECT IDENTIFIER,
      hwSerialNum OCTET STRING }"

/-- (RFC 5911, 7) -/
def CMSFirmwareWrapper_2009.part54 : String := "  END"

/-- All of it. -/
def CMSFirmwareWrapper_2009 : String := "\n\n".intercalate ([CMSFirmwareWrapper_2009.part1, CMSFirmwareWrapper_2009.part2, CMSFirmwareWrapper_2009.part3, CMSFirmwareWrapper_2009.part4, CMSFirmwareWrapper_2009.part5, CMSFirmwareWrapper_2009.part6, CMSFirmwareWrapper_2009.part7, CMSFirmwareWrapper_2009.part8, CMSFirmwareWrapper_2009.part9, CMSFirmwareWrapper_2009.part10, CMSFirmwareWrapper_2009.part11, CMSFirmwareWrapper_2009.part12, CMSFirmwareWrapper_2009.part13, CMSFirmwareWrapper_2009.part14, CMSFirmwareWrapper_2009.part15, CMSFirmwareWrapper_2009.part16, CMSFirmwareWrapper_2009.part17, CMSFirmwareWrapper_2009.part18, CMSFirmwareWrapper_2009.part19, CMSFirmwareWrapper_2009.part20, CMSFirmwareWrapper_2009.part21, CMSFirmwareWrapper_2009.part22, CMSFirmwareWrapper_2009.part23, CMSFirmwareWrapper_2009.part24, CMSFirmwareWrapper_2009.part25, CMSFirmwareWrapper_2009.part26, CMSFirmwareWrapper_2009.part27, CMSFirmwareWrapper_2009.part28, CMSFirmwareWrapper_2009.part29, CMSFirmwareWrapper_2009.part30, CMSFirmwareWrapper_2009.part31, CMSFirmwareWrapper_2009.part32, CMSFirmwareWrapper_2009.part33, CMSFirmwareWrapper_2009.part34, CMSFirmwareWrapper_2009.part35, CMSFirmwareWrapper_2009.part36, CMSFirmwareWrapper_2009.part37, CMSFirmwareWrapper_2009.part38, CMSFirmwareWrapper_2009.part39, CMSFirmwareWrapper_2009.part40, CMSFirmwareWrapper_2009.part41, CMSFirmwareWrapper_2009.part42, CMSFirmwareWrapper_2009.part43, CMSFirmwareWrapper_2009.part44, CMSFirmwareWrapper_2009.part45, CMSFirmwareWrapper_2009.part46, CMSFirmwareWrapper_2009.part47, CMSFirmwareWrapper_2009.part48, CMSFirmwareWrapper_2009.part49, CMSFirmwareWrapper_2009.part50] ++
  [CMSFirmwareWrapper_2009.part51, CMSFirmwareWrapper_2009.part52, CMSFirmwareWrapper_2009.part53, CMSFirmwareWrapper_2009.part54])

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part1 : String := "   ERS {iso(1) identified-organization(3) dod(6) internet(1)
       security(5) mechanisms(5) ltans(11) id-mod(0) id-mod-ers(1)
       id-mod-ers-v1(1) }
   DEFINITIONS IMPLICIT TAGS ::=
   BEGIN
   IMPORTS"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part2 : String := "   AttributeSet{}, ATTRIBUTE
   FROM PKIX-CommonTypes
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0) id-mod-pkixCommon-02(57) }"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part3 : String := "   AlgorithmIdentifier{}, ALGORITHM, DIGEST-ALGORITHM
   FROM AlgorithmInformation-2009
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) pkix(7) id-mod(0)
       id-mod-algorithmInformation-02(58)}"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part4 : String := "   ContentInfo
   FROM CryptographicMessageSyntax-2009
       {iso(1) member-body(2) us(840) rsadsi(113549)
       pkcs(1) pkcs-9(9) smime(16) modules(0) id-mod-cms-2004-02(41)};"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part5 : String := "   aa-er-Internal ATTRIBUTE ::=
       { TYPE EvidenceRecord IDENTIFIED BY id-aa-er-internal }
   id-aa-er-internal OBJECT IDENTIFIER ::=
       { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
       smime(16) id-aa(2) 49 }"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part6 : String := "   aa-er-External ATTRIBUTE ::=
       { TYPE EvidenceRecord IDENTIFIED BY id-aa-er-external }
   id-aa-er-external OBJECT IDENTIFIER ::=
       { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
       smime(16) id-aa(2) 50 }"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part7 : String := "   ltans OBJECT IDENTIFIER ::=
       {iso(1) identified-organization(3) dod(6) internet(1) security(5)
       mechanisms(5) ltans(11) }"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part8 : String := "   EvidenceRecord ::= SEQUENCE {
       version                   INTEGER { v1(1) } ,
       digestAlgorithms          SEQUENCE OF AlgorithmIdentifier
                                     {DIGEST-ALGORITHM, {...}},
       cryptoInfos               [0] CryptoInfos OPTIONAL,
       encryptionInfo            [1] EncryptionInfo OPTIONAL,
       archiveTimeStampSequence  ArchiveTimeStampSequence"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part9 : String := "   }"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part10 : String := "   CryptoInfos ::= SEQUENCE SIZE (1..MAX) OF AttributeSet{{...}}"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part11 : String := "   ArchiveTimeStampSequence ::= SEQUENCE OF ArchiveTimeStampChain
   ArchiveTimeStampChain    ::= SEQUENCE OF ArchiveTimeStamp"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part12 : String := "   ArchiveTimeStamp ::= SEQUENCE {
      digestAlgorithm [0] AlgorithmIdentifier{DIGEST-ALGORITHM, {...}}
                              OPTIONAL,
      attributes      [1] Attributes OPTIONAL,
      reducedHashtree [2] SEQUENCE OF PartialHashtree OPTIONAL,
      timeStamp       ContentInfo
   }"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part13 : String := "   PartialHashtree ::= SEQUENCE OF OCTET STRING"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part14 : String := "   Attributes ::= SET SIZE (1..MAX) OF AttributeSet{{...}}"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part15 : String := "   EncryptionInfo       ::=     SEQUENCE {
       encryptionInfoType   ENCINFO-TYPE.
                                &id({SupportedEncryptionAlgorithms}),
       encryptionInfoValue  ENCINFO-TYPE.
                                &Type({SupportedEncryptionAlgorithms}
                                    {@encryptionInfoType})
   }"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part16 : String := "   ENCINFO-TYPE ::= TYPE-IDENTIFIER"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part17 : String := "   SupportedEncryptionAlgorithms ENCINFO-TYPE ::= {...}"

/-- (RFC 5911, 8, erratum 3128) -/
def ERS.part18 : String := "   END"

/-- All of it. -/
def ERS : String := "\n\n".intercalate ([ERS.part1, ERS.part2, ERS.part3, ERS.part4, ERS.part5, ERS.part6, ERS.part7, ERS.part8, ERS.part9, ERS.part10, ERS.part11, ERS.part12, ERS.part13, ERS.part14, ERS.part15, ERS.part16, ERS.part17, ERS.part18])

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part1 : String := "  ExtendedSecurityServices-2009
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) modules(0) id-mod-ess-2006-02(42) }
  DEFINITIONS IMPLICIT TAGS ::=
  BEGIN
  IMPORTS"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part2 : String := "  AttributeSet{}, ATTRIBUTE, SECURITY-CATEGORY, SecurityCategory{}
  FROM PKIX-CommonTypes-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkixCommon-02(57) }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part3 : String := "  AlgorithmIdentifier{}, ALGORITHM, DIGEST-ALGORITHM
  FROM AlgorithmInformation-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0)
      id-mod-algorithmInformation-02(58)}"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part4 : String := "  ContentType, IssuerAndSerialNumber, SubjectKeyIdentifier,
      CONTENT-TYPE
  FROM CryptographicMessageSyntax-2009
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) modules(0) id-mod-cms-2004-02(41) }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part5 : String := "  CertificateSerialNumber
  FROM PKIX1Explicit-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-explicit-02(51) }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part6 : String := "  PolicyInformation, GeneralNames
  FROM PKIX1Implicit-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-implicit-02(59)}"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part7 : String := "  mda-sha256
  FROM PKIX1-PSS-OAEP-Algorithms-2009
       { iso(1) identified-organization(3) dod(6)
         internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
         id-mod-pkix1-rsa-pkalgs-02(54) } ;"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part8 : String := "  EssSignedAttributes ATTRIBUTE ::= {
      aa-receiptRequest | aa-contentIdentifier | aa-contentHint |
      aa-msgSigDigest | aa-contentReference | aa-securityLabel |
      aa-equivalentLabels | aa-mlExpandHistory | aa-signingCertificate |
      aa-signingCertificateV2, ... }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part9 : String := "  EssContentTypes CONTENT-TYPE ::= { ct-receipt, ... }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part10 : String := "  -- Extended Security Services
  -- The construct \"SEQUENCE SIZE (1..MAX) OF\" appears in several ASN.1
  -- constructs in this module.  A valid ASN.1 SEQUENCE can have zero or
  -- more entries.  The SIZE (1..MAX) construct constrains the SEQUENCE
  -- to have at least one entry.  MAX indicates the upper bound is
  -- unspecified.  Implementations are free to choose an upper bound
  -- that suits their environment."

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part11 : String := "  -- Section 2.7
  aa-receiptRequest ATTRIBUTE ::=
      { TYPE ReceiptRequest IDENTIFIED BY id-aa-receiptRequest}"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part12 : String := "  ReceiptRequest ::= SEQUENCE {
      signedContentIdentifier ContentIdentifier,
      receiptsFrom ReceiptsFrom,
      receiptsTo SEQUENCE SIZE (1..ub-receiptsTo) OF GeneralNames
  }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part13 : String := "  ub-receiptsTo INTEGER ::= 16"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part14 : String := "  aa-contentIdentifier ATTRIBUTE ::=
      { TYPE ContentIdentifier IDENTIFIED BY id-aa-contentIdentifier}
  id-aa-receiptRequest OBJECT IDENTIFIER ::=
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) id-aa(2) 1}"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part15 : String := "  ContentIdentifier ::= OCTET STRING"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part16 : String := "  id-aa-contentIdentifier OBJECT IDENTIFIER ::= { iso(1) member-body(2)
      us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) id-aa(2) 7}"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part17 : String := "  ct-receipt CONTENT-TYPE ::=
      { TYPE Receipt IDENTIFIED BY id-ct-receipt }
  id-ct-receipt OBJECT IDENTIFIER ::=
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) id-ct(1) 1}"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part18 : String := "  ReceiptsFrom ::= CHOICE {
      allOrFirstTier [0] AllOrFirstTier,"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part19 : String := "          -- formerly \"allOrNone [0]AllOrNone\"
      receiptList [1] SEQUENCE OF GeneralNames }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part20 : String := "  AllOrFirstTier ::= INTEGER { -- Formerly AllOrNone
      allReceipts (0),
      firstTierRecipients (1) }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part21 : String := "  -- Section 2.8"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part22 : String := "  Receipt ::= SEQUENCE {
      version                   ESSVersion,
      contentType               ContentType,
      signedContentIdentifier   ContentIdentifier,
      originatorSignatureValue  OCTET STRING
  }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part23 : String := "  ESSVersion ::= INTEGER  { v1(1) }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part24 : String := "  -- Section 2.9"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part25 : String := "  aa-contentHint ATTRIBUTE ::=
      { TYPE ContentHints IDENTIFIED BY id-aa-contentHint }
  id-aa-contentHint OBJECT IDENTIFIER ::=
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) id-aa(2) 4}"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part26 : String := "  ContentHints ::= SEQUENCE {
      contentDescription UTF8String (SIZE (1..MAX)) OPTIONAL,
      contentType ContentType }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part27 : String := "  -- Section 2.10"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part28 : String := "  aa-msgSigDigest ATTRIBUTE ::=
      { TYPE MsgSigDigest IDENTIFIED BY id-aa-msgSigDigest }
  id-aa-msgSigDigest OBJECT IDENTIFIER ::= { iso(1) member-body(2)
      us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) id-aa(2) 5}"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part29 : String := "  MsgSigDigest ::= OCTET STRING"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part30 : String := "  -- Section 2.11"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part31 : String := "  aa-contentReference ATTRIBUTE ::=
      { TYPE ContentReference IDENTIFIED BY id-aa-contentReference }
  id-aa-contentReference OBJECT IDENTIFIER ::=
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) id-aa(2) 10 }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part32 : String := "  ContentReference ::= SEQUENCE {
      contentType ContentType,
      signedContentIdentifier ContentIdentifier,
      originatorSignatureValue OCTET STRING }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part33 : String := "  -- Section 3.2"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part34 : String := "  aa-securityLabel ATTRIBUTE ::=
      { TYPE ESSSecurityLabel IDENTIFIED BY id-aa-securityLabel }
  id-aa-securityLabel OBJECT IDENTIFIER ::=
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) id-aa(2) 2}"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part35 : String := "  ESSSecurityLabel ::= SET {
      security-policy-identifier SecurityPolicyIdentifier,
      security-classification SecurityClassification OPTIONAL,
      privacy-mark ESSPrivacyMark OPTIONAL,
      security-categories SecurityCategories OPTIONAL }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part36 : String := "  SecurityPolicyIdentifier ::= OBJECT IDENTIFIER"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part37 : String := "  SecurityClassification ::= INTEGER {
      unmarked (0),
      unclassified (1),
      restricted (2),
      confidential (3),
      secret (4),
      top-secret (5)
  } (0..ub-integer-options)"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part38 : String := "  ub-integer-options INTEGER ::= 256"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part39 : String := "  ESSPrivacyMark ::= CHOICE {
      pString      PrintableString (SIZE (1..ub-privacy-mark-length)),
      utf8String   UTF8String (SIZE (1..MAX))
  }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part40 : String := "  ub-privacy-mark-length INTEGER ::= 128"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part41 : String := "  SecurityCategories ::=
      SET SIZE (1..ub-security-categories) OF SecurityCategory
          {{SupportedSecurityCategories}}"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part42 : String := "  ub-security-categories INTEGER ::= 64"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part43 : String := "  SupportedSecurityCategories SECURITY-CATEGORY ::= { ... }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part44 : String := "  -- Section 3.4"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part45 : String := "  aa-equivalentLabels ATTRIBUTE ::=
      { TYPE EquivalentLabels IDENTIFIED BY id-aa-equivalentLabels }
  id-aa-equivalentLabels OBJECT IDENTIFIER ::=
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) id-aa(2) 9}"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part46 : String := "  EquivalentLabels ::= SEQUENCE OF ESSSecurityLabel"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part47 : String := "  -- Section 4.4"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part48 : String := "  aa-mlExpandHistory ATTRIBUTE ::=
      { TYPE MLExpansionHistory IDENTIFIED BY id-aa-mlExpandHistory }
  id-aa-mlExpandHistory OBJECT IDENTIFIER ::=
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) id-aa(2) 3 }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part49 : String := "  MLExpansionHistory ::= SEQUENCE
      SIZE (1..ub-ml-expansion-history) OF MLData"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part50 : String := "  ub-ml-expansion-history INTEGER ::= 64"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part51 : String := "  MLData ::= SEQUENCE {
      mailListIdentifier EntityIdentifier,
      expansionTime GeneralizedTime,
      mlReceiptPolicy MLReceiptPolicy OPTIONAL }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part52 : String := "  EntityIdentifier ::= CHOICE {
      issuerAndSerialNumber IssuerAndSerialNumber,
      subjectKeyIdentifier SubjectKeyIdentifier }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part53 : String := "  MLReceiptPolicy ::= CHOICE {
      none         [0] NULL,
      insteadOf    [1] SEQUENCE SIZE (1..MAX) OF GeneralNames,
      inAdditionTo [2] SEQUENCE SIZE (1..MAX) OF GeneralNames }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part54 : String := "  -- Section 5.4"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part55 : String := "  aa-signingCertificate ATTRIBUTE ::=
      { TYPE SigningCertificate IDENTIFIED BY
          id-aa-signingCertificate }
  id-aa-signingCertificate OBJECT IDENTIFIER ::=
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
      smime(16) id-aa(2) 12 }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part56 : String := "  SigningCertificate ::=  SEQUENCE {
      certs        SEQUENCE OF ESSCertID,
      policies     SEQUENCE OF PolicyInformation OPTIONAL
  }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part57 : String := "  aa-signingCertificateV2 ATTRIBUTE ::=
      { TYPE SigningCertificateV2 IDENTIFIED BY
          id-aa-signingCertificateV2 }
  id-aa-signingCertificateV2 OBJECT IDENTIFIER ::=
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs9(9)
      smime(16) id-aa(2) 47 }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part58 : String := "  SigningCertificateV2 ::=  SEQUENCE {
      certs        SEQUENCE OF ESSCertIDv2,
      policies     SEQUENCE OF PolicyInformation OPTIONAL
  }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part59 : String := "  HashAlgorithm ::= AlgorithmIdentifier{DIGEST-ALGORITHM,
                        {mda-sha256, ...}}"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part60 : String := "  ESSCertIDv2 ::= SEQUENCE {
      hashAlgorithm    HashAlgorithm
                          DEFAULT { algorithm mda-sha256.&id },"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part61 : String := "      certHash        Hash,
      issuerSerial    IssuerSerial OPTIONAL
  }
  ESSCertID ::=  SEQUENCE {
      certHash        Hash,
      issuerSerial    IssuerSerial OPTIONAL
  }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part62 : String := "  Hash ::= OCTET STRING"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part63 : String := "  IssuerSerial ::= SEQUENCE {
      issuer          GeneralNames,
      serialNumber    CertificateSerialNumber
  }"

/-- (RFC 5911, 9) -/
def ExtendedSecurityServices_2009.part64 : String := "  END"

/-- All of it. -/
def ExtendedSecurityServices_2009 : String := "\n\n".intercalate ([ExtendedSecurityServices_2009.part1, ExtendedSecurityServices_2009.part2, ExtendedSecurityServices_2009.part3, ExtendedSecurityServices_2009.part4, ExtendedSecurityServices_2009.part5, ExtendedSecurityServices_2009.part6, ExtendedSecurityServices_2009.part7, ExtendedSecurityServices_2009.part8, ExtendedSecurityServices_2009.part9, ExtendedSecurityServices_2009.part10, ExtendedSecurityServices_2009.part11, ExtendedSecurityServices_2009.part12, ExtendedSecurityServices_2009.part13, ExtendedSecurityServices_2009.part14, ExtendedSecurityServices_2009.part15, ExtendedSecurityServices_2009.part16, ExtendedSecurityServices_2009.part17, ExtendedSecurityServices_2009.part18, ExtendedSecurityServices_2009.part19, ExtendedSecurityServices_2009.part20, ExtendedSecurityServices_2009.part21, ExtendedSecurityServices_2009.part22, ExtendedSecurityServices_2009.part23, ExtendedSecurityServices_2009.part24, ExtendedSecurityServices_2009.part25, ExtendedSecurityServices_2009.part26, ExtendedSecurityServices_2009.part27, ExtendedSecurityServices_2009.part28, ExtendedSecurityServices_2009.part29, ExtendedSecurityServices_2009.part30, ExtendedSecurityServices_2009.part31, ExtendedSecurityServices_2009.part32, ExtendedSecurityServices_2009.part33, ExtendedSecurityServices_2009.part34, ExtendedSecurityServices_2009.part35, ExtendedSecurityServices_2009.part36, ExtendedSecurityServices_2009.part37, ExtendedSecurityServices_2009.part38, ExtendedSecurityServices_2009.part39, ExtendedSecurityServices_2009.part40, ExtendedSecurityServices_2009.part41, ExtendedSecurityServices_2009.part42, ExtendedSecurityServices_2009.part43, ExtendedSecurityServices_2009.part44, ExtendedSecurityServices_2009.part45, ExtendedSecurityServices_2009.part46, ExtendedSecurityServices_2009.part47, ExtendedSecurityServices_2009.part48, ExtendedSecurityServices_2009.part49, ExtendedSecurityServices_2009.part50] ++
  [ExtendedSecurityServices_2009.part51, ExtendedSecurityServices_2009.part52, ExtendedSecurityServices_2009.part53, ExtendedSecurityServices_2009.part54, ExtendedSecurityServices_2009.part55, ExtendedSecurityServices_2009.part56, ExtendedSecurityServices_2009.part57, ExtendedSecurityServices_2009.part58, ExtendedSecurityServices_2009.part59, ExtendedSecurityServices_2009.part60, ExtendedSecurityServices_2009.part61, ExtendedSecurityServices_2009.part62, ExtendedSecurityServices_2009.part63, ExtendedSecurityServices_2009.part64])

/-- (RFC 5911, 10) -/
def CMS_AuthEnvelopedData_2009.part1 : String := "   CMS-AuthEnvelopedData-2009
       {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
       smime(16) modules(0) id-mod-cms-authEnvelopedData-02(43)}
   DEFINITIONS IMPLICIT TAGS ::=
   BEGIN
   IMPORTS"

/-- (RFC 5911, 10) -/
def CMS_AuthEnvelopedData_2009.part2 : String := "   AuthAttributes, CMSVersion, EncryptedContentInfo,
       MessageAuthenticationCode, OriginatorInfo, RecipientInfos,
       UnauthAttributes, CONTENT-TYPE
   FROM CryptographicMessageSyntax-2009
       {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
       smime(16) modules(0) id-mod-cms-2004-02(41)} ;"

/-- (RFC 5911, 10) -/
def CMS_AuthEnvelopedData_2009.part3 : String := "   ContentTypes CONTENT-TYPE ::= {ct-authEnvelopedData, ... }"

/-- (RFC 5911, 10) -/
def CMS_AuthEnvelopedData_2009.part4 : String := "   ct-authEnvelopedData CONTENT-TYPE ::= { TYPE
      AuthEnvelopedData IDENTIFIED BY id-ct-authEnvelopedData
   }"

/-- (RFC 5911, 10) -/
def CMS_AuthEnvelopedData_2009.part5 : String := "   id-ct-authEnvelopedData OBJECT IDENTIFIER ::=
       {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
       smime(16) ct(1) 23}"

/-- (RFC 5911, 10) -/
def CMS_AuthEnvelopedData_2009.part6 : String := "   AuthEnvelopedData ::= SEQUENCE {
       version CMSVersion,
       originatorInfo [0] IMPLICIT OriginatorInfo OPTIONAL,
       recipientInfos RecipientInfos,
       authEncryptedContentInfo EncryptedContentInfo,
       authAttrs [1] IMPLICIT AuthAttributes OPTIONAL,
       mac MessageAuthenticationCode,
       unauthAttrs [2] IMPLICIT UnauthAttributes OPTIONAL
   }"

/-- (RFC 5911, 10) -/
def CMS_AuthEnvelopedData_2009.part7 : String := "   END"

/-- All of it. -/
def CMS_AuthEnvelopedData_2009 : String := "\n\n".intercalate ([CMS_AuthEnvelopedData_2009.part1, CMS_AuthEnvelopedData_2009.part2, CMS_AuthEnvelopedData_2009.part3, CMS_AuthEnvelopedData_2009.part4, CMS_AuthEnvelopedData_2009.part5, CMS_AuthEnvelopedData_2009.part6, CMS_AuthEnvelopedData_2009.part7])

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part1 : String := "  CMS-AES-CCM-and-AES-GCM-2009
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
      pkcs-9(9) smime(16) modules(0) id-mod-cms-aes-ccm-gcm-02(44) }
  DEFINITIONS IMPLICIT TAGS ::=
  BEGIN
  EXPORTS ALL;
  IMPORTS"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part2 : String := "  CONTENT-ENCRYPTION, SMIME-CAPS
  FROM AlgorithmInformation-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0)
      id-mod-algorithmInformation-02(58)};"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part3 : String := "  --  Add this algorithm set to include all of the algorithms defined in
  --      this document"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part4 : String := "  ContentEncryptionAlgs CONTENT-ENCRYPTION ::= {
     cea-aes128-CCM | cea-aes192-CCM | cea-aes256-CCM |
     cea-aes128-GCM | cea-aes192-GCM | cea-aes256-GCM, ... }"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part5 : String := "  SMimeCaps SMIME-CAPS ::= {
     cea-aes128-CCM.&smimeCaps |
     cea-aes192-CCM.&smimeCaps |
     cea-aes256-CCM.&smimeCaps |
     cea-aes128-GCM.&smimeCaps |
     cea-aes192-GCM.&smimeCaps |
     cea-aes256-GCM.&smimeCaps,
     ...
  }"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part6 : String := "  --  Defining objects"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part7 : String := "  aes OBJECT IDENTIFIER ::= { joint-iso-itu-t(2) country(16) us(840)
      organization(1) gov(101) csor(3) nistAlgorithms(4) 1 }"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part8 : String := "  cea-aes128-CCM CONTENT-ENCRYPTION ::= {
          IDENTIFIER id-aes128-CCM
          PARAMS TYPE CCMParameters ARE required
          SMIME-CAPS { IDENTIFIED BY id-aes128-CCM }
  }
  id-aes128-CCM OBJECT IDENTIFIER ::= { aes 7 }"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part9 : String := "  cea-aes192-CCM CONTENT-ENCRYPTION ::= {
          IDENTIFIER id-aes192-CCM
          PARAMS TYPE CCMParameters ARE required
          SMIME-CAPS { IDENTIFIED BY id-aes192-CCM }
  }
  id-aes192-CCM OBJECT IDENTIFIER ::= { aes 27 }"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part10 : String := "  cea-aes256-CCM CONTENT-ENCRYPTION ::= {
          IDENTIFIER id-aes256-CCM
          PARAMS TYPE CCMParameters ARE required
          SMIME-CAPS { IDENTIFIED BY id-aes256-CCM }
  }
  id-aes256-CCM OBJECT IDENTIFIER ::= { aes 47 }"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part11 : String := "  cea-aes128-GCM CONTENT-ENCRYPTION ::= {
          IDENTIFIER id-aes128-GCM
          PARAMS TYPE GCMParameters ARE required
          SMIME-CAPS { IDENTIFIED BY id-aes128-GCM }
  }
  id-aes128-GCM OBJECT IDENTIFIER ::= { aes 6 }"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part12 : String := "  cea-aes192-GCM CONTENT-ENCRYPTION ::= {
          IDENTIFIER id-aes192-GCM
          PARAMS TYPE GCMParameters ARE required
          SMIME-CAPS { IDENTIFIED BY id-aes192-GCM }
  }
  id-aes192-GCM OBJECT IDENTIFIER ::= { aes 26 }"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part13 : String := "  cea-aes256-GCM CONTENT-ENCRYPTION ::= {
          IDENTIFIER id-aes256-GCM
          PARAMS TYPE GCMParameters ARE required
          SMIME-CAPS { IDENTIFIED BY id-aes256-GCM }
  }
  id-aes256-GCM OBJECT IDENTIFIER ::= { aes 46 }"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part14 : String := "  -- Parameters for AlgorithmIdentifier"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part15 : String := "  CCMParameters ::= SEQUENCE {
      aes-nonce         OCTET STRING (SIZE(7..13)),
      aes-ICVlen        AES-CCM-ICVlen DEFAULT 12 }"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part16 : String := "  AES-CCM-ICVlen ::= INTEGER (4 | 6 | 8 | 10 | 12 | 14 | 16)"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part17 : String := "  GCMParameters ::= SEQUENCE {"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part18 : String := "      aes-nonce        OCTET STRING, -- recommended size is 12 octets
      aes-ICVlen       AES-GCM-ICVlen DEFAULT 12 }"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part19 : String := "  AES-GCM-ICVlen ::= INTEGER (12 | 13 | 14 | 15 | 16)"

/-- (RFC 5911, 11) -/
def CMS_AES_CCM_and_AES_GCM_2009.part20 : String := "  END"

/-- All of it. -/
def CMS_AES_CCM_and_AES_GCM_2009 : String := "\n\n".intercalate ([CMS_AES_CCM_and_AES_GCM_2009.part1, CMS_AES_CCM_and_AES_GCM_2009.part2, CMS_AES_CCM_and_AES_GCM_2009.part3, CMS_AES_CCM_and_AES_GCM_2009.part4, CMS_AES_CCM_and_AES_GCM_2009.part5, CMS_AES_CCM_and_AES_GCM_2009.part6, CMS_AES_CCM_and_AES_GCM_2009.part7, CMS_AES_CCM_and_AES_GCM_2009.part8, CMS_AES_CCM_and_AES_GCM_2009.part9, CMS_AES_CCM_and_AES_GCM_2009.part10, CMS_AES_CCM_and_AES_GCM_2009.part11, CMS_AES_CCM_and_AES_GCM_2009.part12, CMS_AES_CCM_and_AES_GCM_2009.part13, CMS_AES_CCM_and_AES_GCM_2009.part14, CMS_AES_CCM_and_AES_GCM_2009.part15, CMS_AES_CCM_and_AES_GCM_2009.part16, CMS_AES_CCM_and_AES_GCM_2009.part17, CMS_AES_CCM_and_AES_GCM_2009.part18, CMS_AES_CCM_and_AES_GCM_2009.part19, CMS_AES_CCM_and_AES_GCM_2009.part20])

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part1 : String := "  SMIMESymmetricKeyDistribution-2009
      {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) modules(0) id-mod-symkeydist-02(36)}
  DEFINITIONS IMPLICIT TAGS ::=
  BEGIN
  EXPORTS ALL;
  IMPORTS"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part2 : String := "  AlgorithmIdentifier{}, ALGORITHM, DIGEST-ALGORITHM, KEY-WRAP,
          SMIMECapability{}, SMIMECapabilities{}, SMIME-CAPS
  FROM AlgorithmInformation-2009
      {iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0)
      id-mod-algorithmInformation-02(58)}"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part3 : String := "  GeneralName
  FROM PKIX1Implicit-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-implicit-02(59) }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part4 : String := "  Certificate
  FROM PKIX1Explicit-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-pkix1-explicit-02(51) }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part5 : String := "  RecipientInfos, KEKIdentifier,CertificateSet
  FROM CryptographicMessageSyntax-2009
      {iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) modules(0) id-mod-cms-2004-02(41) }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part6 : String := "  cap-3DESwrap
  FROM CryptographicMessageSyntaxAlgorithms
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) modules(0) id-mod-cmsalg-2001-02(37) }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part7 : String := "  AttributeCertificate
  FROM PKIXAttributeCertificate-2009
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-attribute-cert-02(47) }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part8 : String := "  CMC-CONTROL, EXTENDED-FAILURE-INFO
  FROM EnrollmentMessageSyntax
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) id-mod(0) id-mod-cmc2002-02(53) }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part9 : String := "  kwa-aes128-wrap, kwa-aes192-wrap, kwa-aes256-wrap
  FROM CMSAesRsaesOaep-2009
      { iso(1) member-body(2) us(840) rsadsi(113549)
      pkcs(1) pkcs-9(9) smime(16) modules(0) id-mod-cms-aes-02(38) } ;"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part10 : String := "  -- This defines the group list (GL symmetric key distribution OID arc
  id-skd OBJECT IDENTIFIER ::=
      { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
      smime(16) skd(8) }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part11 : String := "  SKD-ControlSet CMC-CONTROL ::= {
      skd-glUseKEK | skd-glDelete | skd-glAddMember |
      skd-glDeleteMember | skd-glRekey | skd-glAddOwner |
      skd-glRemoveOwner | skd-glKeyCompromise |
      skd-glkRefresh | skd-glaQueryRequest | skd-glProvideCert |
      skd-glManageCert | skd-glKey, ... }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part12 : String := "  -- This defines the GL Use KEK control attribute"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part13 : String := "  skd-glUseKEK CMC-CONTROL ::=
      { GLUseKEK IDENTIFIED BY id-skd-glUseKEK }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part14 : String := "  id-skd-glUseKEK OBJECT IDENTIFIER ::= { id-skd 1}"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part15 : String := "  GLUseKEK ::= SEQUENCE {
      glInfo            GLInfo,
      glOwnerInfo       SEQUENCE SIZE (1..MAX) OF GLOwnerInfo,
      glAdministration  GLAdministration DEFAULT managed,
      glKeyAttributes   GLKeyAttributes OPTIONAL
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part16 : String := "  GLInfo ::= SEQUENCE {
      glName     GeneralName,
      glAddress  GeneralName
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part17 : String := "  GLOwnerInfo ::= SEQUENCE {
      glOwnerName     GeneralName,
      glOwnerAddress  GeneralName,
      certificates    Certificates OPTIONAL
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part18 : String := "  GLAdministration ::= INTEGER {"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part19 : String := "      unmanaged  (0),
      managed    (1),
      closed     (2)
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part20 : String := "  --
  --  The advertised set of algorithm capabilities for the document
  --"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part21 : String := "  SKD-Caps SMIME-CAPS ::= {
      cap-3DESwrap | kwa-aes128-wrap.&smimeCaps |
      kwa-aes192-wrap.&smimeCaps | kwa-aes256-wrap.&smimeCaps,  ...
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part22 : String := "  cap-aes128-cbc KeyWrapAlgorithm ::=
      { capabilityID kwa-aes128-wrap.&smimeCaps.&id }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part23 : String := "  --
  --  The set of key wrap algorithms supported by this specification
  --"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part24 : String := "  KeyWrapAlgorithm ::= SMIMECapability{{SKD-Caps}}"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part25 : String := "  GLKeyAttributes ::= SEQUENCE {
      rekeyControlledByGLO       [0] BOOLEAN DEFAULT FALSE,
      recipientsNotMutuallyAware [1] BOOLEAN DEFAULT TRUE,
      duration                   [2] INTEGER DEFAULT 0,
      generationCounter          [3] INTEGER DEFAULT 2,
      requestedAlgorithm         [4] KeyWrapAlgorithm
                         DEFAULT cap-aes128-cbc
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part26 : String := "  -- This defines the Delete GL control attribute.
  -- It has the simple type GeneralName."

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part27 : String := "  skd-glDelete CMC-CONTROL ::=
      { DeleteGL IDENTIFIED BY id-skd-glDelete }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part28 : String := "  id-skd-glDelete OBJECT IDENTIFIER ::= { id-skd 2}
  DeleteGL ::= GeneralName"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part29 : String := "  -- This defines the Add GL Member control attribute"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part30 : String := "  skd-glAddMember CMC-CONTROL ::=
      { GLAddMember IDENTIFIED BY id-skd-glAddMember }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part31 : String := "  id-skd-glAddMember OBJECT IDENTIFIER ::= { id-skd 3}
  GLAddMember ::= SEQUENCE {"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part32 : String := "      glName    GeneralName,
      glMember  GLMember
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part33 : String := "  GLMember ::= SEQUENCE {
      glMemberName     GeneralName,
      glMemberAddress  GeneralName OPTIONAL,
      certificates     Certificates OPTIONAL
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part34 : String := "  Certificates ::= SEQUENCE {
      pKC       [0] Certificate OPTIONAL,"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part35 : String := "                    -- See RFC 5280
      aC        [1] SEQUENCE SIZE (1.. MAX) OF
                      AttributeCertificate OPTIONAL,"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part36 : String := "                    -- See RFC 3281
      certPath  [2] CertificateSet OPTIONAL"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part37 : String := "                    -- From RFC 3852
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part38 : String := "  -- This defines the Delete GL Member control attribute"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part39 : String := "  skd-glDeleteMember CMC-CONTROL ::=
      { GLDeleteMember IDENTIFIED BY id-skd-glDeleteMember }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part40 : String := "  id-skd-glDeleteMember OBJECT IDENTIFIER ::= { id-skd 4}"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part41 : String := "  GLDeleteMember ::= SEQUENCE {
      glName            GeneralName,
      glMemberToDelete  GeneralName
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part42 : String := "  -- This defines the Delete GL Member control attribute"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part43 : String := "  skd-glRekey CMC-CONTROL ::=
      { GLRekey IDENTIFIED BY id-skd-glRekey }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part44 : String := "  id-skd-glRekey OBJECT IDENTIFIER ::= { id-skd 5}"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part45 : String := "  GLRekey ::= SEQUENCE {
      glName              GeneralName,
      glAdministration    GLAdministration OPTIONAL,
      glNewKeyAttributes  GLNewKeyAttributes OPTIONAL,
      glRekeyAllGLKeys    BOOLEAN OPTIONAL
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part46 : String := "  GLNewKeyAttributes ::= SEQUENCE {
      rekeyControlledByGLO       [0] BOOLEAN OPTIONAL,
      recipientsNotMutuallyAware [1] BOOLEAN OPTIONAL,
      duration                   [2] INTEGER OPTIONAL,
      generationCounter          [3] INTEGER OPTIONAL,
      requestedAlgorithm         [4] KeyWrapAlgorithm OPTIONAL
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part47 : String := "  -- This defines the Add and Delete GL Owner control attributes"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part48 : String := "  skd-glAddOwner CMC-CONTROL ::=
      { GLOwnerAdministration IDENTIFIED BY id-skd-glAddOwner }
  id-skd-glAddOwner OBJECT IDENTIFIER ::= { id-skd 6}"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part49 : String := "  skd-glRemoveOwner CMC-CONTROL ::=
      { GLOwnerAdministration IDENTIFIED BY id-skd-glRemoveOwner }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part50 : String := "  id-skd-glRemoveOwner OBJECT IDENTIFIER ::= { id-skd 7}"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part51 : String := "  GLOwnerAdministration ::= SEQUENCE {
      glName       GeneralName,
      glOwnerInfo  GLOwnerInfo
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part52 : String := "  -- This defines the GL Key Compromise control attribute.
  -- It has the simple type GeneralName."

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part53 : String := "  skd-glKeyCompromise CMC-CONTROL ::=
      { GLKCompromise IDENTIFIED BY id-skd-glKeyCompromise }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part54 : String := "  id-skd-glKeyCompromise OBJECT IDENTIFIER ::= { id-skd 8}
  GLKCompromise ::= GeneralName"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part55 : String := "  -- This defines the GL Key Refresh control attribute."

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part56 : String := "  skd-glkRefresh CMC-CONTROL ::=
      { GLKRefresh IDENTIFIED BY id-skd-glkRefresh }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part57 : String := "  id-skd-glkRefresh OBJECT IDENTIFIER ::= { id-skd 9}"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part58 : String := "  GLKRefresh ::= SEQUENCE {
      glName  GeneralName,
      dates   SEQUENCE SIZE (1..MAX) OF Date
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part59 : String := "  Date ::= SEQUENCE {
      start GeneralizedTime,
      end   GeneralizedTime OPTIONAL
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part60 : String := "  -- This defines the GLA Query Request control attribute."

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part61 : String := "  skd-glaQueryRequest CMC-CONTROL ::=
      { GLAQueryRequest IDENTIFIED BY id-skd-glaQueryRequest }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part62 : String := "  id-skd-glaQueryRequest OBJECT IDENTIFIER ::= { id-skd 11}"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part63 : String := "  SKD-QUERY ::= TYPE-IDENTIFIER"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part64 : String := "  SkdQuerySet SKD-QUERY ::= {skd-AlgRequest, ...}
  GLAQueryRequest ::= SEQUENCE {
      glaRequestType   SKD-QUERY.&id ({SkdQuerySet}),
      glaRequestValue  SKD-QUERY.
                           &Type ({SkdQuerySet}{@glaRequestType})
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part65 : String := "  -- This defines the GLA Query Response control attribute."

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part66 : String := "  skd-glaQueryResponse CMC-CONTROL ::=
      { GLAQueryResponse IDENTIFIED BY id-skd-glaQueryResponse }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part67 : String := "  id-skd-glaQueryResponse OBJECT IDENTIFIER ::= { id-skd 12}"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part68 : String := "  SKD-RESPONSE ::= TYPE-IDENTIFIER"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part69 : String := "  SkdResponseSet SKD-RESPONSE ::= {skd-AlgResponse, ...}"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part70 : String := "  GLAQueryResponse ::= SEQUENCE {
      glaResponseType   SKD-RESPONSE.
                            &id({SkdResponseSet}),
      glaResponseValue  SKD-RESPONSE.
                            &Type({SkdResponseSet}{@glaResponseType})}"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part71 : String := "  -- This defines the GLA Request/Response (glaRR) arc for
  -- glaRequestType/glaResponseType."

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part72 : String := "  id-cmc-glaRR OBJECT IDENTIFIER ::=
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) cmc(7) glaRR(99) }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part73 : String := "  -- This defines the Algorithm Request"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part74 : String := "  skd-AlgRequest SKD-QUERY ::= {
     SKDAlgRequest IDENTIFIED BY id-cmc-gla-skdAlgRequest
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part75 : String := "  id-cmc-gla-skdAlgRequest OBJECT IDENTIFIER ::= { id-cmc-glaRR 1 }
  SKDAlgRequest ::= NULL"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part76 : String := "  -- This defines the Algorithm Response"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part77 : String := "  skd-AlgResponse SKD-RESPONSE ::= {
      SMIMECapability{{SKD-Caps}} IDENTIFIED BY
          id-cmc-gla-skdAlgResponse
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part78 : String := "  id-cmc-gla-skdAlgResponse OBJECT IDENTIFIER ::= { id-cmc-glaRR 2 }
  -- Note that the response for algorithmSupported request is the
  -- smimeCapabilities attribute as defined in RFC 3851."

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part79 : String := "  -- This defines the control attribute to request an updated
  -- certificate to the GLA."

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part80 : String := "  skd-glProvideCert CMC-CONTROL ::=
      { GLManageCert IDENTIFIED BY id-skd-glProvideCert }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part81 : String := "  id-skd-glProvideCert OBJECT IDENTIFIER ::= { id-skd 13}"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part82 : String := "  GLManageCert ::= SEQUENCE {
      glName    GeneralName,
      glMember  GLMember
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part83 : String := "  -- This defines the control attribute to return an updated
  -- certificate to the GLA.  It has the type GLManageCert."

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part84 : String := "  skd-glManageCert CMC-CONTROL ::=
      { GLManageCert IDENTIFIED BY id-skd-glManageCert }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part85 : String := "  id-skd-glManageCert OBJECT IDENTIFIER ::= { id-skd 14}"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part86 : String := "  -- This defines the control attribute to distribute the GL shared
  -- KEK."

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part87 : String := "  skd-glKey CMC-CONTROL ::=
      { GLKey IDENTIFIED BY id-skd-glKey }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part88 : String := "  id-skd-glKey OBJECT IDENTIFIER ::= { id-skd 15}"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part89 : String := "  GLKey ::= SEQUENCE {
      glName        GeneralName,
      glIdentifier  KEKIdentifier,   -- See RFC 3852
      glkWrapped    RecipientInfos,  -- See RFC 3852
      glkAlgorithm  KeyWrapAlgorithm,
      glkNotBefore  GeneralizedTime,
      glkNotAfter   GeneralizedTime
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part90 : String := "  -- This defines the CMC error types"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part91 : String := "  skd-ExtendedFailures EXTENDED-FAILURE-INFO ::= {
     SKDFailInfo IDENTIFIED BY id-cet-skdFailInfo
  }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part92 : String := "  id-cet-skdFailInfo  OBJECT IDENTIFIER ::=
      { iso(1) identified-organization(3) dod(6) internet(1) security(5)
      mechanisms(5) pkix(7) cet(15) skdFailInfo(1) }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part93 : String := "  SKDFailInfo ::= INTEGER {
      unspecified           (0),
      closedGL              (1),
      unsupportedDuration   (2),
      noGLACertificate      (3),
      invalidCert           (4),
      unsupportedAlgorithm  (5),
      noGLONameMatch        (6),
      invalidGLName         (7),
      nameAlreadyInUse      (8),
      noSpam                (9),
      deniedAccess          (10),
      alreadyAMember        (11),
      notAMember            (12),
      alreadyAnOwner        (13),
      notAnOwner            (14) }"

/-- (RFC 5911, 12) -/
def SMIMESymmetricKeyDistribution_2009.part94 : String := "  END"

/-- All of it. -/
def SMIMESymmetricKeyDistribution_2009 : String := "\n\n".intercalate ([SMIMESymmetricKeyDistribution_2009.part1, SMIMESymmetricKeyDistribution_2009.part2, SMIMESymmetricKeyDistribution_2009.part3, SMIMESymmetricKeyDistribution_2009.part4, SMIMESymmetricKeyDistribution_2009.part5, SMIMESymmetricKeyDistribution_2009.part6, SMIMESymmetricKeyDistribution_2009.part7, SMIMESymmetricKeyDistribution_2009.part8, SMIMESymmetricKeyDistribution_2009.part9, SMIMESymmetricKeyDistribution_2009.part10, SMIMESymmetricKeyDistribution_2009.part11, SMIMESymmetricKeyDistribution_2009.part12, SMIMESymmetricKeyDistribution_2009.part13, SMIMESymmetricKeyDistribution_2009.part14, SMIMESymmetricKeyDistribution_2009.part15, SMIMESymmetricKeyDistribution_2009.part16, SMIMESymmetricKeyDistribution_2009.part17, SMIMESymmetricKeyDistribution_2009.part18, SMIMESymmetricKeyDistribution_2009.part19, SMIMESymmetricKeyDistribution_2009.part20, SMIMESymmetricKeyDistribution_2009.part21, SMIMESymmetricKeyDistribution_2009.part22, SMIMESymmetricKeyDistribution_2009.part23, SMIMESymmetricKeyDistribution_2009.part24, SMIMESymmetricKeyDistribution_2009.part25, SMIMESymmetricKeyDistribution_2009.part26, SMIMESymmetricKeyDistribution_2009.part27, SMIMESymmetricKeyDistribution_2009.part28, SMIMESymmetricKeyDistribution_2009.part29, SMIMESymmetricKeyDistribution_2009.part30, SMIMESymmetricKeyDistribution_2009.part31, SMIMESymmetricKeyDistribution_2009.part32, SMIMESymmetricKeyDistribution_2009.part33, SMIMESymmetricKeyDistribution_2009.part34, SMIMESymmetricKeyDistribution_2009.part35, SMIMESymmetricKeyDistribution_2009.part36, SMIMESymmetricKeyDistribution_2009.part37, SMIMESymmetricKeyDistribution_2009.part38, SMIMESymmetricKeyDistribution_2009.part39, SMIMESymmetricKeyDistribution_2009.part40, SMIMESymmetricKeyDistribution_2009.part41, SMIMESymmetricKeyDistribution_2009.part42, SMIMESymmetricKeyDistribution_2009.part43, SMIMESymmetricKeyDistribution_2009.part44, SMIMESymmetricKeyDistribution_2009.part45, SMIMESymmetricKeyDistribution_2009.part46, SMIMESymmetricKeyDistribution_2009.part47, SMIMESymmetricKeyDistribution_2009.part48, SMIMESymmetricKeyDistribution_2009.part49, SMIMESymmetricKeyDistribution_2009.part50] ++
  [SMIMESymmetricKeyDistribution_2009.part51, SMIMESymmetricKeyDistribution_2009.part52, SMIMESymmetricKeyDistribution_2009.part53, SMIMESymmetricKeyDistribution_2009.part54, SMIMESymmetricKeyDistribution_2009.part55, SMIMESymmetricKeyDistribution_2009.part56, SMIMESymmetricKeyDistribution_2009.part57, SMIMESymmetricKeyDistribution_2009.part58, SMIMESymmetricKeyDistribution_2009.part59, SMIMESymmetricKeyDistribution_2009.part60, SMIMESymmetricKeyDistribution_2009.part61, SMIMESymmetricKeyDistribution_2009.part62, SMIMESymmetricKeyDistribution_2009.part63, SMIMESymmetricKeyDistribution_2009.part64, SMIMESymmetricKeyDistribution_2009.part65, SMIMESymmetricKeyDistribution_2009.part66, SMIMESymmetricKeyDistribution_2009.part67, SMIMESymmetricKeyDistribution_2009.part68, SMIMESymmetricKeyDistribution_2009.part69, SMIMESymmetricKeyDistribution_2009.part70, SMIMESymmetricKeyDistribution_2009.part71, SMIMESymmetricKeyDistribution_2009.part72, SMIMESymmetricKeyDistribution_2009.part73, SMIMESymmetricKeyDistribution_2009.part74, SMIMESymmetricKeyDistribution_2009.part75, SMIMESymmetricKeyDistribution_2009.part76, SMIMESymmetricKeyDistribution_2009.part77, SMIMESymmetricKeyDistribution_2009.part78, SMIMESymmetricKeyDistribution_2009.part79, SMIMESymmetricKeyDistribution_2009.part80, SMIMESymmetricKeyDistribution_2009.part81, SMIMESymmetricKeyDistribution_2009.part82, SMIMESymmetricKeyDistribution_2009.part83, SMIMESymmetricKeyDistribution_2009.part84, SMIMESymmetricKeyDistribution_2009.part85, SMIMESymmetricKeyDistribution_2009.part86, SMIMESymmetricKeyDistribution_2009.part87, SMIMESymmetricKeyDistribution_2009.part88, SMIMESymmetricKeyDistribution_2009.part89, SMIMESymmetricKeyDistribution_2009.part90, SMIMESymmetricKeyDistribution_2009.part91, SMIMESymmetricKeyDistribution_2009.part92, SMIMESymmetricKeyDistribution_2009.part93, SMIMESymmetricKeyDistribution_2009.part94])

end Crypto.Modules.Rfc5911
