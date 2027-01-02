/-!
# The modules of RFC 3161

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc3161

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part1 : String := "PKIXTSP {iso(1) identified-organization(3) dod(6) internet(1)
   security(5) mechanisms(5) pkix(7) id-mod(0) id-mod-tsp(13)}"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part2 : String := "DEFINITIONS IMPLICIT TAGS ::="

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part3 : String := "BEGIN"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part4 : String := "-- EXPORTS ALL --"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part5 : String := "IMPORTS"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part6 : String := "     Extensions, AlgorithmIdentifier
     FROM PKIX1Explicit88 {iso(1) identified-organization(3)
     dod(6) internet(1) security(5) mechanisms(5) pkix(7)
     id-mod(0) id-pkix1-explicit-88(1)}"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part7 : String := "     GeneralName FROM PKIX1Implicit88 {iso(1)
     identified-organization(3) dod(6) internet(1) security(5)
     mechanisms(5) pkix(7) id-mod(0) id-pkix1-implicit-88(2)}"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part8 : String := "     ContentInfo FROM CryptographicMessageSyntax {iso(1)
     member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-9(9)
     smime(16) modules(0) cms(1)}"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part9 : String := "     PKIFreeText FROM PKIXCMP {iso(1) identified-organization(3)
     dod(6) internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
     id-mod-cmp(9)} ;"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part10 : String := "                     --  Locally defined OIDs  --"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part11 : String := "-- eContentType for a time-stamp token"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part12 : String := "id-ct-TSTInfo  OBJECT IDENTIFIER ::= { iso(1) member-body(2)
us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) ct(1) 4}"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part13 : String := "-- 2.4.1"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part14 : String := "TimeStampReq ::= SEQUENCE  {
   version                  INTEGER  { v1(1) },
   messageImprint           MessageImprint,
     --a hash algorithm OID and the hash value of the data to be
     --time-stamped
   reqPolicy                TSAPolicyId                OPTIONAL,
   nonce                    INTEGER                    OPTIONAL,
   certReq                  BOOLEAN                    DEFAULT FALSE,
   extensions               [0] IMPLICIT Extensions    OPTIONAL  }"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part15 : String := "MessageImprint ::= SEQUENCE  {
     hashAlgorithm                AlgorithmIdentifier,
     hashedMessage                OCTET STRING  }"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part16 : String := "TSAPolicyId ::= OBJECT IDENTIFIER"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part17 : String := "-- 2.4.2"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part18 : String := "TimeStampResp ::= SEQUENCE  {
     status                  PKIStatusInfo,
     timeStampToken          TimeStampToken     OPTIONAL  }"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part19 : String := "-- The status is based on the definition of status
-- in section 3.2.3 of [RFC2510]"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part20 : String := "PKIStatusInfo ::= SEQUENCE {
    status        PKIStatus,
    statusString  PKIFreeText     OPTIONAL,
    failInfo      PKIFailureInfo  OPTIONAL  }"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part21 : String := "PKIStatus ::= INTEGER {
    granted                (0),"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part22 : String := "    -- when the PKIStatus contains the value zero a TimeStampToken, as
       -- requested, is present.
    grantedWithMods        (1),"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part23 : String := "     -- when the PKIStatus contains the value one a TimeStampToken,
       -- with modifications, is present.
    rejection              (2),
    waiting                (3),
    revocationWarning      (4),"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part24 : String := "     -- this message contains a warning that a revocation is
     -- imminent
    revocationNotification (5)"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part25 : String := "     -- notification that a revocation has occurred --   }"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part26 : String := "    -- When the TimeStampToken is not present
    -- failInfo indicates the reason why the
    -- time-stamp request was rejected and
    -- may be one of the following values."

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part27 : String := "PKIFailureInfo ::= BIT STRING {
    badAlg               (0),"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part28 : String := "      -- unrecognized or unsupported Algorithm Identifier
    badRequest           (2),"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part29 : String := "      -- transaction not permitted or supported
    badDataFormat        (5),"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part30 : String := "      -- the data submitted has the wrong format
    timeNotAvailable    (14),"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part31 : String := "      -- the TSA's time source is not available
    unacceptedPolicy    (15),"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part32 : String := "      -- the requested TSA policy is not supported by the TSA.
    unacceptedExtension (16),"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part33 : String := "      -- the requested extension is not supported by the TSA.
    addInfoNotAvailable (17),"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part34 : String := "      -- the additional information requested could not be understood
      -- or is not available
    systemFailure       (25)"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part35 : String := "      -- the request cannot be handled due to system failure --  }"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part36 : String := "TimeStampToken ::= ContentInfo"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part37 : String := "     -- contentType is id-signedData as defined in [CMS]
     -- content is SignedData as defined in([CMS])
     -- eContentType within SignedData is id-ct-TSTInfo
     -- eContent within SignedData is TSTInfo"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part38 : String := "TSTInfo ::= SEQUENCE  {
    version                      INTEGER  { v1(1) },
    policy                       TSAPolicyId,
    messageImprint               MessageImprint,"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part39 : String := "      -- MUST have the same value as the similar field in
      -- TimeStampReq
    serialNumber                 INTEGER,"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part40 : String := "     -- Time-Stamping users MUST be ready to accommodate integers
     -- up to 160 bits.
    genTime                      GeneralizedTime,
    accuracy                     Accuracy                 OPTIONAL,
    ordering                     BOOLEAN             DEFAULT FALSE,
    nonce                        INTEGER                  OPTIONAL,"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part41 : String := "      -- MUST be present if the similar field was present
      -- in TimeStampReq.  In that case it MUST have the same value.
    tsa                          [0] GeneralName          OPTIONAL,
    extensions                   [1] IMPLICIT Extensions  OPTIONAL   }"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part42 : String := "Accuracy ::= SEQUENCE {
                seconds        INTEGER           OPTIONAL,
                millis     [0] INTEGER  (1..999) OPTIONAL,
                micros     [1] INTEGER  (1..999) OPTIONAL  }"

/-- (RFC 3161, appendix C, erratum 2931, erratum 2932) -/
def PKIXTSP.part43 : String := "END"

/-- All of it. -/
def PKIXTSP : String := "\n\n".intercalate ([PKIXTSP.part1, PKIXTSP.part2, PKIXTSP.part3, PKIXTSP.part4, PKIXTSP.part5, PKIXTSP.part6, PKIXTSP.part7, PKIXTSP.part8, PKIXTSP.part9, PKIXTSP.part10, PKIXTSP.part11, PKIXTSP.part12, PKIXTSP.part13, PKIXTSP.part14, PKIXTSP.part15, PKIXTSP.part16, PKIXTSP.part17, PKIXTSP.part18, PKIXTSP.part19, PKIXTSP.part20, PKIXTSP.part21, PKIXTSP.part22, PKIXTSP.part23, PKIXTSP.part24, PKIXTSP.part25, PKIXTSP.part26, PKIXTSP.part27, PKIXTSP.part28, PKIXTSP.part29, PKIXTSP.part30, PKIXTSP.part31, PKIXTSP.part32, PKIXTSP.part33, PKIXTSP.part34, PKIXTSP.part35, PKIXTSP.part36, PKIXTSP.part37, PKIXTSP.part38, PKIXTSP.part39, PKIXTSP.part40, PKIXTSP.part41, PKIXTSP.part42, PKIXTSP.part43])

end Crypto.Modules.Rfc3161
