/-!
# What RFC 3161 prints of ASN.1 beside what it says

Written by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.
-/

namespace Crypto.Pieces.Rfc3161

/-- (RFC 3161, 2.3) -/
def section_2_3 : String := "   id-kp-timeStamping OBJECT IDENTIFIER ::= {iso(1)
                   identified-organization(3) dod(6)
                   internet(1) security(5) mechanisms(5) pkix(7)
                   kp (3) timestamping (8)}"

/-- (RFC 3161, 2.4.1) -/
def section_2_4_1 : String := "TimeStampReq ::= SEQUENCE  {
   version                      INTEGER  { v1(1) },
   messageImprint               MessageImprint,
     --a hash algorithm OID and the hash value of the data to be
     --time-stamped
   reqPolicy             TSAPolicyId              OPTIONAL,
   nonce                 INTEGER                  OPTIONAL,
   certReq               BOOLEAN                  DEFAULT FALSE,
   extensions            [0] IMPLICIT Extensions  OPTIONAL  }"

/-- (RFC 3161, 2.4.1) -/
def section_2_4_1'1 : String := "   MessageImprint ::= SEQUENCE  {
        hashAlgorithm                AlgorithmIdentifier,
        hashedMessage                OCTET STRING  }"

/-- (RFC 3161, 2.4.1) -/
def section_2_4_1'2 : String := "      TSAPolicyId ::= OBJECT IDENTIFIER"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2 : String := "   TimeStampResp ::= SEQUENCE  {
      status                  PKIStatusInfo,
      timeStampToken          TimeStampToken     OPTIONAL  }"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'1 : String := "   PKIStatusInfo ::= SEQUENCE {
      status        PKIStatus,
      statusString  PKIFreeText     OPTIONAL,
      failInfo      PKIFailureInfo  OPTIONAL  }"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'2.part1 : String := "   PKIStatus ::= INTEGER {
      granted                (0),"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'2.part2 : String := "      -- when the PKIStatus contains the value zero a TimeStampToken, as
         -- requested, is present.
      grantedWithMods        (1),"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'2.part3 : String := "       -- when the PKIStatus contains the value one a TimeStampToken,
         -- with modifications, is present.
      rejection              (2),
      waiting                (3),
      revocationWarning      (4),"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'2.part4 : String := "       -- this message contains a warning that a revocation is
       -- imminent
      revocationNotification (5)"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'2.part5 : String := "       -- notification that a revocation has occurred --  }"

/-- All of it. -/
def section_2_4_2'2 : String := "\n\n".intercalate ([section_2_4_2'2.part1, section_2_4_2'2.part2, section_2_4_2'2.part3, section_2_4_2'2.part4, section_2_4_2'2.part5])

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'3.part1 : String := "PKIFailureInfo ::= BIT STRING {
   badAlg               (0),"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'3.part2 : String := "     -- unrecognized or unsupported Algorithm Identifier
   badRequest           (2),"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'3.part3 : String := "     -- transaction not permitted or supported
   badDataFormat        (5),"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'3.part4 : String := "     -- the data submitted has the wrong format
   timeNotAvailable    (14),"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'3.part5 : String := "     -- the TSA's time source is not available
   unacceptedPolicy    (15),"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'3.part6 : String := "     -- the requested TSA policy is not supported by the TSA
   unacceptedExtension (16),"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'3.part7 : String := "     -- the requested extension is not supported by the TSA
    addInfoNotAvailable (17),"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'3.part8 : String := "      -- the additional information requested could not be understood
      -- or is not available
    systemFailure       (25)"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'3.part9 : String := "      -- the request cannot be handled due to system failure --  }"

/-- All of it. -/
def section_2_4_2'3 : String := "\n\n".intercalate ([section_2_4_2'3.part1, section_2_4_2'3.part2, section_2_4_2'3.part3, section_2_4_2'3.part4, section_2_4_2'3.part5, section_2_4_2'3.part6, section_2_4_2'3.part7, section_2_4_2'3.part8, section_2_4_2'3.part9])

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'4 : String := "   TimeStampToken ::= ContentInfo
     -- contentType is id-signedData ([CMS])
     -- content is SignedData ([CMS])"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'5 : String := "   id-ct-TSTInfo  OBJECT IDENTIFIER ::= { iso(1) member-body(2)
   us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) ct(1) 4}"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'6.part1 : String := "TSTInfo ::= SEQUENCE  {
   version                      INTEGER  { v1(1) },
   policy                       TSAPolicyId,
   messageImprint               MessageImprint,"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'6.part2 : String := "     -- MUST have the same value as the similar field in
     -- TimeStampReq
   serialNumber                 INTEGER,"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'6.part3 : String := "    -- Time-Stamping users MUST be ready to accommodate integers
    -- up to 160 bits.
   genTime                      GeneralizedTime,
   accuracy                     Accuracy                 OPTIONAL,
   ordering                     BOOLEAN             DEFAULT FALSE,
   nonce                        INTEGER                  OPTIONAL,"

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'6.part4 : String := "     -- MUST be present if the similar field was present
     -- in TimeStampReq.  In that case it MUST have the same value.
   tsa                          [0] GeneralName          OPTIONAL,
   extensions                   [1] IMPLICIT Extensions   OPTIONAL  }"

/-- All of it. -/
def section_2_4_2'6 : String := "\n\n".intercalate ([section_2_4_2'6.part1, section_2_4_2'6.part2, section_2_4_2'6.part3, section_2_4_2'6.part4])

/-- (see RFC 3161, 2.4.2, erratum 2931, erratum 2932) -/
def section_2_4_2'7 : String := "   Accuracy ::= SEQUENCE {
         seconds        INTEGER              OPTIONAL,
         millis     [0] INTEGER  (1..999)    OPTIONAL,
         micros     [1] INTEGER  (1..999)    OPTIONAL  }"

/-- (RFC 3161, appendix A) -/
def section_A : String := "   id-aa-timeStampToken OBJECT IDENTIFIER ::= { iso(1) member-body(2)
   us(840) rsadsi(113549) pkcs(1) pkcs-9(9) smime(16) aa(2) 14 }"

/-- (RFC 3161, appendix A) -/
def section_A'1 : String := "   SignatureTimeStampToken ::= TimeStampToken"

/-- (RFC 3161, appendix D) -/
def section_D : String := "   id-ad-timeStamping OBJECT IDENTIFIER ::= {iso(1)
                         identified-organization(3) dod(6)
                         internet(1) security(5) mechanisms(5) pkix(7)
                         ad (48) timestamping (3)}"

end Crypto.Pieces.Rfc3161
