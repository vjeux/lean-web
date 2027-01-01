/-!
# The modules of RFC 5794

Written by `asn1-gen` from the text with its errata. Not a file to change.
-/

namespace Crypto.Modules.Rfc5794

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part1 : String := "   AriaModesOfOperation {
   iso(1) member-body(2) korea(410) nsri(200046) algorithm (1)
   symmetric-encryption-algorithm(1) asn1-module(0) alg-oids(0) }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part2 : String := "   DEFINITIONS IMPLICIT TAGS ::=
   BEGIN"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part3 : String := "   OID ::= OBJECT IDENTIFIER"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part4 : String := "   -- Synonyms --"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part5 : String := "   id-algorithm OID ::=  { iso(1) member-body(2) korea(410) nsri(200046)
   algorithm(1)}"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part6 : String := "   id-sea OID ::= { id-algorithm symmetric-encryption-algorithm(1)}
   id-pad OID ::= { id-algorithm pad(2)}"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part7 : String := "   id-pad-null  RELATIVE-OID ::= {0} -- no padding algorithms identified
   id-pad-1     RELATIVE-OID ::= {1}
   -- padding method 2 of ISO/IEC 9797-1:1999"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part8 : String := "   -- confidentiality modes:
   -- ECB, CBC, CFB, OFB, CTR"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part9 : String := "   id-aria128-ecb OID ::= { id-sea aria128-ecb(1)}
   id-aria128-cbc OID ::= { id-sea aria128-cbc(2)}
   id-aria128-cfb OID ::= { id-sea aria128-cfb(3)}
   id-aria128-ofb OID ::= { id-sea aria128-ofb(4)}
   id-aria128-ctr OID ::= { id-sea aria128-ctr(5)}
   id-aria192-ecb OID ::= { id-sea aria192-ecb(6)}
   id-aria192-cbc OID ::= { id-sea aria192-cbc(7)}
   id-aria192-cfb OID ::= { id-sea aria192-cfb(8)}
   id-aria192-ofb OID ::= { id-sea aria192-ofb(9)}
   id-aria192-ctr OID ::= { id-sea aria192-ctr(10)}"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part10 : String := "   id-aria256-ecb OID ::= { id-sea aria256-ecb(11)}
   id-aria256-cbc OID ::= { id-sea aria256-cbc(12)}
   id-aria256-cfb OID ::= { id-sea aria256-cfb(13)}
   id-aria256-ofb OID ::= { id-sea aria256-ofb(14)}
   id-aria256-ctr OID ::= { id-sea aria256-ctr(15)}"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part11 : String := "   -- authentication modes: CMAC"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part12 : String := "   id-aria128-cmac OID ::= { id-sea aria128-cmac(21)}
   id-aria192-cmac OID ::= { id-sea aria192-cmac(22)}
   id-aria256-cmac OID ::= { id-sea aria256-cmac(23)}"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part13 : String := "   -- modes for both confidentiality and authentication
   -- OCB 2.0, GCM, CCM, Key Wrap"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part14 : String := "   id-aria128-ocb2 OID ::= { id-sea aria128-ocb2(31)}
   id-aria192-ocb2 OID ::= { id-sea aria192-ocb2(32)}
   id-aria256-ocb2 OID ::= { id-sea aria256-ocb2(33)}"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part15 : String := "   id-aria128-gcm OID ::= { id-sea aria128-gcm(34)}
   id-aria192-gcm OID ::= { id-sea aria192-gcm(35)}
   id-aria256-gcm OID ::= { id-sea aria256-gcm(36)}"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part16 : String := "   id-aria128-ccm OID ::= { id-sea aria128-ccm(37)}
   id-aria192-ccm OID ::= { id-sea aria192-ccm(38)}
   id-aria256-ccm OID ::= { id-sea aria256-ccm(39)}"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part17 : String := "   id-aria128-kw OID ::= { id-sea aria128-kw(40)}
   id-aria192-kw OID ::= { id-sea aria192-kw(41)}
   id-aria256-kw OID ::= { id-sea aria256-kw(42)}"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part18 : String := "   -- ARIA Key-Wrap with Padding Algorithm (AES version: RFC 5649)"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part19 : String := "   id-aria128-kwp OID ::= { id-sea aria128-kwp(43)}
   id-aria192-kwp OID ::= { id-sea aria192-kwp(44)}
   id-aria256-kwp OID ::= { id-sea aria256-kwp(45)}
   AriaModeOfOperation ::= AlgorithmIdentifier
   { {AriaModeOfOperationAlgorithms} }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part20 : String := "   AriaModeOfOperationAlgorithms ALGORITHM ::= {
   aria128ecb  |aria128cbc  |aria128cfb  |aria128ofb  |aria128ctr  |
   aria192ecb  |aria192cbc  |aria192cfb  |aria192ofb  |aria192ctr  |
   aria256ecb  |aria256cbc  |aria256cfb  |aria256ofb  |aria256ctr  |
   aria128cmac |aria192cmac |aria256cmac |
   aria128ocb2 |aria192ocb2 |aria256ocb2 |
   aria128gcm  |aria192gcm  |aria256gcm  |
   aria128ccm  |aria192ccm  |aria256ccm  |
   aria128kw   |aria192kw   |aria256kw   |
   aria128kwp  |aria192kwp  |aria256kwp ,
   ... --Extensible
   }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part21 : String := "   aria128ecb  ALGORITHM ::=
   { OID id-aria128-ecb PARAMS AriaEcbParameters }
   aria128cbc  ALGORITHM ::=
   { OID id-aria128-cbc PARAMS AriaCbcParameters }
   aria128cfb  ALGORITHM ::=
   { OID id-aria128-cfb PARAMS AriaCfbParameters }
   aria128ofb  ALGORITHM ::=
   { OID id-aria128-ofb PARAMS AriaOfbParameters }
   aria128ctr  ALGORITHM ::=
   { OID id-aria128-ctr PARAMS AriaCtrParameters }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part22 : String := "   aria192ecb  ALGORITHM ::=
   { OID id-aria192-ecb PARAMS AriaEcbParameters }
   aria192cbc  ALGORITHM ::=
   { OID id-aria192-cbc PARAMS AriaCbcParameters }
   aria192cfb  ALGORITHM ::=
   { OID id-aria192-cfb PARAMS AriaCfbParameters }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part23 : String := "   aria192ofb  ALGORITHM ::=
   { OID id-aria192-ofb PARAMS AriaOfbParameters }
   aria192ctr  ALGORITHM ::=
   { OID id-aria192-ctr PARAMS AriaCtrParameters }
   aria256ecb  ALGORITHM ::=
   { OID id-aria256-ecb PARAMS AriaEcbParameters }
   aria256cbc  ALGORITHM ::=
   { OID id-aria256-cbc PARAMS AriaCbcParameters }
   aria256cfb  ALGORITHM ::=
   { OID id-aria256-cfb PARAMS AriaCfbParameters }
   aria256ofb  ALGORITHM ::=
   { OID id-aria256-ofb PARAMS AriaOfbParameters }
   aria256ctr  ALGORITHM ::=
   { OID id-aria256-ctr PARAMS AriaCtrParameters }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part24 : String := "   aria128cmac ALGORITHM ::=
   { OID id-aria128-cmac PARAMS AriaCmacParameters }
   aria192cmac ALGORITHM ::=
   { OID id-aria192-cmac PARAMS AriaCmacParameters }
   aria256cmac ALGORITHM ::=
   { OID id-aria256-cmac PARAMS AriaCmacParameters }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part25 : String := "   aria128ocb2 ALGORITHM ::=
   { OID id-aria128-ocb2 PARAMS AriaOcb2Parameters }
   aria192ocb2 ALGORITHM ::=
   { OID id-aria192-ocb2 PARAMS AriaOcb2Parameters }
   aria256ocb2 ALGORITHM ::=
   { OID id-aria256-ocb2 PARAMS AriaOcb2Parameters }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part26 : String := "   aria128gcm  ALGORITHM ::=
   { OID id-aria128-gcm PARAMS AriaGcmParameters }
   aria192gcm  ALGORITHM ::=
   { OID id-aria192-gcm PARAMS AriaGcmParameters }
   aria256gcm  ALGORITHM ::=
   { OID id-aria256-gcm PARAMS AriaGcmParameters }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part27 : String := "   aria128ccm  ALGORITHM ::=
   { OID id-aria128-ccm PARAMS AriaCcmParameters }
   aria192ccm  ALGORITHM ::=
   { OID id-aria192-ccm PARAMS AriaCcmParameters }
   aria256ccm  ALGORITHM ::=
   { OID id-aria256-ccm PARAMS AriaCcmParameters }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part28 : String := "   aria128kw   ALGORITHM ::= { OID id-aria128-kw }
   aria192kw   ALGORITHM ::= { OID id-aria192-kw }
   aria256kw   ALGORITHM ::= { OID id-aria256-kw }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part29 : String := "   aria128kwp   ALGORITHM ::= { OID id-aria128-kwp }
   aria192kwp   ALGORITHM ::= { OID id-aria192-kwp }
   aria256kwp   ALGORITHM ::= { OID id-aria256-kwp }
   AriaPadAlgo ::= CHOICE {
       specifiedPadAlgo   RELATIVE-OID,
       generalPadAlgo     OID
   }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part30 : String := "   AriaEcbParameters ::= SEQUENCE {
       padAlgo   AriaPadAlgo  DEFAULT specifiedPadAlgo:id-pad-null
   }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part31 : String := "   AriaCbcParameters ::= SEQUENCE {
       m         INTEGER       DEFAULT 1,"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part32 : String := "       -- number of stored ciphertext blocks
       padAlgo   AriaPadAlgo   DEFAULT specifiedPadAlgo:id-pad-1
   }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part33 : String := "   AriaCfbParameters ::= SEQUENCE {
       r         INTEGER,"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part34 : String := "       -- bit-length of feedback buffer, 128<=r<=128*1024
       k         INTEGER,"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part35 : String := "       -- bit-length of feedback variable, 1<=k<=128
       j         INTEGER,"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part36 : String := "       -- bit-length of plaintext/ciphertext block, 1<=j<=k
       padAlgo   AriaPadAlgo  DEFAULT specifiedPadAlgo:id-pad-null
   }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part37 : String := "   AriaOfbParameters ::= SEQUENCE {
       j         INTEGER,"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part38 : String := "       -- bit-length of plaintext/ciphertext block, 1<=j<=128
       padAlgo   AriaPadAlgo  DEFAULT specifiedPadAlgo:id-pad-null
   }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part39 : String := "   AriaCtrParameters ::= SEQUENCE {
       j         INTEGER,"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part40 : String := "       -- bit-length of plaintext/ciphertext block, 1<=j<=128
       padAlgo   AriaPadAlgo  DEFAULT specifiedPadAlgo:id-pad-null
   }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part41 : String := "   AriaCmacParameters ::= INTEGER -- bit-length of authentication tag"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part42 : String := "   AriaOcb2Parameters ::= INTEGER -- bit-length of authentication tag"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part43 : String := "   AriaGcmParameters  ::= SEQUENCE {
       s       INTEGER,   -- bit-length of starting variable
       t       INTEGER    -- bit-length of authentication tag
   }
   AriaCcmParameters  ::= SEQUENCE {
       w      INTEGER (2|3|4|5|6|7|8),"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part44 : String := "       -- length of message length field in octets
       t      INTEGER (32|48|64|80|96|112|128)"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part45 : String := "       -- bit-length of authentication tag
   }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part46 : String := "   ALGORITHM ::= CLASS {
       &id    OBJECT IDENTIFIER UNIQUE,
       &Type  OPTIONAL
   }
   WITH SYNTAX { OID &id  [PARAMS &Type] }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part47 : String := "   AlgorithmIdentifier { ALGORITHM:AlgoSet } ::= SEQUENCE {
       algorithm    ALGORITHM.&id( {AlgoSet} ),
       parameters ALGORITHM.&Type( {AlgoSet}{@algorithm} ) OPTIONAL
   }"

/-- (RFC 5794, appendix B, erratum 2064) -/
def AriaModesOfOperation.part48 : String := "   END"

/-- All of it. -/
def AriaModesOfOperation : String := "\n\n".intercalate ([AriaModesOfOperation.part1, AriaModesOfOperation.part2, AriaModesOfOperation.part3, AriaModesOfOperation.part4, AriaModesOfOperation.part5, AriaModesOfOperation.part6, AriaModesOfOperation.part7, AriaModesOfOperation.part8, AriaModesOfOperation.part9, AriaModesOfOperation.part10, AriaModesOfOperation.part11, AriaModesOfOperation.part12, AriaModesOfOperation.part13, AriaModesOfOperation.part14, AriaModesOfOperation.part15, AriaModesOfOperation.part16, AriaModesOfOperation.part17, AriaModesOfOperation.part18, AriaModesOfOperation.part19, AriaModesOfOperation.part20, AriaModesOfOperation.part21, AriaModesOfOperation.part22, AriaModesOfOperation.part23, AriaModesOfOperation.part24, AriaModesOfOperation.part25, AriaModesOfOperation.part26, AriaModesOfOperation.part27, AriaModesOfOperation.part28, AriaModesOfOperation.part29, AriaModesOfOperation.part30, AriaModesOfOperation.part31, AriaModesOfOperation.part32, AriaModesOfOperation.part33, AriaModesOfOperation.part34, AriaModesOfOperation.part35, AriaModesOfOperation.part36, AriaModesOfOperation.part37, AriaModesOfOperation.part38, AriaModesOfOperation.part39, AriaModesOfOperation.part40, AriaModesOfOperation.part41, AriaModesOfOperation.part42, AriaModesOfOperation.part43, AriaModesOfOperation.part44, AriaModesOfOperation.part45, AriaModesOfOperation.part46, AriaModesOfOperation.part47, AriaModesOfOperation.part48])

end Crypto.Modules.Rfc5794
