import Crypto.Rsa.Schemes

/-!
# Examples of DER

The examples that X.690 has for the encodings that this library writes, and the ones that RFC 8017 gives for DigestInfo.
-/

namespace Crypto.Test.Der

open Crypto

/-- spec 063 FR8: the examples of X.690 for the short and the long form of a length (8.1.3.4, 8.1.3.5), and the lengths on each side of the
change from one to the other and from one octet to two, each with as few octets as it needs (10.1). -/
theorem der_lengths :
    Der.length 38 = ofNatBE 1 0x26 ∧ Der.length 201 = ofNatBE 2 0x81c9 ∧ Der.length 0 = ofNatBE 1 0 ∧ Der.length 127 = ofNatBE 1 0x7f ∧
      Der.length 128 = ofNatBE 2 0x8180 ∧ Der.length 255 = ofNatBE 2 0x81ff ∧ Der.length 256 = ofNatBE 3 0x820100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- spec 063 FR8: X.690's example of an object identifier, {2 999 3} (8.19.5). -/
theorem der_object_identifier : Der.objectIdentifier [2, 999, 3] = ofNatBE 5 0x0603883703 := by decide +kernel

/-- What stands before the digest in the DigestInfo of the empty message. -/
def prefix_ (algorithm : Rsa.DigestAlgorithm) : ByteArray :=
  let info := Rsa.digestInfo algorithm .empty
  info.extract 0 (info.size - algorithm.hash.outputSize)

set_option maxRecDepth 100000 in
/-- spec 063 FR3, FR8: the encodings of DigestInfo that RFC 8017 lists (9.2, note 1), but for MD2's, which nothing in scope has. -/
theorem der_digest_info :
    prefix_ .md5 = ofNatBE 18 0x3020300c06082a864886f70d020505000410 ∧
      prefix_ .sha1 = ofNatBE 15 0x3021300906052b0e03021a05000414 ∧
      prefix_ .sha224 = ofNatBE 19 0x302d300d06096086480165030402040500041c ∧
      prefix_ .sha256 = ofNatBE 19 0x3031300d060960864801650304020105000420 ∧
      prefix_ .sha384 = ofNatBE 19 0x3041300d060960864801650304020205000430 ∧
      prefix_ .sha512 = ofNatBE 19 0x3051300d060960864801650304020305000440 ∧
      prefix_ .sha512_224 = ofNatBE 19 0x302d300d06096086480165030402050500041c ∧
      prefix_ .sha512_256 = ofNatBE 19 0x3031300d060960864801650304020605000420 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- spec 063 FR19: what stands before the digest of "abc" in the signatures that Node 26 makes with RIPEMD-160 and with SM3, as `crypto.publicDecrypt` shows it; and that MD5's and SHA-1's digests stand by themselves, one after the other (RFC 4346, 4.7). -/
theorem der_digest_info_of_node :
    prefix_ .ripemd160 = ofNatBE 15 0x3021300906052b2403020105000414 ∧ prefix_ .sm3 = ofNatBE 18 0x3030300c06082a811ccf5501837805000420 ∧
      Rsa.digestInfo .md5Sha1 "abc".toUTF8 = ofNatBE 36 0x900150983cd24fb0d6963f7d28e17f72a9993e364706816aba3e25717850c26c9cd0d89d := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Crypto.Test.Der
