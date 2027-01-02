import Crypto.Mac.Hmac

/-!
# Examples of HMAC

Examples that the standards publish, computed by the kernel. NIST's and Wycheproof's vectors run in the suites `crypto/cavp` and
`crypto/wycheproof`.
-/

namespace Crypto.Test.Kdf

set_option maxRecDepth 100000 in
/-- spec 063 FR1: HMAC with MD5 of "Hi There" (RFC 2202, 2). -/
theorem hmac_md5_example : hmac .md5 (ofNatBE 16 0x0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b) (ofNatBE 8 0x4869205468657265) =
    ofNatBE 16 0x9294727a3638bb1c13f48ef8158bfc9d := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: HMAC with SHA-256 of "Hi There" (RFC 4231, 4.2). -/
theorem hmac_example : hmac .sha256 (ofNatBE 20 0x0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b) (ofNatBE 8 0x4869205468657265) =
    ofNatBE 32 0xb0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7 := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1, FR15: HMAC-SHA-256-128, "Test with a truncation of output to 128 bits" (RFC 4231, 4.6). A code has no more bits than its digest
(RFC 2104, 5), and one of 12 bits has 4 bits 0 at the end of its second byte. -/
theorem hmac_truncated_example :
    let code (t : Nat) := (hmacTruncated .sha256 t (ofNatBE 20 0x0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c)
      (ofNatBE 20 0x546573742057697468205472756e636174696f6e)).map (·.bytes)
    code 128 = some (ofNatBE 16 0xa3b6167473100ee06e0c796c2955552b) ∧ code 12 = some (ofNatBE 2 0xa3b0) ∧
      (code 256).isSome ∧ code 257 = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Crypto.Test.Kdf
