import Crypto.Basic.Bytes

/-!
# The table of Camellia

Written by `cipher-tables` from RFC 3713. Not a file to change.
-/

namespace Crypto.Camellia.Gen

/-- The table SBOX1 (RFC 3713, 2.4.1). -/
def sbox1 : ByteArray :=
  ofNatBE 16 0x70822cecb327c0e5e4855735ea0cae41 ++
  ofNatBE 16 0x23ef6b934519a521ed0e4f4e1d6592bd ++
  ofNatBE 16 0x86b8af8f7ceb1fce3e30dc5f5ec50b1a ++
  ofNatBE 16 0xa6e139cad5475d3dd9015ad651566c4d ++
  ofNatBE 16 0x8b0d9a66fbccb02d74122b20f0b18499 ++
  ofNatBE 16 0xdf4ccbc2347e76056db7a931d11704d7 ++
  ofNatBE 16 0x14583a61de1b111c320f9c165318f222 ++
  ofNatBE 16 0xfe44cfb2c3b57a912408e8a860fc6950 ++
  ofNatBE 16 0xaad0a07da1896297545b1e95e0ff64d2 ++
  ofNatBE 16 0x10c40048a3f775db8a03e6da093fdd94 ++
  ofNatBE 16 0x875c8302cd4a90337367f6f39d7fbfe2 ++
  ofNatBE 16 0x529bd826c837c63b81966f4b13be632e ++
  ofNatBE 16 0xe979a78c9f6ebc8e29f5f9b62ffdb459 ++
  ofNatBE 16 0x7898066ae74671bad425ab4288a28dfa ++
  ofNatBE 16 0x7207b955f8eeac0a36492a683c38f1a4 ++
  ofNatBE 16 0x4028d37bbbc943c115e3adf477c7809e

end Crypto.Camellia.Gen
