import Crypto.Basic.Bytes

/-!
# The tables of SM4

Written by `cipher-tables` from GB/T 32907-2016. Not a file to change.
-/

namespace Crypto.Sm4.Gen

/-- The S-box (GB/T 32907-2016, 6.2). -/
def sbox : ByteArray :=
  ofNatBE 16 0xd690e9fecce13db716b614c228fb2c05 ++
  ofNatBE 16 0x2b679a762abe04c3aa44132649860699 ++
  ofNatBE 16 0x9c4250f491ef987a33540b43edcfac62 ++
  ofNatBE 16 0xe4b31ca9c908e89580df94fa758f3fa6 ++
  ofNatBE 16 0x4707a7fcf37317ba83593c19e6854fa8 ++
  ofNatBE 16 0x686b81b27164da8bf8eb0f4b70569d35 ++
  ofNatBE 16 0x1e240e5e6358d1a225227c3b01217887 ++
  ofNatBE 16 0xd40046579fd327524c3602e7a0c4c89e ++
  ofNatBE 16 0xeabf8ad240c738b5a3f7f2cef96115a1 ++
  ofNatBE 16 0xe0ae5da49b341a55ad933230f58cb1e3 ++
  ofNatBE 16 0x1df6e22e8266ca60c02923ab0d534e6f ++
  ofNatBE 16 0xd5db3745defd8e2f03ff6a726d6c5b51 ++
  ofNatBE 16 0x8d1baf92bbddbc7f11d95c411f105ad8 ++
  ofNatBE 16 0x0ac13188a5cd7bbd2d74d012b8e5b4b0 ++
  ofNatBE 16 0x8969974a0c96777e65b9f109c56ec684 ++
  ofNatBE 16 0x18f07dec3adc4d2079ee5f3ed7cb3948

/-- The system parameter FK (GB/T 32907-2016, 7.3). -/
def fk : List UInt32 :=
  [0xa3b1bac6, 0x56aa3350, 0x677d9197, 0xb27022dc]

/-- The fixed parameter CK, a word for each round (GB/T 32907-2016, 7.3). -/
def ck : List UInt32 :=
  [0x00070e15, 0x1c232a31, 0x383f464d, 0x545b6269, 0x70777e85, 0x8c939aa1, 0xa8afb6bd, 0xc4cbd2d9,
   0xe0e7eef5, 0xfc030a11, 0x181f262d, 0x343b4249, 0x50575e65, 0x6c737a81, 0x888f969d, 0xa4abb2b9,
   0xc0c7ced5, 0xdce3eaf1, 0xf8ff060d, 0x141b2229, 0x30373e45, 0x4c535a61, 0x686f767d, 0x848b9299,
   0xa0a7aeb5, 0xbcc3cad1, 0xd8dfe6ed, 0xf4fb0209, 0x10171e25, 0x2c333a41, 0x484f565d, 0x646b7279]

end Crypto.Sm4.Gen
