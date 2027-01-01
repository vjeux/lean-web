import Crypto.Basic.Bytes

/-!
# The tables of RC2

Written by `cipher-tables` from RFC 2268. Not a file to change.
-/

namespace Crypto.Rc2.Gen

/-- The table PITABLE (RFC 2268, 2). -/
def piTable : ByteArray :=
  ofNatBE 16 0xd978f9c419ddb5ed28e9fd794aa0d89d ++
  ofNatBE 16 0xc67e37832b76538e624c6488448bfba2 ++
  ofNatBE 16 0x179a59f587b34f1361456d8d09817d32 ++
  ofNatBE 16 0xbd8f40eb86b77b0bf09521225c6b4e82 ++
  ofNatBE 16 0x54d66593ce60b21c7356c014a78cf1dc ++
  ofNatBE 16 0x1275ca1f3bbee4d1423dd430a33cb626 ++
  ofNatBE 16 0x6fbf0eda4669075727f21d9bbc944303 ++
  ofNatBE 16 0xf811c7f690ef3ee706c3d52fc8661ed7 ++
  ofNatBE 16 0x08e8eade8052eef784aa72ac354d6a2a ++
  ofNatBE 16 0x961ad2715a1549744b9fd05e0418a4ec ++
  ofNatBE 16 0xc2e0416e0f51cbcc2491af50a1f47039 ++
  ofNatBE 16 0x997c3a8523b8b47afc02365b25559731 ++
  ofNatBE 16 0x2d5dfa98e38a92ae05df2910676cbac9 ++
  ofNatBE 16 0xd300e6cfe19ea82c6316013f58e289a9 ++
  ofNatBE 16 0x0d38341bab33ffb0bb480c5fb9b1cd2e ++
  ofNatBE 16 0xc5f3db47e5a59c770aa62068fe7fc1ad

/-- Table: the version number for each number of effective key bits up to 255 (RFC 2268, 6). -/
def versions : ByteArray :=
  ofNatBE 16 0xbd56eaf2a2f1ac2ab093d19c1b33fdd0 ++
  ofNatBE 16 0x3004b6dc7ddf324bf7cb459b31bb215a ++
  ofNatBE 16 0x419fe1d94a4d9edaa0682cc3275f8036 ++
  ofNatBE 16 0x3eeefb951afecea834a913f0a63fd80c ++
  ofNatBE 16 0x7824af2352c16717f56690e7e807b860 ++
  ofNatBE 16 0x48e61e53f392a4728c08156e860084fa ++
  ofNatBE 16 0xf47f8a4219f6dbcd148d5012ba3c064e ++
  ofNatBE 16 0xecb33511a1888e2b9499b77174d3e4bf ++
  ofNatBE 16 0x3ade960ebc0aed77fc376b03798962c6 ++
  ofNatBE 16 0xd7c0d27c6a8b22a35b055d0275d561e3 ++
  ofNatBE 16 0x188f5551ad1f0b5e85e5c25763ca3d6c ++
  ofNatBE 16 0xb4c5cc70b291590d4720c84f58e001e2 ++
  ofNatBE 16 0x1638c46f3b0f6546be7e2d7b82f940b5 ++
  ofNatBE 16 0x1d73f8eb26c787972554b128aa989da5 ++
  ofNatBE 16 0x646d7ad4108144ef49d6ae2edd765c2f ++
  ofNatBE 16 0xa71cc909699a83cf2939b9e94cff43ab

end Crypto.Rc2.Gen
