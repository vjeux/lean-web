import Codecs.Samples

/-! Sound as bytes. -/

namespace Codecs.SamplesTest

/-- spec 068 FR10: samples of a moment stand beside each other, each with its sign in whole bytes, the lowest first: here with 6, 12 and 24 bits. -/
def whole_samples_are_bytes : Bool :=
  let of (depth : Nat) (all : Array (Array Int)) : Option (List UInt8) := (Data.whole depth all).bytes?.map (·.toList)
  of 6 #[#[1, -1], #[-32, 31]] == some [0x01, 0xe0, 0xff, 0x1f]
    && of 12 #[#[-2, 0x123]] == some [0xfe, 0xff, 0x23, 0x01]
    && of 24 #[#[-0x800000]] == some [0x00, 0x00, 0x80]
#guard whole_samples_are_bytes

/-- spec 068 FR11: real samples are the four bytes of their binary32, the lowest first. -/
def real_samples_are_bytes : Bool :=
  (Data.real #[#[1.0], #[-0.5]]).bytes?.map (·.toList) == some [0x00, 0x00, 0x80, 0x3f, 0x00, 0x00, 0x00, 0xbf]
#guard real_samples_are_bytes

/-- spec 068 FR10: channels with different numbers of samples are no sound, and give no bytes; no channel at all is nothing. -/
def channels_have_one_length : Bool :=
  (Data.whole 16 #[#[1, 2], #[1]]).bytes? == none && (Data.whole 16 #[#[1, 2], #[3, 4]]).length? == some 2 && (Data.whole 16 #[]).bytes?.map (·.toList) == some []
#guard channels_have_one_length

end Codecs.SamplesTest
