-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section A.3 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 A.3.1, from its words. -/
def is_of_first_profiles : Function where
  name := "is_of_first_profiles"
  «section» := "A.3.1"
  parameters := []
  body := [
    .give (some (.between .or (.between .or (.between .eq (.name "profile_idc") (.num 66)) (.between .eq (.name "profile_idc") (.num 77))) (.between .eq (.name "profile_idc") (.num 88))))]

/-- H264 A.3.1, from its words. -/
def LevelOf : Function where
  name := "LevelOf"
  «section» := "A.3.1"
  parameters := []
  body := [
    .give (some (.choice (.between .and (.between .and (.between .eq (.name "level_idc") (.num 11)) (.name "constraint_set3_flag")) (.paren (.between .or (.between .or (.between .eq (.name "profile_idc") (.num 66)) (.between .eq (.name "profile_idc") (.num 77))) (.between .eq (.name "profile_idc") (.num 88))))) (.num 9) (.name "level_idc")))]

/-- H264 A.3.1, from its words. -/
def MaxDpbFrames : Function where
  name := "MaxDpbFrames"
  «section» := "A.3.1"
  parameters := []
  body := [
    .give (some (.choice (.between .and (.between .le (.call "LevelOf" []) (.num 62)) (.between .gt (.at (.name "MaxDpbMbsOf") (.call "LevelOf" [])) (.num 0))) (.call "Min" [.between .over (.at (.name "MaxDpbMbsOf") (.call "LevelOf" [])) (.paren (.between .times (.name "PicWidthInMbs") (.name "FrameHeightInMbs"))), .num 16]) (.num 16)))]

/-- H264 A.3.1, from its words. -/
def dpb_size : Function where
  name := "dpb_size"
  «section» := "A.3.1"
  parameters := []
  body := [
    .give (some (.call "Max" [.call "Max" [.call "MaxDpbFrames" [], .name "max_num_ref_frames"], .num 1]))]

/-- H264 A.3.3, from its words. -/
def row_of_factors : Function where
  name := "row_of_factors"
  «section» := "A.3.3"
  parameters := []
  body := [
    .give (some (.choice (.between .eq (.name "profile_idc") (.num 100)) (.num 0) (.choice (.between .eq (.name "profile_idc") (.num 110)) (.num 1) (.choice (.between .eq (.name "profile_idc") (.num 122)) (.num 2) (.num 3)))))]

/-- H264 A.3.1, from the rows of its tables. -/
def MaxDpbMbsOf : Table where
  name := "MaxDpbMbsOf"
  «section» := "A.3.1"
  sizes := [.num 63]
  values := .numbers [63] 20 (-1) [
    0xaa001aa001aa001000000000000000000000000000000000002d0012d0011af410000000000000000000000000000000000008801080010800100000000000000000000000000000000000050010465101fa50000000000000000000000000000000000001fa501291009490000000000000000000000000000000094900949003850018d0018d000000000000000000000000000000000000000000000]

/-- H264 A.3.1, from the rows of its tables. -/
def MaxMBPSOf : Table where
  name := "MaxMBPSOf"
  «section» := "A.3.1"
  sizes := [.num 63]
  values := .numbers [63] 24 (-1) [
    0xff00017f80013fc0010000000000000000000000000000000000000000001fa4010f000109000100000000000000000000000000000000000000000007f80103c00103c001000000000000000000000000000000000000000000034bc101a5e1009e35000000000000000000000000000000000000000000004f1b004d59002e69000000000000000000000000000000000000002e69001771000bb90005ce0005ce000000000000000000000000000000000000000000000000000000]

/-- H264 A.3.1, from the rows of its tables. -/
def MaxFSOf : Table where
  name := "MaxFSOf"
  «section» := "A.3.1"
  sizes := [.num 63]
  values := .numbers [63] 18 (-1) [
    0x2200188006200100000000000000000000000000000000900124004564100000000000000000000000000000000220108004200100000000000000000000000000000000140103844065500000000000000000000000000000000065500c64018d00000000000000000000000000000634018d006340064001900000000000000000000000000000000000000000]

/-- H264 A.3.1, from the rows of its tables. -/
def MaxBROf : Table where
  name := "MaxBROf"
  «section» := "A.3.1"
  sizes := [.num 63]
  values := .numbers [63] 20 (-1) [
    0xc3501753013a981000000000000000000000000000000000003a9813a98120f59000000000000000000000000000000000000c3510c35104e210000000000000000000000000000000000004e21036b1027110000000000000000000000000000000000000fa100fa1007d10000000000000000000000000000000030100181000c10004100081000000000000000000000000000000000000000000000]

/-- H264 A.3.1, from the rows of its tables. -/
def MaxCPBOf : Table where
  name := "MaxCPBOf"
  «section» := "A.3.1"
  sizes := [.num 63]
  values := .numbers [63] 20 (-1) [
    0xc3501753013a981000000000000000000000000000000000003a9813a98120f59000000000000000000000000000000000000f4250f425061a90000000000000000000000000000000000004e21036b1027110000000000000000000000000000000000000fa100fa1007d1000000000000000000000000000000007d1003e9001f5000b00015f000000000000000000000000000000000000000000000]

/-- H264 A.3.1, from the rows of its tables. -/
def MaxVmvROf : Table where
  name := "MaxVmvROf"
  «section» := "A.3.1"
  sizes := [.num 63]
  values := .numbers [63] 14 (-1) [
    0x20018006001000000000000000000000000020108042010000000000000000000000000201080420100000000000000000000000002010804101000000000000000000000000010104040810000000000000000000000204081020404101040000000000000000000000000000000]

/-- H264 A.3.1, from the rows of its tables. -/
def MinCROf : Table where
  name := "MinCROf"
  «section» := "A.3.1"
  sizes := [.num 63]
  values := .numbers [63] 3 (-1) [
    0xdb0000036c00000dd000005ac00000db00001b6d8000000]

/-- H264 A.3.1, from the rows of its tables. -/
def MaxMvsPer2MbOf : Table where
  name := "MaxMvsPer2MbOf"
  «section» := "A.3.1"
  sizes := [.num 63]
  values := .numbers [63] 6 (-1) [
    0x11451000000000011451000000000011451000000000011461000000000000000000000000000000000000000000000]

/-- H264 A.3.3, from the rows of its tables. -/
def cpbBrVclFactorOf : Table where
  name := "cpbBrVclFactorOf"
  «section» := "A.3.3"
  sizes := [.num 4]
  values := .numbers [4] 12 (1250) [
    0xabeabe6d6000]

/-- H264 A.3.3, from the rows of its tables. -/
def cpbBrNalFactorOf : Table where
  name := "cpbBrNalFactorOf"
  «section» := "A.3.3"
  sizes := [.num 4]
  values := .numbers [4] 12 (1500) [
    0xce4ce4834000]

/-- H264 A.3.3.1, from the rows of its tables. -/
def MaxSubMbRectSizeOf : Table where
  name := "MaxSubMbRectSizeOf"
  «section» := "A.3.3.1"
  sizes := [.num 63]
  values := .numbers [63] 10 (-1) [
    0x241000000000000000002419064100000000000000090641906419040000000000000000000000]

/-- H264 A.3.3.2, from the rows of its tables. -/
def SliceRateOf : Table where
  name := "SliceRateOf"
  «section» := "A.3.3.2"
  sizes := [.num 63]
  values := .numbers [63] 6 (-1) [
    0x1965900000000001965900000000001967d00000000003df57000000000000000000000000000000000000000000000]

/-- H264 A.3.3.2, from the rows of its tables. -/
def MinBiPredSizeOf : Table where
  name := "MinBiPredSizeOf"
  «section» := "A.3.3.2"
  sizes := [.num 63]
  values := .numbers [63] 4 (-1) [
    0x999000000099900000009990000000990000000000000000000000000000000]

/-- H264 A.3.3.2, from the rows of its tables. -/
def Direct8x8Of : Table where
  name := "Direct8x8Of"
  «section» := "A.3.3.2"
  sizes := [.num 63]
  values := .numbers [63] 2 (-1) [
    0x2a0002a0002a0002a000000000000000]

/-- H264 A.3.3.2, from the rows of its tables. -/
def FrameMbsOnlyOf : Table where
  name := "FrameMbsOnlyOf"
  «section» := "A.3.3.2"
  sizes := [.num 63]
  values := .numbers [63] 2 (-1) [
    0x2a0002a000200000000002000aa80000]

/-- H264 A.3.3.3, from the rows of its tables. -/
def MaxSubMbRectSizeOfExtended : Table where
  name := "MaxSubMbRectSizeOfExtended"
  «section» := "A.3.3.3"
  sizes := [.num 63]
  values := .numbers [63] 10 (-1) [
    0x241000000000000000002419064100000000000000090641906419040000000000000000000000]

/-- H264 A.3.3.3, from the rows of its tables. -/
def MinBiPredSizeOfExtended : Table where
  name := "MinBiPredSizeOfExtended"
  «section» := "A.3.3.3"
  sizes := [.num 63]
  values := .numbers [63] 4 (-1) [
    0x999000000099900000009990000000990000000000000000000000000000000]

/-- H264 A.3.3.3, from the rows of its tables. -/
def FrameMbsOnlyOfExtended : Table where
  name := "FrameMbsOnlyOfExtended"
  «section» := "A.3.3.3"
  sizes := [.num 63]
  values := .numbers [63] 2 (-1) [
    0x2a0002a000200000000002000aa80000]

end Codecs.H264
