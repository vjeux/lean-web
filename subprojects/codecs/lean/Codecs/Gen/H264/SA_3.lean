-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section A.3 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 A.3.1, from its words. -/
def dpb_size : Function where
  name := "dpb_size"
  «section» := "A.3.1"
  parameters := []
  body := [
    .assign (.name "is1b") .is (.between .and (.between .and (.between .eq (.name "level_idc") (.num 11)) (.name "constraint_set3_flag")) (.paren (.between .or (.between .or (.between .eq (.name "profile_idc") (.num 66)) (.between .eq (.name "profile_idc") (.num 77))) (.between .eq (.name "profile_idc") (.num 88))))),
    .assign (.name "level") .is (.choice (.name "is1b") (.num 9) (.name "level_idc")),
    .assign (.name "most") .is (.choice (.between .and (.between .le (.name "level") (.num 62)) (.between .gt (.at (.name "MaxDpbMbsOf") (.name "level")) (.num 0))) (.call "Min" [.between .over (.at (.name "MaxDpbMbsOf") (.name "level")) (.paren (.between .times (.name "PicWidthInMbs") (.name "FrameHeightInMbs"))), .num 16]) (.num 16)),
    .give (some (.call "Max" [.call "Max" [.name "most", .name "max_num_ref_frames"], .num 1]))]

/-- H264 A.3.1, from the rows of its tables. -/
def MaxDpbMbsOf : Table where
  name := "MaxDpbMbsOf"
  «section» := "A.3.1"
  sizes := [.num 63]
  values := .numbers [63] 20 (-1) [
    0xaa001aa001aa001000000000000000000000000000000000002d0012d0011af410000000000000000000000000000000000008801080010800100000000000000000000000000000000000050010465101fa50000000000000000000000000000000000001fa501291009490000000000000000000000000000000094900949003850018d0018d000000000000000000000000000000000000000000000]

end Codecs.H264
