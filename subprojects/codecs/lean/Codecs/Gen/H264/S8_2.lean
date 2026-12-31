-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 8.2 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 8.2.1. -/
def DiffPicOrderCnt : Function where
  name := "DiffPicOrderCnt"
  «section» := "8.2.1"
  parameters := ["picA", "picB"]
  body := [
    .give (some (.between .minus (.call "PicOrderCnt" [.name "picA"]) (.call "PicOrderCnt" [.name "picB"])))]

/-- H264 8.2.1, from its words. -/
def PicOrderCnt : Function where
  name := "PicOrderCnt"
  «section» := "8.2.1"
  parameters := ["picX"]
  body := [
    .give (some (.name "follows"))]

/-- H264 8.2.2, from its words. -/
def NextMbAddress : Function where
  name := "NextMbAddress"
  «section» := "8.2.2"
  parameters := ["n"]
  body := [
    .give (some (.between .plus (.name "n") (.num 1)))]

/-- H264 8.2.1, from its words. -/
def process_8_2_1 : Function where
  name := "process_8_2_1"
  «section» := "8.2.1"
  parameters := []
  body := [
    .step (.call "section 8.2.1, 4" []),
    .step (.call "section 8.2.1, 5" []),
    .step (.call "section 8.2.1, 6" []),
    .step (.call "section 8.2.1, 7" []),
    .step (.call "section 8.2.1, 8" []),
    .step (.call "section 8.2.1, 12" []),
    .step (.call "section 8.2.1, 14" []),
    .step (.call "section 8.2.1, 29" []),
    .step (.call "section 8.2.1, 34" []),
    .step (.call "section 8.2.1, 37" [])]

/-- H264 8.2.1.1, from its words. -/
def process_8_2_1_1 : Function where
  name := "process_8_2_1_1"
  «section» := "8.2.1.1"
  parameters := []
  body := [
    .step (.call "section 8.2.1.1, 5" []),
    .step (.call "section 8.2.1.1, 6" []),
    .branch (.between .and (.paren (.between .lt (.name "pic_order_cnt_lsb") (.name "prevPicOrderCntLsb"))) (.paren (.between .ge (.paren (.between .minus (.name "prevPicOrderCntLsb") (.name "pic_order_cnt_lsb"))) (.paren (.between .over (.name "MaxPicOrderCntLsb") (.num 2))))))
      (.assign (.name "PicOrderCntMsb") .is (.between .plus (.name "prevPicOrderCntMsb") (.name "MaxPicOrderCntLsb")))
      (.branch (.between .and (.paren (.between .gt (.name "pic_order_cnt_lsb") (.name "prevPicOrderCntLsb"))) (.paren (.between .gt (.paren (.between .minus (.name "pic_order_cnt_lsb") (.name "prevPicOrderCntLsb"))) (.paren (.between .over (.name "MaxPicOrderCntLsb") (.num 2))))))
        (.assign (.name "PicOrderCntMsb") .is (.between .minus (.name "prevPicOrderCntMsb") (.name "MaxPicOrderCntLsb")))
        (.assign (.name "PicOrderCntMsb") .is (.name "prevPicOrderCntMsb"))),
    .step (.call "section 8.2.1.1, 13" []),
    .assign (.name "TopFieldOrderCnt") .is (.between .plus (.name "PicOrderCntMsb") (.name "pic_order_cnt_lsb")),
    .step (.call "section 8.2.1.1, 15" [])]

/-- H264 8.2.1.2, from its words. -/
def process_8_2_1_2 : Function where
  name := "process_8_2_1_2"
  «section» := "8.2.1.2"
  parameters := []
  body := [
    .step (.call "section 8.2.1.2, 4" []),
    .step (.call "section 8.2.1.2, 6" []),
    .branch (.between .eq (.name "IdrPicFlag") (.num 1))
      (.assign (.name "FrameNumOffset") .is (.num 0))
      (.branch (.between .gt (.name "prevFrameNum") (.name "frame_num"))
        (.assign (.name "FrameNumOffset") .is (.between .plus (.name "prevFrameNumOffset") (.name "MaxFrameNum")))
        (.assign (.name "FrameNumOffset") .is (.name "prevFrameNumOffset"))),
    .branch (.between .ne (.name "num_ref_frames_in_pic_order_cnt_cycle") (.num 0))
      (.assign (.name "absFrameNum") .is (.between .plus (.name "FrameNumOffset") (.name "frame_num")))
      (.assign (.name "absFrameNum") .is (.num 0)),
    .branch (.between .and (.between .eq (.name "nal_ref_idc") (.num 0)) (.between .gt (.name "absFrameNum") (.num 0)))
      (.assign (.name "absFrameNum") .is (.between .minus (.name "absFrameNum") (.num 1))) .skip,
    .branch (.between .gt (.name "absFrameNum") (.num 0))
      (.block [
        .assign (.name "picOrderCntCycleCnt") .is (.between .over (.paren (.between .minus (.name "absFrameNum") (.num 1))) (.name "num_ref_frames_in_pic_order_cnt_cycle")),
        .assign (.name "frameNumInPicOrderCntCycle") .is (.between .mod (.paren (.between .minus (.name "absFrameNum") (.num 1))) (.name "num_ref_frames_in_pic_order_cnt_cycle"))]) .skip,
    .branch (.between .gt (.name "absFrameNum") (.num 0))
      (.block [
        .assign (.name "expectedPicOrderCnt") .is (.between .times (.name "picOrderCntCycleCnt") (.name "ExpectedDeltaPerPicOrderCntCycle")),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.name "frameNumInPicOrderCntCycle")) (.step (.after (.name "i") true))
          (.assign (.name "expectedPicOrderCnt") .is (.between .plus (.name "expectedPicOrderCnt") (.at (.name "offset_for_ref_frame") (.name "i"))))])
      (.assign (.name "expectedPicOrderCnt") .is (.num 0)),
    .branch (.between .eq (.name "nal_ref_idc") (.num 0))
      (.assign (.name "expectedPicOrderCnt") .is (.between .plus (.name "expectedPicOrderCnt") (.name "offset_for_non_ref_pic"))) .skip,
    .branch (.before .not (.name "field_pic_flag"))
      (.block [
        .assign (.name "TopFieldOrderCnt") .is (.between .plus (.name "expectedPicOrderCnt") (.at (.name "delta_pic_order_cnt") (.num 0))),
        .assign (.name "BottomFieldOrderCnt") .is (.between .plus (.between .plus (.name "TopFieldOrderCnt") (.name "offset_for_top_to_bottom_field")) (.at (.name "delta_pic_order_cnt") (.num 1)))])
      (.branch (.before .not (.name "bottom_field_flag"))
        (.assign (.name "TopFieldOrderCnt") .is (.between .plus (.name "expectedPicOrderCnt") (.at (.name "delta_pic_order_cnt") (.num 0))))
        (.assign (.name "BottomFieldOrderCnt") .is (.between .plus (.between .plus (.name "expectedPicOrderCnt") (.name "offset_for_top_to_bottom_field")) (.at (.name "delta_pic_order_cnt") (.num 0)))))]

/-- H264 8.2.1.3, from its words. -/
def process_8_2_1_3 : Function where
  name := "process_8_2_1_3"
  «section» := "8.2.1.3"
  parameters := []
  body := [
    .step (.call "section 8.2.1.3, 3" []),
    .step (.call "section 8.2.1.3, 4" []),
    .branch (.between .eq (.name "IdrPicFlag") (.num 1))
      (.assign (.name "FrameNumOffset") .is (.num 0))
      (.branch (.between .gt (.name "prevFrameNum") (.name "frame_num"))
        (.assign (.name "FrameNumOffset") .is (.between .plus (.name "prevFrameNumOffset") (.name "MaxFrameNum")))
        (.assign (.name "FrameNumOffset") .is (.name "prevFrameNumOffset"))),
    .branch (.between .eq (.name "IdrPicFlag") (.num 1))
      (.assign (.name "tempPicOrderCnt") .is (.num 0))
      (.branch (.between .eq (.name "nal_ref_idc") (.num 0))
        (.assign (.name "tempPicOrderCnt") .is (.between .minus (.between .times (.num 2) (.paren (.between .plus (.name "FrameNumOffset") (.name "frame_num")))) (.num 1)))
        (.assign (.name "tempPicOrderCnt") .is (.between .times (.num 2) (.paren (.between .plus (.name "FrameNumOffset") (.name "frame_num")))))),
    .branch (.before .not (.name "field_pic_flag"))
      (.block [
        .assign (.name "TopFieldOrderCnt") .is (.name "tempPicOrderCnt"),
        .assign (.name "BottomFieldOrderCnt") .is (.name "tempPicOrderCnt")])
      (.branch (.name "bottom_field_flag")
        (.assign (.name "BottomFieldOrderCnt") .is (.name "tempPicOrderCnt"))
        (.assign (.name "TopFieldOrderCnt") .is (.name "tempPicOrderCnt")))]

/-- H264 8.2.2, from its words. -/
def process_8_2_2 : Function where
  name := "process_8_2_2"
  «section» := "8.2.2"
  parameters := []
  body := [
    .step (.call "section 8.2.2, 5" []),
    .step (.call "section 8.2.2, table 6" []),
    .step (.call "section 8.2.2, 7" []),
    .step (.call "section 8.2.2, 8" []),
    .branch (.between .eq (.name "num_slice_groups_minus1") (.num 0))
      (.block [
        .assign (.at (.name "mapUnitToSliceGroupMap") (.name "i")) .is (.num 0)])
      (.block [
        .step (.call "section 8.2.2, 14" []),
        .step (.call "section 8.2.2, 15" []),
        .step (.call "section 8.2.2, 16" []),
        .step (.call "section 8.2.2, 17" []),
        .step (.call "section 8.2.2, 18" []),
        .step (.call "section 8.2.2, 19" []),
        .step (.call "section 8.2.2, 20" [])]),
    .step (.call "section 8.2.2, 21" [])]

/-- H264 8.2.3, from its words. -/
def process_8_2_3 : Function where
  name := "process_8_2_3"
  «section» := "8.2.3"
  parameters := []
  body := [
    .step (.call "section 8.2.3, 2" []),
    .step (.call "section 8.2.3, 3" []),
    .step (.call "section 8.2.3, 4" []),
    .step (.call "section 8.2.3, 12" [])]

/-- H264 8.2.4, from its words. -/
def process_8_2_4 : Function where
  name := "process_8_2_4"
  «section» := "8.2.4"
  parameters := []
  body := [
    .step (.call "section 8.2.4, 2" []),
    .step (.call "section 8.2.4, 5" []),
    .step (.call "section 8.2.4, 6" []),
    .step (.call "section 8.2.4, 7" []),
    .step (.call "section 8.2.4, 8" []),
    .step (.call "section 8.2.4, 13" []),
    .step (.call "section 8.2.4, 15" []),
    .step (.call "section 8.2.4, 19" [])]

/-- H264 8.2.4.1, from its words. -/
def process_8_2_4_1 : Function where
  name := "process_8_2_4_1"
  «section» := "8.2.4.1"
  parameters := []
  body := [
    .step (.call "section 8.2.4.1, 3" []),
    .step (.call "section 8.2.4.1, 7" []),
    .step (.call "section 8.2.4.1, 8" []),
    .step (.call "section 8.2.4.1, 9" [])]

/-- H264 8.2.4.2, from its words. -/
def process_8_2_4_2 : Function where
  name := "process_8_2_4_2"
  «section» := "8.2.4.2"
  parameters := []
  body := [
    .step (.call "section 8.2.4.2, 1" []),
    .step (.call "section 8.2.4.2, 3" []),
    .step (.call "section 8.2.4.2, 4" [])]

/-- H264 8.2.4.2.1, from its words. -/
def process_8_2_4_2_1 : Function where
  name := "process_8_2_4_2_1"
  «section» := "8.2.4.2.1"
  parameters := []
  body := [
    .step (.call "section 8.2.4.2.1, 1" []),
    .step (.call "section 8.2.4.2.1, 2" []),
    .step (.call "section 8.2.4.2.1, 3" []),
    .step (.call "section 8.2.4.2.1, 4" []),
    .step (.call "section 8.2.4.2.1, 5" [])]

/-- H264 8.2.4.2.2, from its words. -/
def process_8_2_4_2_2 : Function where
  name := "process_8_2_4_2_2"
  «section» := "8.2.4.2.2"
  parameters := []
  body := [
    .step (.call "section 8.2.4.2.2, 1" []),
    .step (.call "section 8.2.4.2.2, 2" []),
    .step (.call "section 8.2.4.2.2, 3" []),
    .step (.call "section 8.2.4.2.2, 5" []),
    .step (.call "section 8.2.4.2.2, 7" []),
    .step (.call "section 8.2.4.2.2, 10" []),
    .step (.call "section 8.2.4.2.2, 13" [])]

/-- H264 8.2.4.2.3, from its words. -/
def process_8_2_4_2_3 : Function where
  name := "process_8_2_4_2_3"
  «section» := "8.2.4.2.3"
  parameters := []
  body := [
    .step (.call "section 8.2.4.2.3, 1" []),
    .step (.call "section 8.2.4.2.3, 2" []),
    .step (.call "section 8.2.4.2.3, 3" []),
    .step (.call "section 8.2.4.2.3, 4" []),
    .step (.call "section 8.2.4.2.3, 7" []),
    .step (.call "section 8.2.4.2.3, 15" [])]

/-- H264 8.2.4.2.4, from its words. -/
def process_8_2_4_2_4 : Function where
  name := "process_8_2_4_2_4"
  «section» := "8.2.4.2.4"
  parameters := []
  body := [
    .step (.call "section 8.2.4.2.4, 1" []),
    .step (.call "section 8.2.4.2.4, 2" []),
    .step (.call "section 8.2.4.2.4, 3" []),
    .step (.call "section 8.2.4.2.4, 8" []),
    .step (.call "section 8.2.4.2.4, 11" []),
    .step (.call "section 8.2.4.2.4, 16" []),
    .step (.call "section 8.2.4.2.4, 20" []),
    .step (.call "section 8.2.4.2.4, 22" []),
    .step (.call "section 8.2.4.2.4, 25" []),
    .step (.call "section 8.2.4.2.4, 26" []),
    .step (.call "section 8.2.4.2.4, 27" [])]

/-- H264 8.2.4.2.5, from its words. -/
def process_8_2_4_2_5 : Function where
  name := "process_8_2_4_2_5"
  «section» := "8.2.4.2.5"
  parameters := []
  body := [
    .step (.call "section 8.2.4.2.5, 2" [])]

/-- H264 8.2.4.3, from its words. -/
def process_8_2_4_3 : Function where
  name := "process_8_2_4_3"
  «section» := "8.2.4.3"
  parameters := []
  body := [
    .branch (.between .eq (.at (.name "ref_pic_list_modification_flag_l") (.num 0)) (.num 1))
      (.block [
        .step (.call "section 8.2.4.3, 2" []),
        .step (.call "section 8.2.4.3, 5" [])]) .skip,
    .branch (.between .and (.between .eq (.name "slice_type") (.name "B")) (.between .eq (.at (.name "ref_pic_list_modification_flag_l") (.num 1)) (.num 1)))
      (.block [
        .step (.call "section 8.2.4.3, 12" []),
        .step (.call "section 8.2.4.3, 15" [])]) .skip]

/-- H264 8.2.4.3.1, from its words. -/
def process_8_2_4_3_1 : Function where
  name := "process_8_2_4_3_1"
  «section» := "8.2.4.3.1"
  parameters := []
  body := [
    .branch (.between .eq (.name "modification_of_pic_nums_idc") (.num 0))
      (.block [
        .branch (.between .lt (.between .minus (.at (.name "picNumLPred") (.name "X")) (.paren (.between .plus (.name "abs_diff_pic_num_minus1") (.num 1)))) (.num 0))
          (.assign (.at (.name "picNumLNoWrap") (.name "X")) .is (.between .plus (.between .minus (.at (.name "picNumLPred") (.name "X")) (.paren (.between .plus (.name "abs_diff_pic_num_minus1") (.num 1)))) (.name "MaxPicNum")))
          (.assign (.at (.name "picNumLNoWrap") (.name "X")) .is (.between .minus (.at (.name "picNumLPred") (.name "X")) (.paren (.between .plus (.name "abs_diff_pic_num_minus1") (.num 1)))))])
      (.block [
        .branch (.between .ge (.between .plus (.at (.name "picNumLPred") (.name "X")) (.paren (.between .plus (.name "abs_diff_pic_num_minus1") (.num 1)))) (.name "MaxPicNum"))
          (.assign (.at (.name "picNumLNoWrap") (.name "X")) .is (.between .minus (.between .plus (.at (.name "picNumLPred") (.name "X")) (.paren (.between .plus (.name "abs_diff_pic_num_minus1") (.num 1)))) (.name "MaxPicNum")))
          (.assign (.at (.name "picNumLNoWrap") (.name "X")) .is (.between .plus (.at (.name "picNumLPred") (.name "X")) (.paren (.between .plus (.name "abs_diff_pic_num_minus1") (.num 1)))))]),
    .step (.call "section 8.2.4.3.1, 8" []),
    .branch (.between .gt (.at (.name "picNumLNoWrap") (.name "X")) (.name "CurrPicNum"))
      (.assign (.at (.name "picNumL") (.name "X")) .is (.between .minus (.at (.name "picNumLNoWrap") (.name "X")) (.name "MaxPicNum")))
      (.assign (.at (.name "picNumL") (.name "X")) .is (.at (.name "picNumLNoWrap") (.name "X"))),
    .step (.call "section 8.2.4.3.1, 13" []),
    .step (.call "section 8.2.4.3.1, 14" []),
    .step (.call "section 8.2.4.3.1, 15" []),
    .step (.call "section 8.2.4.3.1, 17" []),
    .step (.call "section 8.2.4.3.1, 18" [])]

/-- H264 8.2.4.3.2, from its words. -/
def process_8_2_4_3_2 : Function where
  name := "process_8_2_4_3_2"
  «section» := "8.2.4.3.2"
  parameters := []
  body := [
    .step (.call "section 8.2.4.3.2, 3" []),
    .step (.call "section 8.2.4.3.2, 4" []),
    .step (.call "section 8.2.4.3.2, 6" []),
    .step (.call "section 8.2.4.3.2, 7" [])]

/-- H264 8.2.5, from its words. -/
def process_8_2_5 : Function where
  name := "process_8_2_5"
  «section» := "8.2.5"
  parameters := []
  body := [
    .step (.call "section 8.2.5, 3" []),
    .step (.call "section 8.2.5, 8" []),
    .step (.call "section 8.2.5, 13" [])]

/-- H264 8.2.5.1, from its words. -/
def process_8_2_5_1 : Function where
  name := "process_8_2_5_1"
  «section» := "8.2.5.1"
  parameters := []
  body := [
    .step (.call "section 8.2.5.1, 2" []),
    .step (.call "section 8.2.5.1, 6" []),
    .step (.call "section 8.2.5.1, 11" []),
    .step (.call "section 8.2.5.1, 14" []),
    .step (.call "section 8.2.5.1, 16" [])]

/-- H264 8.2.5.2, from its words. -/
def process_8_2_5_2 : Function where
  name := "process_8_2_5_2"
  «section» := "8.2.5.2"
  parameters := []
  body := [
    .step (.call "section 8.2.5.2, 6" []),
    .step (.call "section 8.2.5.2, 7" []),
    .step (.call "section 8.2.5.2, 16" []),
    .step (.call "section 8.2.5.2, 17" []),
    .step (.call "section 8.2.5.2, 18" []),
    .step (.call "section 8.2.5.2, 19" []),
    .step (.call "section 8.2.5.2, 21" [])]

/-- H264 8.2.5.3, from its words. -/
def process_8_2_5_3 : Function where
  name := "process_8_2_5_3"
  «section» := "8.2.5.3"
  parameters := []
  body := [
    .step (.call "section 8.2.5.3, 3" []),
    .step (.call "section 8.2.5.3, 4" [])]

/-- H264 8.2.5.4, from its words. -/
def process_8_2_5_4 : Function where
  name := "process_8_2_5_4"
  «section» := "8.2.5.4"
  parameters := []
  body := [
    .step (.call "section 8.2.5.4, 2" []),
    .step (.call "section 8.2.5.4, 6" []),
    .step (.call "section 8.2.5.4, 7" [])]

/-- H264 8.2.5.4.1, from its words. -/
def process_8_2_5_4_1 : Function where
  name := "process_8_2_5_4_1"
  «section» := "8.2.5.4.1"
  parameters := []
  body := [
    .assign (.name "picNumX") .is (.between .minus (.name "CurrPicNum") (.paren (.between .plus (.name "difference_of_pic_nums_minus1") (.num 1)))),
    .step (.call "section 8.2.5.4.1, 5" []),
    .step (.call "section 8.2.5.4.1, 6" [])]

/-- H264 8.2.5.4.2, from its words. -/
def process_8_2_5_4_2 : Function where
  name := "process_8_2_5_4_2"
  «section» := "8.2.5.4.2"
  parameters := []
  body := [
    .step (.call "section 8.2.5.4.2, 3" []),
    .step (.call "section 8.2.5.4.2, 4" [])]

/-- H264 8.2.5.4.3, from its words. -/
def process_8_2_5_4_3 : Function where
  name := "process_8_2_5_4_3"
  «section» := "8.2.5.4.3"
  parameters := []
  body := [
    .step (.call "section 8.2.5.4.3, 2" []),
    .step (.call "section 8.2.5.4.3, 3" []),
    .step (.call "section 8.2.5.4.3, 6" []),
    .step (.call "section 8.2.5.4.3, 7" [])]

/-- H264 8.2.5.4.4, from its words. -/
def process_8_2_5_4_4 : Function where
  name := "process_8_2_5_4_4"
  «section» := "8.2.5.4.4"
  parameters := []
  body := [
    .step (.call "section 8.2.5.4.4, 2" []),
    .step (.call "section 8.2.5.4.4, 4" []),
    .step (.call "section 8.2.5.4.4, 5" [])]

/-- H264 8.2.5.4.5, from its words. -/
def process_8_2_5_4_5 : Function where
  name := "process_8_2_5_4_5"
  «section» := "8.2.5.4.5"
  parameters := []
  body := [
    .step (.call "section 8.2.5.4.5, 3" [])]

/-- H264 8.2.5.4.6, from its words. -/
def process_8_2_5_4_6 : Function where
  name := "process_8_2_5_4_6"
  «section» := "8.2.5.4.6"
  parameters := []
  body := [
    .step (.call "section 8.2.5.4.6, 2" []),
    .step (.call "section 8.2.5.4.6, 4" []),
    .step (.call "section 8.2.5.4.6, 5" []),
    .step (.call "section 8.2.5.4.6, 6" []),
    .step (.call "section 8.2.5.4.6, 7" [])]

end Codecs.H264
