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
def IsTopField : Function where
  name := "IsTopField"
  «section» := "8.2.1"
  parameters := []
  body := [
    .give (some (.between .and (.name "field_pic_flag") (.before .not (.name "bottom_field_flag"))))]

/-- H264 8.2.1, from its words. -/
def PicOrderCnt : Function where
  name := "PicOrderCnt"
  «section» := "8.2.1"
  parameters := ["picX"]
  body := [
    .branch (.between .and (.at (.name "HasTop") (.name "picX")) (.at (.name "HasBottom") (.name "picX")))
      (.give (some (.call "Min" [.at (.name "TopOf") (.name "picX"), .at (.name "BottomOf") (.name "picX")]))) .skip,
    .give (some (.choice (.at (.name "HasTop") (.name "picX")) (.at (.name "TopOf") (.name "picX")) (.at (.name "BottomOf") (.name "picX"))))]

/-- H264 8.2.2, from its words. -/
def NextMbAddress : Function where
  name := "NextMbAddress"
  «section» := "8.2.2"
  parameters := ["n"]
  body := [
    .give (some (.between .plus (.name "n") (.num 1)))]

/-- H264 8.2.5, from its words. -/
def IsSecondOfShort : Function where
  name := "IsSecondOfShort"
  «section» := "8.2.5"
  parameters := []
  body := [
    .give (some (.between .and (.between .ge (.name "PairOf") (.num 0)) (.between .eq (.at (.at (.name "MarkOf") (.name "PairOf")) (.before .not (.name "bottom_field_flag"))) (.num 1))))]

/-- H264 8.2.5, from its words. -/
def mark_current : Function where
  name := "mark_current"
  «section» := "8.2.5"
  parameters := ["mark"]
  body := [
    .assign (.at (.at (.name "MarkOf") (.name "CurrPic")) (.name "bottom_field_flag")) .is (.name "mark"),
    .branch (.before .not (.name "field_pic_flag"))
      (.assign (.at (.at (.name "MarkOf") (.name "CurrPic")) (.num 1)) .is (.name "mark")) .skip]

/-- H264 8.2.5, from its words. -/
def IsReference : Function where
  name := "IsReference"
  «section» := "8.2.5"
  parameters := ["s"]
  body := [
    .give (some (.between .or (.between .gt (.at (.at (.name "MarkOf") (.name "s")) (.num 0)) (.num 0)) (.between .gt (.at (.at (.name "MarkOf") (.name "s")) (.num 1)) (.num 0))))]

/-- H264 8.2.5, from its words. -/
def mark_frame : Function where
  name := "mark_frame"
  «section» := "8.2.5"
  parameters := ["s", "mark"]
  body := [
    .assign (.at (.at (.name "MarkOf") (.name "s")) (.num 0)) .is (.name "mark"),
    .assign (.at (.at (.name "MarkOf") (.name "s")) (.num 1)) .is (.name "mark")]

/-- H264 8.2.5, from its words. -/
def IsFrameMarked : Function where
  name := "IsFrameMarked"
  «section» := "8.2.5"
  parameters := ["s", "mark"]
  body := [
    .give (some (.between .and (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 0)) (.name "mark")) (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 1)) (.name "mark"))))]

/-- H264 8.2.5.4.3, from its words. -/
def free_index : Function where
  name := "free_index"
  «section» := "8.2.5.4.3"
  parameters := ["but"]
  body := [
    .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
      (.branch (.between .ne (.name "s") (.name "but"))
        (.forLoop (.assign (.name "f") .is (.num 0)) (.between .lt (.name "f") (.num 2)) (.step (.after (.name "f") true))
          (.branch (.between .and (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.name "f")) (.num 2)) (.between .eq (.at (.name "LongTermFrameIdxOf") (.name "s")) (.name "long_term_frame_idx")))
            (.assign (.at (.at (.name "MarkOf") (.name "s")) (.name "f")) .is (.num 0)) .skip)) .skip)]

/-- H264 8.2.1, from its words. -/
def process_8_2_1 : Function where
  name := "process_8_2_1"
  «section» := "8.2.1"
  parameters := []
  body := [
    .branch (.between .eq (.name "pic_order_cnt_type") (.num 0))
      (.step (.call "process_8_2_1_1" []))
      (.branch (.between .eq (.name "pic_order_cnt_type") (.num 1))
        (.step (.call "process_8_2_1_2" []))
        (.step (.call "process_8_2_1_3" [])))]

/-- H264 8.2.1.1, from its words. -/
def process_8_2_1_1 : Function where
  name := "process_8_2_1_1"
  «section» := "8.2.1.1"
  parameters := []
  body := [
    .branch (.between .eq (.name "IdrPicFlag") (.num 1))
      (.block [
        .assign (.name "prevPicOrderCntMsb") .is (.num 0),
        .assign (.name "prevPicOrderCntLsb") .is (.num 0)])
      (.block [
        .branch (.between .eq (.name "PrevRefHasOperation5") (.num 1))
          (.block [
            .branch (.between .eq (.name "PrevRefIsBottom") (.num 0))
              (.block [
                .assign (.name "prevPicOrderCntMsb") .is (.num 0),
                .assign (.name "prevPicOrderCntLsb") .is (.name "PrevRefTopFieldOrderCnt")])
              (.block [
                .assign (.name "prevPicOrderCntMsb") .is (.num 0),
                .assign (.name "prevPicOrderCntLsb") .is (.num 0)])])
          (.block [
            .assign (.name "prevPicOrderCntMsb") .is (.name "PrevRefPicOrderCntMsb"),
            .assign (.name "prevPicOrderCntLsb") .is (.name "PrevRefPicOrderCntLsb")])]),
    .branch (.between .and (.paren (.between .lt (.name "pic_order_cnt_lsb") (.name "prevPicOrderCntLsb"))) (.paren (.between .ge (.paren (.between .minus (.name "prevPicOrderCntLsb") (.name "pic_order_cnt_lsb"))) (.paren (.between .over (.name "MaxPicOrderCntLsb") (.num 2))))))
      (.assign (.name "PicOrderCntMsb") .is (.between .plus (.name "prevPicOrderCntMsb") (.name "MaxPicOrderCntLsb")))
      (.branch (.between .and (.paren (.between .gt (.name "pic_order_cnt_lsb") (.name "prevPicOrderCntLsb"))) (.paren (.between .gt (.paren (.between .minus (.name "pic_order_cnt_lsb") (.name "prevPicOrderCntLsb"))) (.paren (.between .over (.name "MaxPicOrderCntLsb") (.num 2))))))
        (.assign (.name "PicOrderCntMsb") .is (.between .minus (.name "prevPicOrderCntMsb") (.name "MaxPicOrderCntLsb")))
        (.assign (.name "PicOrderCntMsb") .is (.name "prevPicOrderCntMsb"))),
    .branch (.between .eq (.name "bottom_field_flag") (.num 0))
      (.block [
        .assign (.name "TopFieldOrderCnt") .is (.between .plus (.name "PicOrderCntMsb") (.name "pic_order_cnt_lsb"))]) .skip,
    .branch (.between .eq (.call "IsTopField" []) (.num 0))
      (.block [
        .branch (.before .not (.name "field_pic_flag"))
          (.assign (.name "BottomFieldOrderCnt") .is (.between .plus (.name "TopFieldOrderCnt") (.name "delta_pic_order_cnt_bottom")))
          (.assign (.name "BottomFieldOrderCnt") .is (.between .plus (.name "PicOrderCntMsb") (.name "pic_order_cnt_lsb")))]) .skip]

/-- H264 8.2.1.2, from its words. -/
def process_8_2_1_2 : Function where
  name := "process_8_2_1_2"
  «section» := "8.2.1.2"
  parameters := []
  body := [
    .assign (.name "prevFrameNum") .is (.name "PrevFrameNum"),
    .branch (.between .eq (.name "IdrPicFlag") (.num 0))
      (.block [
        .branch (.between .eq (.name "PrevHasOperation5") (.num 1))
          (.block [
            .assign (.name "prevFrameNumOffset") .is (.num 0)])
          (.block [
            .assign (.name "prevFrameNumOffset") .is (.name "PrevFrameNumOffset")])]) .skip,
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
    .assign (.name "prevFrameNum") .is (.name "PrevFrameNum"),
    .branch (.between .eq (.name "IdrPicFlag") (.num 0))
      (.block [
        .branch (.between .eq (.name "PrevHasOperation5") (.num 1))
          (.block [
            .assign (.name "prevFrameNumOffset") .is (.num 0)])
          (.block [
            .assign (.name "prevFrameNumOffset") .is (.name "PrevFrameNumOffset")])]) .skip,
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
    .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
      (.branch (.call "IsReference" [.name "s"])
        (.block [
          .assign (.name "FrameNum") .is (.at (.name "FrameNumOf") (.name "s")),
          .block [
            .branch (.between .gt (.name "FrameNum") (.name "frame_num"))
              (.assign (.name "FrameNumWrap") .is (.between .minus (.name "FrameNum") (.name "MaxFrameNum")))
              (.assign (.name "FrameNumWrap") .is (.name "FrameNum"))],
          .assign (.at (.name "FrameNumWrapOf") (.name "s")) .is (.name "FrameNumWrap")]) .skip),
    .branch (.between .eq (.name "field_pic_flag") (.num 0))
      (.block [
        .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
          (.branch (.call "IsFrameMarked" [.name "s", .num 1])
            (.block [
              .assign (.name "FrameNumWrap") .is (.at (.name "FrameNumWrapOf") (.name "s")),
              .block [
                .assign (.name "PicNum") .is (.name "FrameNumWrap")],
              .assign (.at (.at (.name "PicNumOf") (.name "s")) (.num 0)) .is (.name "PicNum"),
              .assign (.at (.at (.name "PicNumOf") (.name "s")) (.num 1)) .is (.name "PicNum")]) .skip),
        .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
          (.branch (.call "IsFrameMarked" [.name "s", .num 2])
            (.block [
              .assign (.name "LongTermFrameIdx") .is (.at (.name "LongTermFrameIdxOf") (.name "s")),
              .block [
                .assign (.name "LongTermPicNum") .is (.name "LongTermFrameIdx")],
              .assign (.at (.at (.name "PicNumOf") (.name "s")) (.num 0)) .is (.name "LongTermPicNum"),
              .assign (.at (.at (.name "PicNumOf") (.name "s")) (.num 1)) .is (.name "LongTermPicNum")]) .skip)])
      (.block [
        .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
          (.forLoop (.assign (.name "f") .is (.num 0)) (.between .lt (.name "f") (.num 2)) (.step (.after (.name "f") true))
            (.branch (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.name "f")) (.num 1))
              (.block [
                .assign (.name "IsSameParity") .is (.between .eq (.name "f") (.name "bottom_field_flag")),
                .assign (.name "FrameNumWrap") .is (.at (.name "FrameNumWrapOf") (.name "s")),
                .block [
                  .branch (.between .eq (.name "IsSameParity") (.num 1))
                    (.block [
                      .assign (.name "PicNum") .is (.between .plus (.between .times (.num 2) (.name "FrameNumWrap")) (.num 1))])
                    (.block [
                      .assign (.name "PicNum") .is (.between .times (.num 2) (.name "FrameNumWrap"))])],
                .assign (.at (.at (.name "PicNumOf") (.name "s")) (.name "f")) .is (.name "PicNum")]) .skip)),
        .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
          (.forLoop (.assign (.name "f") .is (.num 0)) (.between .lt (.name "f") (.num 2)) (.step (.after (.name "f") true))
            (.branch (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.name "f")) (.num 2))
              (.block [
                .assign (.name "IsSameParity") .is (.between .eq (.name "f") (.name "bottom_field_flag")),
                .assign (.name "LongTermFrameIdx") .is (.at (.name "LongTermFrameIdxOf") (.name "s")),
                .block [
                  .branch (.between .eq (.name "IsSameParity") (.num 1))
                    (.block [
                      .assign (.name "LongTermPicNum") .is (.between .plus (.between .times (.num 2) (.name "LongTermFrameIdx")) (.num 1))])
                    (.block [
                      .assign (.name "LongTermPicNum") .is (.between .times (.num 2) (.name "LongTermFrameIdx"))])],
                .assign (.at (.at (.name "PicNumOf") (.name "s")) (.name "f")) .is (.name "LongTermPicNum")]) .skip))])]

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
    .branch (.between .eq (.name "IdrPicFlag") (.num 0))
      (.block [
        .invoke "process_8_2_4_1" [] []]) .skip]

/-- H264 8.2.5.1, from its words. -/
def process_8_2_5_1 : Function where
  name := "process_8_2_5_1"
  «section» := "8.2.5.1"
  parameters := []
  body := [
    .branch (.between .eq (.name "IdrPicFlag") (.num 1))
      (.block [
        .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
          (.step (.call "mark_frame" [.name "s", .num 0])),
        .branch (.between .eq (.name "long_term_reference_flag") (.num 0))
          (.block [
            .step (.call "mark_current" [.num 1]),
            .assign (.name "MaxLongTermFrameIdx") .is (.before .minus (.num 1))]) .skip,
        .branch (.between .eq (.name "long_term_reference_flag") (.num 1))
          (.block [
            .step (.call "mark_current" [.num 2]),
            .assign (.at (.name "LongTermFrameIdxOf") (.name "CurrPic")) .is (.num 0),
            .assign (.name "MaxLongTermFrameIdx") .is (.num 0)]) .skip])
      (.block [
        .branch (.between .eq (.name "adaptive_ref_pic_marking_mode_flag") (.num 0))
          (.block [
            .invoke "process_8_2_5_3" [] []])
          (.block [
            .invoke "process_8_2_5_4" [] []])]),
    .branch (.between .and (.before .not (.name "IdrPicFlag")) (.between .ne (.at (.at (.name "MarkOf") (.name "CurrPic")) (.name "bottom_field_flag")) (.num 2)))
      (.step (.call "mark_current" [.num 1])) .skip]

/-- H264 8.2.5.2, from its words. -/
def process_8_2_5_2 : Function where
  name := "process_8_2_5_2"
  «section» := "8.2.5.2"
  parameters := []
  body := [
    .assign (.name "number") .is (.name "frame_num"),
    .block [
      .block [
        .assign (.name "UnusedShortTermFrameNum") .is (.between .mod (.paren (.between .plus (.name "PrevRefFrameNum") (.num 1))) (.name "MaxFrameNum")),
        .whileLoop (.between .ne (.name "UnusedShortTermFrameNum") (.name "number"))
          (.block [
            .assign (.name "frame_num") .is (.name "UnusedShortTermFrameNum"),
            .block [
              .invoke "process_8_2_4_1" [] [],
              .invoke "process_8_2_5_3" [] [],
              .step (.call "store_missing" [])],
            .assign (.name "UnusedShortTermFrameNum") .is (.between .mod (.paren (.between .plus (.name "UnusedShortTermFrameNum") (.num 1))) (.name "MaxFrameNum"))]),
        .assign (.name "frame_num") .is (.name "number")]]]

/-- H264 8.2.5.3, from its words. -/
def process_8_2_5_3 : Function where
  name := "process_8_2_5_3"
  «section» := "8.2.5.3"
  parameters := []
  body := [
    .branch (.between .eq (.call "IsSecondOfShort" []) (.num 1))
      (.block [
        .assign (.at (.at (.name "MarkOf") (.name "CurrPic")) (.name "bottom_field_flag")) .is (.num 1)])
      (.block [
        .block [
          .block [
            .assign (.name "numShortTerm") .is (.num 0),
            .assign (.name "numLongTerm") .is (.num 0),
            .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
              (.block [
                .branch (.between .or (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 0)) (.num 1)) (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 1)) (.num 1)))
                  (.step (.after (.name "numShortTerm") true)) .skip,
                .branch (.between .or (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 0)) (.num 2)) (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 1)) (.num 2)))
                  (.step (.after (.name "numLongTerm") true)) .skip])]],
        .branch (.between .eq (.between .plus (.name "numShortTerm") (.name "numLongTerm")) (.call "Max" [.name "max_num_ref_frames", .num 1]))
          (.block [
            .require (.between .gt (.name "numShortTerm") (.num 0)),
            .assign (.name "least") .is (.before .minus (.num 1)),
            .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
              (.branch (.between .or (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 0)) (.num 1)) (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 1)) (.num 1)))
                (.branch (.between .or (.between .lt (.name "least") (.num 0)) (.between .lt (.at (.name "FrameNumWrapOf") (.name "s")) (.at (.name "FrameNumWrapOf") (.name "least"))))
                  (.assign (.name "least") .is (.name "s")) .skip) .skip),
            .step (.call "mark_frame" [.name "least", .num 0])]) .skip])]

/-- H264 8.2.5.4, from its words. -/
def process_8_2_5_4 : Function where
  name := "process_8_2_5_4"
  «section» := "8.2.5.4"
  parameters := []
  body := [
    .forLoop (.assign (.name "n") .is (.num 0)) (.between .lt (.name "n") (.name "OperationCount")) (.step (.after (.name "n") true))
      (.block [
        .step (.call "process_8_2_4_1" []),
        .assign (.name "memory_management_control_operation") .is (.at (.name "OperationOf") (.name "n")),
        .branch (.between .eq (.name "memory_management_control_operation") (.num 1))
          (.block [
            .assign (.name "difference_of_pic_nums_minus1") .is (.at (.name "DifferenceOf") (.name "n")),
            .step (.call "process_8_2_5_4_1" [])])
          (.branch (.between .eq (.name "memory_management_control_operation") (.num 2))
            (.block [
              .assign (.name "long_term_pic_num") .is (.at (.name "LongNumberOf") (.name "n")),
              .step (.call "process_8_2_5_4_2" [])])
            (.branch (.between .eq (.name "memory_management_control_operation") (.num 3))
              (.block [
                .assign (.name "difference_of_pic_nums_minus1") .is (.at (.name "DifferenceOf") (.name "n")),
                .assign (.name "long_term_frame_idx") .is (.at (.name "LongIndexOf") (.name "n")),
                .step (.call "process_8_2_5_4_3" [])])
              (.branch (.between .eq (.name "memory_management_control_operation") (.num 4))
                (.block [
                  .assign (.name "max_long_term_frame_idx_plus1") .is (.at (.name "LongMostOf") (.name "n")),
                  .step (.call "process_8_2_5_4_4" [])])
                (.branch (.between .eq (.name "memory_management_control_operation") (.num 5))
                  (.step (.call "process_8_2_5_4_5" []))
                  (.branch (.between .eq (.name "memory_management_control_operation") (.num 6))
                    (.block [
                      .assign (.name "long_term_frame_idx") .is (.at (.name "LongIndexOf") (.name "n")),
                      .step (.call "process_8_2_5_4_6" [])]) .skip)))))])]

/-- H264 8.2.5.4.1, from its words. -/
def process_8_2_5_4_1 : Function where
  name := "process_8_2_5_4_1"
  «section» := "8.2.5.4.1"
  parameters := []
  body := [
    .assign (.name "picNumX") .is (.between .minus (.name "CurrPicNum") (.paren (.between .plus (.name "difference_of_pic_nums_minus1") (.num 1)))),
    .branch (.between .eq (.name "field_pic_flag") (.num 0))
      (.step (.call "mark_frame" [.between .over (.call "place_of" [.num 1, .name "picNumX"]) (.num 2), .num 0])) .skip,
    .branch (.between .eq (.name "field_pic_flag") (.num 1))
      (.block [
        .assign (.name "at") .is (.call "place_of" [.num 1, .name "picNumX"]),
        .assign (.at (.at (.name "MarkOf") (.between .over (.name "at") (.num 2))) (.between .mod (.name "at") (.num 2))) .is (.num 0)]) .skip]

/-- H264 8.2.5.4.2, from its words. -/
def process_8_2_5_4_2 : Function where
  name := "process_8_2_5_4_2"
  «section» := "8.2.5.4.2"
  parameters := []
  body := [
    .branch (.between .eq (.name "field_pic_flag") (.num 0))
      (.step (.call "mark_frame" [.between .over (.call "place_of" [.num 2, .name "long_term_pic_num"]) (.num 2), .num 0])) .skip,
    .branch (.between .eq (.name "field_pic_flag") (.num 1))
      (.block [
        .assign (.name "at") .is (.call "place_of" [.num 2, .name "long_term_pic_num"]),
        .assign (.at (.at (.name "MarkOf") (.between .over (.name "at") (.num 2))) (.between .mod (.name "at") (.num 2))) .is (.num 0)]) .skip]

/-- H264 8.2.5.4.3, from its words. -/
def process_8_2_5_4_3 : Function where
  name := "process_8_2_5_4_3"
  «section» := "8.2.5.4.3"
  parameters := []
  body := [
    .block [
      .block [
        .assign (.name "picNumX") .is (.between .minus (.name "CurrPicNum") (.paren (.between .plus (.name "difference_of_pic_nums_minus1") (.num 1)))),
        .assign (.name "at") .is (.call "place_of" [.num 1, .name "picNumX"]),
        .require (.between .and (.before .not (.at (.name "IsMissing") (.between .over (.name "at") (.num 2)))) (.between .le (.name "long_term_frame_idx") (.name "MaxLongTermFrameIdx")))]],
    .step (.call "free_index" [.between .over (.name "at") (.num 2)]),
    .branch (.between .eq (.name "field_pic_flag") (.num 0))
      (.block [
        .step (.call "mark_frame" [.between .over (.name "at") (.num 2), .num 2]),
        .assign (.at (.name "LongTermFrameIdxOf") (.between .over (.name "at") (.num 2))) .is (.name "long_term_frame_idx")]) .skip,
    .branch (.between .eq (.name "field_pic_flag") (.num 1))
      (.block [
        .assign (.at (.at (.name "MarkOf") (.between .over (.name "at") (.num 2))) (.between .mod (.name "at") (.num 2))) .is (.num 2),
        .assign (.at (.name "LongTermFrameIdxOf") (.between .over (.name "at") (.num 2))) .is (.name "long_term_frame_idx")]) .skip]

/-- H264 8.2.5.4.4, from its words. -/
def process_8_2_5_4_4 : Function where
  name := "process_8_2_5_4_4"
  «section» := "8.2.5.4.4"
  parameters := []
  body := [
    .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
      (.forLoop (.assign (.name "f") .is (.num 0)) (.between .lt (.name "f") (.num 2)) (.step (.after (.name "f") true))
        (.branch (.between .and (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.name "f")) (.num 2)) (.between .gt (.at (.name "LongTermFrameIdxOf") (.name "s")) (.between .minus (.name "max_long_term_frame_idx_plus1") (.num 1))))
          (.assign (.at (.at (.name "MarkOf") (.name "s")) (.name "f")) .is (.num 0)) .skip)),
    .branch (.between .eq (.name "max_long_term_frame_idx_plus1") (.num 0))
      (.assign (.name "MaxLongTermFrameIdx") .is (.before .minus (.num 1))) .skip,
    .branch (.between .gt (.name "max_long_term_frame_idx_plus1") (.num 0))
      (.assign (.name "MaxLongTermFrameIdx") .is (.between .minus (.name "max_long_term_frame_idx_plus1") (.num 1))) .skip]

/-- H264 8.2.5.4.5, from its words. -/
def process_8_2_5_4_5 : Function where
  name := "process_8_2_5_4_5"
  «section» := "8.2.5.4.5"
  parameters := []
  body := [
    .block [
      .block [
        .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
          (.step (.call "mark_frame" [.name "s", .num 0])),
        .assign (.name "MaxLongTermFrameIdx") .is (.before .minus (.num 1)),
        .assign (.name "HasOperation5") .is (.num 1)]]]

/-- H264 8.2.5.4.6, from its words. -/
def process_8_2_5_4_6 : Function where
  name := "process_8_2_5_4_6"
  «section» := "8.2.5.4.6"
  parameters := []
  body := [
    .block [
      .block [
        .require (.between .le (.name "long_term_frame_idx") (.name "MaxLongTermFrameIdx")),
        .step (.call "free_index" [.name "CurrPic"])]],
    .block [
      .block [
        .assign (.at (.at (.name "MarkOf") (.name "CurrPic")) (.name "bottom_field_flag")) .is (.num 2),
        .assign (.at (.name "LongTermFrameIdxOf") (.name "CurrPic")) .is (.name "long_term_frame_idx")]],
    .branch (.between .eq (.name "field_pic_flag") (.num 0))
      (.step (.call "mark_frame" [.name "CurrPic", .num 2])) .skip]

end Codecs.H264
