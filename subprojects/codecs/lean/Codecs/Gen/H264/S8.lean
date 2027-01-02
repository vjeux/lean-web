-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 8 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 8, from its words. -/
def put_blocks : Function where
  name := "put_blocks"
  «section» := "8"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.paren (.choice (.name "transform_size_8x8_flag") (.num 4) (.num 16)))) (.step (.after (.name "i") true))
      (.step (.call "process_8_5" [.name "i"]))]

/-- H264 8, from its words. -/
def decode_macroblock : Function where
  name := "decode_macroblock"
  «section» := "8"
  parameters := []
  body := [
    .assign (.name "Component") .is (.num 0),
    .branch (.between .ne (.name "mb_type") (.name "I_PCM"))
      (.block [
        .branch (.between .or (.between .or (.between .eq (.name "mb_type") (.name "P_Skip")) (.between .eq (.name "mb_type") (.name "B_Skip"))) (.between .and (.between .and (.between .eq (.name "CodedBlockPatternLuma") (.num 0)) (.between .eq (.name "CodedBlockPatternChroma") (.num 0))) (.between .ne (.call "MbModeOf" [.name "CurrMbAddr"]) (.name "Intra_16x16"))))
          (.step (.call "no_levels" [])) .skip,
        .step (.call "process_8_5_9" [])]) .skip,
    .branch (.call "MbIsInter" [.name "CurrMbAddr"])
      (.block [
        .step (.call "process_8_4" []),
        .assign (.name "Component") .is (.num 0),
        .step (.call "put_blocks" [])])
      (.step (.call "process_8_3" [])),
    .branch (.between .ne (.name "mb_type") (.name "I_PCM"))
      (.block [
        .branch (.between .eq (.name "ChromaArrayType") (.num 3))
          (.block [
            .assign (.name "Component") .is (.num 0),
            .step (.call "process_8_5_9" [])]) .skip,
        .branch (.between .eq (.call "MbModeOf" [.name "CurrMbAddr"]) (.name "Intra_16x16"))
          (.step (.call "process_8_5_2" [])) .skip,
        .branch (.between .ne (.name "ChromaArrayType") (.num 0))
          (.branch (.call "IsPrimary" [])
            (.step (.call "process_8_6_1_2" []))
            (.branch (.call "IsSwitching" [])
              (.step (.call "process_8_6_2_2" []))
              (.step (.call "process_8_5_4" [])))) .skip]) .skip]

/-- H264 8, from its words. -/
def begin_picture : Function where
  name := "begin_picture"
  «section» := "8"
  parameters := []
  body := [
    .branch (.between .eq (.name "PictureCount") (.num 0))
      (.forLoop (.assign (.name "s") .is (.num 0)) (.between .le (.name "s") (.num 16)) (.step (.after (.name "s") true))
        (.step (.call "begin_place" [.name "s"]))) .skip,
    .branch (.between .and (.between .eq (.name "PictureCount") (.num 0)) (.before .not (.name "IdrPicFlag")))
      (.step (.call "begin_at_recovery" [])) .skip,
    .assign (.name "IsSecond") .is (.call "is_second_field" []),
    .assign (.name "PairOf") .is (.before .minus (.num 1)),
    .branch (.name "IsSecond")
      (.block [
        .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
          (.branch (.between .and (.at (.name "IsUsed") (.name "s")) (.between .eq (.at (.name "NumberOf") (.name "s")) (.name "PictureCount")))
            (.assign (.name "PairOf") .is (.name "s")) .skip)])
      (.step (.after (.name "PictureCount") true)),
    .assign (.name "HasOperation5") .is (.num 0),
    .assign (.name "ReferenceOfPicture") .is (.name "nal_ref_idc"),
    .assign (.name "IdrFlagOfPicture") .is (.name "IdrPicFlag"),
    .step (.call "begin_place" [.name "CurrPic"]),
    .branch (.between .and (.between .ne (.name "frame_num") (.name "PrevRefFrameNum")) (.between .ne (.name "frame_num") (.between .mod (.paren (.between .plus (.name "PrevRefFrameNum") (.num 1))) (.name "MaxFrameNum"))))
      (.step (.call "process_8_2_5_2" [])) .skip,
    .step (.call "process_8_2_1" []),
    .assign (.at (.name "HasTop") (.name "CurrPic")) .is (.between .or (.before .not (.name "field_pic_flag")) (.before .not (.name "bottom_field_flag"))),
    .assign (.at (.name "HasBottom") (.name "CurrPic")) .is (.between .or (.before .not (.name "field_pic_flag")) (.name "bottom_field_flag")),
    .assign (.at (.name "TopOf") (.name "CurrPic")) .is (.choice (.at (.name "HasTop") (.name "CurrPic")) (.name "TopFieldOrderCnt") (.name "BottomFieldOrderCnt")),
    .assign (.at (.name "BottomOf") (.name "CurrPic")) .is (.choice (.at (.name "HasBottom") (.name "CurrPic")) (.name "BottomFieldOrderCnt") (.name "TopFieldOrderCnt"))]

/-- H264 8, from its words. -/
def end_picture : Function where
  name := "end_picture"
  «section» := "8"
  parameters := []
  body := [
    .assign (.name "nal_ref_idc") .is (.name "ReferenceOfPicture"),
    .assign (.name "IdrPicFlag") .is (.name "IdrFlagOfPicture"),
    .branch (.between .and (.name "IdrPicFlag") (.name "no_output_of_prior_pics_flag"))
      (.step (.call "drop_all" [])) .skip,
    .branch (.name "nal_ref_idc")
      (.block [
        .step (.call "process_8_2_5" []),
        .step (.call "process_8_2_5_1" [])]) .skip,
    .branch (.name "HasOperation5")
      (.block [
        .assign (.name "tempPicOrderCnt") .is (.call "PicOrderCnt" [.name "CurrPic"]),
        .assign (.at (.name "TopOf") (.name "CurrPic")) .is (.between .minus (.at (.name "TopOf") (.name "CurrPic")) (.name "tempPicOrderCnt")),
        .assign (.at (.name "BottomOf") (.name "CurrPic")) .is (.between .minus (.at (.name "BottomOf") (.name "CurrPic")) (.name "tempPicOrderCnt"))]) .skip,
    .step (.call "empty_unneeded" []),
    .branch (.between .or (.name "IdrPicFlag") (.name "HasOperation5"))
      (.step (.call "flush" [])) .skip,
    .branch (.between .ge (.name "PairOf") (.num 0))
      (.step (.call "store_second" [.name "PairOf"])) .skip,
    .branch (.name "nal_ref_idc")
      (.block [
        .branch (.between .lt (.name "PairOf") (.num 0))
          (.block [
            .step (.call "make_room" []),
            .step (.call "store_current" [])]) .skip,
        .assign (.name "HasGapBehind") .is (.num 0),
        .assign (.name "FrameNumOfReference") .is (.choice (.name "HasOperation5") (.num 0) (.name "frame_num")),
        .assign (.name "PrevRefHasOperation5") .is (.name "HasOperation5"),
        .assign (.name "PrevRefIsBottom") .is (.name "bottom_field_flag"),
        .assign (.name "PrevRefTopFieldOrderCnt") .is (.at (.name "TopOf") (.name "CurrPic")),
        .branch (.between .eq (.name "pic_order_cnt_type") (.num 0))
          (.block [
            .assign (.name "PrevRefPicOrderCntMsb") .is (.name "PicOrderCntMsb"),
            .assign (.name "PrevRefPicOrderCntLsb") .is (.name "pic_order_cnt_lsb")]) .skip])
      (.branch (.between .lt (.name "PairOf") (.num 0))
        (.step (.call "store_unreferenced" [])) .skip),
    .assign (.name "FirstIsOpen") .is (.between .and (.name "field_pic_flag") (.before .not (.name "IsSecond"))),
    .assign (.name "FirstIsBottom") .is (.name "bottom_field_flag"),
    .assign (.name "FirstIsReference") .is (.between .gt (.name "nal_ref_idc") (.num 0)),
    .assign (.name "PrevHasOperation5") .is (.name "HasOperation5"),
    .assign (.name "PrevFrameNum") .is (.choice (.name "HasOperation5") (.num 0) (.name "frame_num")),
    .assign (.name "PrevFrameNumOffset") .is (.name "FrameNumOffset")]

/-- H264 8, from its words. -/
def process_8 : Function where
  name := "process_8"
  «section» := "8"
  parameters := []
  body := [
    .step (.call "section 8, 3" []),
    .step (.call "section 8, 4" []),
    .step (.call "section 8, 12" []),
    .step (.call "section 8, 13" []),
    .step (.call "section 8, 44" [])]

end Codecs.H264
