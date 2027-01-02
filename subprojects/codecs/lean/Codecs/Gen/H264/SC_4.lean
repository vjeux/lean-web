-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section C.4 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 C.4.1, from its words. -/
def begin_place : Function where
  name := "begin_place"
  «section» := "C.4.1"
  parameters := ["s"]
  body := [
    .assign (.at (.name "IsUsed") (.name "s")) .is (.num 0),
    .assign (.at (.name "IsNeeded") (.name "s")) .is (.num 0),
    .assign (.at (.name "IsMissing") (.name "s")) .is (.num 0),
    .assign (.at (.name "HasTop") (.name "s")) .is (.num 0),
    .assign (.at (.name "HasBottom") (.name "s")) .is (.num 0),
    .assign (.at (.name "FrameNumOf") (.name "s")) .is (.num 0),
    .assign (.at (.name "FrameNumWrapOf") (.name "s")) .is (.num 0),
    .assign (.at (.name "LongTermFrameIdxOf") (.name "s")) .is (.num 0),
    .assign (.at (.name "NumberOf") (.name "s")) .is (.num 0),
    .assign (.at (.name "IsOfFields") (.name "s")) .is (.num 0),
    .forget (.at (.name "PlanesOf") (.name "s")),
    .forget (.at (.name "FieldsOf") (.name "s")),
    .assign (.at (.name "HasPlanes") (.name "s")) .is (.num 0),
    .assign (.at (.name "HasFields") (.name "s")) .is (.num 0),
    .step (.call "mark_frame" [.name "s", .num 0])]

/-- H264 C.4.1, from its words. -/
def fullness : Function where
  name := "fullness"
  «section» := "C.4.1"
  parameters := []
  body := [
    .assign (.name "count") .is (.num 0),
    .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
      (.assign (.name "count") .plus (.at (.name "IsUsed") (.name "s"))),
    .give (some (.name "count"))]

/-- H264 C.4.1, from its words. -/
def empty_place : Function where
  name := "empty_place"
  «section» := "C.4.1"
  parameters := []
  body := [
    .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
      (.branch (.before .not (.at (.name "IsUsed") (.name "s")))
        (.give (some (.name "s"))) .skip),
    .require (.num 0),
    .give (some (.num 0))]

/-- H264 C.4.1, from its words. -/
def keep_samples : Function where
  name := "keep_samples"
  «section» := "C.4.1"
  parameters := ["at"]
  body := [
    .assign (.at (.name "IsOfFields") (.name "at")) .is (.name "field_pic_flag"),
    .assign (.at (.name "HasFields") (.name "at")) .is (.name "field_pic_flag"),
    .assign (.at (.name "HasPlanes") (.name "at")) .is (.before .not (.name "field_pic_flag")),
    .branch (.name "field_pic_flag")
      (.block [
        .branch (.before .not (.name "IsSecond"))
          (.forget (.at (.name "FieldsOf") (.name "at"))) .skip,
        .assign (.at (.at (.name "FieldsOf") (.name "at")) (.name "bottom_field_flag")) .is (.name "S"),
        .forget (.at (.name "PlanesOf") (.name "at")),
        .step (.call "keep_motion" [.between .plus (.between .plus (.num 32) (.between .times (.num 2) (.name "at"))) (.name "bottom_field_flag")])])
      (.block [
        .assign (.at (.name "PlanesOf") (.name "at")) .is (.name "S"),
        .forget (.at (.name "FieldsOf") (.name "at")),
        .step (.call "keep_motion" [.name "at"])])]

/-- H264 C.4.2, from its words. -/
def store_missing : Function where
  name := "store_missing"
  «section» := "C.4.2"
  parameters := []
  body := [
    .branch (.between .ne (.name "pic_order_cnt_type") (.num 0))
      (.block [
        .assign (.name "isField") .is (.name "field_pic_flag"),
        .assign (.name "isBottom") .is (.name "bottom_field_flag"),
        .assign (.name "reference") .is (.name "nal_ref_idc"),
        .assign (.name "first") .is (.choice (.between .eq (.name "pic_order_cnt_type") (.num 1)) (.at (.name "delta_pic_order_cnt") (.num 0)) (.num 0)),
        .assign (.name "second") .is (.choice (.between .eq (.name "pic_order_cnt_type") (.num 1)) (.at (.name "delta_pic_order_cnt") (.num 1)) (.num 0)),
        .assign (.name "field_pic_flag") .is (.num 0),
        .assign (.name "bottom_field_flag") .is (.num 0),
        .assign (.name "nal_ref_idc") .is (.num 1),
        .assign (.at (.name "delta_pic_order_cnt") (.num 0)) .is (.num 0),
        .assign (.at (.name "delta_pic_order_cnt") (.num 1)) .is (.num 0),
        .step (.call "process_8_2_1" []),
        .assign (.name "field_pic_flag") .is (.name "isField"),
        .assign (.name "bottom_field_flag") .is (.name "isBottom"),
        .assign (.name "nal_ref_idc") .is (.name "reference"),
        .assign (.at (.name "delta_pic_order_cnt") (.num 0)) .is (.name "first"),
        .assign (.at (.name "delta_pic_order_cnt") (.num 1)) .is (.name "second")]) .skip,
    .step (.call "empty_unneeded" []),
    .step (.call "make_room" []),
    .assign (.name "at") .is (.call "empty_place" []),
    .step (.call "begin_place" [.name "at"]),
    .assign (.at (.name "IsUsed") (.name "at")) .is (.num 1),
    .assign (.at (.name "IsMissing") (.name "at")) .is (.num 1),
    .assign (.at (.name "HasTop") (.name "at")) .is (.num 1),
    .assign (.at (.name "HasBottom") (.name "at")) .is (.num 1),
    .assign (.at (.name "TopOf") (.name "at")) .is (.choice (.between .ne (.name "pic_order_cnt_type") (.num 0)) (.name "TopFieldOrderCnt") (.num 0)),
    .assign (.at (.name "BottomOf") (.name "at")) .is (.choice (.between .ne (.name "pic_order_cnt_type") (.num 0)) (.name "BottomFieldOrderCnt") (.num 0)),
    .assign (.at (.name "FrameNumOf") (.name "at")) .is (.name "frame_num"),
    .step (.call "mark_frame" [.name "at", .num 1]),
    .assign (.name "PrevFrameNum") .is (.name "frame_num"),
    .assign (.name "PrevFrameNumOffset") .is (.name "FrameNumOffset"),
    .assign (.name "PrevHasOperation5") .is (.num 0),
    .branch (.before .not (.name "ReferenceOfPicture"))
      (.block [
        .assign (.name "HasGapBehind") .is (.num 1),
        .assign (.name "FrameNumOfGap") .is (.name "frame_num")]) .skip]

/-- H264 C.4.4, from its words. -/
def empty_unneeded : Function where
  name := "empty_unneeded"
  «section» := "C.4.4"
  parameters := []
  body := [
    .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
      (.branch (.between .and (.between .and (.at (.name "IsUsed") (.name "s")) (.before .not (.at (.name "IsNeeded") (.name "s")))) (.before .not (.call "IsReference" [.name "s"])))
        (.assign (.at (.name "IsUsed") (.name "s")) .is (.num 0)) .skip)]

/-- H264 C.4.4, from its words. -/
def drop_all : Function where
  name := "drop_all"
  «section» := "C.4.4"
  parameters := []
  body := [
    .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
      (.assign (.at (.name "IsNeeded") (.name "s")) .is (.num 0))]

/-- H264 C.4.5.1, from its words. -/
def store_current : Function where
  name := "store_current"
  «section» := "C.4.5.1"
  parameters := []
  body := [
    .assign (.name "at") .is (.call "empty_place" []),
    .assign (.at (.name "IsUsed") (.name "at")) .is (.num 1),
    .assign (.at (.name "IsNeeded") (.name "at")) .is (.num 1),
    .assign (.at (.name "IsMissing") (.name "at")) .is (.num 0),
    .assign (.at (.name "NumberOf") (.name "at")) .is (.name "PictureCount"),
    .assign (.at (.name "HasTop") (.name "at")) .is (.at (.name "HasTop") (.name "CurrPic")),
    .assign (.at (.name "HasBottom") (.name "at")) .is (.at (.name "HasBottom") (.name "CurrPic")),
    .assign (.at (.name "TopOf") (.name "at")) .is (.at (.name "TopOf") (.name "CurrPic")),
    .assign (.at (.name "BottomOf") (.name "at")) .is (.at (.name "BottomOf") (.name "CurrPic")),
    .assign (.at (.name "FrameNumOf") (.name "at")) .is (.choice (.name "HasOperation5") (.num 0) (.name "frame_num")),
    .assign (.at (.name "LongTermFrameIdxOf") (.name "at")) .is (.at (.name "LongTermFrameIdxOf") (.name "CurrPic")),
    .assign (.at (.at (.name "MarkOf") (.name "at")) (.num 0)) .is (.at (.at (.name "MarkOf") (.name "CurrPic")) (.num 0)),
    .assign (.at (.at (.name "MarkOf") (.name "at")) (.num 1)) .is (.at (.at (.name "MarkOf") (.name "CurrPic")) (.num 1)),
    .step (.call "keep_samples" [.name "at"])]

/-- H264 C.4.5.1, from its words. -/
def store_second : Function where
  name := "store_second"
  «section» := "C.4.5.1"
  parameters := ["at"]
  body := [
    .assign (.at (.name "IsNeeded") (.name "at")) .is (.num 1),
    .assign (.at (.name "HasTop") (.name "at")) .is (.num 1),
    .assign (.at (.name "HasBottom") (.name "at")) .is (.num 1),
    .branch (.name "bottom_field_flag")
      (.assign (.at (.name "BottomOf") (.name "at")) .is (.at (.name "BottomOf") (.name "CurrPic")))
      (.assign (.at (.name "TopOf") (.name "at")) .is (.at (.name "TopOf") (.name "CurrPic"))),
    .assign (.at (.at (.name "MarkOf") (.name "at")) (.name "bottom_field_flag")) .is (.at (.at (.name "MarkOf") (.name "CurrPic")) (.name "bottom_field_flag")),
    .branch (.between .eq (.at (.at (.name "MarkOf") (.name "CurrPic")) (.name "bottom_field_flag")) (.num 2))
      (.assign (.at (.name "LongTermFrameIdxOf") (.name "at")) .is (.at (.name "LongTermFrameIdxOf") (.name "CurrPic"))) .skip,
    .step (.call "keep_samples" [.name "at"])]

/-- H264 C.4.5.2, from its words. -/
def store_unreferenced : Function where
  name := "store_unreferenced"
  «section» := "C.4.5.2"
  parameters := []
  body := [
    .whileLoop (.between .ge (.call "fullness" []) (.call "dpb_size" []))
      (.block [
        .assign (.name "first") .is (.call "first_needed" []),
        .branch (.between .or (.between .lt (.name "first") (.num 0)) (.between .lt (.call "PicOrderCnt" [.name "CurrPic"]) (.call "PicOrderCnt" [.name "first"])))
          (.block [
            .step (.call "show" [.name "PictureCount"]),
            .give (some (.num 0))]) .skip,
        .step (.call "bump" [])]),
    .step (.call "store_current" []),
    .give (some (.num 1))]

/-- H264 C.4.5.3, from its words. -/
def first_needed : Function where
  name := "first_needed"
  «section» := "C.4.5.3"
  parameters := []
  body := [
    .assign (.name "first") .is (.before .minus (.num 1)),
    .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
      (.branch (.between .and (.at (.name "IsUsed") (.name "s")) (.at (.name "IsNeeded") (.name "s")))
        (.branch (.between .or (.between .lt (.name "first") (.num 0)) (.between .lt (.call "PicOrderCnt" [.name "s"]) (.call "PicOrderCnt" [.name "first"])))
          (.assign (.name "first") .is (.name "s")) .skip) .skip),
    .give (some (.name "first"))]

/-- H264 C.4.5.3, from its words. -/
def bump : Function where
  name := "bump"
  «section» := "C.4.5.3"
  parameters := []
  body := [
    .assign (.name "first") .is (.call "first_needed" []),
    .require (.between .ge (.name "first") (.num 0)),
    .step (.call "show" [.at (.name "NumberOf") (.name "first")]),
    .assign (.at (.name "IsNeeded") (.name "first")) .is (.num 0),
    .branch (.before .not (.call "IsReference" [.name "first"]))
      (.assign (.at (.name "IsUsed") (.name "first")) .is (.num 0)) .skip]

/-- H264 C.4.5.3, from its words. -/
def make_room : Function where
  name := "make_room"
  «section» := "C.4.5.3"
  parameters := []
  body := [
    .whileLoop (.between .ge (.call "fullness" []) (.call "dpb_size" []))
      (.step (.call "bump" []))]

/-- H264 C.4.5.3, from its words. -/
def flush : Function where
  name := "flush"
  «section» := "C.4.5.3"
  parameters := []
  body := [
    .whileLoop (.between .ge (.call "first_needed" []) (.num 0))
      (.step (.call "bump" []))]

end Codecs.H264
