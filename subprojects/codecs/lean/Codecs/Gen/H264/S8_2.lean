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

/-- H264 8.2.2, from its words. -/
def NextMbAddress : Function where
  name := "NextMbAddress"
  «section» := "8.2.2"
  parameters := ["n"]
  body := [
    .assign (.name "i") .is (.between .plus (.name "n") (.num 1)),
    .whileLoop (.between .and (.between .lt (.name "i") (.name "PicSizeInMbs")) (.between .ne (.at (.name "MbToSliceGroupMap") (.name "i")) (.at (.name "MbToSliceGroupMap") (.name "n"))))
      (.step (.after (.name "i") true)),
    .assign (.name "nextMbAddress") .is (.name "i"),
    .give (some (.name "nextMbAddress"))]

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
    .branch (.between .ge (.name "picX") (.num 32))
      (.give (some (.choice (.between .mod (.name "picX") (.num 2)) (.at (.name "BottomOf") (.between .minus (.between .over (.name "picX") (.num 2)) (.num 16))) (.at (.name "TopOf") (.between .minus (.between .over (.name "picX") (.num 2)) (.num 16)))))) .skip,
    .branch (.between .and (.at (.name "HasTop") (.name "picX")) (.at (.name "HasBottom") (.name "picX")))
      (.give (some (.call "Min" [.at (.name "TopOf") (.name "picX"), .at (.name "BottomOf") (.name "picX")]))) .skip,
    .give (some (.choice (.at (.name "HasTop") (.name "picX")) (.at (.name "TopOf") (.name "picX")) (.at (.name "BottomOf") (.name "picX"))))]

/-- H264 8.2.3, from its words. -/
def begin_slice : Function where
  name := "begin_slice"
  «section» := "8.2.3"
  parameters := []
  body := [
    .assign (.name "Part") .is (.num 2)]

/-- H264 8.2.3, from its words. -/
def keep_partition : Function where
  name := "keep_partition"
  «section» := "8.2.3"
  parameters := []
  body := [
    .assign (.at (.name "PartBegin") (.name "nal_unit_type")) .is (.call "get_position" []),
    .assign (.name "last") .is (.between .minus (.between .times (.num 8) (.name "Input_Size")) (.num 1)),
    .whileLoop (.between .and (.between .gt (.name "last") (.call "get_position" [])) (.before .not (.call "bit_at" [.name "last"])))
      (.step (.after (.name "last") false)),
    .assign (.at (.name "PartEnd") (.name "nal_unit_type")) .is (.name "last"),
    .step (.call "advance" [.between .minus (.name "last") (.call "get_position" [])])]

/-- H264 8.2.3, from its words. -/
def take_partition : Function where
  name := "take_partition"
  «section» := "8.2.3"
  parameters := ["kind"]
  body := [
    .branch (.between .and (.between .eq (.name "nal_unit_type") (.num 2)) (.between .ne (.name "Part") (.name "kind")))
      (.block [
        .require (.there (.at (.name "PartBegin") (.name "kind"))),
        .require (.between .or (.between .eq (.name "Part") (.num 2)) (.between .le (.call "get_position" []) (.at (.name "PartEnd") (.name "Part")))),
        .assign (.at (.name "PartBegin") (.name "Part")) .is (.call "get_position" []),
        .step (.call "advance" [.between .minus (.at (.name "PartBegin") (.name "kind")) (.call "get_position" [])]),
        .assign (.name "Part") .is (.name "kind")]) .skip]

/-- H264 8.2.3, from its words. -/
def slice_in_parts : Function where
  name := "slice_in_parts"
  «section» := "8.2.3"
  parameters := ["sizeOfIntra", "sizeOfInter", "size"]
  body := [
    .require (.before .not (.name "entropy_coding_mode_flag")),
    .forget (.name "PartBegin"),
    .forget (.name "PartEnd"),
    .branch (.between .gt (.name "sizeOfIntra") (.num 0))
      (.block [
        .assign (.name "nal_unit_type") .is (.num 3),
        .assign (.name "Input_Size") .is (.name "sizeOfIntra"),
        .step (.call "slice_data_partition_b_layer_rbsp" [])]) .skip,
    .step (.call "advance" [.between .minus (.between .times (.num 8) (.name "sizeOfIntra")) (.call "get_position" [])]),
    .branch (.between .gt (.name "sizeOfInter") (.num 0))
      (.block [
        .assign (.name "nal_unit_type") .is (.num 4),
        .assign (.name "Input_Size") .is (.between .plus (.name "sizeOfIntra") (.name "sizeOfInter")),
        .step (.call "slice_data_partition_c_layer_rbsp" [])]) .skip,
    .step (.call "advance" [.between .minus (.between .times (.num 8) (.paren (.between .plus (.name "sizeOfIntra") (.name "sizeOfInter")))) (.call "get_position" [])]),
    .assign (.name "nal_unit_type") .is (.num 2),
    .assign (.name "Input_Size") .is (.between .plus (.between .plus (.name "sizeOfIntra") (.name "sizeOfInter")) (.name "size")),
    .assign (.name "IsJoined") .is (.num 1),
    .step (.call "slice_data_partition_a_layer_rbsp" []),
    .assign (.name "IsJoined") .is (.num 0),
    .step (.call "close_partitions" [])]

/-- H264 8.2.3, from its words. -/
def close_partitions : Function where
  name := "close_partitions"
  «section» := "8.2.3"
  parameters := []
  body := [
    .forLoop (.assign (.name "kind") .is (.num 3)) (.between .lt (.name "kind") (.num 5)) (.step (.after (.name "kind") true))
      (.require (.between .or (.before .not (.there (.at (.name "PartBegin") (.name "kind")))) (.between .eq (.at (.name "PartBegin") (.name "kind")) (.at (.name "PartEnd") (.name "kind")))))]

/-- H264 8.2.4.2.1, from its words. -/
def IsEntry : Function where
  name := "IsEntry"
  «section» := "8.2.4.2.1"
  parameters := ["s", "mark"]
  body := [
    .branch (.between .and (.between .and (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1)) (.between .eq (.name "pic_order_cnt_type") (.num 0))) (.at (.name "IsMissing") (.name "s")))
      (.give (some (.num 0))) .skip,
    .give (some (.choice (.name "field_pic_flag") (.between .or (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 0)) (.name "mark")) (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 1)) (.name "mark"))) (.call "IsFrameMarked" [.name "s", .name "mark"])))]

/-- H264 8.2.4.2.1, from its words. -/
def is_placed : Function where
  name := "is_placed"
  «section» := "8.2.4.2.1"
  parameters := ["kind", "s"]
  body := [
    .forLoop (.assign (.name "n") .is (.num 0)) (.between .lt (.name "n") (.at (.name "PlaceCount") (.name "kind"))) (.step (.after (.name "n") true))
      (.branch (.between .eq (.at (.at (.name "PlaceOf") (.name "kind")) (.name "n")) (.name "s"))
        (.give (some (.num 1))) .skip),
    .give (some (.num 0))]

/-- H264 8.2.4.2.1, from its words. -/
def KeyOf : Function where
  name := "KeyOf"
  «section» := "8.2.4.2.1"
  parameters := ["s", "mark"]
  body := [
    .give (some (.choice (.between .eq (.name "mark") (.num 2)) (.at (.name "LongTermFrameIdxOf") (.name "s")) (.choice (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1)) (.call "PicOrderCnt" [.name "s"]) (.at (.name "FrameNumWrapOf") (.name "s")))))]

/-- H264 8.2.4.2.1, from its words. -/
def put_places : Function where
  name := "put_places"
  «section» := "8.2.4.2.1"
  parameters := ["kind", "mark", "isDown", "part"]
  body := [
    .doLoop
      (.block [
        .assign (.name "best") .is (.before .minus (.num 1)),
        .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
          (.branch (.between .and (.between .and (.call "IsEntry" [.name "s", .name "mark"]) (.before .not (.call "is_placed" [.name "kind", .name "s"]))) (.paren (.between .or (.between .eq (.name "part") (.num 0)) (.call "is_in_part" [.name "s", .name "part"]))))
            (.branch (.between .or (.between .lt (.name "best") (.num 0)) (.paren (.choice (.name "isDown") (.between .gt (.call "KeyOf" [.name "s", .name "mark"]) (.call "KeyOf" [.name "best", .name "mark"])) (.between .lt (.call "KeyOf" [.name "s", .name "mark"]) (.call "KeyOf" [.name "best", .name "mark"])))))
              (.assign (.name "best") .is (.name "s")) .skip) .skip),
        .branch (.between .ge (.name "best") (.num 0))
          (.block [
            .assign (.at (.at (.name "PlaceOf") (.name "kind")) (.at (.name "PlaceCount") (.name "kind"))) .is (.name "best"),
            .step (.after (.at (.name "PlaceCount") (.name "kind")) true)]) .skip])
      (.between .ge (.name "best") (.num 0))]

/-- H264 8.2.4.2.1, from its words. -/
def put_entry : Function where
  name := "put_entry"
  «section» := "8.2.4.2.1"
  parameters := ["X", "entry"]
  body := [
    .assign (.at (.at (.name "RefPicList") (.name "X")) (.name "ListCount")) .is (.name "entry"),
    .step (.after (.name "ListCount") true)]

/-- H264 8.2.4.2.1, from its words. -/
def put_frames : Function where
  name := "put_frames"
  «section» := "8.2.4.2.1"
  parameters := ["X"]
  body := [
    .assign (.name "ListCount") .is (.num 0),
    .forLoop (.assign (.name "n") .is (.num 0)) (.between .lt (.name "n") (.at (.name "PlaceCount") (.name "X"))) (.step (.after (.name "n") true))
      (.step (.call "put_entry" [.name "X", .between .times (.num 2) (.at (.at (.name "PlaceOf") (.name "X")) (.name "n"))])),
    .forLoop (.assign (.name "n") .is (.num 0)) (.between .lt (.name "n") (.at (.name "PlaceCount") (.num 2))) (.step (.after (.name "n") true))
      (.step (.call "put_entry" [.name "X", .between .times (.num 2) (.at (.at (.name "PlaceOf") (.num 2)) (.name "n"))]))]

/-- H264 8.2.4.2.1, from its words. -/
def fill_list : Function where
  name := "fill_list"
  «section» := "8.2.4.2.1"
  parameters := ["X"]
  body := [
    .forLoop (.assign (.name "n") .is (.name "ListCount")) (.between .le (.name "n") (.num 33)) (.step (.after (.name "n") true))
      (.assign (.at (.at (.name "RefPicList") (.name "X")) (.name "n")) .is (.name "NoPicture"))]

/-- H264 8.2.4.2.1, from its words. -/
def HasReference : Function where
  name := "HasReference"
  «section» := "8.2.4.2.1"
  parameters := []
  body := [
    .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
      (.branch (.between .and (.before .not (.at (.name "IsMissing") (.name "s"))) (.paren (.between .or (.call "IsEntry" [.name "s", .num 1]) (.call "IsEntry" [.name "s", .num 2]))))
        (.give (some (.num 1))) .skip),
    .give (some (.num 0))]

/-- H264 8.2.4.2.3, from its words. -/
def is_in_part : Function where
  name := "is_in_part"
  «section» := "8.2.4.2.3"
  parameters := ["s", "part"]
  body := [
    .branch (.between .eq (.name "part") (.num 1))
      (.give (some (.choice (.name "field_pic_flag") (.between .le (.call "PicOrderCnt" [.name "s"]) (.call "PicOrderCnt" [.name "CurrPic"])) (.between .lt (.call "PicOrderCnt" [.name "s"]) (.call "PicOrderCnt" [.name "CurrPic"]))))) .skip,
    .give (some (.between .gt (.call "PicOrderCnt" [.name "s"]) (.call "PicOrderCnt" [.name "CurrPic"])))]

/-- H264 8.2.4.2.3, from its words. -/
def turn_second_list : Function where
  name := "turn_second_list"
  «section» := "8.2.4.2.3"
  parameters := []
  body := [
    .assign (.name "isSame") .is (.between .gt (.name "ListCount") (.num 1)),
    .forLoop (.assign (.name "n") .is (.num 0)) (.between .lt (.name "n") (.name "ListCount")) (.step (.after (.name "n") true))
      (.branch (.between .ne (.at (.at (.name "RefPicList") (.num 0)) (.name "n")) (.at (.at (.name "RefPicList") (.num 1)) (.name "n")))
        (.assign (.name "isSame") .is (.num 0)) .skip),
    .branch (.name "isSame")
      (.block [
        .assign (.name "entry") .is (.at (.at (.name "RefPicList") (.num 1)) (.num 0)),
        .assign (.at (.at (.name "RefPicList") (.num 1)) (.num 0)) .is (.at (.at (.name "RefPicList") (.num 1)) (.num 1)),
        .assign (.at (.at (.name "RefPicList") (.num 1)) (.num 1)) .is (.name "entry")]) .skip]

/-- H264 8.2.4.2.5, from its words. -/
def next_field : Function where
  name := "next_field"
  «section» := "8.2.4.2.5"
  parameters := ["kind", "parity"]
  body := [
    .forLoop (.assign (.name "n") .is (.at (.name "NextOf") (.name "parity"))) (.between .lt (.name "n") (.at (.name "PlaceCount") (.name "kind"))) (.step (.after (.name "n") true))
      (.branch (.between .eq (.at (.at (.name "MarkOf") (.at (.at (.name "PlaceOf") (.name "kind")) (.name "n"))) (.name "parity")) (.paren (.choice (.between .eq (.name "kind") (.num 2)) (.num 2) (.num 1))))
        (.give (some (.name "n"))) .skip),
    .give (some (.before .minus (.num 1)))]

/-- H264 8.2.4.2.5, from its words. -/
def put_fields : Function where
  name := "put_fields"
  «section» := "8.2.4.2.5"
  parameters := ["X", "kind"]
  body := [
    .assign (.at (.name "NextOf") (.num 0)) .is (.num 0),
    .assign (.at (.name "NextOf") (.num 1)) .is (.num 0),
    .assign (.name "parity") .is (.name "bottom_field_flag"),
    .whileLoop (.between .or (.between .ge (.call "next_field" [.name "kind", .num 0]) (.num 0)) (.between .ge (.call "next_field" [.name "kind", .num 1]) (.num 0)))
      (.block [
        .branch (.between .lt (.call "next_field" [.name "kind", .name "parity"]) (.num 0))
          (.assign (.name "parity") .is (.between .minus (.num 1) (.name "parity"))) .skip,
        .assign (.name "n") .is (.call "next_field" [.name "kind", .name "parity"]),
        .step (.call "put_entry" [.name "X", .between .plus (.between .times (.num 2) (.at (.at (.name "PlaceOf") (.name "kind")) (.name "n"))) (.name "parity")]),
        .assign (.at (.name "NextOf") (.name "parity")) .is (.between .plus (.name "n") (.num 1)),
        .assign (.name "parity") .is (.between .minus (.num 1) (.name "parity"))])]

/-- H264 8.2.4.3, from its words. -/
def begin_change : Function where
  name := "begin_change"
  «section» := "8.2.4.3"
  parameters := ["X", "n"]
  body := [
    .assign (.name "modification_of_pic_nums_idc") .is (.at (.at (.name "ChangeOf") (.name "X")) (.name "n")),
    .assign (.name "abs_diff_pic_num_minus1") .is (.at (.at (.name "ChangeBy") (.name "X")) (.name "n")),
    .assign (.name "long_term_pic_num") .is (.at (.at (.name "ChangeBy") (.name "X")) (.name "n"))]

/-- H264 8.2.4.3.1, from its words. -/
def move_entry : Function where
  name := "move_entry"
  «section» := "8.2.4.3.1"
  parameters := ["X", "mark", "number"]
  body := [
    .assign (.name "at") .is (.call "place_of" [.name "mark", .name "number"]),
    .forLoop (.assign (.name "cIdx") .is (.between .plus (.at (.name "num_ref_idx_l_active_minus1") (.name "X")) (.num 1))) (.between .gt (.name "cIdx") (.at (.name "refIdxL") (.name "X"))) (.step (.after (.name "cIdx") false))
      (.assign (.at (.at (.name "RefPicList") (.name "X")) (.name "cIdx")) .is (.at (.at (.name "RefPicList") (.name "X")) (.between .minus (.name "cIdx") (.num 1)))),
    .assign (.at (.at (.name "RefPicList") (.name "X")) (.at (.name "refIdxL") (.name "X"))) .is (.name "at"),
    .step (.after (.at (.name "refIdxL") (.name "X")) true),
    .assign (.name "nIdx") .is (.at (.name "refIdxL") (.name "X")),
    .forLoop (.assign (.name "cIdx") .is (.at (.name "refIdxL") (.name "X"))) (.between .le (.name "cIdx") (.between .plus (.at (.name "num_ref_idx_l_active_minus1") (.name "X")) (.num 1))) (.step (.after (.name "cIdx") true))
      (.branch (.between .ne (.at (.at (.name "RefPicList") (.name "X")) (.name "cIdx")) (.name "at"))
        (.block [
          .assign (.at (.at (.name "RefPicList") (.name "X")) (.name "nIdx")) .is (.at (.at (.name "RefPicList") (.name "X")) (.name "cIdx")),
          .step (.after (.name "nIdx") true)]) .skip)]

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
    .branch (.between .and (.between .eq (.name "num_slice_groups_minus1") (.num 1)) (.paren (.between .or (.between .eq (.name "slice_group_map_type") (.num 4)) (.between .eq (.name "slice_group_map_type") (.num 5)))))
      (.block [
        .assign (.name "sizeOfUpperLeftGroup") .is (.paren (.choice (.name "slice_group_change_direction_flag") (.paren (.between .minus (.name "PicSizeInMapUnits") (.name "MapUnitsInSliceGroup0"))) (.name "MapUnitsInSliceGroup0")))]) .skip,
    .branch (.between .eq (.name "num_slice_groups_minus1") (.num 0))
      (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "PicSizeInMapUnits")) (.step (.after (.name "i") true))
        (.block [
          .assign (.at (.name "mapUnitToSliceGroupMap") (.name "i")) .is (.num 0)])) .skip,
    .branch (.between .ne (.name "num_slice_groups_minus1") (.num 0))
      (.block [
        .branch (.between .eq (.name "slice_group_map_type") (.num 0))
          (.block [
            .invoke "process_8_2_2_1" [] []])
          (.branch (.between .eq (.name "slice_group_map_type") (.num 1))
            (.block [
              .invoke "process_8_2_2_2" [] []])
            (.branch (.between .eq (.name "slice_group_map_type") (.num 2))
              (.block [
                .invoke "process_8_2_2_3" [] []])
              (.branch (.between .eq (.name "slice_group_map_type") (.num 3))
                (.block [
                  .invoke "process_8_2_2_4" [] []])
                (.branch (.between .eq (.name "slice_group_map_type") (.num 4))
                  (.block [
                    .invoke "process_8_2_2_5" [] []])
                  (.branch (.between .eq (.name "slice_group_map_type") (.num 5))
                    (.block [
                      .invoke "process_8_2_2_6" [] []])
                    (.block [
                      .invoke "process_8_2_2_7" [] []]))))))]) .skip,
    .invoke "process_8_2_2_8" [] []]

/-- H264 8.2.2.1, from its words. -/
def process_8_2_2_1 : Function where
  name := "process_8_2_2_1"
  «section» := "8.2.2.1"
  parameters := []
  body := [
    .assign (.name "i") .is (.num 0),
    .doLoop
      (.forLoop (.assign (.name "iGroup") .is (.num 0)) (.between .and (.between .le (.name "iGroup") (.name "num_slice_groups_minus1")) (.between .lt (.name "i") (.name "PicSizeInMapUnits"))) (.assign (.name "i") .plus (.between .plus (.at (.name "run_length_minus1") (.after (.name "iGroup") true)) (.num 1)))
        (.forLoop (.assign (.name "j") .is (.num 0)) (.between .and (.between .le (.name "j") (.at (.name "run_length_minus1") (.name "iGroup"))) (.between .lt (.between .plus (.name "i") (.name "j")) (.name "PicSizeInMapUnits"))) (.step (.after (.name "j") true))
          (.assign (.at (.name "mapUnitToSliceGroupMap") (.between .plus (.name "i") (.name "j"))) .is (.name "iGroup"))))
      (.between .lt (.name "i") (.name "PicSizeInMapUnits"))]

/-- H264 8.2.2.2, from its words. -/
def process_8_2_2_2 : Function where
  name := "process_8_2_2_2"
  «section» := "8.2.2.2"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "PicSizeInMapUnits")) (.step (.after (.name "i") true))
      (.assign (.at (.name "mapUnitToSliceGroupMap") (.name "i")) .is (.between .mod (.paren (.between .plus (.paren (.between .mod (.name "i") (.name "PicWidthInMbs"))) (.paren (.between .over (.paren (.between .times (.paren (.between .over (.name "i") (.name "PicWidthInMbs"))) (.paren (.between .plus (.name "num_slice_groups_minus1") (.num 1))))) (.num 2))))) (.paren (.between .plus (.name "num_slice_groups_minus1") (.num 1)))))]

/-- H264 8.2.2.3, from its words. -/
def process_8_2_2_3 : Function where
  name := "process_8_2_2_3"
  «section» := "8.2.2.3"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "PicSizeInMapUnits")) (.step (.after (.name "i") true))
      (.assign (.at (.name "mapUnitToSliceGroupMap") (.name "i")) .is (.name "num_slice_groups_minus1")),
    .forLoop (.assign (.name "iGroup") .is (.between .minus (.name "num_slice_groups_minus1") (.num 1))) (.between .ge (.name "iGroup") (.num 0)) (.step (.after (.name "iGroup") false))
      (.block [
        .assign (.name "yTopLeft") .is (.between .over (.at (.name "top_left") (.name "iGroup")) (.name "PicWidthInMbs")),
        .assign (.name "xTopLeft") .is (.between .mod (.at (.name "top_left") (.name "iGroup")) (.name "PicWidthInMbs")),
        .assign (.name "yBottomRight") .is (.between .over (.at (.name "bottom_right") (.name "iGroup")) (.name "PicWidthInMbs")),
        .assign (.name "xBottomRight") .is (.between .mod (.at (.name "bottom_right") (.name "iGroup")) (.name "PicWidthInMbs")),
        .forLoop (.assign (.name "y") .is (.name "yTopLeft")) (.between .le (.name "y") (.name "yBottomRight")) (.step (.after (.name "y") true))
          (.forLoop (.assign (.name "x") .is (.name "xTopLeft")) (.between .le (.name "x") (.name "xBottomRight")) (.step (.after (.name "x") true))
            (.assign (.at (.name "mapUnitToSliceGroupMap") (.between .plus (.between .times (.name "y") (.name "PicWidthInMbs")) (.name "x"))) .is (.name "iGroup")))])]

/-- H264 8.2.2.4, from its words. -/
def process_8_2_2_4 : Function where
  name := "process_8_2_2_4"
  «section» := "8.2.2.4"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "PicSizeInMapUnits")) (.step (.after (.name "i") true))
      (.assign (.at (.name "mapUnitToSliceGroupMap") (.name "i")) .is (.num 1)),
    .assign (.name "x") .is (.between .over (.paren (.between .minus (.name "PicWidthInMbs") (.name "slice_group_change_direction_flag"))) (.num 2)),
    .assign (.name "y") .is (.between .over (.paren (.between .minus (.name "PicHeightInMapUnits") (.name "slice_group_change_direction_flag"))) (.num 2)),
    .assign (.name "leftBound") .is (.name "x"),
    .assign (.name "topBound") .is (.name "y"),
    .assign (.name "rightBound") .is (.name "x"),
    .assign (.name "bottomBound") .is (.name "y"),
    .assign (.name "xDir") .is (.between .minus (.name "slice_group_change_direction_flag") (.num 1)),
    .assign (.name "yDir") .is (.name "slice_group_change_direction_flag"),
    .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "MapUnitsInSliceGroup0")) (.assign (.name "k") .plus (.name "mapUnitVacant"))
      (.block [
        .assign (.name "mapUnitVacant") .is (.paren (.between .eq (.at (.name "mapUnitToSliceGroupMap") (.between .plus (.between .times (.name "y") (.name "PicWidthInMbs")) (.name "x"))) (.num 1))),
        .branch (.name "mapUnitVacant")
          (.assign (.at (.name "mapUnitToSliceGroupMap") (.between .plus (.between .times (.name "y") (.name "PicWidthInMbs")) (.name "x"))) .is (.num 0)) .skip,
        .branch (.between .and (.between .eq (.name "xDir") (.before .minus (.num 1))) (.between .eq (.name "x") (.name "leftBound")))
          (.block [
            .assign (.name "leftBound") .is (.call "Max" [.between .minus (.name "leftBound") (.num 1), .num 0]),
            .assign (.name "x") .is (.name "leftBound"),
            .assign (.name "xDir") .is (.num 0),
            .assign (.name "yDir") .is (.between .minus (.between .times (.num 2) (.name "slice_group_change_direction_flag")) (.num 1))])
          (.branch (.between .and (.between .eq (.name "xDir") (.num 1)) (.between .eq (.name "x") (.name "rightBound")))
            (.block [
              .assign (.name "rightBound") .is (.call "Min" [.between .plus (.name "rightBound") (.num 1), .between .minus (.name "PicWidthInMbs") (.num 1)]),
              .assign (.name "x") .is (.name "rightBound"),
              .assign (.name "xDir") .is (.num 0),
              .assign (.name "yDir") .is (.between .minus (.num 1) (.between .times (.num 2) (.name "slice_group_change_direction_flag")))])
            (.branch (.between .and (.between .eq (.name "yDir") (.before .minus (.num 1))) (.between .eq (.name "y") (.name "topBound")))
              (.block [
                .assign (.name "topBound") .is (.call "Max" [.between .minus (.name "topBound") (.num 1), .num 0]),
                .assign (.name "y") .is (.name "topBound"),
                .assign (.name "xDir") .is (.between .minus (.num 1) (.between .times (.num 2) (.name "slice_group_change_direction_flag"))),
                .assign (.name "yDir") .is (.num 0)])
              (.branch (.between .and (.between .eq (.name "yDir") (.num 1)) (.between .eq (.name "y") (.name "bottomBound")))
                (.block [
                  .assign (.name "bottomBound") .is (.call "Min" [.between .plus (.name "bottomBound") (.num 1), .between .minus (.name "PicHeightInMapUnits") (.num 1)]),
                  .assign (.name "y") .is (.name "bottomBound"),
                  .assign (.name "xDir") .is (.between .minus (.between .times (.num 2) (.name "slice_group_change_direction_flag")) (.num 1)),
                  .assign (.name "yDir") .is (.num 0)])
                (.block [
                  .assign (.name "x") .is (.between .plus (.name "x") (.name "xDir")),
                  .assign (.name "y") .is (.between .plus (.name "y") (.name "yDir"))]))))])]

/-- H264 8.2.2.5, from its words. -/
def process_8_2_2_5 : Function where
  name := "process_8_2_2_5"
  «section» := "8.2.2.5"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "PicSizeInMapUnits")) (.step (.after (.name "i") true))
      (.branch (.between .lt (.name "i") (.name "sizeOfUpperLeftGroup"))
        (.assign (.at (.name "mapUnitToSliceGroupMap") (.name "i")) .is (.name "slice_group_change_direction_flag"))
        (.assign (.at (.name "mapUnitToSliceGroupMap") (.name "i")) .is (.between .minus (.num 1) (.name "slice_group_change_direction_flag"))))]

/-- H264 8.2.2.6, from its words. -/
def process_8_2_2_6 : Function where
  name := "process_8_2_2_6"
  «section» := "8.2.2.6"
  parameters := []
  body := [
    .assign (.name "k") .is (.num 0),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "PicWidthInMbs")) (.step (.after (.name "j") true))
      (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "PicHeightInMapUnits")) (.step (.after (.name "i") true))
        (.branch (.between .lt (.after (.name "k") true) (.name "sizeOfUpperLeftGroup"))
          (.assign (.at (.name "mapUnitToSliceGroupMap") (.between .plus (.between .times (.name "i") (.name "PicWidthInMbs")) (.name "j"))) .is (.name "slice_group_change_direction_flag"))
          (.assign (.at (.name "mapUnitToSliceGroupMap") (.between .plus (.between .times (.name "i") (.name "PicWidthInMbs")) (.name "j"))) .is (.between .minus (.num 1) (.name "slice_group_change_direction_flag")))))]

/-- H264 8.2.2.7, from its words. -/
def process_8_2_2_7 : Function where
  name := "process_8_2_2_7"
  «section» := "8.2.2.7"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "PicSizeInMapUnits")) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "mapUnitToSliceGroupMap") (.name "i")) .is (.at (.name "slice_group_id") (.name "i"))])]

/-- H264 8.2.2.8, from its words. -/
def process_8_2_2_8 : Function where
  name := "process_8_2_2_8"
  «section» := "8.2.2.8"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "PicSizeInMbs")) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .or (.paren (.between .eq (.name "frame_mbs_only_flag") (.num 1))) (.paren (.between .eq (.name "field_pic_flag") (.num 1))))
          (.block [
            .assign (.at (.name "MbToSliceGroupMap") (.name "i")) .is (.at (.name "mapUnitToSliceGroupMap") (.name "i"))])
          (.branch (.between .eq (.name "MbaffFrameFlag") (.num 1))
            (.block [
              .assign (.at (.name "MbToSliceGroupMap") (.name "i")) .is (.at (.name "mapUnitToSliceGroupMap") (.between .over (.name "i") (.num 2)))])
            (.block [
              .assign (.at (.name "MbToSliceGroupMap") (.name "i")) .is (.at (.name "mapUnitToSliceGroupMap") (.between .plus (.between .times (.paren (.between .over (.name "i") (.paren (.between .times (.num 2) (.name "PicWidthInMbs"))))) (.name "PicWidthInMbs")) (.paren (.between .mod (.name "i") (.name "PicWidthInMbs")))))]))])]

/-- H264 8.2.4, from its words. -/
def process_8_2_4 : Function where
  name := "process_8_2_4"
  «section» := "8.2.4"
  parameters := []
  body := [
    .step (.call "process_8_2_4_1" []),
    .step (.call "process_8_2_4_2" []),
    .step (.call "process_8_2_4_3" [])]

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
    .block [
      .block [
        .assign (.at (.name "PlaceCount") (.num 0)) .is (.num 0),
        .assign (.at (.name "PlaceCount") (.num 1)) .is (.num 0),
        .assign (.at (.name "PlaceCount") (.num 2)) .is (.num 0),
        .branch (.name "field_pic_flag")
          (.block [
            .branch (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1))
              (.step (.call "process_8_2_4_2_4" []))
              (.step (.call "process_8_2_4_2_2" []))])
          (.branch (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1))
            (.step (.call "process_8_2_4_2_3" []))
            (.step (.call "process_8_2_4_2_1" [])))]],
    .forLoop (.assign (.name "X") .is (.num 0)) (.between .le (.name "X") (.paren (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1)))) (.step (.after (.name "X") true))
      (.forLoop (.assign (.name "n") .is (.between .plus (.at (.name "num_ref_idx_l_active_minus1") (.name "X")) (.num 1))) (.between .le (.name "n") (.num 33)) (.step (.after (.name "n") true))
        (.assign (.at (.at (.name "RefPicList") (.name "X")) (.name "n")) .is (.name "NoPicture")))]

/-- H264 8.2.4.2.1, from its words. -/
def process_8_2_4_2_1 : Function where
  name := "process_8_2_4_2_1"
  «section» := "8.2.4.2.1"
  parameters := []
  body := [
    .step (.call "put_places" [.num 0, .num 1, .num 1, .num 0]),
    .block [
      .block [
        .step (.call "put_places" [.num 2, .num 2, .num 0, .num 0]),
        .step (.call "put_frames" [.num 0]),
        .step (.call "fill_list" [.num 0])]]]

/-- H264 8.2.4.2.2, from its words. -/
def process_8_2_4_2_2 : Function where
  name := "process_8_2_4_2_2"
  «section» := "8.2.4.2.2"
  parameters := []
  body := [
    .step (.call "put_places" [.num 0, .num 1, .num 1, .num 0]),
    .step (.call "put_places" [.num 2, .num 2, .num 0, .num 0]),
    .step (.call "process_8_2_4_2_5" [.num 0])]

/-- H264 8.2.4.2.3, from its words. -/
def process_8_2_4_2_3 : Function where
  name := "process_8_2_4_2_3"
  «section» := "8.2.4.2.3"
  parameters := []
  body := [
    .block [
      .block [
        .step (.call "put_places" [.num 0, .num 1, .num 1, .num 1]),
        .step (.call "put_places" [.num 0, .num 1, .num 0, .num 0])]],
    .block [
      .block [
        .step (.call "put_places" [.num 2, .num 2, .num 0, .num 0]),
        .step (.call "put_frames" [.num 0]),
        .step (.call "fill_list" [.num 0])]],
    .block [
      .block [
        .step (.call "put_places" [.num 1, .num 1, .num 0, .num 2]),
        .step (.call "put_places" [.num 1, .num 1, .num 1, .num 0])]],
    .block [
      .block [
        .step (.call "put_frames" [.num 1]),
        .step (.call "fill_list" [.num 1])]],
    .step (.call "turn_second_list" [])]

/-- H264 8.2.4.2.4, from its words. -/
def process_8_2_4_2_4 : Function where
  name := "process_8_2_4_2_4"
  «section» := "8.2.4.2.4"
  parameters := []
  body := [
    .block [
      .block [
        .step (.call "put_places" [.num 0, .num 1, .num 1, .num 1]),
        .step (.call "put_places" [.num 0, .num 1, .num 0, .num 0])]],
    .step (.call "put_places" [.num 1, .num 1, .num 0, .num 2]),
    .step (.call "put_places" [.num 1, .num 1, .num 1, .num 0]),
    .step (.call "put_places" [.num 2, .num 2, .num 0, .num 0]),
    .step (.call "process_8_2_4_2_5" [.num 0]),
    .step (.call "process_8_2_4_2_5" [.num 1]),
    .step (.call "turn_second_list" [])]

/-- H264 8.2.4.2.5, from its words. -/
def process_8_2_4_2_5 : Function where
  name := "process_8_2_4_2_5"
  «section» := "8.2.4.2.5"
  parameters := ["X"]
  body := [
    .block [
      .block [
        .assign (.name "ListCount") .is (.num 0),
        .step (.call "put_fields" [.name "X", .name "X"])]],
    .block [
      .block [
        .step (.call "put_fields" [.name "X", .num 2]),
        .step (.call "fill_list" [.name "X"])]]]

/-- H264 8.2.4.3, from its words. -/
def process_8_2_4_3 : Function where
  name := "process_8_2_4_3"
  «section» := "8.2.4.3"
  parameters := []
  body := [
    .branch (.between .eq (.at (.name "ref_pic_list_modification_flag_l") (.num 0)) (.num 1))
      (.block [
        .block [
          .block [
            .assign (.at (.name "refIdxL") (.num 0)) .is (.num 0),
            .assign (.at (.name "picNumLPred") (.num 0)) .is (.name "CurrPicNum")]],
        .forLoop (.assign (.name "n") .is (.num 0)) (.between .lt (.name "n") (.between .minus (.at (.name "ChangeCount") (.num 0)) (.num 1))) (.step (.after (.name "n") true))
          (.block [
            .step (.call "begin_change" [.num 0, .name "n"]),
            .block [
              .branch (.paren (.between .or (.between .eq (.name "modification_of_pic_nums_idc") (.num 0)) (.between .eq (.name "modification_of_pic_nums_idc") (.num 1))))
                (.block [
                  .invoke "process_8_2_4_3_1" [.num 0] []])
                (.branch (.between .eq (.name "modification_of_pic_nums_idc") (.num 2))
                  (.block [
                    .invoke "process_8_2_4_3_2" [.num 0] []]) .skip)]])]) .skip,
    .branch (.between .and (.between .eq (.name "slice_type") (.name "B")) (.between .eq (.at (.name "ref_pic_list_modification_flag_l") (.num 1)) (.num 1)))
      (.block [
        .block [
          .block [
            .assign (.at (.name "refIdxL") (.num 1)) .is (.num 0),
            .assign (.at (.name "picNumLPred") (.num 1)) .is (.name "CurrPicNum")]],
        .forLoop (.assign (.name "n") .is (.num 0)) (.between .lt (.name "n") (.between .minus (.at (.name "ChangeCount") (.num 1)) (.num 1))) (.step (.after (.name "n") true))
          (.block [
            .step (.call "begin_change" [.num 1, .name "n"]),
            .block [
              .branch (.paren (.between .or (.between .eq (.name "modification_of_pic_nums_idc") (.num 0)) (.between .eq (.name "modification_of_pic_nums_idc") (.num 1))))
                (.block [
                  .invoke "process_8_2_4_3_1" [.num 1] []])
                (.branch (.between .eq (.name "modification_of_pic_nums_idc") (.num 2))
                  (.block [
                    .invoke "process_8_2_4_3_2" [.num 1] []]) .skip)]])]) .skip]

/-- H264 8.2.4.3.1, from its words. -/
def process_8_2_4_3_1 : Function where
  name := "process_8_2_4_3_1"
  «section» := "8.2.4.3.1"
  parameters := ["X"]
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
    .assign (.at (.name "picNumLPred") (.name "X")) .is (.at (.name "picNumLNoWrap") (.name "X")),
    .branch (.between .gt (.at (.name "picNumLNoWrap") (.name "X")) (.name "CurrPicNum"))
      (.assign (.at (.name "picNumL") (.name "X")) .is (.between .minus (.at (.name "picNumLNoWrap") (.name "X")) (.name "MaxPicNum")))
      (.assign (.at (.name "picNumL") (.name "X")) .is (.at (.name "picNumLNoWrap") (.name "X"))),
    .step (.call "move_entry" [.name "X", .num 1, .at (.name "picNumL") (.name "X")])]

/-- H264 8.2.4.3.2, from its words. -/
def process_8_2_4_3_2 : Function where
  name := "process_8_2_4_3_2"
  «section» := "8.2.4.3.2"
  parameters := ["X"]
  body := [
    .step (.call "move_entry" [.name "X", .num 2, .name "long_term_pic_num"])]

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
        .block [
          .block [
            .assign (.name "isFull") .is (.between .eq (.between .plus (.name "numShortTerm") (.name "numLongTerm")) (.call "Max" [.name "max_num_ref_frames", .num 1])),
            .branch (.name "isFull")
              (.block [
                .assign (.name "least") .is (.before .minus (.num 1)),
                .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
                  (.branch (.between .or (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 0)) (.num 1)) (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 1)) (.num 1)))
                    (.branch (.between .or (.between .lt (.name "least") (.num 0)) (.between .lt (.at (.name "FrameNumWrapOf") (.name "s")) (.at (.name "FrameNumWrapOf") (.name "least"))))
                      (.assign (.name "least") .is (.name "s")) .skip) .skip),
                .step (.call "mark_frame" [.name "least", .num 0])]) .skip]]])]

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
        .step (.call "free_index" [.choice (.between .ge (.name "PairOf") (.num 0)) (.name "PairOf") (.name "CurrPic")])]],
    .block [
      .block [
        .assign (.at (.at (.name "MarkOf") (.name "CurrPic")) (.name "bottom_field_flag")) .is (.num 2),
        .assign (.at (.name "LongTermFrameIdxOf") (.name "CurrPic")) .is (.name "long_term_frame_idx")]],
    .branch (.between .eq (.name "field_pic_flag") (.num 0))
      (.step (.call "mark_frame" [.name "CurrPic", .num 2])) .skip]

end Codecs.H264
