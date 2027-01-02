-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 7.4 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 7.4.1, from its words. -/
def rbsp : Function where
  name := "rbsp"
  «section» := "7.4.1"
  parameters := []
  body := [
    .branch (.between .eq (.name "nal_unit_type") (.num 1))
      (.step (.call "slice_layer_without_partitioning_rbsp" []))
      (.branch (.between .eq (.name "nal_unit_type") (.num 2))
        (.step (.call "slice_data_partition_a_layer_rbsp" []))
        (.branch (.between .eq (.name "nal_unit_type") (.num 3))
          (.step (.call "slice_data_partition_b_layer_rbsp" []))
          (.branch (.between .eq (.name "nal_unit_type") (.num 4))
            (.step (.call "slice_data_partition_c_layer_rbsp" []))
            (.branch (.between .eq (.name "nal_unit_type") (.num 5))
              (.step (.call "slice_layer_without_partitioning_rbsp" []))
              (.branch (.between .eq (.name "nal_unit_type") (.num 6))
                (.step (.call "sei_rbsp" []))
                (.branch (.between .eq (.name "nal_unit_type") (.num 7))
                  (.step (.call "seq_parameter_set_rbsp" []))
                  (.branch (.between .eq (.name "nal_unit_type") (.num 8))
                    (.step (.call "pic_parameter_set_rbsp" []))
                    (.branch (.between .eq (.name "nal_unit_type") (.num 9))
                      (.step (.call "access_unit_delimiter_rbsp" []))
                      (.branch (.between .eq (.name "nal_unit_type") (.num 10))
                        (.step (.call "end_of_seq_rbsp" []))
                        (.branch (.between .eq (.name "nal_unit_type") (.num 11))
                          (.step (.call "end_of_stream_rbsp" []))
                          (.branch (.between .eq (.name "nal_unit_type") (.num 12))
                            (.step (.call "filler_data_rbsp" []))
                            (.branch (.between .eq (.name "nal_unit_type") (.num 13))
                              (.step (.call "seq_parameter_set_extension_rbsp" []))
                              (.branch (.between .eq (.name "nal_unit_type") (.num 14))
                                (.step (.call "prefix_nal_unit_rbsp" []))
                                (.branch (.between .eq (.name "nal_unit_type") (.num 15))
                                  (.step (.call "subset_seq_parameter_set_rbsp" []))
                                  (.branch (.between .eq (.name "nal_unit_type") (.num 16))
                                    (.step (.call "depth_parameter_set_rbsp" []))
                                    (.branch (.between .eq (.name "nal_unit_type") (.num 19))
                                      (.step (.call "slice_layer_without_partitioning_rbsp" []))
                                      (.branch (.between .eq (.name "nal_unit_type") (.num 20))
                                        (.step (.call "slice_layer_extension_rbsp" []))
                                        (.branch (.between .eq (.name "nal_unit_type") (.num 21))
                                          (.step (.call "slice_layer_extension_rbsp" [])) .skip))))))))))))))))))]

/-- H264 7.4.1.2.1, from its words. -/
def picture_of_slice : Function where
  name := "picture_of_slice"
  «section» := "7.4.1.2.1"
  parameters := []
  body := [
    .assign (.name "address") .is (.call "ue" []),
    .assign (.name "type") .is (.call "ue" []),
    .give (some (.call "ue" []))]

/-- H264 7.4.1.2.1, from its words. -/
def sequence_of_picture : Function where
  name := "sequence_of_picture"
  «section» := "7.4.1.2.1"
  parameters := []
  body := [
    .assign (.name "own") .is (.call "ue" []),
    .give (some (.call "ue" []))]

/-- H264 7.4.2.1.1, from its words. -/
def use_default_list : Function where
  name := "use_default_list"
  «section» := "7.4.2.1.1"
  parameters := ["i"]
  body := [
    .branch (.between .lt (.name "i") (.num 6))
      (.assign (.at (.name "ScalingList4x4") (.name "i")) .is (.choice (.between .lt (.name "i") (.num 3)) (.name "Default_4x4_Intra") (.name "Default_4x4_Inter")))
      (.assign (.at (.name "ScalingList8x8") (.between .minus (.name "i") (.num 6))) .is (.choice (.between .eq (.between .mod (.name "i") (.num 2)) (.num 0)) (.name "Default_8x8_Intra") (.name "Default_8x8_Inter")))]

/-- H264 7.4.2.1.1, from its words. -/
def use_list_before : Function where
  name := "use_list_before"
  «section» := "7.4.2.1.1"
  parameters := ["i"]
  body := [
    .branch (.between .lt (.name "i") (.num 6))
      (.assign (.at (.name "ScalingList4x4") (.name "i")) .is (.at (.name "ScalingList4x4") (.between .minus (.name "i") (.num 1))))
      (.assign (.at (.name "ScalingList8x8") (.between .minus (.name "i") (.num 6))) .is (.at (.name "ScalingList8x8") (.between .minus (.name "i") (.num 8))))]

/-- H264 7.4.2.1.1, from its words. -/
def is_first_list : Function where
  name := "is_first_list"
  «section» := "7.4.2.1.1"
  parameters := ["i"]
  body := [
    .give (some (.between .or (.between .or (.between .or (.between .eq (.name "i") (.num 0)) (.between .eq (.name "i") (.num 3))) (.between .eq (.name "i") (.num 6))) (.between .eq (.name "i") (.num 7))))]

/-- H264 7.4.2.2, from its words. -/
def bits_of_slice_group_id : Function where
  name := "bits_of_slice_group_id"
  «section» := "7.4.2.2"
  parameters := ["i"]
  body := [
    .give (some (.call "bits_for" [.between .plus (.name "num_slice_groups_minus1") (.num 1)]))]

/-- H264 7.4.2.3.1, from its words. -/
def knows_message : Function where
  name := "knows_message"
  «section» := "7.4.2.3.1"
  parameters := ["type"]
  body := [
    .give (some (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "type") (.num 0)) (.between .eq (.name "type") (.num 1))) (.between .eq (.name "type") (.num 4))) (.between .eq (.name "type") (.num 5))) (.between .eq (.name "type") (.num 6))) (.between .eq (.name "type") (.num 19))) (.between .eq (.name "type") (.num 137))) (.between .eq (.name "type") (.num 144))) (.between .eq (.name "type") (.num 147))) (.call "is_reserved_message" [.name "type"])))]

/-- H264 7.4.2.3.1, from its words. -/
def is_reserved_message : Function where
  name := "is_reserved_message"
  «section» := "7.4.2.3.1"
  parameters := ["type"]
  body := [
    .give (some (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "type") (.num 55)) (.between .and (.between .ge (.name "type") (.num 57)) (.between .le (.name "type") (.num 63)))) (.between .and (.between .ge (.name "type") (.num 66)) (.between .le (.name "type") (.num 136)))) (.between .and (.between .ge (.name "type") (.num 138)) (.between .le (.name "type") (.num 141)))) (.between .eq (.name "type") (.num 143))) (.between .eq (.name "type") (.num 145))) (.between .eq (.name "type") (.num 146))) (.between .eq (.name "type") (.num 152))) (.between .eq (.name "type") (.num 153))) (.between .and (.between .ge (.name "type") (.num 157)) (.between .le (.name "type") (.num 180)))) (.between .and (.between .ge (.name "type") (.num 182)) (.between .le (.name "type") (.num 199)))) (.between .eq (.name "type") (.num 203))) (.between .eq (.name "type") (.num 204))) (.between .and (.between .ge (.name "type") (.num 206)) (.between .le (.name "type") (.num 209)))) (.between .eq (.name "type") (.num 217))) (.between .eq (.name "type") (.num 219))) (.between .gt (.name "type") (.num 225))))]

/-- H264 7.4.3, from its words. -/
def bits_of_frame_num : Function where
  name := "bits_of_frame_num"
  «section» := "7.4.3"
  parameters := []
  body := [
    .give (some (.between .plus (.name "log2_max_frame_num_minus4") (.num 4)))]

/-- H264 7.4.3, from its words. -/
def is_second_field : Function where
  name := "is_second_field"
  «section» := "7.4.3"
  parameters := []
  body := [
    .branch (.between .or (.between .or (.between .or (.between .or (.between .or (.before .not (.name "FirstIsOpen")) (.before .not (.name "field_pic_flag"))) (.between .eq (.name "bottom_field_flag") (.name "FirstIsBottom"))) (.between .ne (.name "frame_num") (.name "PrevFrameNum"))) (.name "IdrPicFlag")) (.between .ne (.paren (.between .gt (.name "nal_ref_idc") (.num 0))) (.name "FirstIsReference")))
      (.give (some (.num 0))) .skip,
    .branch (.between .gt (.name "nal_ref_idc") (.num 0))
      (.forLoop (.assign (.name "n") .is (.num 0)) (.between .lt (.name "n") (.name "OperationCount")) (.step (.after (.name "n") true))
        (.branch (.between .eq (.at (.name "OperationOf") (.name "n")) (.num 5))
          (.give (some (.num 0))) .skip)) .skip,
    .give (some (.num 1))]

/-- H264 7.4.3, from its words. -/
def bits_of_pic_order_cnt_lsb : Function where
  name := "bits_of_pic_order_cnt_lsb"
  «section» := "7.4.3"
  parameters := []
  body := [
    .give (some (.between .plus (.name "log2_max_pic_order_cnt_lsb_minus4") (.num 4)))]

/-- H264 7.4.3, from its words. -/
def bits_of_slice_group_change_cycle : Function where
  name := "bits_of_slice_group_change_cycle"
  «section» := "7.4.3"
  parameters := []
  body := [
    .give (some (.call "bits_for" [.between .plus (.between .over (.paren (.between .minus (.between .plus (.name "PicSizeInMapUnits") (.name "SliceGroupChangeRate")) (.num 1))) (.name "SliceGroupChangeRate")) (.num 1)]))]

/-- H264 7.4.3.3, from its words. -/
def has_place : Function where
  name := "has_place"
  «section» := "7.4.3.3"
  parameters := ["mark", "number"]
  body := [
    .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
      (.branch (.choice (.name "field_pic_flag") (.between .or (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 0)) (.name "mark")) (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 1)) (.name "mark"))) (.call "IsFrameMarked" [.name "s", .name "mark"]))
        (.forLoop (.assign (.name "f") .is (.num 0)) (.between .lt (.name "f") (.num 2)) (.step (.after (.name "f") true))
          (.branch (.between .and (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.name "f")) (.name "mark")) (.between .eq (.at (.at (.name "PicNumOf") (.name "s")) (.name "f")) (.name "number")))
            (.give (some (.num 1))) .skip)) .skip),
    .give (some (.num 0))]

/-- H264 7.4.3.3, from its words. -/
def place_of : Function where
  name := "place_of"
  «section» := "7.4.3.3"
  parameters := ["mark", "number"]
  body := [
    .forLoop (.assign (.name "s") .is (.num 0)) (.between .lt (.name "s") (.num 16)) (.step (.after (.name "s") true))
      (.branch (.choice (.name "field_pic_flag") (.between .or (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 0)) (.name "mark")) (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.num 1)) (.name "mark"))) (.call "IsFrameMarked" [.name "s", .name "mark"]))
        (.forLoop (.assign (.name "f") .is (.num 0)) (.between .lt (.name "f") (.num 2)) (.step (.after (.name "f") true))
          (.branch (.between .and (.between .eq (.at (.at (.name "MarkOf") (.name "s")) (.name "f")) (.name "mark")) (.between .eq (.at (.at (.name "PicNumOf") (.name "s")) (.name "f")) (.name "number")))
            (.give (some (.between .plus (.between .times (.num 2) (.name "s")) (.name "f")))) .skip)) .skip),
    .require (.num 0),
    .give (some (.num 0))]

/-- H264 7.4.4, from its words. -/
def wait_for_field : Function where
  name := "wait_for_field"
  «section» := "7.4.4"
  parameters := []
  body := [
    .assign (.at (.name "TypeOf") (.name "CurrMbAddr")) .is (.choice (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1)) (.name "B_Skip") (.name "P_Skip")),
    .assign (.at (.name "SliceOf") (.name "CurrMbAddr")) .is (.name "SliceNumber"),
    .assign (.name "TopWaits") .is (.num 1)]

/-- H264 7.4.4, from its words. -/
def decode_waiting : Function where
  name := "decode_waiting"
  «section» := "7.4.4"
  parameters := []
  body := [
    .branch (.name "TopWaits")
      (.block [
        .assign (.name "TopWaits") .is (.num 0),
        .assign (.name "CurrMbAddr") .is (.between .minus (.name "CurrMbAddr") (.num 1)),
        .step (.call "skip_macroblock" []),
        .assign (.name "CurrMbAddr") .is (.between .plus (.name "CurrMbAddr") (.num 1))]) .skip]

/-- H264 7.4.4, from its words. -/
def infer_field : Function where
  name := "infer_field"
  «section» := "7.4.4"
  parameters := []
  body := [
    .assign (.name "pair") .is (.between .over (.name "CurrMbAddr") (.num 2)),
    .branch (.between .gt (.between .mod (.name "pair") (.name "PicWidthInMbs")) (.num 0))
      (.branch (.before .not (.call "IsOfOther" [.between .times (.num 2) (.paren (.between .minus (.name "pair") (.num 1)))]))
        (.give (some (.at (.name "MbIsField") (.between .times (.num 2) (.paren (.between .minus (.name "pair") (.num 1))))))) .skip) .skip,
    .branch (.between .ge (.name "pair") (.name "PicWidthInMbs"))
      (.branch (.before .not (.call "IsOfOther" [.between .times (.num 2) (.paren (.between .minus (.name "pair") (.name "PicWidthInMbs")))]))
        (.give (some (.at (.name "MbIsField") (.between .times (.num 2) (.paren (.between .minus (.name "pair") (.name "PicWidthInMbs"))))))) .skip) .skip,
    .give (some (.num 0))]

/-- H264 7.4.4, from its words. -/
def set_field : Function where
  name := "set_field"
  «section» := "7.4.4"
  parameters := []
  body := [
    .branch (.before .not (.name "MbaffFrameFlag"))
      (.assign (.name "mb_field_decoding_flag") .is (.name "field_pic_flag")) .skip,
    .assign (.at (.name "MbIsField") (.name "CurrMbAddr")) .is (.name "mb_field_decoding_flag")]

/-- H264 7.4.4, from its words. -/
def skip_macroblock : Function where
  name := "skip_macroblock"
  «section» := "7.4.4"
  parameters := []
  body := [
    .assign (.name "mb_type") .is (.choice (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1)) (.name "B_Skip") (.name "P_Skip")),
    .step (.call "begin_macroblock" []),
    .assign (.name "CodedBlockPatternLuma") .is (.num 0),
    .assign (.name "CodedBlockPatternChroma") .is (.num 0),
    .assign (.at (.name "QpOf") (.name "CurrMbAddr")) .is (.name "QP_Y"),
    .step (.call "decode_macroblock" [])]

/-- H264 7.4.5, from its words. -/
def type_of_slice : Function where
  name := "type_of_slice"
  «section» := "7.4.5"
  parameters := ["value"]
  body := [
    .give (some (.choice (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 2)) (.name "value") (.choice (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1)) (.paren (.choice (.between .lt (.name "value") (.num 23)) (.between .plus (.num 200) (.name "value")) (.between .minus (.name "value") (.num 23)))) (.choice (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 4)) (.paren (.choice (.between .lt (.name "value") (.num 1)) (.num 300) (.between .minus (.name "value") (.num 1)))) (.paren (.choice (.between .lt (.name "value") (.num 5)) (.between .plus (.num 100) (.name "value")) (.between .minus (.name "value") (.num 5))))))))]

/-- H264 7.4.5, from its words. -/
def MbPartPredMode : Function where
  name := "MbPartPredMode"
  «section» := "7.4.5"
  parameters := ["type", "part"]
  body := [
    .branch (.between .lt (.name "type") (.num 100))
      (.give (some (.choice (.between .eq (.name "type") (.num 0)) (.paren (.choice (.name "transform_size_8x8_flag") (.name "Intra_8x8") (.name "Intra_4x4"))) (.choice (.between .eq (.name "type") (.name "I_PCM")) (.name "na") (.at (.name "ModeOfI") (.name "type")))))) .skip,
    .branch (.between .eq (.name "type") (.num 300))
      (.give (some (.name "Intra_4x4"))) .skip,
    .branch (.between .eq (.name "type") (.name "P_Skip"))
      (.give (some (.name "Pred_L0"))) .skip,
    .branch (.between .eq (.name "type") (.name "B_Skip"))
      (.give (some (.name "Direct"))) .skip,
    .branch (.between .lt (.name "type") (.num 200))
      (.give (some (.choice (.between .eq (.name "part") (.num 0)) (.at (.name "FirstModeOfP") (.between .minus (.name "type") (.num 100))) (.at (.name "SecondModeOfP") (.between .minus (.name "type") (.num 100)))))) .skip,
    .give (some (.choice (.between .eq (.name "part") (.num 0)) (.at (.name "FirstModeOfB") (.between .minus (.name "type") (.num 200))) (.at (.name "SecondModeOfB") (.between .minus (.name "type") (.num 200)))))]

/-- H264 7.4.5, from its words. -/
def MbTypeOf : Function where
  name := "MbTypeOf"
  «section» := "7.4.5"
  parameters := ["address"]
  body := [
    .give (some (.at (.name "TypeOf") (.name "address")))]

/-- H264 7.4.5, from its words. -/
def begin_macroblock : Function where
  name := "begin_macroblock"
  «section» := "7.4.5"
  parameters := []
  body := [
    .step (.call "begin_quantization" []),
    .assign (.at (.name "TypeOf") (.name "CurrMbAddr")) .is (.name "mb_type"),
    .assign (.at (.name "SliceOf") (.name "CurrMbAddr")) .is (.name "SliceNumber"),
    .step (.call "set_field" []),
    .assign (.at (.name "Has8x8Of") (.name "CurrMbAddr")) .is (.num 0),
    .step (.call "begin_for_contexts" []),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 16)) (.step (.after (.name "j") true))
        (.assign (.at (.at (.at (.name "CountOf") (.name "i")) (.name "CurrMbAddr")) (.name "j")) .is (.choice (.between .eq (.name "mb_type") (.name "I_PCM")) (.num 16) (.num 0))))]

/-- H264 7.4.5, from its words. -/
def MbIsInter : Function where
  name := "MbIsInter"
  «section» := "7.4.5"
  parameters := ["address"]
  body := [
    .give (some (.between .and (.between .ge (.at (.name "TypeOf") (.name "address")) (.num 100)) (.between .lt (.at (.name "TypeOf") (.name "address")) (.num 300))))]

/-- H264 7.4.5, from its words. -/
def MbModeIsNxN : Function where
  name := "MbModeIsNxN"
  «section» := "7.4.5"
  parameters := ["address"]
  body := [
    .give (some (.call "is_nxn" [.at (.name "TypeOf") (.name "address")]))]

/-- H264 7.4.5, from its words. -/
def MbModeOf : Function where
  name := "MbModeOf"
  «section» := "7.4.5"
  parameters := ["address"]
  body := [
    .give (some (.choice (.between .eq (.at (.name "TypeOf") (.name "address")) (.num 300)) (.name "Intra_4x4") (.choice (.between .eq (.at (.name "TypeOf") (.name "address")) (.num 0)) (.paren (.choice (.at (.name "Has8x8Of") (.name "address")) (.name "Intra_8x8") (.name "Intra_4x4"))) (.choice (.between .lt (.at (.name "TypeOf") (.name "address")) (.num 25)) (.name "Intra_16x16") (.name "na")))))]

/-- H264 7.4.5, from its words. -/
def NumMbPart : Function where
  name := "NumMbPart"
  «section» := "7.4.5"
  parameters := ["type"]
  body := [
    .give (some (.choice (.between .or (.between .lt (.name "type") (.num 100)) (.between .eq (.name "type") (.name "SiMacroblock"))) (.num 0) (.choice (.between .eq (.name "type") (.name "P_Skip")) (.num 1) (.choice (.between .lt (.name "type") (.num 200)) (.at (.name "PartsOfP") (.between .minus (.name "type") (.num 100))) (.at (.name "PartsOfB") (.between .minus (.name "type") (.num 200)))))))]

/-- H264 7.4.5, from its words. -/
def bits_of_pcm_sample_luma : Function where
  name := "bits_of_pcm_sample_luma"
  «section» := "7.4.5"
  parameters := ["i"]
  body := [
    .give (some (.name "BitDepth_Y"))]

/-- H264 7.4.5, from its words. -/
def put_raw : Function where
  name := "put_raw"
  «section» := "7.4.5"
  parameters := ["own", "left", "top", "step", "first"]
  body := [
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "MbHeightC")) (.step (.after (.name "j") true))
      (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "MbWidthC")) (.step (.after (.name "i") true))
        (.assign (.at (.at (.name "own") (.between .plus (.name "left") (.name "i"))) (.between .plus (.name "top") (.between .times (.name "step") (.name "j")))) .is (.at (.name "pcm_sample_chroma") (.between .plus (.between .plus (.name "first") (.between .times (.name "MbWidthC") (.name "j"))) (.name "i")))))]

/-- H264 7.4.5, from its words. -/
def bits_of_pcm_sample_chroma : Function where
  name := "bits_of_pcm_sample_chroma"
  «section» := "7.4.5"
  parameters := ["i"]
  body := [
    .give (some (.name "BitDepth_C"))]

/-- H264 7.4.5, from its words. -/
def begin_quantization : Function where
  name := "begin_quantization"
  «section» := "7.4.5"
  parameters := []
  body := [
    .assign (.name "mb_qp_delta") .is (.num 0),
    .assign (.name "QP_Y") .is (.name "QP_Y_PREV"),
    .assign (.name "QPprime_Y") .is (.between .plus (.name "QP_Y") (.name "QpBdOffset_Y")),
    .assign (.name "TransformBypassModeFlag") .is (.between .and (.name "qpprime_y_zero_transform_bypass_flag") (.between .eq (.name "QPprime_Y") (.num 0)))]

/-- H264 7.4.5.1, from its words. -/
def range_of_ref_idx_l : Function where
  name := "range_of_ref_idx_l"
  «section» := "7.4.5.1"
  parameters := ["X", "mbPartIdx"]
  body := [
    .give (some (.choice (.between .and (.name "MbaffFrameFlag") (.name "mb_field_decoding_flag")) (.between .plus (.between .times (.num 2) (.at (.name "num_ref_idx_l_active_minus1") (.name "X"))) (.num 1)) (.at (.name "num_ref_idx_l_active_minus1") (.name "X"))))]

/-- H264 7.4.5.2, from its words. -/
def type_of_sub : Function where
  name := "type_of_sub"
  «section» := "7.4.5.2"
  parameters := ["value"]
  body := [
    .give (some (.choice (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1)) (.between .plus (.num 400) (.name "value")) (.between .plus (.num 500) (.name "value"))))]

/-- H264 7.4.5.2, from its words. -/
def NumSubMbPart : Function where
  name := "NumSubMbPart"
  «section» := "7.4.5.2"
  parameters := ["type"]
  body := [
    .give (some (.choice (.between .ge (.name "type") (.num 500)) (.at (.name "SubPartsOfP") (.between .minus (.name "type") (.num 500))) (.at (.name "SubPartsOfB") (.between .minus (.name "type") (.num 400)))))]

/-- H264 7.4.5.2, from its words. -/
def SubMbPredMode : Function where
  name := "SubMbPredMode"
  «section» := "7.4.5.2"
  parameters := ["type"]
  body := [
    .give (some (.choice (.between .ge (.name "type") (.num 500)) (.at (.name "SubModeOfP") (.between .minus (.name "type") (.num 500))) (.at (.name "SubModeOfB") (.between .minus (.name "type") (.num 400)))))]

/-- H264 7.4.5.3.2, from its words. -/
def TotalCoeff : Function where
  name := "TotalCoeff"
  «section» := "7.4.5.3.2"
  parameters := ["token"]
  body := [
    .give (some (.at (.name "CoeffTokens_2") (.name "token")))]

/-- H264 7.4.5.3.2, from its words. -/
def TrailingOnes : Function where
  name := "TrailingOnes"
  «section» := "7.4.5.3.2"
  parameters := ["token"]
  body := [
    .give (some (.at (.name "CoeffTokens_1") (.name "token")))]

/-- H264 7.4.5.3.2, from its words. -/
def residual_block : Function where
  name := "residual_block"
  «section» := "7.4.5.3.2"
  parameters := ["coeffLevel", "startIdx", "endIdx", "maxNumCoeff"]
  body := [
    .assign (.name "BlockSize") .is (.name "maxNumCoeff"),
    .branch (.name "entropy_coding_mode_flag")
      (.block [
        .step (.call "residual_block_cabac" [.name "coeffLevel", .name "startIdx", .name "endIdx", .name "maxNumCoeff"]),
        .step (.call "keep_coded" [])])
      (.block [
        .step (.call "residual_block_cavlc" [.name "coeffLevel", .name "startIdx", .name "endIdx", .name "maxNumCoeff"]),
        .branch (.between .and (.between .ne (.name "BlockKind") (.num 0)) (.between .ne (.name "BlockKind") (.num 3)))
          (.assign (.at (.at (.at (.name "CountOf") (.name "BlockPlane")) (.name "CurrMbAddr")) (.name "BlockIdx")) .is (.call "TotalCoeff" [.name "coeff_token"])) .skip])]

/-- H264 7.4.2.1.1, from the rows of its tables. -/
def Default_4x4_Intra : Table where
  name := "Default_4x4_Intra"
  «section» := "7.4.2.1.1"
  sizes := [.num 16]
  values := .numbers [16] 6 (6) [
    0x91f7da69a59659638e3871c0]

/-- H264 7.4.2.1.1, from the rows of its tables. -/
def Default_4x4_Inter : Table where
  name := "Default_4x4_Inter"
  «section» := "7.4.2.1.1"
  sizes := [.num 16]
  values := .numbers [16] 5 (10) [
    0xc52918c5ce7394a51080]

/-- H264 7.4.2.1.1, from the rows of its tables. -/
def Default_8x8_Intra : Table where
  name := "Default_8x8_Intra"
  «section» := "7.4.2.1.1"
  sizes := [.num 64]
  values := .numbers [64] 6 (6) [
    0x9228a082079e79e6db6db6d96596596575d75d75d75555555555554d34d34d34d145145144c30c30c28a28a1c51c4100]

/-- H264 7.4.2.1.1, from the rows of its tables. -/
def Default_8x8_Inter : Table where
  name := "Default_8x8_Inter"
  «section» := "7.4.2.1.1"
  sizes := [.num 64]
  values := .numbers [64] 5 (9) [
    0xd6317bdeb5ad6739ce7294a5294210842107bdef7bdef6b5ad6b5ac6318c6294a52908420c431080]

/-- H264 7.4.5, from the rows of its tables. -/
def ModeOfI : Table where
  name := "ModeOfI"
  «section» := "7.4.5"
  sizes := [.num 26]
  values := .written (.list [.name "Intra_4x4", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .name "Intra_16x16", .before .minus (.num 1)])

/-- H264 7.4.5, from the rows of its tables. -/
def PredModeOfI : Table where
  name := "PredModeOfI"
  «section» := "7.4.5"
  sizes := [.num 26]
  values := .numbers [26] 3 (-1) [
    0x468c68c68c68c68c688]

/-- H264 7.4.5, from the rows of its tables. -/
def ChromaOfI : Table where
  name := "ChromaOfI"
  «section» := "7.4.5"
  sizes := [.num 26]
  values := .numbers [26] 2 (-1) [
    0x3fea957fea954]

/-- H264 7.4.5, from the rows of its tables. -/
def LumaOfI : Table where
  name := "LumaOfI"
  «section» := "7.4.5"
  sizes := [.num 26]
  values := .numbers [26] 5 (-1) [
    0x10842108421084201084210842108420]

/-- H264 7.4.5, from the rows of its tables. -/
def FirstModeOfP : Table where
  name := "FirstModeOfP"
  «section» := "7.4.5"
  sizes := [.num 5]
  values := .written (.list [.name "Pred_L0", .name "Pred_L0", .name "Pred_L0", .before .minus (.num 1), .before .minus (.num 1)])

/-- H264 7.4.5, from the rows of its tables. -/
def SecondModeOfP : Table where
  name := "SecondModeOfP"
  «section» := "7.4.5"
  sizes := [.num 5]
  values := .written (.list [.before .minus (.num 1), .name "Pred_L0", .name "Pred_L0", .before .minus (.num 1), .before .minus (.num 1)])

/-- H264 7.4.5, from the rows of its tables. -/
def PartsOfP : Table where
  name := "PartsOfP"
  «section» := "7.4.5"
  sizes := [.num 5]
  values := .numbers [5] 2 (1) [
    0x3d4]

/-- H264 7.4.5, from the rows of its tables. -/
def FirstModeOfB : Table where
  name := "FirstModeOfB"
  «section» := "7.4.5"
  sizes := [.num 23]
  values := .written (.list [.name "Direct", .name "Pred_L0", .name "Pred_L1", .name "BiPred", .name "Pred_L0", .name "Pred_L0", .name "Pred_L1", .name "Pred_L1", .name "Pred_L0", .name "Pred_L0", .name "Pred_L1", .name "Pred_L1", .name "Pred_L0", .name "Pred_L0", .name "Pred_L1", .name "Pred_L1", .name "BiPred", .name "BiPred", .name "BiPred", .name "BiPred", .name "BiPred", .name "BiPred", .before .minus (.num 1)])

/-- H264 7.4.5, from the rows of its tables. -/
def SecondModeOfB : Table where
  name := "SecondModeOfB"
  «section» := "7.4.5"
  sizes := [.num 23]
  values := .written (.list [.before .minus (.num 1), .before .minus (.num 1), .before .minus (.num 1), .before .minus (.num 1), .name "Pred_L0", .name "Pred_L0", .name "Pred_L1", .name "Pred_L1", .name "Pred_L1", .name "Pred_L1", .name "Pred_L0", .name "Pred_L0", .name "BiPred", .name "BiPred", .name "BiPred", .name "BiPred", .name "Pred_L0", .name "Pred_L0", .name "Pred_L1", .name "Pred_L1", .name "BiPred", .name "BiPred", .before .minus (.num 1)])

/-- H264 7.4.5, from the rows of its tables. -/
def PartsOfB : Table where
  name := "PartsOfB"
  «section» := "7.4.5"
  sizes := [.num 23]
  values := .numbers [23] 3 (-1) [
    0x15b6db6db6db6db490]

/-- H264 7.4.5, from the rows of its tables. -/
def WidthOfP : Table where
  name := "WidthOfP"
  «section» := "7.4.5"
  sizes := [.num 5]
  values := .numbers [5] 4 (8) [
    0x88]

/-- H264 7.4.5, from the rows of its tables. -/
def HeightOfP : Table where
  name := "HeightOfP"
  «section» := "7.4.5"
  sizes := [.num 5]
  values := .numbers [5] 4 (8) [
    0x808]

/-- H264 7.4.5, from the rows of its tables. -/
def WidthOfB : Table where
  name := "WidthOfB"
  «section» := "7.4.5"
  sizes := [.num 23]
  values := .numbers [23] 4 (8) [
    0x808080808080808088880]

/-- H264 7.4.5, from the rows of its tables. -/
def HeightOfB : Table where
  name := "HeightOfB"
  «section» := "7.4.5"
  sizes := [.num 23]
  values := .numbers [23] 4 (8) [
    0x8080808080808080808880]

/-- H264 7.4.5.2, from the rows of its tables. -/
def SubPartsOfP : Table where
  name := "SubPartsOfP"
  «section» := "7.4.5.2"
  sizes := [.num 4]
  values := .numbers [4] 2 (1) [
    0xd4]

/-- H264 7.4.5.2, from the rows of its tables. -/
def SubModeOfP : Table where
  name := "SubModeOfP"
  «section» := "7.4.5.2"
  sizes := [.num 4]
  values := .written (.list [.name "Pred_L0", .name "Pred_L0", .name "Pred_L0", .name "Pred_L0"])

/-- H264 7.4.5.2, from the rows of its tables. -/
def SubWidthOfP : Table where
  name := "SubWidthOfP"
  «section» := "7.4.5.2"
  sizes := [.num 4]
  values := .numbers [4] 3 (4) [
    0x24]

/-- H264 7.4.5.2, from the rows of its tables. -/
def SubHeightOfP : Table where
  name := "SubHeightOfP"
  «section» := "7.4.5.2"
  sizes := [.num 4]
  values := .numbers [4] 3 (4) [
    0x104]

/-- H264 7.4.5.2, from the rows of its tables. -/
def SubPartsOfB : Table where
  name := "SubPartsOfB"
  «section» := "7.4.5.2"
  sizes := [.num 13]
  values := .numbers [13] 2 (1) [
    0x3f55503]

/-- H264 7.4.5.2, from the rows of its tables. -/
def SubModeOfB : Table where
  name := "SubModeOfB"
  «section» := "7.4.5.2"
  sizes := [.num 13]
  values := .written (.list [.name "Direct", .name "Pred_L0", .name "Pred_L1", .name "BiPred", .name "Pred_L0", .name "Pred_L0", .name "Pred_L1", .name "Pred_L1", .name "BiPred", .name "BiPred", .name "Pred_L0", .name "Pred_L1", .name "BiPred"])

/-- H264 7.4.5.2, from the rows of its tables. -/
def SubWidthOfB : Table where
  name := "SubWidthOfB"
  «section» := "7.4.5.2"
  sizes := [.num 13]
  values := .numbers [13] 3 (4) [
    0x4104920]

/-- H264 7.4.5.2, from the rows of its tables. -/
def SubHeightOfB : Table where
  name := "SubHeightOfB"
  «section» := "7.4.5.2"
  sizes := [.num 13]
  values := .numbers [13] 3 (4) [
    0x20820920]

end Codecs.H264
