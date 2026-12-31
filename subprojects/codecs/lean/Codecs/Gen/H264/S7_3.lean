-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 7.3 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 7.3.1. -/
def nal_unit : Function where
  name := "nal_unit"
  «section» := "7.3.1"
  parameters := ["NumBytesInNALunit"]
  body := [
    .read (.name "forbidden_zero_bit") (some (.call "read_bits" [.num 1])),
    .read (.name "nal_ref_idc") (some (.call "read_bits" [.num 2])),
    .read (.name "nal_unit_type") (some (.call "read_bits" [.num 5])),
    .assign (.name "NumBytesInRBSP") .is (.num 0),
    .assign (.name "nalUnitHeaderBytes") .is (.num 1),
    .branch (.between .or (.between .or (.between .eq (.name "nal_unit_type") (.num 14)) (.between .eq (.name "nal_unit_type") (.num 20))) (.between .eq (.name "nal_unit_type") (.num 21)))
      (.block [
        .branch (.between .ne (.name "nal_unit_type") (.num 21))
          (.read (.name "svc_extension_flag") (some (.call "read_bits" [.num 1])))
          (.read (.name "avc_3d_extension_flag") (some (.call "read_bits" [.num 1]))),
        .branch (.name "svc_extension_flag")
          (.block [
            .step (.call "nal_unit_header_svc_extension" []),
            .assign (.name "nalUnitHeaderBytes") .plus (.num 3)])
          (.branch (.name "avc_3d_extension_flag")
            (.block [
              .step (.call "nal_unit_header_3davc_extension" []),
              .assign (.name "nalUnitHeaderBytes") .plus (.num 2)])
            (.block [
              .step (.call "nal_unit_header_mvc_extension" []),
              .assign (.name "nalUnitHeaderBytes") .plus (.num 3)]))]) .skip,
    .forLoop (.assign (.name "i") .is (.name "nalUnitHeaderBytes")) (.between .lt (.name "i") (.name "NumBytesInNALunit")) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .and (.between .lt (.between .plus (.name "i") (.num 2)) (.name "NumBytesInNALunit")) (.between .eq (.call "next_bits" [.num 24]) (.num 3)))
          (.block [
            .read (.at (.name "rbsp_byte") (.after (.name "NumBytesInRBSP") true)) (some (.call "read_bits" [.num 8])),
            .read (.at (.name "rbsp_byte") (.after (.name "NumBytesInRBSP") true)) (some (.call "read_bits" [.num 8])),
            .assign (.name "i") .plus (.num 2),
            .read (.name "emulation_prevention_three_byte") (some (.call "read_bits" [.num 8]))])
          (.read (.at (.name "rbsp_byte") (.after (.name "NumBytesInRBSP") true)) (some (.call "read_bits" [.num 8])))])]

/-- H264 7.3.2.1. -/
def seq_parameter_set_rbsp : Function where
  name := "seq_parameter_set_rbsp"
  «section» := "7.3.2.1"
  parameters := []
  body := [
    .step (.call "seq_parameter_set_data" []),
    .step (.call "rbsp_trailing_bits" [])]

/-- H264 7.3.2.1.1. -/
def seq_parameter_set_data : Function where
  name := "seq_parameter_set_data"
  «section» := "7.3.2.1.1"
  parameters := []
  body := [
    .read (.name "profile_idc") (some (.call "read_bits" [.num 8])),
    .read (.name "constraint_set0_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "constraint_set1_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "constraint_set2_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "constraint_set3_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "constraint_set4_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "constraint_set5_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "reserved_zero_2bits") (some (.call "read_bits" [.num 2])),
    .read (.name "level_idc") (some (.call "read_bits" [.num 8])),
    .read (.name "seq_parameter_set_id") (some (.call "ue" [])),
    .branch (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "profile_idc") (.num 100)) (.between .eq (.name "profile_idc") (.num 110))) (.between .eq (.name "profile_idc") (.num 122))) (.between .eq (.name "profile_idc") (.num 244))) (.between .eq (.name "profile_idc") (.num 44))) (.between .eq (.name "profile_idc") (.num 83))) (.between .eq (.name "profile_idc") (.num 86))) (.between .eq (.name "profile_idc") (.num 118))) (.between .eq (.name "profile_idc") (.num 128))) (.between .eq (.name "profile_idc") (.num 138))) (.between .eq (.name "profile_idc") (.num 139))) (.between .eq (.name "profile_idc") (.num 134))) (.between .eq (.name "profile_idc") (.num 135)))
      (.block [
        .read (.name "chroma_format_idc") (some (.call "ue" [])),
        .branch (.between .eq (.name "chroma_format_idc") (.num 3))
          (.read (.name "separate_colour_plane_flag") (some (.call "read_bits" [.num 1]))) .skip,
        .read (.name "bit_depth_luma_minus8") (some (.call "ue" [])),
        .read (.name "bit_depth_chroma_minus8") (some (.call "ue" [])),
        .read (.name "qpprime_y_zero_transform_bypass_flag") (some (.call "read_bits" [.num 1])),
        .read (.name "seq_scaling_matrix_present_flag") (some (.call "read_bits" [.num 1])),
        .branch (.name "seq_scaling_matrix_present_flag")
          (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.paren (.choice (.paren (.between .ne (.name "chroma_format_idc") (.num 3))) (.num 8) (.num 12)))) (.step (.after (.name "i") true))
            (.block [
              .read (.at (.name "seq_scaling_list_present_flag") (.name "i")) (some (.call "read_bits" [.num 1])),
              .branch (.at (.name "seq_scaling_list_present_flag") (.name "i"))
                (.branch (.between .lt (.name "i") (.num 6))
                  (.step (.call "scaling_list" [.at (.name "ScalingList4x4") (.name "i"), .num 16, .at (.name "UseDefaultScalingMatrix4x4Flag") (.name "i")]))
                  (.step (.call "scaling_list" [.at (.name "ScalingList8x8") (.between .minus (.name "i") (.num 6)), .num 64, .at (.name "UseDefaultScalingMatrix8x8Flag") (.between .minus (.name "i") (.num 6))]))) .skip])) .skip]) .skip,
    .read (.name "log2_max_frame_num_minus4") (some (.call "ue" [])),
    .read (.name "pic_order_cnt_type") (some (.call "ue" [])),
    .branch (.between .eq (.name "pic_order_cnt_type") (.num 0))
      (.read (.name "log2_max_pic_order_cnt_lsb_minus4") (some (.call "ue" [])))
      (.branch (.between .eq (.name "pic_order_cnt_type") (.num 1))
        (.block [
          .read (.name "delta_pic_order_always_zero_flag") (some (.call "read_bits" [.num 1])),
          .read (.name "offset_for_non_ref_pic") (some (.call "se" [])),
          .read (.name "offset_for_top_to_bottom_field") (some (.call "se" [])),
          .read (.name "num_ref_frames_in_pic_order_cnt_cycle") (some (.call "ue" [])),
          .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "num_ref_frames_in_pic_order_cnt_cycle")) (.step (.after (.name "i") true))
            (.read (.at (.name "offset_for_ref_frame") (.name "i")) (some (.call "se" [])))]) .skip),
    .read (.name "max_num_ref_frames") (some (.call "ue" [])),
    .read (.name "gaps_in_frame_num_value_allowed_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "pic_width_in_mbs_minus1") (some (.call "ue" [])),
    .read (.name "pic_height_in_map_units_minus1") (some (.call "ue" [])),
    .read (.name "frame_mbs_only_flag") (some (.call "read_bits" [.num 1])),
    .branch (.before .not (.name "frame_mbs_only_flag"))
      (.read (.name "mb_adaptive_frame_field_flag") (some (.call "read_bits" [.num 1]))) .skip,
    .read (.name "direct_8x8_inference_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "frame_cropping_flag") (some (.call "read_bits" [.num 1])),
    .branch (.name "frame_cropping_flag")
      (.block [
        .read (.name "frame_crop_left_offset") (some (.call "ue" [])),
        .read (.name "frame_crop_right_offset") (some (.call "ue" [])),
        .read (.name "frame_crop_top_offset") (some (.call "ue" [])),
        .read (.name "frame_crop_bottom_offset") (some (.call "ue" []))]) .skip,
    .read (.name "vui_parameters_present_flag") (some (.call "read_bits" [.num 1])),
    .branch (.name "vui_parameters_present_flag")
      (.step (.call "vui_parameters" [])) .skip]

/-- H264 7.3.2.1.1.1. -/
def scaling_list : Function where
  name := "scaling_list"
  «section» := "7.3.2.1.1.1"
  parameters := ["scalingList", "sizeOfScalingList", "useDefaultScalingMatrixFlag"]
  body := [
    .assign (.name "lastScale") .is (.num 8),
    .assign (.name "nextScale") .is (.num 8),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "sizeOfScalingList")) (.step (.after (.name "j") true))
      (.block [
        .branch (.between .ne (.name "nextScale") (.num 0))
          (.block [
            .read (.name "delta_scale") (some (.call "se" [])),
            .assign (.name "nextScale") .is (.between .mod (.paren (.between .plus (.between .plus (.name "lastScale") (.name "delta_scale")) (.num 256))) (.num 256)),
            .assign (.name "useDefaultScalingMatrixFlag") .is (.paren (.between .and (.between .eq (.name "j") (.num 0)) (.between .eq (.name "nextScale") (.num 0))))]) .skip,
        .assign (.at (.name "scalingList") (.name "j")) .is (.choice (.paren (.between .eq (.name "nextScale") (.num 0))) (.name "lastScale") (.name "nextScale")),
        .assign (.name "lastScale") .is (.at (.name "scalingList") (.name "j"))])]

/-- H264 7.3.2.1.2. -/
def seq_parameter_set_extension_rbsp : Function where
  name := "seq_parameter_set_extension_rbsp"
  «section» := "7.3.2.1.2"
  parameters := []
  body := [
    .read (.name "seq_parameter_set_id") (some (.call "ue" [])),
    .read (.name "aux_format_idc") (some (.call "ue" [])),
    .branch (.between .ne (.name "aux_format_idc") (.num 0))
      (.block [
        .read (.name "bit_depth_aux_minus8") (some (.call "ue" [])),
        .read (.name "alpha_incr_flag") (some (.call "read_bits" [.num 1])),
        .read (.name "alpha_opaque_value") (some (.call "read_bits" [.call "bits_of_alpha_opaque_value" []])),
        .read (.name "alpha_transparent_value") (some (.call "read_bits" [.call "bits_of_alpha_transparent_value" []]))]) .skip,
    .read (.name "additional_extension_flag") (some (.call "read_bits" [.num 1])),
    .step (.call "rbsp_trailing_bits" [])]

/-- H264 7.3.2.1.3. -/
def subset_seq_parameter_set_rbsp : Function where
  name := "subset_seq_parameter_set_rbsp"
  «section» := "7.3.2.1.3"
  parameters := []
  body := [
    .step (.call "seq_parameter_set_data" []),
    .branch (.between .or (.between .eq (.name "profile_idc") (.num 83)) (.between .eq (.name "profile_idc") (.num 86)))
      (.block [
        .step (.call "seq_parameter_set_svc_extension" []),
        .read (.name "svc_vui_parameters_present_flag") (some (.call "read_bits" [.num 1])),
        .branch (.between .eq (.name "svc_vui_parameters_present_flag") (.num 1))
          (.step (.call "svc_vui_parameters_extension" [])) .skip])
      (.branch (.between .or (.between .or (.between .eq (.name "profile_idc") (.num 118)) (.between .eq (.name "profile_idc") (.num 128))) (.between .eq (.name "profile_idc") (.num 134)))
        (.block [
          .read (.name "bit_equal_to_one") (some (.call "read_bits" [.num 1])),
          .step (.call "seq_parameter_set_mvc_extension" []),
          .read (.name "mvc_vui_parameters_present_flag") (some (.call "read_bits" [.num 1])),
          .branch (.between .eq (.name "mvc_vui_parameters_present_flag") (.num 1))
            (.step (.call "mvc_vui_parameters_extension" [])) .skip])
        (.branch (.between .or (.between .eq (.name "profile_idc") (.num 138)) (.between .eq (.name "profile_idc") (.num 135)))
          (.block [
            .read (.name "bit_equal_to_one") (some (.call "read_bits" [.num 1])),
            .step (.call "seq_parameter_set_mvcd_extension" [])])
          (.branch (.between .eq (.name "profile_idc") (.num 139))
            (.block [
              .read (.name "bit_equal_to_one") (some (.call "read_bits" [.num 1])),
              .step (.call "seq_parameter_set_mvcd_extension" []),
              .step (.call "seq_parameter_set_3davc_extension" [])]) .skip))),
    .read (.name "additional_extension2_flag") (some (.call "read_bits" [.num 1])),
    .branch (.between .eq (.name "additional_extension2_flag") (.num 1))
      (.whileLoop (.call "more_rbsp_data" [])
        (.read (.name "additional_extension2_data_flag") (some (.call "read_bits" [.num 1])))) .skip,
    .step (.call "rbsp_trailing_bits" [])]

/-- H264 7.3.2.2. -/
def pic_parameter_set_rbsp : Function where
  name := "pic_parameter_set_rbsp"
  «section» := "7.3.2.2"
  parameters := []
  body := [
    .read (.name "pic_parameter_set_id") (some (.call "ue" [])),
    .read (.name "seq_parameter_set_id") (some (.call "ue" [])),
    .read (.name "entropy_coding_mode_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "bottom_field_pic_order_in_frame_present_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "num_slice_groups_minus1") (some (.call "ue" [])),
    .branch (.between .gt (.name "num_slice_groups_minus1") (.num 0))
      (.block [
        .read (.name "slice_group_map_type") (some (.call "ue" [])),
        .branch (.between .eq (.name "slice_group_map_type") (.num 0))
          (.forLoop (.assign (.name "iGroup") .is (.num 0)) (.between .le (.name "iGroup") (.name "num_slice_groups_minus1")) (.step (.after (.name "iGroup") true))
            (.read (.at (.name "run_length_minus1") (.name "iGroup")) (some (.call "ue" []))))
          (.branch (.between .eq (.name "slice_group_map_type") (.num 2))
            (.forLoop (.assign (.name "iGroup") .is (.num 0)) (.between .lt (.name "iGroup") (.name "num_slice_groups_minus1")) (.step (.after (.name "iGroup") true))
              (.block [
                .read (.at (.name "top_left") (.name "iGroup")) (some (.call "ue" [])),
                .read (.at (.name "bottom_right") (.name "iGroup")) (some (.call "ue" []))]))
            (.branch (.between .or (.between .or (.between .eq (.name "slice_group_map_type") (.num 3)) (.between .eq (.name "slice_group_map_type") (.num 4))) (.between .eq (.name "slice_group_map_type") (.num 5)))
              (.block [
                .read (.name "slice_group_change_direction_flag") (some (.call "read_bits" [.num 1])),
                .read (.name "slice_group_change_rate_minus1") (some (.call "ue" []))])
              (.branch (.between .eq (.name "slice_group_map_type") (.num 6))
                (.block [
                  .read (.name "pic_size_in_map_units_minus1") (some (.call "ue" [])),
                  .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.name "pic_size_in_map_units_minus1")) (.step (.after (.name "i") true))
                    (.read (.at (.name "slice_group_id") (.name "i")) (some (.call "read_bits" [.call "bits_of_slice_group_id" [.name "i"]])))]) .skip)))]) .skip,
    .read (.name "num_ref_idx_l0_default_active_minus1") (some (.call "ue" [])),
    .read (.name "num_ref_idx_l1_default_active_minus1") (some (.call "ue" [])),
    .read (.name "weighted_pred_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "weighted_bipred_idc") (some (.call "read_bits" [.num 2])),
    .read (.name "pic_init_qp_minus26") (some (.call "se" [])),
    .read (.name "pic_init_qs_minus26") (some (.call "se" [])),
    .read (.name "chroma_qp_index_offset") (some (.call "se" [])),
    .read (.name "deblocking_filter_control_present_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "constrained_intra_pred_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "redundant_pic_cnt_present_flag") (some (.call "read_bits" [.num 1])),
    .branch (.call "more_rbsp_data" [])
      (.block [
        .read (.name "transform_8x8_mode_flag") (some (.call "read_bits" [.num 1])),
        .read (.name "pic_scaling_matrix_present_flag") (some (.call "read_bits" [.num 1])),
        .branch (.name "pic_scaling_matrix_present_flag")
          (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.between .plus (.num 6) (.between .times (.paren (.choice (.paren (.between .ne (.name "chroma_format_idc") (.num 3))) (.num 2) (.num 6))) (.name "transform_8x8_mode_flag")))) (.step (.after (.name "i") true))
            (.block [
              .read (.at (.name "pic_scaling_list_present_flag") (.name "i")) (some (.call "read_bits" [.num 1])),
              .branch (.at (.name "pic_scaling_list_present_flag") (.name "i"))
                (.branch (.between .lt (.name "i") (.num 6))
                  (.step (.call "scaling_list" [.at (.name "ScalingList4x4") (.name "i"), .num 16, .at (.name "UseDefaultScalingMatrix4x4Flag") (.name "i")]))
                  (.step (.call "scaling_list" [.at (.name "ScalingList8x8") (.between .minus (.name "i") (.num 6)), .num 64, .at (.name "UseDefaultScalingMatrix8x8Flag") (.between .minus (.name "i") (.num 6))]))) .skip])) .skip,
        .read (.name "second_chroma_qp_index_offset") (some (.call "se" []))]) .skip,
    .step (.call "rbsp_trailing_bits" [])]

/-- H264 7.3.2.3. -/
def sei_rbsp : Function where
  name := "sei_rbsp"
  «section» := "7.3.2.3"
  parameters := []
  body := [
    .doLoop
      (.step (.call "sei_message" []))
      (.call "more_rbsp_data" []),
    .step (.call "rbsp_trailing_bits" [])]

/-- H264 7.3.2.3.1. -/
def sei_message : Function where
  name := "sei_message"
  «section» := "7.3.2.3.1"
  parameters := []
  body := [
    .assign (.name "payloadType") .is (.num 0),
    .whileLoop (.between .eq (.call "next_bits" [.num 8]) (.num 255))
      (.block [
        .read (.name "ff_byte") (some (.call "read_bits" [.num 8])),
        .assign (.name "payloadType") .plus (.num 255)]),
    .read (.name "last_payload_type_byte") (some (.call "read_bits" [.num 8])),
    .assign (.name "payloadType") .plus (.name "last_payload_type_byte"),
    .assign (.name "payloadSize") .is (.num 0),
    .whileLoop (.between .eq (.call "next_bits" [.num 8]) (.num 255))
      (.block [
        .read (.name "ff_byte") (some (.call "read_bits" [.num 8])),
        .assign (.name "payloadSize") .plus (.num 255)]),
    .read (.name "last_payload_size_byte") (some (.call "read_bits" [.num 8])),
    .assign (.name "payloadSize") .plus (.name "last_payload_size_byte"),
    .step (.call "sei_payload" [.name "payloadType", .name "payloadSize"])]

/-- H264 7.3.2.4. -/
def access_unit_delimiter_rbsp : Function where
  name := "access_unit_delimiter_rbsp"
  «section» := "7.3.2.4"
  parameters := []
  body := [
    .read (.name "primary_pic_type") (some (.call "read_bits" [.num 3])),
    .step (.call "rbsp_trailing_bits" [])]

/-- H264 7.3.2.5. -/
def end_of_seq_rbsp : Function where
  name := "end_of_seq_rbsp"
  «section» := "7.3.2.5"
  parameters := []
  body := []

/-- H264 7.3.2.6. -/
def end_of_stream_rbsp : Function where
  name := "end_of_stream_rbsp"
  «section» := "7.3.2.6"
  parameters := []
  body := []

/-- H264 7.3.2.7. -/
def filler_data_rbsp : Function where
  name := "filler_data_rbsp"
  «section» := "7.3.2.7"
  parameters := []
  body := [
    .whileLoop (.between .eq (.call "next_bits" [.num 8]) (.num 255))
      (.read (.name "ff_byte") (some (.call "read_bits" [.num 8]))),
    .step (.call "rbsp_trailing_bits" [])]

/-- H264 7.3.2.8. -/
def slice_layer_without_partitioning_rbsp : Function where
  name := "slice_layer_without_partitioning_rbsp"
  «section» := "7.3.2.8"
  parameters := []
  body := [
    .step (.call "slice_header" []),
    .step (.call "slice_data" []),
    .step (.call "rbsp_slice_trailing_bits" [])]

/-- H264 7.3.2.9.1. -/
def slice_data_partition_a_layer_rbsp : Function where
  name := "slice_data_partition_a_layer_rbsp"
  «section» := "7.3.2.9.1"
  parameters := []
  body := [
    .step (.call "slice_header" []),
    .read (.name "slice_id") (some (.call "ue" [])),
    .step (.call "slice_data" []),
    .step (.call "rbsp_slice_trailing_bits" [])]

/-- H264 7.3.2.9.2. -/
def slice_data_partition_b_layer_rbsp : Function where
  name := "slice_data_partition_b_layer_rbsp"
  «section» := "7.3.2.9.2"
  parameters := []
  body := [
    .read (.name "slice_id") (some (.call "ue" [])),
    .branch (.between .eq (.name "separate_colour_plane_flag") (.num 1))
      (.read (.name "colour_plane_id") (some (.call "read_bits" [.num 2]))) .skip,
    .branch (.name "redundant_pic_cnt_present_flag")
      (.read (.name "redundant_pic_cnt") (some (.call "ue" []))) .skip,
    .step (.call "slice_data" []),
    .step (.call "rbsp_slice_trailing_bits" [])]

/-- H264 7.3.2.9.3. -/
def slice_data_partition_c_layer_rbsp : Function where
  name := "slice_data_partition_c_layer_rbsp"
  «section» := "7.3.2.9.3"
  parameters := []
  body := [
    .read (.name "slice_id") (some (.call "ue" [])),
    .branch (.between .eq (.name "separate_colour_plane_flag") (.num 1))
      (.read (.name "colour_plane_id") (some (.call "read_bits" [.num 2]))) .skip,
    .branch (.name "redundant_pic_cnt_present_flag")
      (.read (.name "redundant_pic_cnt") (some (.call "ue" []))) .skip,
    .step (.call "slice_data" []),
    .step (.call "rbsp_slice_trailing_bits" [])]

/-- H264 7.3.2.10. -/
def rbsp_slice_trailing_bits : Function where
  name := "rbsp_slice_trailing_bits"
  «section» := "7.3.2.10"
  parameters := []
  body := [
    .step (.call "rbsp_trailing_bits" []),
    .branch (.name "entropy_coding_mode_flag")
      (.whileLoop (.call "more_rbsp_trailing_data" [])
        (.read (.name "cabac_zero_word") (some (.call "read_bits" [.num 16])))) .skip]

/-- H264 7.3.2.11. -/
def rbsp_trailing_bits : Function where
  name := "rbsp_trailing_bits"
  «section» := "7.3.2.11"
  parameters := []
  body := [
    .read (.name "rbsp_stop_one_bit") (some (.call "read_bits" [.num 1])),
    .whileLoop (.before .not (.call "byte_aligned" []))
      (.read (.name "rbsp_alignment_zero_bit") (some (.call "read_bits" [.num 1])))]

/-- H264 7.3.2.12. -/
def prefix_nal_unit_rbsp : Function where
  name := "prefix_nal_unit_rbsp"
  «section» := "7.3.2.12"
  parameters := []
  body := [
    .branch (.name "svc_extension_flag")
      (.step (.call "prefix_nal_unit_svc" [])) .skip]

/-- H264 7.3.2.13. -/
def slice_layer_extension_rbsp : Function where
  name := "slice_layer_extension_rbsp"
  «section» := "7.3.2.13"
  parameters := []
  body := [
    .branch (.name "svc_extension_flag")
      (.block [
        .step (.call "slice_header_in_scalable_extension" []),
        .branch (.before .not (.name "slice_skip_flag"))
          (.step (.call "slice_data_in_scalable_extension" [])) .skip])
      (.branch (.name "avc_3d_extension_flag")
        (.block [
          .step (.call "slice_header_in_3davc_extension" []),
          .step (.call "slice_data_in_3davc_extension" [])])
        (.block [
          .step (.call "slice_header" []),
          .step (.call "slice_data" [])])),
    .step (.call "rbsp_slice_trailing_bits" [])]

/-- H264 7.3.3. -/
def slice_header : Function where
  name := "slice_header"
  «section» := "7.3.3"
  parameters := []
  body := [
    .read (.name "first_mb_in_slice") (some (.call "ue" [])),
    .read (.name "slice_type") (some (.call "ue" [])),
    .read (.name "pic_parameter_set_id") (some (.call "ue" [])),
    .branch (.between .eq (.name "separate_colour_plane_flag") (.num 1))
      (.read (.name "colour_plane_id") (some (.call "read_bits" [.num 2]))) .skip,
    .read (.name "frame_num") (some (.call "read_bits" [.call "bits_of_frame_num" []])),
    .branch (.before .not (.name "frame_mbs_only_flag"))
      (.block [
        .read (.name "field_pic_flag") (some (.call "read_bits" [.num 1])),
        .branch (.name "field_pic_flag")
          (.read (.name "bottom_field_flag") (some (.call "read_bits" [.num 1]))) .skip]) .skip,
    .branch (.name "IdrPicFlag")
      (.read (.name "idr_pic_id") (some (.call "ue" []))) .skip,
    .branch (.between .eq (.name "pic_order_cnt_type") (.num 0))
      (.block [
        .read (.name "pic_order_cnt_lsb") (some (.call "read_bits" [.call "bits_of_pic_order_cnt_lsb" []])),
        .branch (.between .and (.name "bottom_field_pic_order_in_frame_present_flag") (.before .not (.name "field_pic_flag")))
          (.read (.name "delta_pic_order_cnt_bottom") (some (.call "se" []))) .skip]) .skip,
    .branch (.between .and (.between .eq (.name "pic_order_cnt_type") (.num 1)) (.before .not (.name "delta_pic_order_always_zero_flag")))
      (.block [
        .read (.at (.name "delta_pic_order_cnt") (.num 0)) (some (.call "se" [])),
        .branch (.between .and (.name "bottom_field_pic_order_in_frame_present_flag") (.before .not (.name "field_pic_flag")))
          (.read (.at (.name "delta_pic_order_cnt") (.num 1)) (some (.call "se" []))) .skip]) .skip,
    .branch (.name "redundant_pic_cnt_present_flag")
      (.read (.name "redundant_pic_cnt") (some (.call "ue" []))) .skip,
    .branch (.between .eq (.name "slice_type") (.name "B"))
      (.read (.name "direct_spatial_mv_pred_flag") (some (.call "read_bits" [.num 1]))) .skip,
    .branch (.between .or (.between .or (.between .eq (.name "slice_type") (.name "P")) (.between .eq (.name "slice_type") (.name "SP"))) (.between .eq (.name "slice_type") (.name "B")))
      (.block [
        .read (.name "num_ref_idx_active_override_flag") (some (.call "read_bits" [.num 1])),
        .branch (.name "num_ref_idx_active_override_flag")
          (.block [
            .read (.at (.name "num_ref_idx_l_active_minus1") (.num 0)) (some (.call "ue" [])),
            .branch (.between .eq (.name "slice_type") (.name "B"))
              (.read (.at (.name "num_ref_idx_l_active_minus1") (.num 1)) (some (.call "ue" []))) .skip]) .skip]) .skip,
    .branch (.between .or (.between .eq (.name "nal_unit_type") (.num 20)) (.between .eq (.name "nal_unit_type") (.num 21)))
      (.step (.call "ref_pic_list_mvc_modification" []))
      (.step (.call "ref_pic_list_modification" [])),
    .branch (.between .or (.paren (.between .and (.name "weighted_pred_flag") (.paren (.between .or (.between .eq (.name "slice_type") (.name "P")) (.between .eq (.name "slice_type") (.name "SP")))))) (.paren (.between .and (.between .eq (.name "weighted_bipred_idc") (.num 1)) (.between .eq (.name "slice_type") (.name "B")))))
      (.step (.call "pred_weight_table" [])) .skip,
    .branch (.between .ne (.name "nal_ref_idc") (.num 0))
      (.step (.call "dec_ref_pic_marking" [])) .skip,
    .branch (.between .and (.between .and (.name "entropy_coding_mode_flag") (.between .ne (.name "slice_type") (.name "I"))) (.between .ne (.name "slice_type") (.name "SI")))
      (.read (.name "cabac_init_idc") (some (.call "ue" []))) .skip,
    .read (.name "slice_qp_delta") (some (.call "se" [])),
    .branch (.between .or (.between .eq (.name "slice_type") (.name "SP")) (.between .eq (.name "slice_type") (.name "SI")))
      (.block [
        .branch (.between .eq (.name "slice_type") (.name "SP"))
          (.read (.name "sp_for_switch_flag") (some (.call "read_bits" [.num 1]))) .skip,
        .read (.name "slice_qs_delta") (some (.call "se" []))]) .skip,
    .branch (.name "deblocking_filter_control_present_flag")
      (.block [
        .read (.name "disable_deblocking_filter_idc") (some (.call "ue" [])),
        .branch (.between .ne (.name "disable_deblocking_filter_idc") (.num 1))
          (.block [
            .read (.name "slice_alpha_c0_offset_div2") (some (.call "se" [])),
            .read (.name "slice_beta_offset_div2") (some (.call "se" []))]) .skip]) .skip,
    .branch (.between .and (.between .and (.between .gt (.name "num_slice_groups_minus1") (.num 0)) (.between .ge (.name "slice_group_map_type") (.num 3))) (.between .le (.name "slice_group_map_type") (.num 5)))
      (.read (.name "slice_group_change_cycle") (some (.call "read_bits" [.call "bits_of_slice_group_change_cycle" []]))) .skip]

/-- H264 7.3.3.1. -/
def ref_pic_list_modification : Function where
  name := "ref_pic_list_modification"
  «section» := "7.3.3.1"
  parameters := []
  body := [
    .branch (.between .and (.between .ne (.between .mod (.name "slice_type") (.num 5)) (.num 2)) (.between .ne (.between .mod (.name "slice_type") (.num 5)) (.num 4)))
      (.block [
        .read (.at (.name "ref_pic_list_modification_flag_l") (.num 0)) (some (.call "read_bits" [.num 1])),
        .branch (.at (.name "ref_pic_list_modification_flag_l") (.num 0))
          (.doLoop
            (.block [
              .read (.name "modification_of_pic_nums_idc") (some (.call "ue" [])),
              .branch (.between .or (.between .eq (.name "modification_of_pic_nums_idc") (.num 0)) (.between .eq (.name "modification_of_pic_nums_idc") (.num 1)))
                (.read (.name "abs_diff_pic_num_minus1") (some (.call "ue" [])))
                (.branch (.between .eq (.name "modification_of_pic_nums_idc") (.num 2))
                  (.read (.name "long_term_pic_num") (some (.call "ue" []))) .skip)])
            (.between .ne (.name "modification_of_pic_nums_idc") (.num 3))) .skip]) .skip,
    .branch (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1))
      (.block [
        .read (.at (.name "ref_pic_list_modification_flag_l") (.num 1)) (some (.call "read_bits" [.num 1])),
        .branch (.at (.name "ref_pic_list_modification_flag_l") (.num 1))
          (.doLoop
            (.block [
              .read (.name "modification_of_pic_nums_idc") (some (.call "ue" [])),
              .branch (.between .or (.between .eq (.name "modification_of_pic_nums_idc") (.num 0)) (.between .eq (.name "modification_of_pic_nums_idc") (.num 1)))
                (.read (.name "abs_diff_pic_num_minus1") (some (.call "ue" [])))
                (.branch (.between .eq (.name "modification_of_pic_nums_idc") (.num 2))
                  (.read (.name "long_term_pic_num") (some (.call "ue" []))) .skip)])
            (.between .ne (.name "modification_of_pic_nums_idc") (.num 3))) .skip]) .skip]

/-- H264 7.3.3.2. -/
def pred_weight_table : Function where
  name := "pred_weight_table"
  «section» := "7.3.3.2"
  parameters := []
  body := [
    .read (.name "luma_log2_weight_denom") (some (.call "ue" [])),
    .branch (.between .ne (.name "ChromaArrayType") (.num 0))
      (.read (.name "chroma_log2_weight_denom") (some (.call "ue" []))) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.at (.name "num_ref_idx_l_active_minus1") (.num 0))) (.step (.after (.name "i") true))
      (.block [
        .read (.at (.name "luma_weight_l_flag") (.num 0)) (some (.call "read_bits" [.num 1])),
        .branch (.at (.name "luma_weight_l_flag") (.num 0))
          (.block [
            .read (.at (.at (.name "luma_weight_l") (.num 0)) (.name "i")) (some (.call "se" [])),
            .read (.at (.at (.name "luma_offset_l") (.num 0)) (.name "i")) (some (.call "se" []))]) .skip,
        .branch (.between .ne (.name "ChromaArrayType") (.num 0))
          (.block [
            .read (.at (.name "chroma_weight_l_flag") (.num 0)) (some (.call "read_bits" [.num 1])),
            .branch (.at (.name "chroma_weight_l_flag") (.num 0))
              (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
                (.block [
                  .read (.at (.at (.at (.name "chroma_weight_l") (.num 0)) (.name "i")) (.name "j")) (some (.call "se" [])),
                  .read (.at (.at (.at (.name "chroma_offset_l") (.num 0)) (.name "i")) (.name "j")) (some (.call "se" []))])) .skip]) .skip]),
    .branch (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1))
      (.forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.at (.name "num_ref_idx_l_active_minus1") (.num 1))) (.step (.after (.name "i") true))
        (.block [
          .read (.at (.name "luma_weight_l_flag") (.num 1)) (some (.call "read_bits" [.num 1])),
          .branch (.at (.name "luma_weight_l_flag") (.num 1))
            (.block [
              .read (.at (.at (.name "luma_weight_l") (.num 1)) (.name "i")) (some (.call "se" [])),
              .read (.at (.at (.name "luma_offset_l") (.num 1)) (.name "i")) (some (.call "se" []))]) .skip,
          .branch (.between .ne (.name "ChromaArrayType") (.num 0))
            (.block [
              .read (.at (.name "chroma_weight_l_flag") (.num 1)) (some (.call "read_bits" [.num 1])),
              .branch (.at (.name "chroma_weight_l_flag") (.num 1))
                (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
                  (.block [
                    .read (.at (.at (.at (.name "chroma_weight_l") (.num 1)) (.name "i")) (.name "j")) (some (.call "se" [])),
                    .read (.at (.at (.at (.name "chroma_offset_l") (.num 1)) (.name "i")) (.name "j")) (some (.call "se" []))])) .skip]) .skip])) .skip]

/-- H264 7.3.3.3. -/
def dec_ref_pic_marking : Function where
  name := "dec_ref_pic_marking"
  «section» := "7.3.3.3"
  parameters := []
  body := [
    .branch (.name "IdrPicFlag")
      (.block [
        .read (.name "no_output_of_prior_pics_flag") (some (.call "read_bits" [.num 1])),
        .read (.name "long_term_reference_flag") (some (.call "read_bits" [.num 1]))])
      (.block [
        .read (.name "adaptive_ref_pic_marking_mode_flag") (some (.call "read_bits" [.num 1])),
        .branch (.name "adaptive_ref_pic_marking_mode_flag")
          (.doLoop
            (.block [
              .read (.name "memory_management_control_operation") (some (.call "ue" [])),
              .branch (.between .or (.between .eq (.name "memory_management_control_operation") (.num 1)) (.between .eq (.name "memory_management_control_operation") (.num 3)))
                (.read (.name "difference_of_pic_nums_minus1") (some (.call "ue" []))) .skip,
              .branch (.between .eq (.name "memory_management_control_operation") (.num 2))
                (.read (.name "long_term_pic_num") (some (.call "ue" []))) .skip,
              .branch (.between .or (.between .eq (.name "memory_management_control_operation") (.num 3)) (.between .eq (.name "memory_management_control_operation") (.num 6)))
                (.read (.name "long_term_frame_idx") (some (.call "ue" []))) .skip,
              .branch (.between .eq (.name "memory_management_control_operation") (.num 4))
                (.read (.name "max_long_term_frame_idx_plus1") (some (.call "ue" []))) .skip])
            (.between .ne (.name "memory_management_control_operation") (.num 0))) .skip])]

/-- H264 7.3.4. -/
def slice_data : Function where
  name := "slice_data"
  «section» := "7.3.4"
  parameters := []
  body := [
    .branch (.name "entropy_coding_mode_flag")
      (.whileLoop (.before .not (.call "byte_aligned" []))
        (.read (.name "cabac_alignment_one_bit") (some (.call "read_bits" [.num 1])))) .skip,
    .assign (.name "CurrMbAddr") .is (.between .times (.name "first_mb_in_slice") (.paren (.between .plus (.num 1) (.name "MbaffFrameFlag")))),
    .assign (.name "moreDataFlag") .is (.num 1),
    .assign (.name "prevMbSkipped") .is (.num 0),
    .doLoop
      (.block [
        .branch (.between .and (.between .ne (.name "slice_type") (.name "I")) (.between .ne (.name "slice_type") (.name "SI")))
          (.branch (.before .not (.name "entropy_coding_mode_flag"))
            (.block [
              .read (.name "mb_skip_run") (some (.call "ue" [])),
              .assign (.name "prevMbSkipped") .is (.paren (.between .gt (.name "mb_skip_run") (.num 0))),
              .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "mb_skip_run")) (.step (.after (.name "i") true))
                (.assign (.name "CurrMbAddr") .is (.call "NextMbAddress" [.name "CurrMbAddr"])),
              .branch (.between .gt (.name "mb_skip_run") (.num 0))
                (.assign (.name "moreDataFlag") .is (.call "more_rbsp_data" [])) .skip])
            (.block [
              .read (.name "mb_skip_flag") (some (.call "ae_mb_skip_flag" [])),
              .assign (.name "moreDataFlag") .is (.before .not (.name "mb_skip_flag"))])) .skip,
        .branch (.name "moreDataFlag")
          (.block [
            .branch (.between .and (.name "MbaffFrameFlag") (.paren (.between .or (.between .eq (.between .mod (.name "CurrMbAddr") (.num 2)) (.num 0)) (.paren (.between .and (.between .eq (.between .mod (.name "CurrMbAddr") (.num 2)) (.num 1)) (.name "prevMbSkipped"))))))
              (.read (.name "mb_field_decoding_flag") (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_mb_field_decoding_flag" []) (.call "read_bits" [.num 1])))) .skip,
            .step (.call "macroblock_layer" [])]) .skip,
        .branch (.before .not (.name "entropy_coding_mode_flag"))
          (.assign (.name "moreDataFlag") .is (.call "more_rbsp_data" []))
          (.block [
            .branch (.between .and (.between .ne (.name "slice_type") (.name "I")) (.between .ne (.name "slice_type") (.name "SI")))
              (.assign (.name "prevMbSkipped") .is (.name "mb_skip_flag")) .skip,
            .branch (.between .and (.name "MbaffFrameFlag") (.between .eq (.between .mod (.name "CurrMbAddr") (.num 2)) (.num 0)))
              (.assign (.name "moreDataFlag") .is (.num 1))
              (.block [
                .read (.name "end_of_slice_flag") (some (.call "ae_end_of_slice_flag" [])),
                .assign (.name "moreDataFlag") .is (.before .not (.name "end_of_slice_flag"))])]),
        .assign (.name "CurrMbAddr") .is (.call "NextMbAddress" [.name "CurrMbAddr"])])
      (.name "moreDataFlag")]

/-- H264 7.3.5. -/
def macroblock_layer : Function where
  name := "macroblock_layer"
  «section» := "7.3.5"
  parameters := []
  body := [
    .read (.name "mb_type") (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_mb_type" []) (.call "ue" []))),
    .branch (.between .eq (.name "mb_type") (.name "I_PCM"))
      (.block [
        .whileLoop (.before .not (.call "byte_aligned" []))
          (.read (.name "pcm_alignment_zero_bit") (some (.call "read_bits" [.num 1]))),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 256)) (.step (.after (.name "i") true))
          (.read (.at (.name "pcm_sample_luma") (.name "i")) (some (.call "read_bits" [.call "bits_of_pcm_sample_luma" [.name "i"]]))),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.between .times (.between .times (.num 2) (.name "MbWidthC")) (.name "MbHeightC"))) (.step (.after (.name "i") true))
          (.read (.at (.name "pcm_sample_chroma") (.name "i")) (some (.call "read_bits" [.call "bits_of_pcm_sample_chroma" [.name "i"]])))])
      (.block [
        .assign (.name "noSubMbPartSizeLessThan8x8Flag") .is (.num 1),
        .branch (.between .and (.between .and (.between .ne (.name "mb_type") (.name "I_NxN")) (.between .ne (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_16x16"))) (.between .eq (.call "NumMbPart" [.name "mb_type"]) (.num 4)))
          (.block [
            .step (.call "sub_mb_pred" [.name "mb_type"]),
            .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .lt (.name "mbPartIdx") (.num 4)) (.step (.after (.name "mbPartIdx") true))
              (.branch (.between .ne (.at (.name "sub_mb_type") (.name "mbPartIdx")) (.name "B_Direct_8x8"))
                (.block [
                  .branch (.between .gt (.call "NumSubMbPart" [.at (.name "sub_mb_type") (.name "mbPartIdx")]) (.num 1))
                    (.assign (.name "noSubMbPartSizeLessThan8x8Flag") .is (.num 0)) .skip])
                (.branch (.before .not (.name "direct_8x8_inference_flag"))
                  (.assign (.name "noSubMbPartSizeLessThan8x8Flag") .is (.num 0)) .skip))])
          (.block [
            .branch (.between .and (.name "transform_8x8_mode_flag") (.between .eq (.name "mb_type") (.name "I_NxN")))
              (.read (.name "transform_size_8x8_flag") (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_transform_size_8x8_flag" []) (.call "read_bits" [.num 1])))) .skip,
            .step (.call "mb_pred" [.name "mb_type"])]),
        .branch (.between .ne (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_16x16"))
          (.block [
            .read (.name "coded_block_pattern") (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_coded_block_pattern" []) (.call "me" []))),
            .branch (.between .and (.between .and (.between .and (.between .and (.between .gt (.name "CodedBlockPatternLuma") (.num 0)) (.name "transform_8x8_mode_flag")) (.between .ne (.name "mb_type") (.name "I_NxN"))) (.name "noSubMbPartSizeLessThan8x8Flag")) (.paren (.between .or (.between .ne (.name "mb_type") (.name "B_Direct_16x16")) (.name "direct_8x8_inference_flag"))))
              (.read (.name "transform_size_8x8_flag") (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_transform_size_8x8_flag" []) (.call "read_bits" [.num 1])))) .skip]) .skip,
        .branch (.between .or (.between .or (.between .gt (.name "CodedBlockPatternLuma") (.num 0)) (.between .gt (.name "CodedBlockPatternChroma") (.num 0))) (.between .eq (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_16x16")))
          (.block [
            .read (.name "mb_qp_delta") (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_mb_qp_delta" []) (.call "se" []))),
            .step (.call "residual" [.num 0, .num 15])]) .skip])]

/-- H264 7.3.5.1. -/
def mb_pred : Function where
  name := "mb_pred"
  «section» := "7.3.5.1"
  parameters := ["mb_type"]
  body := [
    .branch (.between .or (.between .or (.between .eq (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_4x4")) (.between .eq (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_8x8"))) (.between .eq (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_16x16")))
      (.block [
        .branch (.between .eq (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_4x4"))
          (.forLoop (.assign (.name "luma4x4BlkIdx") .is (.num 0)) (.between .lt (.name "luma4x4BlkIdx") (.num 16)) (.step (.after (.name "luma4x4BlkIdx") true))
            (.block [
              .read (.at (.name "prev_intra4x4_pred_mode_flag") (.name "luma4x4BlkIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_prev_intra4x4_pred_mode_flag" [.name "luma4x4BlkIdx"]) (.call "read_bits" [.num 1]))),
              .branch (.before .not (.at (.name "prev_intra4x4_pred_mode_flag") (.name "luma4x4BlkIdx")))
                (.read (.at (.name "rem_intra4x4_pred_mode") (.name "luma4x4BlkIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_rem_intra4x4_pred_mode" [.name "luma4x4BlkIdx"]) (.call "read_bits" [.num 3])))) .skip])) .skip,
        .branch (.between .eq (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_8x8"))
          (.forLoop (.assign (.name "luma8x8BlkIdx") .is (.num 0)) (.between .lt (.name "luma8x8BlkIdx") (.num 4)) (.step (.after (.name "luma8x8BlkIdx") true))
            (.block [
              .read (.at (.name "prev_intra8x8_pred_mode_flag") (.name "luma8x8BlkIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_prev_intra8x8_pred_mode_flag" [.name "luma8x8BlkIdx"]) (.call "read_bits" [.num 1]))),
              .branch (.before .not (.at (.name "prev_intra8x8_pred_mode_flag") (.name "luma8x8BlkIdx")))
                (.read (.at (.name "rem_intra8x8_pred_mode") (.name "luma8x8BlkIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_rem_intra8x8_pred_mode" [.name "luma8x8BlkIdx"]) (.call "read_bits" [.num 3])))) .skip])) .skip,
        .branch (.between .or (.between .eq (.name "ChromaArrayType") (.num 1)) (.between .eq (.name "ChromaArrayType") (.num 2)))
          (.read (.name "intra_chroma_pred_mode") (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_intra_chroma_pred_mode" []) (.call "ue" [])))) .skip])
      (.branch (.between .ne (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Direct"))
        (.block [
          .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .lt (.name "mbPartIdx") (.call "NumMbPart" [.name "mb_type"])) (.step (.after (.name "mbPartIdx") true))
            (.branch (.between .and (.paren (.between .or (.between .gt (.at (.name "num_ref_idx_l_active_minus1") (.num 0)) (.num 0)) (.between .ne (.name "mb_field_decoding_flag") (.name "field_pic_flag")))) (.between .ne (.call "MbPartPredMode" [.name "mb_type", .name "mbPartIdx"]) (.name "Pred_L1")))
              (.read (.at (.at (.name "ref_idx_l") (.num 0)) (.name "mbPartIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_ref_idx_l" [.num 0, .name "mbPartIdx"]) (.call "te" [.call "range_of_ref_idx_l" [.num 0, .name "mbPartIdx"]])))) .skip),
          .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .lt (.name "mbPartIdx") (.call "NumMbPart" [.name "mb_type"])) (.step (.after (.name "mbPartIdx") true))
            (.branch (.between .and (.paren (.between .or (.between .gt (.at (.name "num_ref_idx_l_active_minus1") (.num 1)) (.num 0)) (.between .ne (.name "mb_field_decoding_flag") (.name "field_pic_flag")))) (.between .ne (.call "MbPartPredMode" [.name "mb_type", .name "mbPartIdx"]) (.name "Pred_L0")))
              (.read (.at (.at (.name "ref_idx_l") (.num 1)) (.name "mbPartIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_ref_idx_l" [.num 1, .name "mbPartIdx"]) (.call "te" [.call "range_of_ref_idx_l" [.num 1, .name "mbPartIdx"]])))) .skip),
          .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .lt (.name "mbPartIdx") (.call "NumMbPart" [.name "mb_type"])) (.step (.after (.name "mbPartIdx") true))
            (.branch (.between .ne (.call "MbPartPredMode" [.name "mb_type", .name "mbPartIdx"]) (.name "Pred_L1"))
              (.forLoop (.assign (.name "compIdx") .is (.num 0)) (.between .lt (.name "compIdx") (.num 2)) (.step (.after (.name "compIdx") true))
                (.read (.at (.at (.at (.at (.name "mvd_l") (.num 0)) (.name "mbPartIdx")) (.num 0)) (.name "compIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_mvd_l" [.num 0, .name "mbPartIdx", .num 0, .name "compIdx"]) (.call "se" []))))) .skip),
          .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .lt (.name "mbPartIdx") (.call "NumMbPart" [.name "mb_type"])) (.step (.after (.name "mbPartIdx") true))
            (.branch (.between .ne (.call "MbPartPredMode" [.name "mb_type", .name "mbPartIdx"]) (.name "Pred_L0"))
              (.forLoop (.assign (.name "compIdx") .is (.num 0)) (.between .lt (.name "compIdx") (.num 2)) (.step (.after (.name "compIdx") true))
                (.read (.at (.at (.at (.at (.name "mvd_l") (.num 1)) (.name "mbPartIdx")) (.num 0)) (.name "compIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_mvd_l" [.num 1, .name "mbPartIdx", .num 0, .name "compIdx"]) (.call "se" []))))) .skip)]) .skip)]

/-- H264 7.3.5.2. -/
def sub_mb_pred : Function where
  name := "sub_mb_pred"
  «section» := "7.3.5.2"
  parameters := ["mb_type"]
  body := [
    .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .lt (.name "mbPartIdx") (.num 4)) (.step (.after (.name "mbPartIdx") true))
      (.read (.at (.name "sub_mb_type") (.name "mbPartIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_sub_mb_type" [.name "mbPartIdx"]) (.call "ue" [])))),
    .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .lt (.name "mbPartIdx") (.num 4)) (.step (.after (.name "mbPartIdx") true))
      (.branch (.between .and (.between .and (.between .and (.paren (.between .or (.between .gt (.at (.name "num_ref_idx_l_active_minus1") (.num 0)) (.num 0)) (.between .ne (.name "mb_field_decoding_flag") (.name "field_pic_flag")))) (.between .ne (.name "mb_type") (.name "P_8x8ref0"))) (.between .ne (.at (.name "sub_mb_type") (.name "mbPartIdx")) (.name "B_Direct_8x8"))) (.between .ne (.call "SubMbPredMode" [.at (.name "sub_mb_type") (.name "mbPartIdx")]) (.name "Pred_L1")))
        (.read (.at (.at (.name "ref_idx_l") (.num 0)) (.name "mbPartIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_ref_idx_l" [.num 0, .name "mbPartIdx"]) (.call "te" [.call "range_of_ref_idx_l" [.num 0, .name "mbPartIdx"]])))) .skip),
    .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .lt (.name "mbPartIdx") (.num 4)) (.step (.after (.name "mbPartIdx") true))
      (.branch (.between .and (.between .and (.paren (.between .or (.between .gt (.at (.name "num_ref_idx_l_active_minus1") (.num 1)) (.num 0)) (.between .ne (.name "mb_field_decoding_flag") (.name "field_pic_flag")))) (.between .ne (.at (.name "sub_mb_type") (.name "mbPartIdx")) (.name "B_Direct_8x8"))) (.between .ne (.call "SubMbPredMode" [.at (.name "sub_mb_type") (.name "mbPartIdx")]) (.name "Pred_L0")))
        (.read (.at (.at (.name "ref_idx_l") (.num 1)) (.name "mbPartIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_ref_idx_l" [.num 1, .name "mbPartIdx"]) (.call "te" [.call "range_of_ref_idx_l" [.num 1, .name "mbPartIdx"]])))) .skip),
    .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .lt (.name "mbPartIdx") (.num 4)) (.step (.after (.name "mbPartIdx") true))
      (.branch (.between .and (.between .ne (.at (.name "sub_mb_type") (.name "mbPartIdx")) (.name "B_Direct_8x8")) (.between .ne (.call "SubMbPredMode" [.at (.name "sub_mb_type") (.name "mbPartIdx")]) (.name "Pred_L1")))
        (.forLoop (.assign (.name "subMbPartIdx") .is (.num 0)) (.between .lt (.name "subMbPartIdx") (.call "NumSubMbPart" [.at (.name "sub_mb_type") (.name "mbPartIdx")])) (.step (.after (.name "subMbPartIdx") true))
          (.forLoop (.assign (.name "compIdx") .is (.num 0)) (.between .lt (.name "compIdx") (.num 2)) (.step (.after (.name "compIdx") true))
            (.read (.at (.at (.at (.at (.name "mvd_l") (.num 0)) (.name "mbPartIdx")) (.name "subMbPartIdx")) (.name "compIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_mvd_l" [.num 0, .name "mbPartIdx", .name "subMbPartIdx", .name "compIdx"]) (.call "se" [])))))) .skip),
    .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .lt (.name "mbPartIdx") (.num 4)) (.step (.after (.name "mbPartIdx") true))
      (.branch (.between .and (.between .ne (.at (.name "sub_mb_type") (.name "mbPartIdx")) (.name "B_Direct_8x8")) (.between .ne (.call "SubMbPredMode" [.at (.name "sub_mb_type") (.name "mbPartIdx")]) (.name "Pred_L0")))
        (.forLoop (.assign (.name "subMbPartIdx") .is (.num 0)) (.between .lt (.name "subMbPartIdx") (.call "NumSubMbPart" [.at (.name "sub_mb_type") (.name "mbPartIdx")])) (.step (.after (.name "subMbPartIdx") true))
          (.forLoop (.assign (.name "compIdx") .is (.num 0)) (.between .lt (.name "compIdx") (.num 2)) (.step (.after (.name "compIdx") true))
            (.read (.at (.at (.at (.at (.name "mvd_l") (.num 1)) (.name "mbPartIdx")) (.name "subMbPartIdx")) (.name "compIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_mvd_l" [.num 1, .name "mbPartIdx", .name "subMbPartIdx", .name "compIdx"]) (.call "se" [])))))) .skip)]

/-- H264 7.3.5.3. -/
def residual : Function where
  name := "residual"
  «section» := "7.3.5.3"
  parameters := ["startIdx", "endIdx"]
  body := [
    .branch (.before .not (.name "entropy_coding_mode_flag"))
      (.assign (.name "residual_block") .is (.name "residual_block_cavlc"))
      (.assign (.name "residual_block") .is (.name "residual_block_cabac")),
    .step (.call "residual_luma" [.name "i16x16DClevel", .name "i16x16AClevel", .name "level4x4", .name "level8x8", .name "startIdx", .name "endIdx"]),
    .assign (.at (.name "Intra16x16DCLevel_C") (.num 0)) .is (.name "i16x16DClevel"),
    .assign (.at (.name "Intra16x16ACLevel_C") (.num 0)) .is (.name "i16x16AClevel"),
    .assign (.at (.name "Level4x4_C") (.num 0)) .is (.name "level4x4"),
    .assign (.at (.name "Level8x8_C") (.num 0)) .is (.name "level8x8"),
    .branch (.between .or (.between .eq (.name "ChromaArrayType") (.num 1)) (.between .eq (.name "ChromaArrayType") (.num 2)))
      (.block [
        .assign (.name "NumC8x8") .is (.between .over (.num 4) (.paren (.between .times (.name "SubWidthC") (.name "SubHeightC")))),
        .forLoop (.assign (.name "iCbCr") .is (.num 0)) (.between .lt (.name "iCbCr") (.num 2)) (.step (.after (.name "iCbCr") true))
          (.branch (.between .and (.paren (.between .bitAnd (.name "CodedBlockPatternChroma") (.num 3))) (.between .eq (.name "startIdx") (.num 0)))
            (.step (.call "residual_block" [.at (.name "ChromaDCLevel") (.name "iCbCr"), .num 0, .between .minus (.between .times (.num 4) (.name "NumC8x8")) (.num 1), .between .times (.num 4) (.name "NumC8x8")]))
            (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.between .times (.num 4) (.name "NumC8x8"))) (.step (.after (.name "i") true))
              (.assign (.at (.at (.name "ChromaDCLevel") (.name "iCbCr")) (.name "i")) .is (.num 0)))),
        .forLoop (.assign (.name "iCbCr") .is (.num 0)) (.between .lt (.name "iCbCr") (.num 2)) (.step (.after (.name "iCbCr") true))
          (.forLoop (.assign (.name "i8x8") .is (.num 0)) (.between .lt (.name "i8x8") (.name "NumC8x8")) (.step (.after (.name "i8x8") true))
            (.forLoop (.assign (.name "i4x4") .is (.num 0)) (.between .lt (.name "i4x4") (.num 4)) (.step (.after (.name "i4x4") true))
              (.branch (.between .bitAnd (.name "CodedBlockPatternChroma") (.num 2))
                (.step (.call "residual_block" [.at (.at (.name "ChromaACLevel") (.name "iCbCr")) (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4")), .call "Max" [.num 0, .between .minus (.name "startIdx") (.num 1)], .between .minus (.name "endIdx") (.num 1), .num 15]))
                (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 15)) (.step (.after (.name "i") true))
                  (.assign (.at (.at (.at (.name "ChromaACLevel") (.name "iCbCr")) (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4"))) (.name "i")) .is (.num 0))))))])
      (.branch (.between .eq (.name "ChromaArrayType") (.num 3))
        (.block [
          .step (.call "residual_luma" [.name "i16x16DClevel", .name "i16x16AClevel", .name "level4x4", .name "level8x8", .name "startIdx", .name "endIdx"]),
          .assign (.at (.name "Intra16x16DCLevel_C") (.num 1)) .is (.name "i16x16DClevel"),
          .assign (.at (.name "Intra16x16ACLevel_C") (.num 1)) .is (.name "i16x16AClevel"),
          .assign (.at (.name "Level4x4_C") (.num 1)) .is (.name "level4x4"),
          .assign (.at (.name "Level8x8_C") (.num 1)) .is (.name "level8x8"),
          .step (.call "residual_luma" [.name "i16x16DClevel", .name "i16x16AClevel", .name "level4x4", .name "level8x8", .name "startIdx", .name "endIdx"]),
          .assign (.at (.name "Intra16x16DCLevel_C") (.num 2)) .is (.name "i16x16DClevel"),
          .assign (.at (.name "Intra16x16ACLevel_C") (.num 2)) .is (.name "i16x16AClevel"),
          .assign (.at (.name "Level4x4_C") (.num 2)) .is (.name "level4x4"),
          .assign (.at (.name "Level8x8_C") (.num 2)) .is (.name "level8x8")]) .skip)]

/-- H264 7.3.5.3.1. -/
def residual_luma : Function where
  name := "residual_luma"
  «section» := "7.3.5.3.1"
  parameters := ["i16x16DClevel", "i16x16AClevel", "level4x4", "level8x8", "startIdx", "endIdx"]
  body := [
    .branch (.between .and (.between .eq (.name "startIdx") (.num 0)) (.between .eq (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_16x16")))
      (.step (.call "residual_block" [.name "i16x16DClevel", .num 0, .num 15, .num 16])) .skip,
    .forLoop (.assign (.name "i8x8") .is (.num 0)) (.between .lt (.name "i8x8") (.num 4)) (.step (.after (.name "i8x8") true))
      (.branch (.between .or (.before .not (.name "transform_size_8x8_flag")) (.before .not (.name "entropy_coding_mode_flag")))
        (.forLoop (.assign (.name "i4x4") .is (.num 0)) (.between .lt (.name "i4x4") (.num 4)) (.step (.after (.name "i4x4") true))
          (.block [
            .branch (.between .bitAnd (.name "CodedBlockPatternLuma") (.paren (.between .left (.num 1) (.name "i8x8"))))
              (.branch (.between .eq (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_16x16"))
                (.step (.call "residual_block" [.at (.name "i16x16AClevel") (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4")), .call "Max" [.num 0, .between .minus (.name "startIdx") (.num 1)], .between .minus (.name "endIdx") (.num 1), .num 15]))
                (.step (.call "residual_block" [.at (.name "level4x4") (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4")), .name "startIdx", .name "endIdx", .num 16])))
              (.branch (.between .eq (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_16x16"))
                (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 15)) (.step (.after (.name "i") true))
                  (.assign (.at (.at (.name "i16x16AClevel") (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4"))) (.name "i")) .is (.num 0)))
                (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 16)) (.step (.after (.name "i") true))
                  (.assign (.at (.at (.name "level4x4") (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4"))) (.name "i")) .is (.num 0)))),
            .branch (.between .and (.before .not (.name "entropy_coding_mode_flag")) (.name "transform_size_8x8_flag"))
              (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 16)) (.step (.after (.name "i") true))
                (.assign (.at (.at (.name "level8x8") (.name "i8x8")) (.between .plus (.between .times (.num 4) (.name "i")) (.name "i4x4"))) .is (.at (.at (.name "level4x4") (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4"))) (.name "i")))) .skip]))
        (.branch (.between .bitAnd (.name "CodedBlockPatternLuma") (.paren (.between .left (.num 1) (.name "i8x8"))))
          (.step (.call "residual_block" [.at (.name "level8x8") (.name "i8x8"), .between .times (.num 4) (.name "startIdx"), .between .plus (.between .times (.num 4) (.name "endIdx")) (.num 3), .num 64]))
          (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 64)) (.step (.after (.name "i") true))
            (.assign (.at (.at (.name "level8x8") (.name "i8x8")) (.name "i")) .is (.num 0)))))]

/-- H264 7.3.5.3.2. -/
def residual_block_cavlc : Function where
  name := "residual_block_cavlc"
  «section» := "7.3.5.3.2"
  parameters := ["coeffLevel", "startIdx", "endIdx", "maxNumCoeff"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "maxNumCoeff")) (.step (.after (.name "i") true))
      (.assign (.at (.name "coeffLevel") (.name "i")) .is (.num 0)),
    .read (.name "coeff_token") (some (.call "ce_coeff_token" [])),
    .branch (.between .gt (.call "TotalCoeff" [.name "coeff_token"]) (.num 0))
      (.block [
        .branch (.between .and (.between .gt (.call "TotalCoeff" [.name "coeff_token"]) (.num 10)) (.between .lt (.call "TrailingOnes" [.name "coeff_token"]) (.num 3)))
          (.assign (.name "suffixLength") .is (.num 1))
          (.assign (.name "suffixLength") .is (.num 0)),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.call "TotalCoeff" [.name "coeff_token"])) (.step (.after (.name "i") true))
          (.branch (.between .lt (.name "i") (.call "TrailingOnes" [.name "coeff_token"]))
            (.block [
              .read (.name "trailing_ones_sign_flag") (some (.call "read_bits" [.num 1])),
              .assign (.at (.name "levelVal") (.name "i")) .is (.between .minus (.num 1) (.between .times (.num 2) (.name "trailing_ones_sign_flag")))])
            (.block [
              .read (.name "level_prefix") (some (.call "ce_level_prefix" [])),
              .assign (.name "levelCode") .is (.paren (.between .left (.call "Min" [.num 15, .name "level_prefix"]) (.name "suffixLength"))),
              .branch (.between .or (.between .gt (.name "suffixLength") (.num 0)) (.between .ge (.name "level_prefix") (.num 14)))
                (.block [
                  .read (.name "level_suffix") (some (.call "read_bits" [.call "bits_of_level_suffix" []])),
                  .assign (.name "levelCode") .plus (.name "level_suffix")]) .skip,
              .branch (.between .and (.between .ge (.name "level_prefix") (.num 15)) (.between .eq (.name "suffixLength") (.num 0)))
                (.assign (.name "levelCode") .plus (.num 15)) .skip,
              .branch (.between .ge (.name "level_prefix") (.num 16))
                (.assign (.name "levelCode") .plus (.between .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "level_prefix") (.num 3))))) (.num 4096))) .skip,
              .branch (.between .and (.between .eq (.name "i") (.call "TrailingOnes" [.name "coeff_token"])) (.between .lt (.call "TrailingOnes" [.name "coeff_token"]) (.num 3)))
                (.assign (.name "levelCode") .plus (.num 2)) .skip,
              .branch (.between .eq (.between .mod (.name "levelCode") (.num 2)) (.num 0))
                (.assign (.at (.name "levelVal") (.name "i")) .is (.between .right (.paren (.between .plus (.name "levelCode") (.num 2))) (.num 1)))
                (.assign (.at (.name "levelVal") (.name "i")) .is (.between .right (.paren (.between .minus (.before .minus (.name "levelCode")) (.num 1))) (.num 1))),
              .branch (.between .eq (.name "suffixLength") (.num 0))
                (.assign (.name "suffixLength") .is (.num 1)) .skip,
              .branch (.between .and (.between .gt (.call "Abs" [.at (.name "levelVal") (.name "i")]) (.paren (.between .left (.num 3) (.paren (.between .minus (.name "suffixLength") (.num 1)))))) (.between .lt (.name "suffixLength") (.num 6)))
                (.step (.after (.name "suffixLength") true)) .skip])),
        .branch (.between .lt (.call "TotalCoeff" [.name "coeff_token"]) (.between .plus (.between .minus (.name "endIdx") (.name "startIdx")) (.num 1)))
          (.block [
            .read (.name "total_zeros") (some (.call "ce_total_zeros" [])),
            .assign (.name "zerosLeft") .is (.name "total_zeros")])
          (.assign (.name "zerosLeft") .is (.num 0)),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.between .minus (.call "TotalCoeff" [.name "coeff_token"]) (.num 1))) (.step (.after (.name "i") true))
          (.block [
            .branch (.between .gt (.name "zerosLeft") (.num 0))
              (.block [
                .read (.name "run_before") (some (.call "ce_run_before" [])),
                .assign (.at (.name "runVal") (.name "i")) .is (.name "run_before")])
              (.assign (.at (.name "runVal") (.name "i")) .is (.num 0)),
            .assign (.name "zerosLeft") .is (.between .minus (.name "zerosLeft") (.at (.name "runVal") (.name "i")))]),
        .assign (.at (.name "runVal") (.between .minus (.call "TotalCoeff" [.name "coeff_token"]) (.num 1))) .is (.name "zerosLeft"),
        .assign (.name "coeffNum") .is (.before .minus (.num 1)),
        .forLoop (.assign (.name "i") .is (.between .minus (.call "TotalCoeff" [.name "coeff_token"]) (.num 1))) (.between .ge (.name "i") (.num 0)) (.step (.after (.name "i") false))
          (.block [
            .assign (.name "coeffNum") .plus (.between .plus (.at (.name "runVal") (.name "i")) (.num 1)),
            .assign (.at (.name "coeffLevel") (.between .plus (.name "startIdx") (.name "coeffNum"))) .is (.at (.name "levelVal") (.name "i"))])]) .skip]

/-- H264 7.3.5.3.3. -/
def residual_block_cabac : Function where
  name := "residual_block_cabac"
  «section» := "7.3.5.3.3"
  parameters := ["coeffLevel", "startIdx", "endIdx", "maxNumCoeff"]
  body := [
    .branch (.between .or (.between .ne (.name "maxNumCoeff") (.num 64)) (.between .eq (.name "ChromaArrayType") (.num 3)))
      (.read (.name "coded_block_flag") (some (.call "ae_coded_block_flag" []))) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "maxNumCoeff")) (.step (.after (.name "i") true))
      (.assign (.at (.name "coeffLevel") (.name "i")) .is (.num 0)),
    .branch (.name "coded_block_flag")
      (.block [
        .assign (.name "numCoeff") .is (.between .plus (.name "endIdx") (.num 1)),
        .assign (.name "i") .is (.name "startIdx"),
        .whileLoop (.between .lt (.name "i") (.between .minus (.name "numCoeff") (.num 1)))
          (.block [
            .read (.at (.name "significant_coeff_flag") (.name "i")) (some (.call "ae_significant_coeff_flag" [.name "i"])),
            .branch (.at (.name "significant_coeff_flag") (.name "i"))
              (.block [
                .read (.at (.name "last_significant_coeff_flag") (.name "i")) (some (.call "ae_last_significant_coeff_flag" [.name "i"])),
                .branch (.at (.name "last_significant_coeff_flag") (.name "i"))
                  (.assign (.name "numCoeff") .is (.between .plus (.name "i") (.num 1))) .skip]) .skip,
            .step (.after (.name "i") true)]),
        .read (.at (.name "coeff_abs_level_minus1") (.between .minus (.name "numCoeff") (.num 1))) (some (.call "ae_coeff_abs_level_minus1" [.between .minus (.name "numCoeff") (.num 1)])),
        .read (.at (.name "coeff_sign_flag") (.between .minus (.name "numCoeff") (.num 1))) (some (.call "ae_coeff_sign_flag" [.between .minus (.name "numCoeff") (.num 1)])),
        .assign (.at (.name "coeffLevel") (.between .minus (.name "numCoeff") (.num 1))) .is (.between .times (.paren (.between .plus (.at (.name "coeff_abs_level_minus1") (.between .minus (.name "numCoeff") (.num 1))) (.num 1))) (.paren (.between .minus (.num 1) (.between .times (.num 2) (.at (.name "coeff_sign_flag") (.between .minus (.name "numCoeff") (.num 1))))))),
        .forLoop (.assign (.name "i") .is (.between .minus (.name "numCoeff") (.num 2))) (.between .ge (.name "i") (.name "startIdx")) (.step (.after (.name "i") false))
          (.branch (.at (.name "significant_coeff_flag") (.name "i"))
            (.block [
              .read (.at (.name "coeff_abs_level_minus1") (.name "i")) (some (.call "ae_coeff_abs_level_minus1" [.name "i"])),
              .read (.at (.name "coeff_sign_flag") (.name "i")) (some (.call "ae_coeff_sign_flag" [.name "i"])),
              .assign (.at (.name "coeffLevel") (.name "i")) .is (.between .times (.paren (.between .plus (.at (.name "coeff_abs_level_minus1") (.name "i")) (.num 1))) (.paren (.between .minus (.num 1) (.between .times (.num 2) (.at (.name "coeff_sign_flag") (.name "i"))))))]) .skip)]) .skip]

end Codecs.H264
