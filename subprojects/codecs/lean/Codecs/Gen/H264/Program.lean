-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Gen.H264.Index
import Codecs.Notation.Program

/-! # H264, as a program -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 7.3.1, with what its words say. -/
def Meant.nal_unit : Function where
  name := "nal_unit"
  «section» := "7.3.1"
  parameters := ["NumBytesInNALunit"]
  body := [
    .forget (.name "emulation_prevention_three_byte"),
    .forget (.name "rbsp_byte"),
    .read (.name "forbidden_zero_bit") (some (.call "read_bits" [.num 1])),
    .read (.name "nal_ref_idc") (some (.call "read_bits" [.num 2])),
    .read (.name "nal_unit_type") (some (.call "read_bits" [.num 5])),
    .assign (.name "IdrPicFlag") .is (.paren (.choice (.paren (.between .eq (.name "nal_unit_type") (.num 5))) (.num 1) (.num 0))),
    .assign (.name "NumBytesInRBSP") .is (.num 0),
    .assign (.name "nalUnitHeaderBytes") .is (.num 1),
    .assign (.name "svc_extension_flag") .is (.num 0),
    .assign (.name "avc_3d_extension_flag") .is (.num 0),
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
    .assign (.name "DepthFlag") .is (.choice (.paren (.between .ne (.name "nal_unit_type") (.num 21))) (.num 0) (.paren (.choice (.name "avc_3d_extension_flag") (.name "depth_flag") (.num 1)))),
    .forLoop (.assign (.name "i") .is (.name "nalUnitHeaderBytes")) (.between .lt (.name "i") (.name "NumBytesInNALunit")) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .and (.between .lt (.between .plus (.name "i") (.num 2)) (.name "NumBytesInNALunit")) (.between .eq (.call "next_bits" [.num 24]) (.num 3)))
          (.block [
            .read (.at (.name "rbsp_byte") (.after (.name "NumBytesInRBSP") true)) (some (.call "read_bits" [.num 8])),
            .read (.at (.name "rbsp_byte") (.after (.name "NumBytesInRBSP") true)) (some (.call "read_bits" [.num 8])),
            .assign (.name "i") .plus (.num 2),
            .read (.name "emulation_prevention_three_byte") (some (.call "read_bits" [.num 8]))])
          (.read (.at (.name "rbsp_byte") (.after (.name "NumBytesInRBSP") true)) (some (.call "read_bits" [.num 8])))])]

/-- H264 7.3.2.1, with what its words say. -/
def Meant.seq_parameter_set_rbsp : Function where
  name := "seq_parameter_set_rbsp"
  «section» := "7.3.2.1"
  parameters := []
  body := [
    .forget (.name "aspect_ratio_info_present_flag"),
    .forget (.name "bit_rate_scale"),
    .forget (.name "bit_rate_value_minus1"),
    .forget (.name "bitstream_restriction_flag"),
    .forget (.name "cbr_flag"),
    .forget (.name "chroma_loc_info_present_flag"),
    .forget (.name "colour_description_present_flag"),
    .forget (.name "cpb_size_scale"),
    .forget (.name "cpb_size_value_minus1"),
    .forget (.name "delta_pic_order_always_zero_flag"),
    .forget (.name "delta_scale"),
    .forget (.name "frame_crop_bottom_offset"),
    .forget (.name "frame_crop_left_offset"),
    .forget (.name "frame_crop_right_offset"),
    .forget (.name "frame_crop_top_offset"),
    .forget (.name "log2_max_pic_order_cnt_lsb_minus4"),
    .forget (.name "nal_hrd_parameters_present_flag"),
    .forget (.name "num_ref_frames_in_pic_order_cnt_cycle"),
    .forget (.name "num_units_in_tick"),
    .forget (.name "offset_for_non_ref_pic"),
    .forget (.name "offset_for_ref_frame"),
    .forget (.name "offset_for_top_to_bottom_field"),
    .forget (.name "overscan_appropriate_flag"),
    .forget (.name "overscan_info_present_flag"),
    .forget (.name "rbsp_alignment_zero_bit"),
    .forget (.name "sar_height"),
    .forget (.name "sar_width"),
    .forget (.name "seq_scaling_list_present_flag"),
    .forget (.name "time_scale"),
    .forget (.name "timing_info_present_flag"),
    .forget (.name "vcl_hrd_parameters_present_flag"),
    .forget (.name "video_signal_type_present_flag"),
    .step (.call "seq_parameter_set_data" []),
    .step (.call "rbsp_trailing_bits" [])]

/-- H264 7.3.2.1.1, with what its words say. -/
def Meant.seq_parameter_set_data : Function where
  name := "seq_parameter_set_data"
  «section» := "7.3.2.1.1"
  parameters := []
  body := [
    .forget (.name "aspect_ratio_info_present_flag"),
    .forget (.name "bit_rate_scale"),
    .forget (.name "bit_rate_value_minus1"),
    .forget (.name "bitstream_restriction_flag"),
    .forget (.name "cbr_flag"),
    .forget (.name "chroma_loc_info_present_flag"),
    .forget (.name "colour_description_present_flag"),
    .forget (.name "cpb_size_scale"),
    .forget (.name "cpb_size_value_minus1"),
    .forget (.name "delta_pic_order_always_zero_flag"),
    .forget (.name "delta_scale"),
    .forget (.name "frame_crop_bottom_offset"),
    .forget (.name "frame_crop_left_offset"),
    .forget (.name "frame_crop_right_offset"),
    .forget (.name "frame_crop_top_offset"),
    .forget (.name "log2_max_pic_order_cnt_lsb_minus4"),
    .forget (.name "nal_hrd_parameters_present_flag"),
    .forget (.name "num_ref_frames_in_pic_order_cnt_cycle"),
    .forget (.name "num_units_in_tick"),
    .forget (.name "offset_for_non_ref_pic"),
    .forget (.name "offset_for_ref_frame"),
    .forget (.name "offset_for_top_to_bottom_field"),
    .forget (.name "overscan_appropriate_flag"),
    .forget (.name "overscan_info_present_flag"),
    .forget (.name "sar_height"),
    .forget (.name "sar_width"),
    .forget (.name "seq_scaling_list_present_flag"),
    .forget (.name "time_scale"),
    .forget (.name "timing_info_present_flag"),
    .forget (.name "vcl_hrd_parameters_present_flag"),
    .forget (.name "video_signal_type_present_flag"),
    .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.num 63)) (.step (.after (.name "k") true))
      (.block [
        .assign (.at (.name "Flat_8x8_16") (.name "k")) .is (.num 16)]),
    .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.num 15)) (.step (.after (.name "k") true))
      (.block [
        .assign (.at (.name "Flat_4x4_16") (.name "k")) .is (.num 16)]),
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
    .assign (.name "chroma_format_idc") .is (.num 1),
    .assign (.name "separate_colour_plane_flag") .is (.num 0),
    .assign (.name "bit_depth_luma_minus8") .is (.num 0),
    .assign (.name "bit_depth_chroma_minus8") .is (.num 0),
    .assign (.name "qpprime_y_zero_transform_bypass_flag") .is (.num 0),
    .assign (.name "seq_scaling_matrix_present_flag") .is (.num 0),
    .block [
      .branch (.before .not (.name "seq_scaling_matrix_present_flag"))
        (.block [
          .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 6)) (.step (.after (.name "i") true))
            (.assign (.at (.name "ScalingList4x4") (.name "i")) .is (.name "Flat_4x4_16")),
          .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 6)) (.step (.after (.name "i") true))
            (.assign (.at (.name "ScalingList8x8") (.name "i")) .is (.name "Flat_8x8_16"))]) .skip],
    .branch (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "profile_idc") (.num 100)) (.between .eq (.name "profile_idc") (.num 110))) (.between .eq (.name "profile_idc") (.num 122))) (.between .eq (.name "profile_idc") (.num 244))) (.between .eq (.name "profile_idc") (.num 44))) (.between .eq (.name "profile_idc") (.num 83))) (.between .eq (.name "profile_idc") (.num 86))) (.between .eq (.name "profile_idc") (.num 118))) (.between .eq (.name "profile_idc") (.num 128))) (.between .eq (.name "profile_idc") (.num 138))) (.between .eq (.name "profile_idc") (.num 139))) (.between .eq (.name "profile_idc") (.num 134))) (.between .eq (.name "profile_idc") (.num 135)))
      (.block [
        .read (.name "chroma_format_idc") (some (.call "ue" [])),
        .branch (.between .eq (.name "chroma_format_idc") (.num 3))
          (.read (.name "separate_colour_plane_flag") (some (.call "read_bits" [.num 1]))) .skip,
        .read (.name "bit_depth_luma_minus8") (some (.call "ue" [])),
        .read (.name "bit_depth_chroma_minus8") (some (.call "ue" [])),
        .read (.name "qpprime_y_zero_transform_bypass_flag") (some (.call "read_bits" [.num 1])),
        .read (.name "seq_scaling_matrix_present_flag") (some (.call "read_bits" [.num 1])),
        .block [
          .branch (.before .not (.name "seq_scaling_matrix_present_flag"))
            (.block [
              .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 6)) (.step (.after (.name "i") true))
                (.assign (.at (.name "ScalingList4x4") (.name "i")) .is (.name "Flat_4x4_16")),
              .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 6)) (.step (.after (.name "i") true))
                (.assign (.at (.name "ScalingList8x8") (.name "i")) .is (.name "Flat_8x8_16"))]) .skip],
        .branch (.name "seq_scaling_matrix_present_flag")
          (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.paren (.choice (.paren (.between .ne (.name "chroma_format_idc") (.num 3))) (.num 8) (.num 12)))) (.step (.after (.name "i") true))
            (.block [
              .read (.at (.name "seq_scaling_list_present_flag") (.name "i")) (some (.call "read_bits" [.num 1])),
              .block [
                .branch (.before .not (.at (.name "seq_scaling_list_present_flag") (.name "i")))
                  (.block [
                    .branch (.call "is_first_list" [.name "i"])
                      (.step (.call "use_default_list" [.name "i"]))
                      (.step (.call "use_list_before" [.name "i"]))]) .skip],
              .branch (.at (.name "seq_scaling_list_present_flag") (.name "i"))
                (.branch (.between .lt (.name "i") (.num 6))
                  (.block [
                    .assign (.at (.name "UseDefaultScalingMatrix4x4Flag") (.name "i")) .is (.call "scaling_list" [.at (.name "ScalingList4x4") (.name "i"), .num 16, .at (.name "UseDefaultScalingMatrix4x4Flag") (.name "i")]),
                    .block [
                      .branch (.at (.name "UseDefaultScalingMatrix4x4Flag") (.name "i"))
                        (.step (.call "use_default_list" [.name "i"])) .skip]])
                  (.block [
                    .assign (.at (.name "UseDefaultScalingMatrix8x8Flag") (.between .minus (.name "i") (.num 6))) .is (.call "scaling_list" [.at (.name "ScalingList8x8") (.between .minus (.name "i") (.num 6)), .num 64, .at (.name "UseDefaultScalingMatrix8x8Flag") (.between .minus (.name "i") (.num 6))]),
                    .block [
                      .branch (.at (.name "UseDefaultScalingMatrix8x8Flag") (.between .minus (.name "i") (.num 6)))
                        (.step (.call "use_default_list" [.name "i"])) .skip]])) .skip])) .skip]) .skip,
    .assign (.name "QpBdOffset_C") .is (.between .times (.num 6) (.name "bit_depth_chroma_minus8")),
    .assign (.name "BitDepth_C") .is (.between .plus (.num 8) (.name "bit_depth_chroma_minus8")),
    .assign (.name "QpBdOffset_Y") .is (.between .times (.num 6) (.name "bit_depth_luma_minus8")),
    .assign (.name "BitDepth_Y") .is (.between .plus (.num 8) (.name "bit_depth_luma_minus8")),
    .branch (.between .eq (.name "separate_colour_plane_flag") (.num 0))
      (.block [
        .assign (.name "ChromaArrayType") .is (.name "chroma_format_idc")])
      (.block [
        .assign (.name "ChromaArrayType") .is (.num 0)]),
    .branch (.between .and (.between .eq (.name "chroma_format_idc") (.num 0)) (.between .eq (.name "separate_colour_plane_flag") (.num 0)))
      (.block [
        .forget (.name "SubWidthC"),
        .forget (.name "SubHeightC")])
      (.branch (.between .and (.between .eq (.name "chroma_format_idc") (.num 1)) (.between .eq (.name "separate_colour_plane_flag") (.num 0)))
        (.block [
          .assign (.name "SubWidthC") .is (.num 2),
          .assign (.name "SubHeightC") .is (.num 2)])
        (.branch (.between .and (.between .eq (.name "chroma_format_idc") (.num 2)) (.between .eq (.name "separate_colour_plane_flag") (.num 0)))
          (.block [
            .assign (.name "SubWidthC") .is (.num 2),
            .assign (.name "SubHeightC") .is (.num 1)])
          (.branch (.between .and (.between .eq (.name "chroma_format_idc") (.num 3)) (.between .eq (.name "separate_colour_plane_flag") (.num 0)))
            (.block [
              .assign (.name "SubWidthC") .is (.num 1),
              .assign (.name "SubHeightC") .is (.num 1)])
            (.branch (.between .and (.between .eq (.name "chroma_format_idc") (.num 3)) (.between .eq (.name "separate_colour_plane_flag") (.num 1)))
              (.block [
                .forget (.name "SubWidthC"),
                .forget (.name "SubHeightC")]) .skip)))),
    .branch (.between .or (.paren (.between .eq (.name "chroma_format_idc") (.num 0))) (.paren (.between .eq (.name "separate_colour_plane_flag") (.num 1))))
      (.block [
        .assign (.name "MbWidthC") .is (.num 0),
        .assign (.name "MbHeightC") .is (.num 0)])
      (.block [
        .assign (.name "MbWidthC") .is (.between .over (.num 16) (.name "SubWidthC")),
        .assign (.name "MbHeightC") .is (.between .over (.num 16) (.name "SubHeightC"))]),
    .assign (.name "RawMbBits") .is (.between .plus (.between .times (.num 256) (.name "BitDepth_Y")) (.between .times (.between .times (.between .times (.num 2) (.name "MbWidthC")) (.name "MbHeightC")) (.name "BitDepth_C"))),
    .read (.name "log2_max_frame_num_minus4") (some (.call "ue" [])),
    .assign (.name "MaxFrameNum") .is (.paren (.between .left (.num 1) (.paren (.paren (.between .plus (.name "log2_max_frame_num_minus4") (.num 4)))))),
    .read (.name "pic_order_cnt_type") (some (.call "ue" [])),
    .branch (.between .eq (.name "pic_order_cnt_type") (.num 0))
      (.block [
        .read (.name "log2_max_pic_order_cnt_lsb_minus4") (some (.call "ue" [])),
        .assign (.name "MaxPicOrderCntLsb") .is (.paren (.between .left (.num 1) (.paren (.paren (.between .plus (.name "log2_max_pic_order_cnt_lsb_minus4") (.num 4))))))])
      (.branch (.between .eq (.name "pic_order_cnt_type") (.num 1))
        (.block [
          .read (.name "delta_pic_order_always_zero_flag") (some (.call "read_bits" [.num 1])),
          .read (.name "offset_for_non_ref_pic") (some (.call "se" [])),
          .read (.name "offset_for_top_to_bottom_field") (some (.call "se" [])),
          .read (.name "num_ref_frames_in_pic_order_cnt_cycle") (some (.call "ue" [])),
          .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "num_ref_frames_in_pic_order_cnt_cycle")) (.step (.after (.name "i") true))
            (.read (.at (.name "offset_for_ref_frame") (.name "i")) (some (.call "se" [])))]) .skip),
    .branch (.between .eq (.name "pic_order_cnt_type") (.num 1))
      (.block [
        .assign (.name "ExpectedDeltaPerPicOrderCntCycle") .is (.num 0),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "num_ref_frames_in_pic_order_cnt_cycle")) (.step (.after (.name "i") true))
          (.assign (.name "ExpectedDeltaPerPicOrderCntCycle") .plus (.at (.name "offset_for_ref_frame") (.name "i")))]) .skip,
    .read (.name "max_num_ref_frames") (some (.call "ue" [])),
    .read (.name "gaps_in_frame_num_value_allowed_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "pic_width_in_mbs_minus1") (some (.call "ue" [])),
    .assign (.name "PicWidthInMbs") .is (.between .plus (.name "pic_width_in_mbs_minus1") (.num 1)),
    .assign (.name "PicWidthInSamples_C") .is (.between .times (.name "PicWidthInMbs") (.name "MbWidthC")),
    .assign (.name "PicWidthInSamples_L") .is (.between .times (.name "PicWidthInMbs") (.num 16)),
    .read (.name "pic_height_in_map_units_minus1") (some (.call "ue" [])),
    .assign (.name "PicHeightInMapUnits") .is (.between .plus (.name "pic_height_in_map_units_minus1") (.num 1)),
    .assign (.name "PicSizeInMapUnits") .is (.between .times (.name "PicWidthInMbs") (.name "PicHeightInMapUnits")),
    .read (.name "frame_mbs_only_flag") (some (.call "read_bits" [.num 1])),
    .branch (.between .eq (.name "ChromaArrayType") (.num 0))
      (.block [
        .assign (.name "CropUnitX") .is (.num 1),
        .assign (.name "CropUnitY") .is (.between .minus (.num 2) (.name "frame_mbs_only_flag"))])
      (.block [
        .assign (.name "CropUnitX") .is (.name "SubWidthC"),
        .assign (.name "CropUnitY") .is (.between .times (.name "SubHeightC") (.paren (.between .minus (.num 2) (.name "frame_mbs_only_flag"))))]),
    .assign (.name "FrameHeightInMbs") .is (.between .times (.paren (.between .minus (.num 2) (.name "frame_mbs_only_flag"))) (.name "PicHeightInMapUnits")),
    .assign (.name "mb_adaptive_frame_field_flag") .is (.num 0),
    .branch (.before .not (.name "frame_mbs_only_flag"))
      (.read (.name "mb_adaptive_frame_field_flag") (some (.call "read_bits" [.num 1]))) .skip,
    .read (.name "direct_8x8_inference_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "frame_cropping_flag") (some (.call "read_bits" [.num 1])),
    .branch (.between .eq (.name "frame_cropping_flag") (.num 0))
      (.block [
        .assign (.name "frame_crop_left_offset") .is (.num 0)]) .skip,
    .branch (.between .eq (.name "frame_cropping_flag") (.num 0))
      (.block [
        .assign (.name "frame_crop_right_offset") .is (.num 0)]) .skip,
    .branch (.between .eq (.name "frame_cropping_flag") (.num 0))
      (.block [
        .assign (.name "frame_crop_top_offset") .is (.num 0)]) .skip,
    .branch (.between .eq (.name "frame_cropping_flag") (.num 0))
      (.block [
        .assign (.name "frame_crop_bottom_offset") .is (.num 0)]) .skip,
    .branch (.name "frame_cropping_flag")
      (.block [
        .read (.name "frame_crop_left_offset") (some (.call "ue" [])),
        .read (.name "frame_crop_right_offset") (some (.call "ue" [])),
        .read (.name "frame_crop_top_offset") (some (.call "ue" [])),
        .read (.name "frame_crop_bottom_offset") (some (.call "ue" []))]) .skip,
    .assign (.name "CroppedHeight") .is (.between .minus (.between .times (.num 16) (.name "FrameHeightInMbs")) (.between .times (.name "CropUnitY") (.paren (.between .plus (.name "frame_crop_top_offset") (.name "frame_crop_bottom_offset"))))),
    .assign (.name "CroppedWidth") .is (.between .minus (.name "PicWidthInSamples_L") (.between .times (.name "CropUnitX") (.paren (.between .plus (.name "frame_crop_left_offset") (.name "frame_crop_right_offset"))))),
    .read (.name "vui_parameters_present_flag") (some (.call "read_bits" [.num 1])),
    .block [
      .assign (.name "NalHrdBpPresentFlag") .is (.num 0),
      .assign (.name "VclHrdBpPresentFlag") .is (.num 0),
      .assign (.name "CpbDpbDelaysPresentFlag") .is (.num 0)],
    .block [
      .step (.call "infer_buffers" []),
      .assign (.name "SampleWidth") .is (.num 0),
      .assign (.name "SampleHeight") .is (.num 0)],
    .assign (.name "aspect_ratio_idc") .is (.num 0),
    .assign (.name "video_format") .is (.num 5),
    .assign (.name "video_full_range_flag") .is (.num 0),
    .assign (.name "colour_primaries") .is (.num 2),
    .assign (.name "transfer_characteristics") .is (.num 2),
    .assign (.name "matrix_coefficients") .is (.num 2),
    .assign (.name "chroma_sample_loc_type_top_field") .is (.num 0),
    .assign (.name "chroma_sample_loc_type_bottom_field") .is (.num 0),
    .assign (.name "fixed_frame_rate_flag") .is (.num 0),
    .assign (.name "low_delay_hrd_flag") .is (.between .minus (.num 1) (.name "fixed_frame_rate_flag")),
    .assign (.name "pic_struct_present_flag") .is (.num 0),
    .assign (.name "motion_vectors_over_pic_boundaries_flag") .is (.num 1),
    .assign (.name "max_bytes_per_pic_denom") .is (.num 2),
    .assign (.name "max_bits_per_mb_denom") .is (.num 1),
    .assign (.name "log2_max_mv_length_horizontal") .is (.num 15),
    .assign (.name "log2_max_mv_length_vertical") .is (.num 15),
    .assign (.name "cpb_cnt_minus1") .is (.num 0),
    .assign (.name "initial_cpb_removal_delay_length_minus1") .is (.num 23),
    .assign (.name "cpb_removal_delay_length_minus1") .is (.num 23),
    .assign (.name "dpb_output_delay_length_minus1") .is (.num 23),
    .assign (.name "time_offset_length") .is (.num 24),
    .assign (.name "max_num_reorder_frames") .is (.choice (.call "has_no_references" []) (.num 0) (.call "MaxDpbFrames" [])),
    .assign (.name "max_dec_frame_buffering") .is (.choice (.call "has_no_references" []) (.num 0) (.call "MaxDpbFrames" [])),
    .branch (.name "vui_parameters_present_flag")
      (.step (.call "vui_parameters" [])) .skip]

/-- H264 7.3.2.1.1.1, with what its words say. -/
def Meant.scaling_list : Function where
  name := "scaling_list"
  «section» := "7.3.2.1.1.1"
  parameters := ["scalingList", "sizeOfScalingList", "useDefaultScalingMatrixFlag"]
  body := [
    .forget (.name "delta_scale"),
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
        .assign (.name "lastScale") .is (.at (.name "scalingList") (.name "j"))]),
    .give (some (.name "useDefaultScalingMatrixFlag"))]

/-- H264 7.3.2.1.2, with what its words say. -/
def Meant.seq_parameter_set_extension_rbsp : Function where
  name := "seq_parameter_set_extension_rbsp"
  «section» := "7.3.2.1.2"
  parameters := []
  body := [
    .forget (.name "alpha_incr_flag"),
    .forget (.name "alpha_opaque_value"),
    .forget (.name "alpha_transparent_value"),
    .forget (.name "bit_depth_aux_minus8"),
    .forget (.name "rbsp_alignment_zero_bit"),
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

/-- H264 7.3.2.1.3, with what its words say. -/
def Meant.subset_seq_parameter_set_rbsp : Function where
  name := "subset_seq_parameter_set_rbsp"
  «section» := "7.3.2.1.3"
  parameters := []
  body := [
    .forget (.name "additional_extension2_data_flag"),
    .forget (.name "aspect_ratio_info_present_flag"),
    .forget (.name "bit_equal_to_one"),
    .forget (.name "bit_rate_scale"),
    .forget (.name "bit_rate_value_minus1"),
    .forget (.name "bitstream_restriction_flag"),
    .forget (.name "cbr_flag"),
    .forget (.name "chroma_loc_info_present_flag"),
    .forget (.name "colour_description_present_flag"),
    .forget (.name "cpb_size_scale"),
    .forget (.name "cpb_size_value_minus1"),
    .forget (.name "delta_pic_order_always_zero_flag"),
    .forget (.name "delta_scale"),
    .forget (.name "frame_crop_bottom_offset"),
    .forget (.name "frame_crop_left_offset"),
    .forget (.name "frame_crop_right_offset"),
    .forget (.name "frame_crop_top_offset"),
    .forget (.name "log2_max_pic_order_cnt_lsb_minus4"),
    .forget (.name "mvc_vui_parameters_present_flag"),
    .forget (.name "nal_hrd_parameters_present_flag"),
    .forget (.name "num_ref_frames_in_pic_order_cnt_cycle"),
    .forget (.name "num_units_in_tick"),
    .forget (.name "offset_for_non_ref_pic"),
    .forget (.name "offset_for_ref_frame"),
    .forget (.name "offset_for_top_to_bottom_field"),
    .forget (.name "overscan_appropriate_flag"),
    .forget (.name "overscan_info_present_flag"),
    .forget (.name "rbsp_alignment_zero_bit"),
    .forget (.name "sar_height"),
    .forget (.name "sar_width"),
    .forget (.name "seq_scaling_list_present_flag"),
    .forget (.name "svc_vui_parameters_present_flag"),
    .forget (.name "time_scale"),
    .forget (.name "timing_info_present_flag"),
    .forget (.name "vcl_hrd_parameters_present_flag"),
    .forget (.name "video_signal_type_present_flag"),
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

/-- H264 7.3.2.2, with what its words say. -/
def Meant.pic_parameter_set_rbsp : Function where
  name := "pic_parameter_set_rbsp"
  «section» := "7.3.2.2"
  parameters := []
  body := [
    .forget (.name "bottom_right"),
    .forget (.name "delta_scale"),
    .forget (.name "pic_scaling_list_present_flag"),
    .forget (.name "pic_size_in_map_units_minus1"),
    .forget (.name "rbsp_alignment_zero_bit"),
    .forget (.name "run_length_minus1"),
    .forget (.name "slice_group_change_direction_flag"),
    .forget (.name "slice_group_change_rate_minus1"),
    .forget (.name "slice_group_id"),
    .forget (.name "slice_group_map_type"),
    .forget (.name "top_left"),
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
          (.block [
            .branch (.between .eq (.name "slice_group_map_type") (.num 2))
              (.forLoop (.assign (.name "iGroup") .is (.num 0)) (.between .lt (.name "iGroup") (.name "num_slice_groups_minus1")) (.step (.after (.name "iGroup") true))
                (.block [
                  .read (.at (.name "top_left") (.name "iGroup")) (some (.call "ue" [])),
                  .read (.at (.name "bottom_right") (.name "iGroup")) (some (.call "ue" []))]))
              (.block [
                .branch (.between .or (.between .or (.between .eq (.name "slice_group_map_type") (.num 3)) (.between .eq (.name "slice_group_map_type") (.num 4))) (.between .eq (.name "slice_group_map_type") (.num 5)))
                  (.block [
                    .read (.name "slice_group_change_direction_flag") (some (.call "read_bits" [.num 1])),
                    .read (.name "slice_group_change_rate_minus1") (some (.call "ue" [])),
                    .assign (.name "SliceGroupChangeRate") .is (.between .plus (.name "slice_group_change_rate_minus1") (.num 1))])
                  (.branch (.between .eq (.name "slice_group_map_type") (.num 6))
                    (.block [
                      .read (.name "pic_size_in_map_units_minus1") (some (.call "ue" [])),
                      .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.name "pic_size_in_map_units_minus1")) (.step (.after (.name "i") true))
                        (.read (.at (.name "slice_group_id") (.name "i")) (some (.call "read_bits" [.call "bits_of_slice_group_id" [.name "i"]])))]) .skip)])])]) .skip,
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
    .assign (.name "transform_8x8_mode_flag") .is (.num 0),
    .assign (.name "pic_scaling_matrix_present_flag") .is (.num 0),
    .assign (.name "second_chroma_qp_index_offset") .is (.name "chroma_qp_index_offset"),
    .branch (.call "more_rbsp_data" [])
      (.block [
        .read (.name "transform_8x8_mode_flag") (some (.call "read_bits" [.num 1])),
        .read (.name "pic_scaling_matrix_present_flag") (some (.call "read_bits" [.num 1])),
        .branch (.name "pic_scaling_matrix_present_flag")
          (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.between .plus (.num 6) (.between .times (.paren (.choice (.paren (.between .ne (.name "chroma_format_idc") (.num 3))) (.num 2) (.num 6))) (.name "transform_8x8_mode_flag")))) (.step (.after (.name "i") true))
            (.block [
              .read (.at (.name "pic_scaling_list_present_flag") (.name "i")) (some (.call "read_bits" [.num 1])),
              .block [
                .branch (.before .not (.at (.name "pic_scaling_list_present_flag") (.name "i")))
                  (.block [
                    .branch (.before .not (.call "is_first_list" [.name "i"]))
                      (.step (.call "use_list_before" [.name "i"]))
                      (.branch (.before .not (.name "seq_scaling_matrix_present_flag"))
                        (.step (.call "use_default_list" [.name "i"])) .skip)]) .skip],
              .branch (.at (.name "pic_scaling_list_present_flag") (.name "i"))
                (.branch (.between .lt (.name "i") (.num 6))
                  (.block [
                    .assign (.at (.name "UseDefaultScalingMatrix4x4Flag") (.name "i")) .is (.call "scaling_list" [.at (.name "ScalingList4x4") (.name "i"), .num 16, .at (.name "UseDefaultScalingMatrix4x4Flag") (.name "i")]),
                    .block [
                      .branch (.at (.name "UseDefaultScalingMatrix4x4Flag") (.name "i"))
                        (.step (.call "use_default_list" [.name "i"])) .skip]])
                  (.block [
                    .assign (.at (.name "UseDefaultScalingMatrix8x8Flag") (.between .minus (.name "i") (.num 6))) .is (.call "scaling_list" [.at (.name "ScalingList8x8") (.between .minus (.name "i") (.num 6)), .num 64, .at (.name "UseDefaultScalingMatrix8x8Flag") (.between .minus (.name "i") (.num 6))]),
                    .block [
                      .branch (.at (.name "UseDefaultScalingMatrix8x8Flag") (.between .minus (.name "i") (.num 6)))
                        (.step (.call "use_default_list" [.name "i"])) .skip]])) .skip])) .skip,
        .read (.name "second_chroma_qp_index_offset") (some (.call "se" []))]) .skip,
    .step (.call "rbsp_trailing_bits" [])]

/-- H264 7.3.2.3, with what its words say. -/
def Meant.sei_rbsp : Function where
  name := "sei_rbsp"
  «section» := "7.3.2.3"
  parameters := []
  body := [
    .forget (.name "accurate_statistics_flag"),
    .forget (.name "adaptive_ref_pic_marking_mode_flag"),
    .forget (.name "additional_extension_flag"),
    .forget (.name "ambient_illuminance"),
    .forget (.name "ambient_light_x"),
    .forget (.name "ambient_light_y"),
    .forget (.name "anticlockwise_rotation"),
    .forget (.name "average_bit_rate"),
    .forget (.name "average_frame_rate"),
    .forget (.name "average_rate_flag"),
    .forget (.name "bit_equal_to_one"),
    .forget (.name "bit_equal_to_zero"),
    .forget (.name "blending_mode_id"),
    .forget (.name "bottom_gb_height"),
    .forget (.name "broken_link_flag"),
    .forget (.name "byte_alignment_bit_equal_to_one"),
    .forget (.name "camera_iso_speed_idc"),
    .forget (.name "camera_iso_speed_value"),
    .forget (.name "ccv_avg_luminance_value"),
    .forget (.name "ccv_avg_luminance_value_present_flag"),
    .forget (.name "ccv_cancel_flag"),
    .forget (.name "ccv_max_luminance_value"),
    .forget (.name "ccv_max_luminance_value_present_flag"),
    .forget (.name "ccv_min_luminance_value"),
    .forget (.name "ccv_min_luminance_value_present_flag"),
    .forget (.name "ccv_persistence_flag"),
    .forget (.name "ccv_primaries_present_flag"),
    .forget (.name "ccv_primaries_x"),
    .forget (.name "ccv_primaries_y"),
    .forget (.name "ccv_reserved_zero_2bits"),
    .forget (.name "changing_slice_group_idc"),
    .forget (.name "clock_timestamp_flag"),
    .forget (.name "cmp_cancel_flag"),
    .forget (.name "cmp_persistence_flag"),
    .forget (.name "cnt_dropped_flag"),
    .forget (.name "coded_data_bit_depth"),
    .forget (.name "coded_pivot_value"),
    .forget (.name "colour_remap_cancel_flag"),
    .forget (.name "colour_remap_coeffs"),
    .forget (.name "colour_remap_full_range_flag"),
    .forget (.name "colour_remap_id"),
    .forget (.name "colour_remap_input_bit_depth"),
    .forget (.name "colour_remap_matrix_coefficients"),
    .forget (.name "colour_remap_matrix_present_flag"),
    .forget (.name "colour_remap_output_bit_depth"),
    .forget (.name "colour_remap_primaries"),
    .forget (.name "colour_remap_repetition_period"),
    .forget (.name "colour_remap_transfer_function"),
    .forget (.name "colour_remap_video_signal_info_present_flag"),
    .forget (.name "comp_model_present_flag"),
    .forget (.name "comp_model_value"),
    .forget (.name "constituent_picture_matching_flag"),
    .forget (.name "content_interpretation_type"),
    .forget (.name "counting_type"),
    .forget (.name "cpb_removal_delay"),
    .forget (.name "ct_type"),
    .forget (.name "current_frame_is_frame0_flag"),
    .forget (.name "current_frame_is_left_view_flag"),
    .forget (.name "deblocking_display_preference_cancel_flag"),
    .forget (.name "deblocking_display_preference_repetition_period"),
    .forget (.name "dec_frame_buffering_constraint_flag"),
    .forget (.name "delta_spare_frame_num"),
    .forget (.name "difference_of_pic_nums_minus1"),
    .forget (.name "discontinuity_flag"),
    .forget (.name "display_orientation_cancel_flag"),
    .forget (.name "display_orientation_extension_flag"),
    .forget (.name "display_orientation_repetition_period"),
    .forget (.name "display_primaries_x"),
    .forget (.name "display_primaries_y"),
    .forget (.name "display_prior_to_deblocking_preferred_flag"),
    .forget (.name "dpb_output_delay"),
    .forget (.name "duration_flag"),
    .forget (.name "exact_match_flag"),
    .forget (.name "exact_sample_value_match_flag"),
    .forget (.name "exposure_compensation_value_denom_idc"),
    .forget (.name "exposure_compensation_value_numerator"),
    .forget (.name "exposure_compensation_value_sign_flag"),
    .forget (.name "exposure_index_idc"),
    .forget (.name "exposure_index_value"),
    .forget (.name "extended_range_white_level"),
    .forget (.name "extended_white_level_luma_code_value"),
    .forget (.name "ff_byte"),
    .forget (.name "field_views_flag"),
    .forget (.name "film_grain_characteristics_cancel_flag"),
    .forget (.name "film_grain_characteristics_repetition_period"),
    .forget (.name "film_grain_model_id"),
    .forget (.name "filter_hint_size_x"),
    .forget (.name "filter_hint_size_y"),
    .forget (.name "filter_hint_type"),
    .forget (.name "filter_hint_value"),
    .forget (.name "first_ref_pic_flag"),
    .forget (.name "fixed_shutter_interval_within_cvs_flag"),
    .forget (.name "frame0_flipped_flag"),
    .forget (.name "frame0_grid_position_x"),
    .forget (.name "frame0_grid_position_y"),
    .forget (.name "frame0_self_contained_flag"),
    .forget (.name "frame1_grid_position_x"),
    .forget (.name "frame1_grid_position_y"),
    .forget (.name "frame1_self_contained_flag"),
    .forget (.name "frame_packing_arrangement_cancel_flag"),
    .forget (.name "frame_packing_arrangement_extension_flag"),
    .forget (.name "frame_packing_arrangement_id"),
    .forget (.name "frame_packing_arrangement_repetition_period"),
    .forget (.name "frame_packing_arrangement_reserved_byte"),
    .forget (.name "frame_packing_arrangement_type"),
    .forget (.name "full_frame_freeze_repetition_period"),
    .forget (.name "full_timestamp_flag"),
    .forget (.name "gb_not_used_for_pred_flag"),
    .forget (.name "gb_type"),
    .forget (.name "guard_band_flag"),
    .forget (.name "hor_flip"),
    .forget (.name "hours_flag"),
    .forget (.name "hours_value"),
    .forget (.name "initial_cpb_removal_delay"),
    .forget (.name "initial_cpb_removal_delay_offset"),
    .forget (.name "intensity_interval_lower_bound"),
    .forget (.name "intensity_interval_upper_bound"),
    .forget (.name "itu_t_t35_country_code"),
    .forget (.name "itu_t_t35_country_code_extension_byte"),
    .forget (.name "itu_t_t35_payload_byte"),
    .forget (.name "last_pic_flag"),
    .forget (.name "leading_non_ref_pic_flag"),
    .forget (.name "left_gb_width"),
    .forget (.name "left_view_self_contained_flag"),
    .forget (.name "log2_matrix_denom"),
    .forget (.name "log2_scale_factor"),
    .forget (.name "long_term_frame_idx"),
    .forget (.name "long_term_pic_num"),
    .forget (.name "long_term_reference_flag"),
    .forget (.name "manifest_num_sei_msg_types"),
    .forget (.name "manifest_sei_description"),
    .forget (.name "manifest_sei_payload_type"),
    .forget (.name "max_content_light_level"),
    .forget (.name "max_display_mastering_luminance"),
    .forget (.name "max_long_term_frame_idx_plus1"),
    .forget (.name "max_pic_average_light_level"),
    .forget (.name "max_value"),
    .forget (.name "memory_management_control_operation"),
    .forget (.name "min_display_mastering_luminance"),
    .forget (.name "min_value"),
    .forget (.name "minutes_flag"),
    .forget (.name "minutes_value"),
    .forget (.name "n_frames"),
    .forget (.name "next_frame_is_second_view_flag"),
    .forget (.name "no_output_of_prior_pics_flag"),
    .forget (.name "nominal_black_level_luma_code_value"),
    .forget (.name "nominal_white_level_luma_code_value"),
    .forget (.name "nuit_field_based_flag"),
    .forget (.name "num_bits_in_prefix_indication_minus1"),
    .forget (.name "num_intensity_intervals_minus1"),
    .forget (.name "num_model_values_minus1"),
    .forget (.name "num_packed_regions"),
    .forget (.name "num_pivots"),
    .forget (.name "num_referenced_subseqs"),
    .forget (.name "num_refinement_steps_minus1"),
    .forget (.name "num_sei_prefix_indications_minus1"),
    .forget (.name "num_slice_groups_in_set_minus1"),
    .forget (.name "num_spare_pics_minus1"),
    .forget (.name "num_sub_seq_layers_minus1"),
    .forget (.name "omni_viewport_azimuth_centre"),
    .forget (.name "omni_viewport_cancel_flag"),
    .forget (.name "omni_viewport_cnt_minus1"),
    .forget (.name "omni_viewport_elevation_centre"),
    .forget (.name "omni_viewport_hor_range"),
    .forget (.name "omni_viewport_id"),
    .forget (.name "omni_viewport_persistence_flag"),
    .forget (.name "omni_viewport_tilt_centre"),
    .forget (.name "omni_viewport_ver_range"),
    .forget (.name "original_bottom_field_flag"),
    .forget (.name "original_field_pic_flag"),
    .forget (.name "original_frame_num"),
    .forget (.name "original_idr_flag"),
    .forget (.name "packed_picture_height"),
    .forget (.name "packed_picture_width"),
    .forget (.name "packed_region_height"),
    .forget (.name "packed_region_left"),
    .forget (.name "packed_region_top"),
    .forget (.name "packed_region_width"),
    .forget (.name "pan_scan_cnt_minus1"),
    .forget (.name "pan_scan_rect_bottom_offset"),
    .forget (.name "pan_scan_rect_cancel_flag"),
    .forget (.name "pan_scan_rect_flag"),
    .forget (.name "pan_scan_rect_id"),
    .forget (.name "pan_scan_rect_left_offset"),
    .forget (.name "pan_scan_rect_repetition_period"),
    .forget (.name "pan_scan_rect_right_offset"),
    .forget (.name "pan_scan_rect_top_offset"),
    .forget (.name "pic_struct"),
    .forget (.name "pitch_rotation"),
    .forget (.name "post_lut_coded_value"),
    .forget (.name "post_lut_num_val_minus1"),
    .forget (.name "post_lut_target_value"),
    .forget (.name "pre_lut_coded_value"),
    .forget (.name "pre_lut_num_val_minus1"),
    .forget (.name "pre_lut_target_value"),
    .forget (.name "preferred_transfer_characteristics"),
    .forget (.name "prefix_sei_payload_type"),
    .forget (.name "progressive_refinement_id"),
    .forget (.name "proj_picture_height"),
    .forget (.name "proj_picture_width"),
    .forget (.name "proj_region_height"),
    .forget (.name "proj_region_left"),
    .forget (.name "proj_region_top"),
    .forget (.name "proj_region_width"),
    .forget (.name "quincunx_sampling_flag"),
    .forget (.name "rbsp_alignment_zero_bit"),
    .forget (.name "recovery_frame_cnt"),
    .forget (.name "ref_screen_luminance_white"),
    .forget (.name "ref_sub_seq_direction"),
    .forget (.name "ref_sub_seq_id"),
    .forget (.name "ref_sub_seq_layer_num"),
    .forget (.name "reserved_sei_message_payload_byte"),
    .forget (.name "right_gb_width"),
    .forget (.name "right_view_self_contained_flag"),
    .forget (.name "roll_rotation"),
    .forget (.name "rwp_cancel_flag"),
    .forget (.name "rwp_gb_reserved_zero_3bits"),
    .forget (.name "rwp_persistence_flag"),
    .forget (.name "rwp_reserved_zero_4bits"),
    .forget (.name "rwp_reserved_zero_5bits"),
    .forget (.name "scene_id"),
    .forget (.name "scene_info_present_flag"),
    .forget (.name "scene_transition_type"),
    .forget (.name "second_scene_id"),
    .forget (.name "seconds_flag"),
    .forget (.name "seconds_value"),
    .forget (.name "sei_prefix_data_bit"),
    .forget (.name "sei_reserved_payload_extension_data"),
    .forget (.name "separate_colour_description_present_flag"),
    .forget (.name "seq_parameter_set_id"),
    .forget (.name "shutter_interval_info_present_flag"),
    .forget (.name "sigmoid_midpoint"),
    .forget (.name "sigmoid_width"),
    .forget (.name "sii_max_sub_layers_minus1"),
    .forget (.name "sii_num_units_in_shutter_interval"),
    .forget (.name "sii_sub_layer_idx"),
    .forget (.name "sii_time_scale"),
    .forget (.name "slice_group_id"),
    .forget (.name "snapshot_id"),
    .forget (.name "spare_area_idc"),
    .forget (.name "spare_bottom_field_flag"),
    .forget (.name "spare_field_flag"),
    .forget (.name "spare_unit_flag"),
    .forget (.name "spatial_flipping_flag"),
    .forget (.name "sphere_rotation_cancel_flag"),
    .forget (.name "sphere_rotation_persistence_flag"),
    .forget (.name "sphere_rotation_reserved_zero_6bits"),
    .forget (.name "start_of_coded_interval"),
    .forget (.name "sub_layer_num_units_in_shutter_interval"),
    .forget (.name "sub_seq_duration"),
    .forget (.name "sub_seq_frame_num"),
    .forget (.name "sub_seq_frame_num_flag"),
    .forget (.name "sub_seq_id"),
    .forget (.name "sub_seq_layer_num"),
    .forget (.name "target_bit_depth"),
    .forget (.name "target_bottom_field_flag"),
    .forget (.name "target_frame_num"),
    .forget (.name "target_pivot_value"),
    .forget (.name "time_offset"),
    .forget (.name "tone_map_cancel_flag"),
    .forget (.name "tone_map_id"),
    .forget (.name "tone_map_model_id"),
    .forget (.name "tone_map_repetition_period"),
    .forget (.name "top_field_is_left_view_flag"),
    .forget (.name "top_gb_height"),
    .forget (.name "transform_type"),
    .forget (.name "user_data_payload_byte"),
    .forget (.name "uuid_iso_iec_11578"),
    .forget (.name "ver_flip"),
    .forget (.name "white_point_x"),
    .forget (.name "white_point_y"),
    .forget (.name "yaw_rotation"),
    .forget (.name "zero_run_length"),
    .doLoop
      (.block [
        .step (.call "sei_message" [])])
      (.call "more_rbsp_data" []),
    .step (.call "rbsp_trailing_bits" [])]

/-- H264 7.3.2.3.1, with what its words say. -/
def Meant.sei_message : Function where
  name := "sei_message"
  «section» := "7.3.2.3.1"
  parameters := []
  body := [
    .forget (.name "accurate_statistics_flag"),
    .forget (.name "adaptive_ref_pic_marking_mode_flag"),
    .forget (.name "additional_extension_flag"),
    .forget (.name "ambient_illuminance"),
    .forget (.name "ambient_light_x"),
    .forget (.name "ambient_light_y"),
    .forget (.name "anticlockwise_rotation"),
    .forget (.name "average_bit_rate"),
    .forget (.name "average_frame_rate"),
    .forget (.name "average_rate_flag"),
    .forget (.name "bit_equal_to_one"),
    .forget (.name "bit_equal_to_zero"),
    .forget (.name "blending_mode_id"),
    .forget (.name "bottom_gb_height"),
    .forget (.name "broken_link_flag"),
    .forget (.name "byte_alignment_bit_equal_to_one"),
    .forget (.name "camera_iso_speed_idc"),
    .forget (.name "camera_iso_speed_value"),
    .forget (.name "ccv_avg_luminance_value"),
    .forget (.name "ccv_avg_luminance_value_present_flag"),
    .forget (.name "ccv_cancel_flag"),
    .forget (.name "ccv_max_luminance_value"),
    .forget (.name "ccv_max_luminance_value_present_flag"),
    .forget (.name "ccv_min_luminance_value"),
    .forget (.name "ccv_min_luminance_value_present_flag"),
    .forget (.name "ccv_persistence_flag"),
    .forget (.name "ccv_primaries_present_flag"),
    .forget (.name "ccv_primaries_x"),
    .forget (.name "ccv_primaries_y"),
    .forget (.name "ccv_reserved_zero_2bits"),
    .forget (.name "changing_slice_group_idc"),
    .forget (.name "clock_timestamp_flag"),
    .forget (.name "cmp_cancel_flag"),
    .forget (.name "cmp_persistence_flag"),
    .forget (.name "cnt_dropped_flag"),
    .forget (.name "coded_data_bit_depth"),
    .forget (.name "coded_pivot_value"),
    .forget (.name "colour_remap_cancel_flag"),
    .forget (.name "colour_remap_coeffs"),
    .forget (.name "colour_remap_full_range_flag"),
    .forget (.name "colour_remap_id"),
    .forget (.name "colour_remap_input_bit_depth"),
    .forget (.name "colour_remap_matrix_coefficients"),
    .forget (.name "colour_remap_matrix_present_flag"),
    .forget (.name "colour_remap_output_bit_depth"),
    .forget (.name "colour_remap_primaries"),
    .forget (.name "colour_remap_repetition_period"),
    .forget (.name "colour_remap_transfer_function"),
    .forget (.name "colour_remap_video_signal_info_present_flag"),
    .forget (.name "comp_model_present_flag"),
    .forget (.name "comp_model_value"),
    .forget (.name "constituent_picture_matching_flag"),
    .forget (.name "content_interpretation_type"),
    .forget (.name "counting_type"),
    .forget (.name "cpb_removal_delay"),
    .forget (.name "ct_type"),
    .forget (.name "current_frame_is_frame0_flag"),
    .forget (.name "current_frame_is_left_view_flag"),
    .forget (.name "deblocking_display_preference_cancel_flag"),
    .forget (.name "deblocking_display_preference_repetition_period"),
    .forget (.name "dec_frame_buffering_constraint_flag"),
    .forget (.name "delta_spare_frame_num"),
    .forget (.name "difference_of_pic_nums_minus1"),
    .forget (.name "discontinuity_flag"),
    .forget (.name "display_orientation_cancel_flag"),
    .forget (.name "display_orientation_extension_flag"),
    .forget (.name "display_orientation_repetition_period"),
    .forget (.name "display_primaries_x"),
    .forget (.name "display_primaries_y"),
    .forget (.name "display_prior_to_deblocking_preferred_flag"),
    .forget (.name "dpb_output_delay"),
    .forget (.name "duration_flag"),
    .forget (.name "exact_match_flag"),
    .forget (.name "exact_sample_value_match_flag"),
    .forget (.name "exposure_compensation_value_denom_idc"),
    .forget (.name "exposure_compensation_value_numerator"),
    .forget (.name "exposure_compensation_value_sign_flag"),
    .forget (.name "exposure_index_idc"),
    .forget (.name "exposure_index_value"),
    .forget (.name "extended_range_white_level"),
    .forget (.name "extended_white_level_luma_code_value"),
    .forget (.name "ff_byte"),
    .forget (.name "field_views_flag"),
    .forget (.name "film_grain_characteristics_cancel_flag"),
    .forget (.name "film_grain_characteristics_repetition_period"),
    .forget (.name "film_grain_model_id"),
    .forget (.name "filter_hint_size_x"),
    .forget (.name "filter_hint_size_y"),
    .forget (.name "filter_hint_type"),
    .forget (.name "filter_hint_value"),
    .forget (.name "first_ref_pic_flag"),
    .forget (.name "fixed_shutter_interval_within_cvs_flag"),
    .forget (.name "frame0_flipped_flag"),
    .forget (.name "frame0_grid_position_x"),
    .forget (.name "frame0_grid_position_y"),
    .forget (.name "frame0_self_contained_flag"),
    .forget (.name "frame1_grid_position_x"),
    .forget (.name "frame1_grid_position_y"),
    .forget (.name "frame1_self_contained_flag"),
    .forget (.name "frame_packing_arrangement_cancel_flag"),
    .forget (.name "frame_packing_arrangement_extension_flag"),
    .forget (.name "frame_packing_arrangement_id"),
    .forget (.name "frame_packing_arrangement_repetition_period"),
    .forget (.name "frame_packing_arrangement_reserved_byte"),
    .forget (.name "frame_packing_arrangement_type"),
    .forget (.name "full_frame_freeze_repetition_period"),
    .forget (.name "full_timestamp_flag"),
    .forget (.name "gb_not_used_for_pred_flag"),
    .forget (.name "gb_type"),
    .forget (.name "guard_band_flag"),
    .forget (.name "hor_flip"),
    .forget (.name "hours_flag"),
    .forget (.name "hours_value"),
    .forget (.name "initial_cpb_removal_delay"),
    .forget (.name "initial_cpb_removal_delay_offset"),
    .forget (.name "intensity_interval_lower_bound"),
    .forget (.name "intensity_interval_upper_bound"),
    .forget (.name "itu_t_t35_country_code"),
    .forget (.name "itu_t_t35_country_code_extension_byte"),
    .forget (.name "itu_t_t35_payload_byte"),
    .forget (.name "last_pic_flag"),
    .forget (.name "leading_non_ref_pic_flag"),
    .forget (.name "left_gb_width"),
    .forget (.name "left_view_self_contained_flag"),
    .forget (.name "log2_matrix_denom"),
    .forget (.name "log2_scale_factor"),
    .forget (.name "long_term_frame_idx"),
    .forget (.name "long_term_pic_num"),
    .forget (.name "long_term_reference_flag"),
    .forget (.name "manifest_num_sei_msg_types"),
    .forget (.name "manifest_sei_description"),
    .forget (.name "manifest_sei_payload_type"),
    .forget (.name "max_content_light_level"),
    .forget (.name "max_display_mastering_luminance"),
    .forget (.name "max_long_term_frame_idx_plus1"),
    .forget (.name "max_pic_average_light_level"),
    .forget (.name "max_value"),
    .forget (.name "memory_management_control_operation"),
    .forget (.name "min_display_mastering_luminance"),
    .forget (.name "min_value"),
    .forget (.name "minutes_flag"),
    .forget (.name "minutes_value"),
    .forget (.name "n_frames"),
    .forget (.name "next_frame_is_second_view_flag"),
    .forget (.name "no_output_of_prior_pics_flag"),
    .forget (.name "nominal_black_level_luma_code_value"),
    .forget (.name "nominal_white_level_luma_code_value"),
    .forget (.name "nuit_field_based_flag"),
    .forget (.name "num_bits_in_prefix_indication_minus1"),
    .forget (.name "num_intensity_intervals_minus1"),
    .forget (.name "num_model_values_minus1"),
    .forget (.name "num_packed_regions"),
    .forget (.name "num_pivots"),
    .forget (.name "num_referenced_subseqs"),
    .forget (.name "num_refinement_steps_minus1"),
    .forget (.name "num_sei_prefix_indications_minus1"),
    .forget (.name "num_slice_groups_in_set_minus1"),
    .forget (.name "num_spare_pics_minus1"),
    .forget (.name "num_sub_seq_layers_minus1"),
    .forget (.name "omni_viewport_azimuth_centre"),
    .forget (.name "omni_viewport_cancel_flag"),
    .forget (.name "omni_viewport_cnt_minus1"),
    .forget (.name "omni_viewport_elevation_centre"),
    .forget (.name "omni_viewport_hor_range"),
    .forget (.name "omni_viewport_id"),
    .forget (.name "omni_viewport_persistence_flag"),
    .forget (.name "omni_viewport_tilt_centre"),
    .forget (.name "omni_viewport_ver_range"),
    .forget (.name "original_bottom_field_flag"),
    .forget (.name "original_field_pic_flag"),
    .forget (.name "original_frame_num"),
    .forget (.name "original_idr_flag"),
    .forget (.name "packed_picture_height"),
    .forget (.name "packed_picture_width"),
    .forget (.name "packed_region_height"),
    .forget (.name "packed_region_left"),
    .forget (.name "packed_region_top"),
    .forget (.name "packed_region_width"),
    .forget (.name "pan_scan_cnt_minus1"),
    .forget (.name "pan_scan_rect_bottom_offset"),
    .forget (.name "pan_scan_rect_cancel_flag"),
    .forget (.name "pan_scan_rect_flag"),
    .forget (.name "pan_scan_rect_id"),
    .forget (.name "pan_scan_rect_left_offset"),
    .forget (.name "pan_scan_rect_repetition_period"),
    .forget (.name "pan_scan_rect_right_offset"),
    .forget (.name "pan_scan_rect_top_offset"),
    .forget (.name "pic_struct"),
    .forget (.name "pitch_rotation"),
    .forget (.name "post_lut_coded_value"),
    .forget (.name "post_lut_num_val_minus1"),
    .forget (.name "post_lut_target_value"),
    .forget (.name "pre_lut_coded_value"),
    .forget (.name "pre_lut_num_val_minus1"),
    .forget (.name "pre_lut_target_value"),
    .forget (.name "preferred_transfer_characteristics"),
    .forget (.name "prefix_sei_payload_type"),
    .forget (.name "progressive_refinement_id"),
    .forget (.name "proj_picture_height"),
    .forget (.name "proj_picture_width"),
    .forget (.name "proj_region_height"),
    .forget (.name "proj_region_left"),
    .forget (.name "proj_region_top"),
    .forget (.name "proj_region_width"),
    .forget (.name "quincunx_sampling_flag"),
    .forget (.name "recovery_frame_cnt"),
    .forget (.name "ref_screen_luminance_white"),
    .forget (.name "ref_sub_seq_direction"),
    .forget (.name "ref_sub_seq_id"),
    .forget (.name "ref_sub_seq_layer_num"),
    .forget (.name "reserved_sei_message_payload_byte"),
    .forget (.name "right_gb_width"),
    .forget (.name "right_view_self_contained_flag"),
    .forget (.name "roll_rotation"),
    .forget (.name "rwp_cancel_flag"),
    .forget (.name "rwp_gb_reserved_zero_3bits"),
    .forget (.name "rwp_persistence_flag"),
    .forget (.name "rwp_reserved_zero_4bits"),
    .forget (.name "rwp_reserved_zero_5bits"),
    .forget (.name "scene_id"),
    .forget (.name "scene_info_present_flag"),
    .forget (.name "scene_transition_type"),
    .forget (.name "second_scene_id"),
    .forget (.name "seconds_flag"),
    .forget (.name "seconds_value"),
    .forget (.name "sei_prefix_data_bit"),
    .forget (.name "sei_reserved_payload_extension_data"),
    .forget (.name "separate_colour_description_present_flag"),
    .forget (.name "seq_parameter_set_id"),
    .forget (.name "shutter_interval_info_present_flag"),
    .forget (.name "sigmoid_midpoint"),
    .forget (.name "sigmoid_width"),
    .forget (.name "sii_max_sub_layers_minus1"),
    .forget (.name "sii_num_units_in_shutter_interval"),
    .forget (.name "sii_sub_layer_idx"),
    .forget (.name "sii_time_scale"),
    .forget (.name "slice_group_id"),
    .forget (.name "snapshot_id"),
    .forget (.name "spare_area_idc"),
    .forget (.name "spare_bottom_field_flag"),
    .forget (.name "spare_field_flag"),
    .forget (.name "spare_unit_flag"),
    .forget (.name "spatial_flipping_flag"),
    .forget (.name "sphere_rotation_cancel_flag"),
    .forget (.name "sphere_rotation_persistence_flag"),
    .forget (.name "sphere_rotation_reserved_zero_6bits"),
    .forget (.name "start_of_coded_interval"),
    .forget (.name "sub_layer_num_units_in_shutter_interval"),
    .forget (.name "sub_seq_duration"),
    .forget (.name "sub_seq_frame_num"),
    .forget (.name "sub_seq_frame_num_flag"),
    .forget (.name "sub_seq_id"),
    .forget (.name "sub_seq_layer_num"),
    .forget (.name "target_bit_depth"),
    .forget (.name "target_bottom_field_flag"),
    .forget (.name "target_frame_num"),
    .forget (.name "target_pivot_value"),
    .forget (.name "time_offset"),
    .forget (.name "tone_map_cancel_flag"),
    .forget (.name "tone_map_id"),
    .forget (.name "tone_map_model_id"),
    .forget (.name "tone_map_repetition_period"),
    .forget (.name "top_field_is_left_view_flag"),
    .forget (.name "top_gb_height"),
    .forget (.name "transform_type"),
    .forget (.name "user_data_payload_byte"),
    .forget (.name "uuid_iso_iec_11578"),
    .forget (.name "ver_flip"),
    .forget (.name "white_point_x"),
    .forget (.name "white_point_y"),
    .forget (.name "yaw_rotation"),
    .forget (.name "zero_run_length"),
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
    .block [
      .assign (.name "PayloadEnd") .is (.between .plus (.call "get_position" []) (.between .times (.num 8) (.name "payloadSize"))),
      .step (.call "show" [.name "payloadType", .between .over (.call "get_position" []) (.num 8), .name "payloadSize"]),
      .branch (.before .not (.call "knows_message" [.name "payloadType"]))
        (.block [
          .step (.call "advance" [.between .times (.num 8) (.name "payloadSize")]),
          .give none]) .skip],
    .step (.call "sei_payload" [.name "payloadType", .name "payloadSize"]),
    .block [
      .step (.call "advance" [.between .minus (.name "PayloadEnd") (.call "get_position" [])])]]

/-- H264 7.3.2.4, with what its words say. -/
def Meant.access_unit_delimiter_rbsp : Function where
  name := "access_unit_delimiter_rbsp"
  «section» := "7.3.2.4"
  parameters := []
  body := [
    .forget (.name "rbsp_alignment_zero_bit"),
    .read (.name "primary_pic_type") (some (.call "read_bits" [.num 3])),
    .step (.call "rbsp_trailing_bits" [])]

/-- H264 7.3.2.7, with what its words say. -/
def Meant.filler_data_rbsp : Function where
  name := "filler_data_rbsp"
  «section» := "7.3.2.7"
  parameters := []
  body := [
    .forget (.name "ff_byte"),
    .forget (.name "rbsp_alignment_zero_bit"),
    .whileLoop (.between .eq (.call "next_bits" [.num 8]) (.num 255))
      (.read (.name "ff_byte") (some (.call "read_bits" [.num 8]))),
    .step (.call "rbsp_trailing_bits" [])]

/-- H264 7.3.2.8, with what its words say. -/
def Meant.slice_layer_without_partitioning_rbsp : Function where
  name := "slice_layer_without_partitioning_rbsp"
  «section» := "7.3.2.8"
  parameters := []
  body := [
    .forget (.name "abs_diff_pic_num_minus1"),
    .forget (.name "adaptive_ref_pic_marking_mode_flag"),
    .forget (.name "cabac_alignment_one_bit"),
    .forget (.name "cabac_init_idc"),
    .forget (.name "cabac_zero_word"),
    .forget (.name "chroma_log2_weight_denom"),
    .forget (.name "chroma_offset_l"),
    .forget (.name "chroma_weight_l"),
    .forget (.name "chroma_weight_l_flag"),
    .forget (.name "coded_block_pattern"),
    .forget (.name "colour_plane_id"),
    .forget (.name "delta_pic_order_cnt"),
    .forget (.name "difference_of_pic_nums_minus1"),
    .forget (.name "direct_spatial_mv_pred_flag"),
    .forget (.name "end_of_slice_flag"),
    .forget (.name "idr_pic_id"),
    .forget (.name "intra_chroma_pred_mode"),
    .forget (.name "long_term_frame_idx"),
    .forget (.name "long_term_pic_num"),
    .forget (.name "long_term_reference_flag"),
    .forget (.name "luma_log2_weight_denom"),
    .forget (.name "luma_offset_l"),
    .forget (.name "luma_weight_l"),
    .forget (.name "luma_weight_l_flag"),
    .forget (.name "max_long_term_frame_idx_plus1"),
    .forget (.name "mb_field_decoding_flag"),
    .forget (.name "mb_qp_delta"),
    .forget (.name "mb_skip_flag"),
    .forget (.name "mb_skip_run"),
    .forget (.name "mb_type"),
    .forget (.name "memory_management_control_operation"),
    .forget (.name "modification_of_pic_nums_idc"),
    .forget (.name "mvd_l"),
    .forget (.name "no_output_of_prior_pics_flag"),
    .forget (.name "num_ref_idx_active_override_flag"),
    .forget (.name "num_ref_idx_l_active_minus1"),
    .forget (.name "pcm_alignment_zero_bit"),
    .forget (.name "pcm_sample_chroma"),
    .forget (.name "pcm_sample_luma"),
    .forget (.name "pic_order_cnt_lsb"),
    .forget (.name "prev_intra4x4_pred_mode_flag"),
    .forget (.name "prev_intra8x8_pred_mode_flag"),
    .forget (.name "rbsp_alignment_zero_bit"),
    .forget (.name "ref_idx_l"),
    .forget (.name "ref_pic_list_modification_flag_l"),
    .forget (.name "rem_intra4x4_pred_mode"),
    .forget (.name "rem_intra8x8_pred_mode"),
    .forget (.name "slice_group_change_cycle"),
    .forget (.name "slice_qs_delta"),
    .forget (.name "sp_for_switch_flag"),
    .forget (.name "sub_mb_type"),
    .step (.call "slice_header" []),
    .step (.call "slice_data" []),
    .step (.call "rbsp_slice_trailing_bits" [])]

/-- H264 7.3.2.9.1, with what its words say. -/
def Meant.slice_data_partition_a_layer_rbsp : Function where
  name := "slice_data_partition_a_layer_rbsp"
  «section» := "7.3.2.9.1"
  parameters := []
  body := [
    .forget (.name "abs_diff_pic_num_minus1"),
    .forget (.name "adaptive_ref_pic_marking_mode_flag"),
    .forget (.name "cabac_alignment_one_bit"),
    .forget (.name "cabac_init_idc"),
    .forget (.name "cabac_zero_word"),
    .forget (.name "chroma_log2_weight_denom"),
    .forget (.name "chroma_offset_l"),
    .forget (.name "chroma_weight_l"),
    .forget (.name "chroma_weight_l_flag"),
    .forget (.name "coded_block_pattern"),
    .forget (.name "colour_plane_id"),
    .forget (.name "delta_pic_order_cnt"),
    .forget (.name "difference_of_pic_nums_minus1"),
    .forget (.name "direct_spatial_mv_pred_flag"),
    .forget (.name "end_of_slice_flag"),
    .forget (.name "idr_pic_id"),
    .forget (.name "intra_chroma_pred_mode"),
    .forget (.name "long_term_frame_idx"),
    .forget (.name "long_term_pic_num"),
    .forget (.name "long_term_reference_flag"),
    .forget (.name "luma_log2_weight_denom"),
    .forget (.name "luma_offset_l"),
    .forget (.name "luma_weight_l"),
    .forget (.name "luma_weight_l_flag"),
    .forget (.name "max_long_term_frame_idx_plus1"),
    .forget (.name "mb_field_decoding_flag"),
    .forget (.name "mb_qp_delta"),
    .forget (.name "mb_skip_flag"),
    .forget (.name "mb_skip_run"),
    .forget (.name "mb_type"),
    .forget (.name "memory_management_control_operation"),
    .forget (.name "modification_of_pic_nums_idc"),
    .forget (.name "mvd_l"),
    .forget (.name "no_output_of_prior_pics_flag"),
    .forget (.name "num_ref_idx_active_override_flag"),
    .forget (.name "num_ref_idx_l_active_minus1"),
    .forget (.name "pcm_alignment_zero_bit"),
    .forget (.name "pcm_sample_chroma"),
    .forget (.name "pcm_sample_luma"),
    .forget (.name "pic_order_cnt_lsb"),
    .forget (.name "prev_intra4x4_pred_mode_flag"),
    .forget (.name "prev_intra8x8_pred_mode_flag"),
    .forget (.name "rbsp_alignment_zero_bit"),
    .forget (.name "ref_idx_l"),
    .forget (.name "ref_pic_list_modification_flag_l"),
    .forget (.name "rem_intra4x4_pred_mode"),
    .forget (.name "rem_intra8x8_pred_mode"),
    .forget (.name "slice_group_change_cycle"),
    .forget (.name "slice_qs_delta"),
    .forget (.name "sp_for_switch_flag"),
    .forget (.name "sub_mb_type"),
    .step (.call "slice_header" []),
    .read (.name "slice_id") (some (.call "ue" [])),
    .step (.call "slice_data" []),
    .step (.call "rbsp_slice_trailing_bits" [])]

/-- H264 7.3.2.9.2, with what its words say. -/
def Meant.slice_data_partition_b_layer_rbsp : Function where
  name := "slice_data_partition_b_layer_rbsp"
  «section» := "7.3.2.9.2"
  parameters := []
  body := [
    .forget (.name "cabac_alignment_one_bit"),
    .forget (.name "cabac_zero_word"),
    .forget (.name "coded_block_pattern"),
    .forget (.name "colour_plane_id"),
    .forget (.name "end_of_slice_flag"),
    .forget (.name "intra_chroma_pred_mode"),
    .forget (.name "mb_field_decoding_flag"),
    .forget (.name "mb_qp_delta"),
    .forget (.name "mb_skip_flag"),
    .forget (.name "mb_skip_run"),
    .forget (.name "mb_type"),
    .forget (.name "mvd_l"),
    .forget (.name "pcm_alignment_zero_bit"),
    .forget (.name "pcm_sample_chroma"),
    .forget (.name "pcm_sample_luma"),
    .forget (.name "prev_intra4x4_pred_mode_flag"),
    .forget (.name "prev_intra8x8_pred_mode_flag"),
    .forget (.name "rbsp_alignment_zero_bit"),
    .forget (.name "ref_idx_l"),
    .forget (.name "rem_intra4x4_pred_mode"),
    .forget (.name "rem_intra8x8_pred_mode"),
    .forget (.name "sub_mb_type"),
    .read (.name "slice_id") (some (.call "ue" [])),
    .branch (.between .eq (.name "separate_colour_plane_flag") (.num 1))
      (.read (.name "colour_plane_id") (some (.call "read_bits" [.num 2]))) .skip,
    .assign (.name "redundant_pic_cnt") .is (.num 0),
    .branch (.name "redundant_pic_cnt_present_flag")
      (.read (.name "redundant_pic_cnt") (some (.call "ue" []))) .skip,
    .step (.call "slice_data" []),
    .step (.call "rbsp_slice_trailing_bits" [])]

/-- H264 7.3.2.9.3, with what its words say. -/
def Meant.slice_data_partition_c_layer_rbsp : Function where
  name := "slice_data_partition_c_layer_rbsp"
  «section» := "7.3.2.9.3"
  parameters := []
  body := [
    .forget (.name "cabac_alignment_one_bit"),
    .forget (.name "cabac_zero_word"),
    .forget (.name "coded_block_pattern"),
    .forget (.name "colour_plane_id"),
    .forget (.name "end_of_slice_flag"),
    .forget (.name "intra_chroma_pred_mode"),
    .forget (.name "mb_field_decoding_flag"),
    .forget (.name "mb_qp_delta"),
    .forget (.name "mb_skip_flag"),
    .forget (.name "mb_skip_run"),
    .forget (.name "mb_type"),
    .forget (.name "mvd_l"),
    .forget (.name "pcm_alignment_zero_bit"),
    .forget (.name "pcm_sample_chroma"),
    .forget (.name "pcm_sample_luma"),
    .forget (.name "prev_intra4x4_pred_mode_flag"),
    .forget (.name "prev_intra8x8_pred_mode_flag"),
    .forget (.name "rbsp_alignment_zero_bit"),
    .forget (.name "ref_idx_l"),
    .forget (.name "rem_intra4x4_pred_mode"),
    .forget (.name "rem_intra8x8_pred_mode"),
    .forget (.name "sub_mb_type"),
    .read (.name "slice_id") (some (.call "ue" [])),
    .branch (.between .eq (.name "separate_colour_plane_flag") (.num 1))
      (.read (.name "colour_plane_id") (some (.call "read_bits" [.num 2]))) .skip,
    .assign (.name "redundant_pic_cnt") .is (.num 0),
    .branch (.name "redundant_pic_cnt_present_flag")
      (.read (.name "redundant_pic_cnt") (some (.call "ue" []))) .skip,
    .step (.call "slice_data" []),
    .step (.call "rbsp_slice_trailing_bits" [])]

/-- H264 7.3.2.10, with what its words say. -/
def Meant.rbsp_slice_trailing_bits : Function where
  name := "rbsp_slice_trailing_bits"
  «section» := "7.3.2.10"
  parameters := []
  body := [
    .forget (.name "cabac_zero_word"),
    .forget (.name "rbsp_alignment_zero_bit"),
    .step (.call "rbsp_trailing_bits" []),
    .branch (.name "entropy_coding_mode_flag")
      (.whileLoop (.call "more_rbsp_trailing_data" [])
        (.read (.name "cabac_zero_word") (some (.call "read_bits" [.num 16])))) .skip]

/-- H264 7.3.2.11, with what its words say. -/
def Meant.rbsp_trailing_bits : Function where
  name := "rbsp_trailing_bits"
  «section» := "7.3.2.11"
  parameters := []
  body := [
    .forget (.name "rbsp_alignment_zero_bit"),
    .read (.name "rbsp_stop_one_bit") (some (.call "read_bits" [.num 1])),
    .whileLoop (.before .not (.call "byte_aligned" []))
      (.read (.name "rbsp_alignment_zero_bit") (some (.call "read_bits" [.num 1])))]

/-- H264 7.3.2.13, with what its words say. -/
def Meant.slice_layer_extension_rbsp : Function where
  name := "slice_layer_extension_rbsp"
  «section» := "7.3.2.13"
  parameters := []
  body := [
    .forget (.name "abs_diff_pic_num_minus1"),
    .forget (.name "adaptive_ref_pic_marking_mode_flag"),
    .forget (.name "cabac_alignment_one_bit"),
    .forget (.name "cabac_init_idc"),
    .forget (.name "cabac_zero_word"),
    .forget (.name "chroma_log2_weight_denom"),
    .forget (.name "chroma_offset_l"),
    .forget (.name "chroma_weight_l"),
    .forget (.name "chroma_weight_l_flag"),
    .forget (.name "coded_block_pattern"),
    .forget (.name "colour_plane_id"),
    .forget (.name "delta_pic_order_cnt"),
    .forget (.name "difference_of_pic_nums_minus1"),
    .forget (.name "direct_spatial_mv_pred_flag"),
    .forget (.name "end_of_slice_flag"),
    .forget (.name "first_mb_in_slice"),
    .forget (.name "frame_num"),
    .forget (.name "idr_pic_id"),
    .forget (.name "intra_chroma_pred_mode"),
    .forget (.name "long_term_frame_idx"),
    .forget (.name "long_term_pic_num"),
    .forget (.name "long_term_reference_flag"),
    .forget (.name "luma_log2_weight_denom"),
    .forget (.name "luma_offset_l"),
    .forget (.name "luma_weight_l"),
    .forget (.name "luma_weight_l_flag"),
    .forget (.name "max_long_term_frame_idx_plus1"),
    .forget (.name "mb_field_decoding_flag"),
    .forget (.name "mb_qp_delta"),
    .forget (.name "mb_skip_flag"),
    .forget (.name "mb_skip_run"),
    .forget (.name "mb_type"),
    .forget (.name "memory_management_control_operation"),
    .forget (.name "modification_of_pic_nums_idc"),
    .forget (.name "mvd_l"),
    .forget (.name "no_output_of_prior_pics_flag"),
    .forget (.name "num_ref_idx_active_override_flag"),
    .forget (.name "num_ref_idx_l_active_minus1"),
    .forget (.name "pcm_alignment_zero_bit"),
    .forget (.name "pcm_sample_chroma"),
    .forget (.name "pcm_sample_luma"),
    .forget (.name "pic_order_cnt_lsb"),
    .forget (.name "pic_parameter_set_id"),
    .forget (.name "prev_intra4x4_pred_mode_flag"),
    .forget (.name "prev_intra8x8_pred_mode_flag"),
    .forget (.name "rbsp_alignment_zero_bit"),
    .forget (.name "ref_idx_l"),
    .forget (.name "ref_pic_list_modification_flag_l"),
    .forget (.name "rem_intra4x4_pred_mode"),
    .forget (.name "rem_intra8x8_pred_mode"),
    .forget (.name "slice_group_change_cycle"),
    .forget (.name "slice_qp_delta"),
    .forget (.name "slice_qs_delta"),
    .forget (.name "slice_type"),
    .forget (.name "sp_for_switch_flag"),
    .forget (.name "sub_mb_type"),
    .assign (.name "redundant_pic_cnt") .is (.num 0),
    .assign (.name "field_pic_flag") .is (.num 0),
    .assign (.name "bottom_field_flag") .is (.num 0),
    .assign (.name "redundant_pic_cnt") .is (.num 0),
    .assign (.name "disable_deblocking_filter_idc") .is (.num 0),
    .assign (.name "slice_alpha_c0_offset_div2") .is (.num 0),
    .assign (.name "slice_beta_offset_div2") .is (.num 0),
    .assign (.name "transform_size_8x8_flag") .is (.num 0),
    .assign (.name "delta_pic_order_cnt_bottom") .is (.num 0),
    .assign (.name "redundant_pic_cnt") .is (.num 0),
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

/-- H264 7.3.3, with what its words say. -/
def Meant.slice_header : Function where
  name := "slice_header"
  «section» := "7.3.3"
  parameters := []
  body := [
    .forget (.name "abs_diff_pic_num_minus1"),
    .forget (.name "adaptive_ref_pic_marking_mode_flag"),
    .forget (.name "cabac_init_idc"),
    .forget (.name "chroma_log2_weight_denom"),
    .forget (.name "chroma_offset_l"),
    .forget (.name "chroma_weight_l"),
    .forget (.name "chroma_weight_l_flag"),
    .forget (.name "colour_plane_id"),
    .forget (.name "delta_pic_order_cnt"),
    .forget (.name "difference_of_pic_nums_minus1"),
    .forget (.name "direct_spatial_mv_pred_flag"),
    .forget (.name "idr_pic_id"),
    .forget (.name "long_term_frame_idx"),
    .forget (.name "long_term_pic_num"),
    .forget (.name "long_term_reference_flag"),
    .forget (.name "luma_log2_weight_denom"),
    .forget (.name "luma_offset_l"),
    .forget (.name "luma_weight_l"),
    .forget (.name "luma_weight_l_flag"),
    .forget (.name "max_long_term_frame_idx_plus1"),
    .forget (.name "memory_management_control_operation"),
    .forget (.name "modification_of_pic_nums_idc"),
    .forget (.name "no_output_of_prior_pics_flag"),
    .forget (.name "num_ref_idx_active_override_flag"),
    .forget (.name "num_ref_idx_l_active_minus1"),
    .forget (.name "pic_order_cnt_lsb"),
    .forget (.name "ref_pic_list_modification_flag_l"),
    .forget (.name "slice_group_change_cycle"),
    .forget (.name "slice_qs_delta"),
    .forget (.name "sp_for_switch_flag"),
    .branch (.between .eq (.name "IdrPicFlag") (.num 1))
      (.block [
        .assign (.name "PrevRefFrameNum") .is (.num 0)])
      (.block [
        .branch (.between .eq (.name "HasGapBehind") (.num 1))
          (.block [
            .assign (.name "PrevRefFrameNum") .is (.name "FrameNumOfGap")])
          (.block [
            .assign (.name "PrevRefFrameNum") .is (.name "FrameNumOfReference")])]),
    .read (.name "first_mb_in_slice") (some (.call "ue" [])),
    .block [
      .assign (.name "SliceNumber") .is (.between .plus (.name "SliceNumber") (.num 1))],
    .read (.name "slice_type") (some (.call "ue" [])),
    .read (.name "pic_parameter_set_id") (some (.call "ue" [])),
    .branch (.between .eq (.name "separate_colour_plane_flag") (.num 1))
      (.read (.name "colour_plane_id") (some (.call "read_bits" [.num 2]))) .skip,
    .read (.name "frame_num") (some (.call "read_bits" [.call "bits_of_frame_num" []])),
    .assign (.name "field_pic_flag") .is (.num 0),
    .assign (.name "bottom_field_flag") .is (.num 0),
    .branch (.before .not (.name "frame_mbs_only_flag"))
      (.block [
        .read (.name "field_pic_flag") (some (.call "read_bits" [.num 1])),
        .branch (.name "field_pic_flag")
          (.read (.name "bottom_field_flag") (some (.call "read_bits" [.num 1]))) .skip]) .skip,
    .branch (.between .eq (.name "field_pic_flag") (.num 0))
      (.block [
        .assign (.name "CurrPicNum") .is (.name "frame_num")])
      (.block [
        .assign (.name "CurrPicNum") .is (.between .plus (.between .times (.num 2) (.name "frame_num")) (.num 1))]),
    .branch (.between .eq (.name "field_pic_flag") (.num 0))
      (.block [
        .assign (.name "MaxPicNum") .is (.name "MaxFrameNum")])
      (.block [
        .assign (.name "MaxPicNum") .is (.between .times (.num 2) (.name "MaxFrameNum"))]),
    .assign (.name "PicHeightInMbs") .is (.between .over (.name "FrameHeightInMbs") (.paren (.between .plus (.num 1) (.name "field_pic_flag")))),
    .assign (.name "PicSizeInMbs") .is (.between .times (.name "PicWidthInMbs") (.name "PicHeightInMbs")),
    .assign (.name "PicHeightInSamples_C") .is (.between .times (.name "PicHeightInMbs") (.name "MbHeightC")),
    .assign (.name "PicHeightInSamples_L") .is (.between .times (.name "PicHeightInMbs") (.num 16)),
    .assign (.name "MbaffFrameFlag") .is (.paren (.between .and (.name "mb_adaptive_frame_field_flag") (.before .not (.name "field_pic_flag")))),
    .branch (.name "IdrPicFlag")
      (.read (.name "idr_pic_id") (some (.call "ue" []))) .skip,
    .assign (.name "delta_pic_order_cnt_bottom") .is (.num 0),
    .branch (.between .eq (.name "pic_order_cnt_type") (.num 0))
      (.block [
        .read (.name "pic_order_cnt_lsb") (some (.call "read_bits" [.call "bits_of_pic_order_cnt_lsb" []])),
        .branch (.between .and (.name "bottom_field_pic_order_in_frame_present_flag") (.before .not (.name "field_pic_flag")))
          (.read (.name "delta_pic_order_cnt_bottom") (some (.call "se" []))) .skip]) .skip,
    .assign (.at (.name "delta_pic_order_cnt") (.num 0)) .is (.num 0),
    .assign (.at (.name "delta_pic_order_cnt") (.num 1)) .is (.num 0),
    .branch (.between .and (.between .eq (.name "pic_order_cnt_type") (.num 1)) (.before .not (.name "delta_pic_order_always_zero_flag")))
      (.block [
        .read (.at (.name "delta_pic_order_cnt") (.num 0)) (some (.call "se" [])),
        .branch (.between .and (.name "bottom_field_pic_order_in_frame_present_flag") (.before .not (.name "field_pic_flag")))
          (.read (.at (.name "delta_pic_order_cnt") (.num 1)) (some (.call "se" []))) .skip]) .skip,
    .assign (.name "redundant_pic_cnt") .is (.num 0),
    .branch (.name "redundant_pic_cnt_present_flag")
      (.read (.name "redundant_pic_cnt") (some (.call "ue" []))) .skip,
    .branch (.paren (.between .or (.between .eq (.name "slice_type") (.name "B")) (.between .eq (.name "slice_type") (.num 6))))
      (.read (.name "direct_spatial_mv_pred_flag") (some (.call "read_bits" [.num 1]))) .skip,
    .branch (.paren (.between .or (.between .or (.paren (.between .or (.between .eq (.name "slice_type") (.name "P")) (.between .eq (.name "slice_type") (.num 5)))) (.paren (.between .or (.between .eq (.name "slice_type") (.name "SP")) (.between .eq (.name "slice_type") (.num 8))))) (.paren (.between .or (.between .eq (.name "slice_type") (.name "B")) (.between .eq (.name "slice_type") (.num 6))))))
      (.block [
        .assign (.at (.name "num_ref_idx_l_active_minus1") (.num 0)) .is (.name "num_ref_idx_l0_default_active_minus1")]) .skip,
    .branch (.paren (.between .or (.between .eq (.name "slice_type") (.name "B")) (.between .eq (.name "slice_type") (.num 6))))
      (.block [
        .assign (.at (.name "num_ref_idx_l_active_minus1") (.num 1)) .is (.name "num_ref_idx_l1_default_active_minus1")]) .skip,
    .branch (.between .or (.between .or (.paren (.between .or (.between .eq (.name "slice_type") (.name "P")) (.between .eq (.name "slice_type") (.num 5)))) (.paren (.between .or (.between .eq (.name "slice_type") (.name "SP")) (.between .eq (.name "slice_type") (.num 8))))) (.paren (.between .or (.between .eq (.name "slice_type") (.name "B")) (.between .eq (.name "slice_type") (.num 6)))))
      (.block [
        .read (.name "num_ref_idx_active_override_flag") (some (.call "read_bits" [.num 1])),
        .branch (.name "num_ref_idx_active_override_flag")
          (.block [
            .read (.at (.name "num_ref_idx_l_active_minus1") (.num 0)) (some (.call "ue" [])),
            .branch (.paren (.between .or (.between .eq (.name "slice_type") (.name "B")) (.between .eq (.name "slice_type") (.num 6))))
              (.read (.at (.name "num_ref_idx_l_active_minus1") (.num 1)) (some (.call "ue" []))) .skip]) .skip]) .skip,
    .branch (.between .or (.between .eq (.name "nal_unit_type") (.num 20)) (.between .eq (.name "nal_unit_type") (.num 21)))
      (.step (.call "ref_pic_list_mvc_modification" []))
      (.step (.call "ref_pic_list_modification" [])),
    .branch (.between .or (.paren (.between .and (.name "weighted_pred_flag") (.paren (.between .or (.paren (.between .or (.between .eq (.name "slice_type") (.name "P")) (.between .eq (.name "slice_type") (.num 5)))) (.paren (.between .or (.between .eq (.name "slice_type") (.name "SP")) (.between .eq (.name "slice_type") (.num 8)))))))) (.paren (.between .and (.between .eq (.name "weighted_bipred_idc") (.num 1)) (.paren (.between .or (.between .eq (.name "slice_type") (.name "B")) (.between .eq (.name "slice_type") (.num 6)))))))
      (.step (.call "pred_weight_table" [])) .skip,
    .branch (.between .ne (.name "nal_ref_idc") (.num 0))
      (.step (.call "dec_ref_pic_marking" [])) .skip,
    .branch (.between .and (.between .and (.name "entropy_coding_mode_flag") (.paren (.between .and (.between .ne (.name "slice_type") (.name "I")) (.between .ne (.name "slice_type") (.num 7))))) (.paren (.between .and (.between .ne (.name "slice_type") (.name "SI")) (.between .ne (.name "slice_type") (.num 9)))))
      (.read (.name "cabac_init_idc") (some (.call "ue" []))) .skip,
    .read (.name "slice_qp_delta") (some (.call "se" [])),
    .assign (.name "SliceQP_Y") .is (.between .plus (.between .plus (.num 26) (.name "pic_init_qp_minus26")) (.name "slice_qp_delta")),
    .branch (.between .or (.paren (.between .or (.between .eq (.name "slice_type") (.name "SP")) (.between .eq (.name "slice_type") (.num 8)))) (.paren (.between .or (.between .eq (.name "slice_type") (.name "SI")) (.between .eq (.name "slice_type") (.num 9)))))
      (.block [
        .branch (.paren (.between .or (.between .eq (.name "slice_type") (.name "SP")) (.between .eq (.name "slice_type") (.num 8))))
          (.read (.name "sp_for_switch_flag") (some (.call "read_bits" [.num 1]))) .skip,
        .read (.name "slice_qs_delta") (some (.call "se" [])),
        .assign (.name "QS_Y") .is (.between .plus (.between .plus (.num 26) (.name "pic_init_qs_minus26")) (.name "slice_qs_delta"))]) .skip,
    .assign (.name "disable_deblocking_filter_idc") .is (.num 0),
    .assign (.name "slice_alpha_c0_offset_div2") .is (.num 0),
    .assign (.name "slice_beta_offset_div2") .is (.num 0),
    .branch (.name "deblocking_filter_control_present_flag")
      (.block [
        .read (.name "disable_deblocking_filter_idc") (some (.call "ue" [])),
        .branch (.between .ne (.name "disable_deblocking_filter_idc") (.num 1))
          (.block [
            .read (.name "slice_alpha_c0_offset_div2") (some (.call "se" [])),
            .read (.name "slice_beta_offset_div2") (some (.call "se" []))]) .skip]) .skip,
    .assign (.name "FilterOffsetB") .is (.between .left (.name "slice_beta_offset_div2") (.num 1)),
    .assign (.name "FilterOffsetA") .is (.between .left (.name "slice_alpha_c0_offset_div2") (.num 1)),
    .branch (.between .and (.between .and (.between .gt (.name "num_slice_groups_minus1") (.num 0)) (.between .ge (.name "slice_group_map_type") (.num 3))) (.between .le (.name "slice_group_map_type") (.num 5)))
      (.block [
        .read (.name "slice_group_change_cycle") (some (.call "read_bits" [.call "bits_of_slice_group_change_cycle" []])),
        .assign (.name "MapUnitsInSliceGroup0") .is (.call "Min" [.between .times (.name "slice_group_change_cycle") (.name "SliceGroupChangeRate"), .name "PicSizeInMapUnits"])]) .skip]

/-- H264 7.3.3.1, with what its words say. -/
def Meant.ref_pic_list_modification : Function where
  name := "ref_pic_list_modification"
  «section» := "7.3.3.1"
  parameters := []
  body := [
    .forget (.name "abs_diff_pic_num_minus1"),
    .forget (.name "long_term_pic_num"),
    .forget (.name "modification_of_pic_nums_idc"),
    .forget (.name "ref_pic_list_modification_flag_l"),
    .branch (.between .and (.between .ne (.between .mod (.name "slice_type") (.num 5)) (.num 2)) (.between .ne (.between .mod (.name "slice_type") (.num 5)) (.num 4)))
      (.block [
        .read (.at (.name "ref_pic_list_modification_flag_l") (.num 0)) (some (.call "read_bits" [.num 1])),
        .block [
          .step (.after (.name "ChangedList") true)],
        .branch (.at (.name "ref_pic_list_modification_flag_l") (.num 0))
          (.doLoop
            (.block [
              .read (.name "modification_of_pic_nums_idc") (some (.call "ue" [])),
              .block [
                .assign (.at (.at (.name "ChangeOf") (.name "ChangedList")) (.at (.name "ChangeCount") (.name "ChangedList"))) .is (.name "modification_of_pic_nums_idc"),
                .step (.after (.at (.name "ChangeCount") (.name "ChangedList")) true)],
              .branch (.between .or (.between .eq (.name "modification_of_pic_nums_idc") (.num 0)) (.between .eq (.name "modification_of_pic_nums_idc") (.num 1)))
                (.block [
                  .read (.name "abs_diff_pic_num_minus1") (some (.call "ue" [])),
                  .block [
                    .assign (.at (.at (.name "ChangeBy") (.name "ChangedList")) (.between .minus (.at (.name "ChangeCount") (.name "ChangedList")) (.num 1))) .is (.name "abs_diff_pic_num_minus1")]])
                (.branch (.between .eq (.name "modification_of_pic_nums_idc") (.num 2))
                  (.block [
                    .read (.name "long_term_pic_num") (some (.call "ue" [])),
                    .block [
                      .assign (.at (.at (.name "ChangeBy") (.name "ChangedList")) (.between .minus (.at (.name "ChangeCount") (.name "ChangedList")) (.num 1))) .is (.name "long_term_pic_num")]]) .skip)])
            (.between .ne (.name "modification_of_pic_nums_idc") (.num 3))) .skip]) .skip,
    .branch (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1))
      (.block [
        .read (.at (.name "ref_pic_list_modification_flag_l") (.num 1)) (some (.call "read_bits" [.num 1])),
        .block [
          .step (.after (.name "ChangedList") true)],
        .branch (.at (.name "ref_pic_list_modification_flag_l") (.num 1))
          (.doLoop
            (.block [
              .read (.name "modification_of_pic_nums_idc") (some (.call "ue" [])),
              .block [
                .assign (.at (.at (.name "ChangeOf") (.name "ChangedList")) (.at (.name "ChangeCount") (.name "ChangedList"))) .is (.name "modification_of_pic_nums_idc"),
                .step (.after (.at (.name "ChangeCount") (.name "ChangedList")) true)],
              .branch (.between .or (.between .eq (.name "modification_of_pic_nums_idc") (.num 0)) (.between .eq (.name "modification_of_pic_nums_idc") (.num 1)))
                (.block [
                  .read (.name "abs_diff_pic_num_minus1") (some (.call "ue" [])),
                  .block [
                    .assign (.at (.at (.name "ChangeBy") (.name "ChangedList")) (.between .minus (.at (.name "ChangeCount") (.name "ChangedList")) (.num 1))) .is (.name "abs_diff_pic_num_minus1")]])
                (.branch (.between .eq (.name "modification_of_pic_nums_idc") (.num 2))
                  (.block [
                    .read (.name "long_term_pic_num") (some (.call "ue" [])),
                    .block [
                      .assign (.at (.at (.name "ChangeBy") (.name "ChangedList")) (.between .minus (.at (.name "ChangeCount") (.name "ChangedList")) (.num 1))) .is (.name "long_term_pic_num")]]) .skip)])
            (.between .ne (.name "modification_of_pic_nums_idc") (.num 3))) .skip]) .skip]

/-- H264 7.3.3.2, with what its words say. -/
def Meant.pred_weight_table : Function where
  name := "pred_weight_table"
  «section» := "7.3.3.2"
  parameters := []
  body := [
    .forget (.name "chroma_log2_weight_denom"),
    .forget (.name "chroma_offset_l"),
    .forget (.name "chroma_weight_l"),
    .forget (.name "chroma_weight_l_flag"),
    .forget (.name "luma_offset_l"),
    .forget (.name "luma_weight_l"),
    .forget (.name "luma_weight_l_flag"),
    .read (.name "luma_log2_weight_denom") (some (.call "ue" [])),
    .branch (.between .ne (.name "ChromaArrayType") (.num 0))
      (.read (.name "chroma_log2_weight_denom") (some (.call "ue" []))) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.at (.name "num_ref_idx_l_active_minus1") (.num 0))) (.step (.after (.name "i") true))
      (.block [
        .read (.at (.name "luma_weight_l_flag") (.num 0)) (some (.call "read_bits" [.num 1])),
        .branch (.between .eq (.at (.name "luma_weight_l_flag") (.num 0)) (.num 0))
          (.block [
            .assign (.at (.at (.name "luma_weight_l") (.num 0)) (.name "i")) .is (.paren (.between .left (.num 1) (.paren (.name "luma_log2_weight_denom"))))]) .skip,
        .branch (.between .eq (.at (.name "luma_weight_l_flag") (.num 0)) (.num 0))
          (.block [
            .assign (.at (.at (.name "luma_offset_l") (.num 0)) (.name "i")) .is (.num 0)]) .skip,
        .branch (.at (.name "luma_weight_l_flag") (.num 0))
          (.block [
            .read (.at (.at (.name "luma_weight_l") (.num 0)) (.name "i")) (some (.call "se" [])),
            .read (.at (.at (.name "luma_offset_l") (.num 0)) (.name "i")) (some (.call "se" []))]) .skip,
        .branch (.between .ne (.name "ChromaArrayType") (.num 0))
          (.block [
            .read (.at (.name "chroma_weight_l_flag") (.num 0)) (some (.call "read_bits" [.num 1])),
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
              (.branch (.between .eq (.at (.name "chroma_weight_l_flag") (.num 0)) (.num 0))
                (.block [
                  .assign (.at (.at (.at (.name "chroma_weight_l") (.num 0)) (.name "i")) (.name "j")) .is (.paren (.between .left (.num 1) (.paren (.name "chroma_log2_weight_denom"))))]) .skip),
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
              (.branch (.between .eq (.at (.name "chroma_weight_l_flag") (.num 0)) (.num 0))
                (.block [
                  .assign (.at (.at (.at (.name "chroma_offset_l") (.num 0)) (.name "i")) (.name "j")) .is (.num 0)]) .skip),
            .branch (.at (.name "chroma_weight_l_flag") (.num 0))
              (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
                (.block [
                  .read (.at (.at (.at (.name "chroma_weight_l") (.num 0)) (.name "i")) (.name "j")) (some (.call "se" [])),
                  .read (.at (.at (.at (.name "chroma_offset_l") (.num 0)) (.name "i")) (.name "j")) (some (.call "se" []))])) .skip]) .skip]),
    .branch (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.at (.name "num_ref_idx_l_active_minus1") (.num 1))) (.step (.after (.name "i") true))
          (.block [
            .read (.at (.name "luma_weight_l_flag") (.num 1)) (some (.call "read_bits" [.num 1])),
            .branch (.between .eq (.at (.name "luma_weight_l_flag") (.num 1)) (.num 0))
              (.block [
                .assign (.at (.at (.name "luma_weight_l") (.num 1)) (.name "i")) .is (.paren (.between .left (.num 1) (.paren (.name "luma_log2_weight_denom"))))]) .skip,
            .branch (.between .eq (.at (.name "luma_weight_l_flag") (.num 1)) (.num 0))
              (.block [
                .assign (.at (.at (.name "luma_offset_l") (.num 1)) (.name "i")) .is (.num 0)]) .skip,
            .branch (.at (.name "luma_weight_l_flag") (.num 1))
              (.block [
                .read (.at (.at (.name "luma_weight_l") (.num 1)) (.name "i")) (some (.call "se" [])),
                .read (.at (.at (.name "luma_offset_l") (.num 1)) (.name "i")) (some (.call "se" []))]) .skip,
            .branch (.between .ne (.name "ChromaArrayType") (.num 0))
              (.block [
                .read (.at (.name "chroma_weight_l_flag") (.num 1)) (some (.call "read_bits" [.num 1])),
                .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
                  (.branch (.between .eq (.at (.name "chroma_weight_l_flag") (.num 1)) (.num 0))
                    (.block [
                      .assign (.at (.at (.at (.name "chroma_weight_l") (.num 1)) (.name "i")) (.name "j")) .is (.paren (.between .left (.num 1) (.paren (.name "chroma_log2_weight_denom"))))]) .skip),
                .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
                  (.branch (.between .eq (.at (.name "chroma_weight_l_flag") (.num 1)) (.num 0))
                    (.block [
                      .assign (.at (.at (.at (.name "chroma_offset_l") (.num 1)) (.name "i")) (.name "j")) .is (.num 0)]) .skip),
                .branch (.at (.name "chroma_weight_l_flag") (.num 1))
                  (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
                    (.block [
                      .read (.at (.at (.at (.name "chroma_weight_l") (.num 1)) (.name "i")) (.name "j")) (some (.call "se" [])),
                      .read (.at (.at (.at (.name "chroma_offset_l") (.num 1)) (.name "i")) (.name "j")) (some (.call "se" []))])) .skip]) .skip])]) .skip]

/-- H264 7.3.3.3, with what its words say. -/
def Meant.dec_ref_pic_marking : Function where
  name := "dec_ref_pic_marking"
  «section» := "7.3.3.3"
  parameters := []
  body := [
    .forget (.name "adaptive_ref_pic_marking_mode_flag"),
    .forget (.name "difference_of_pic_nums_minus1"),
    .forget (.name "long_term_frame_idx"),
    .forget (.name "long_term_pic_num"),
    .forget (.name "long_term_reference_flag"),
    .forget (.name "max_long_term_frame_idx_plus1"),
    .forget (.name "memory_management_control_operation"),
    .forget (.name "no_output_of_prior_pics_flag"),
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
              .block [
                .assign (.at (.name "OperationOf") (.name "OperationCount")) .is (.name "memory_management_control_operation"),
                .step (.after (.name "OperationCount") true)],
              .branch (.between .or (.between .eq (.name "memory_management_control_operation") (.num 1)) (.between .eq (.name "memory_management_control_operation") (.num 3)))
                (.block [
                  .read (.name "difference_of_pic_nums_minus1") (some (.call "ue" [])),
                  .block [
                    .assign (.at (.name "DifferenceOf") (.between .minus (.name "OperationCount") (.num 1))) .is (.name "difference_of_pic_nums_minus1")]]) .skip,
              .branch (.between .eq (.name "memory_management_control_operation") (.num 2))
                (.block [
                  .read (.name "long_term_pic_num") (some (.call "ue" [])),
                  .block [
                    .assign (.at (.name "LongNumberOf") (.between .minus (.name "OperationCount") (.num 1))) .is (.name "long_term_pic_num")]]) .skip,
              .branch (.between .or (.between .eq (.name "memory_management_control_operation") (.num 3)) (.between .eq (.name "memory_management_control_operation") (.num 6)))
                (.block [
                  .read (.name "long_term_frame_idx") (some (.call "ue" [])),
                  .block [
                    .assign (.at (.name "LongIndexOf") (.between .minus (.name "OperationCount") (.num 1))) .is (.name "long_term_frame_idx")]]) .skip,
              .branch (.between .eq (.name "memory_management_control_operation") (.num 4))
                (.block [
                  .read (.name "max_long_term_frame_idx_plus1") (some (.call "ue" [])),
                  .block [
                    .assign (.at (.name "LongMostOf") (.between .minus (.name "OperationCount") (.num 1))) .is (.name "max_long_term_frame_idx_plus1")]]) .skip])
            (.between .ne (.name "memory_management_control_operation") (.num 0))) .skip])]

/-- H264 7.3.4, with what its words say. -/
def Meant.slice_data : Function where
  name := "slice_data"
  «section» := "7.3.4"
  parameters := []
  body := [
    .forget (.name "cabac_alignment_one_bit"),
    .forget (.name "coded_block_pattern"),
    .forget (.name "end_of_slice_flag"),
    .forget (.name "intra_chroma_pred_mode"),
    .forget (.name "mb_field_decoding_flag"),
    .forget (.name "mb_qp_delta"),
    .forget (.name "mb_skip_flag"),
    .forget (.name "mb_skip_run"),
    .forget (.name "mb_type"),
    .forget (.name "mvd_l"),
    .forget (.name "pcm_alignment_zero_bit"),
    .forget (.name "pcm_sample_chroma"),
    .forget (.name "pcm_sample_luma"),
    .forget (.name "prev_intra4x4_pred_mode_flag"),
    .forget (.name "prev_intra8x8_pred_mode_flag"),
    .forget (.name "ref_idx_l"),
    .forget (.name "rem_intra4x4_pred_mode"),
    .forget (.name "rem_intra8x8_pred_mode"),
    .forget (.name "sub_mb_type"),
    .branch (.name "entropy_coding_mode_flag")
      (.whileLoop (.before .not (.call "byte_aligned" []))
        (.read (.name "cabac_alignment_one_bit") (some (.call "read_bits" [.num 1])))) .skip,
    .assign (.name "CurrMbAddr") .is (.between .times (.name "first_mb_in_slice") (.paren (.between .plus (.num 1) (.name "MbaffFrameFlag")))),
    .assign (.name "moreDataFlag") .is (.num 1),
    .assign (.name "prevMbSkipped") .is (.num 0),
    .block [
      .branch (.name "entropy_coding_mode_flag")
        (.block [
          .step (.call "begin_contexts" []),
          .step (.call "process_9_3_1_2" [])]) .skip],
    .doLoop
      (.block [
        .branch (.between .and (.paren (.between .and (.between .ne (.name "slice_type") (.name "I")) (.between .ne (.name "slice_type") (.num 7)))) (.paren (.between .and (.between .ne (.name "slice_type") (.name "SI")) (.between .ne (.name "slice_type") (.num 9)))))
          (.branch (.before .not (.name "entropy_coding_mode_flag"))
            (.block [
              .read (.name "mb_skip_run") (some (.call "ue" [])),
              .block [
                .assign (.name "address") .is (.name "CurrMbAddr"),
                .assign (.name "transform_size_8x8_flag") .is (.num 0),
                .forLoop (.assign (.name "skipped") .is (.num 0)) (.between .lt (.name "skipped") (.name "mb_skip_run")) (.step (.after (.name "skipped") true))
                  (.block [
                    .require (.before .not (.there (.at (.name "SliceOf") (.name "CurrMbAddr")))),
                    .branch (.between .and (.name "MbaffFrameFlag") (.between .eq (.between .mod (.name "CurrMbAddr") (.num 2)) (.num 0)))
                      (.block [
                        .assign (.name "mb_field_decoding_flag") .is (.choice (.between .and (.between .eq (.name "skipped") (.between .minus (.name "mb_skip_run") (.num 1))) (.call "more_rbsp_data" [])) (.call "next_bits" [.num 1]) (.call "infer_field" [])),
                        .block [
                          .step (.call "decode_waiting" [])]]) .skip,
                    .step (.call "skip_macroblock" []),
                    .assign (.name "CurrMbAddr") .is (.call "NextMbAddress" [.name "CurrMbAddr"])]),
                .assign (.name "CurrMbAddr") .is (.name "address")],
              .assign (.name "prevMbSkipped") .is (.paren (.between .gt (.name "mb_skip_run") (.num 0))),
              .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "mb_skip_run")) (.step (.after (.name "i") true))
                (.assign (.name "CurrMbAddr") .is (.call "NextMbAddress" [.name "CurrMbAddr"])),
              .branch (.between .gt (.name "mb_skip_run") (.num 0))
                (.assign (.name "moreDataFlag") .is (.call "more_rbsp_data" [])) .skip])
            (.block [
              .read (.name "mb_skip_flag") (some (.call "ae_mb_skip_flag" [])),
              .block [
                .branch (.name "mb_skip_flag")
                  (.block [
                    .assign (.name "transform_size_8x8_flag") .is (.num 0),
                    .require (.before .not (.there (.at (.name "SliceOf") (.name "CurrMbAddr")))),
                    .branch (.between .and (.name "MbaffFrameFlag") (.between .eq (.between .mod (.name "CurrMbAddr") (.num 2)) (.num 0)))
                      (.step (.call "wait_for_field" []))
                      (.block [
                        .branch (.name "TopWaits")
                          (.block [
                            .assign (.name "mb_field_decoding_flag") .is (.call "infer_field" []),
                            .block [
                              .step (.call "decode_waiting" [])]]) .skip,
                        .step (.call "decode_waiting" []),
                        .step (.call "skip_macroblock" [])]),
                    .assign (.name "prevMbAddr") .is (.name "CurrMbAddr")]) .skip],
              .assign (.name "moreDataFlag") .is (.before .not (.name "mb_skip_flag"))])) .skip,
        .assign (.name "transform_size_8x8_flag") .is (.num 0),
        .branch (.name "moreDataFlag")
          (.block [
            .branch (.between .and (.name "MbaffFrameFlag") (.paren (.between .or (.between .eq (.between .mod (.name "CurrMbAddr") (.num 2)) (.num 0)) (.paren (.between .and (.between .eq (.between .mod (.name "CurrMbAddr") (.num 2)) (.num 1)) (.name "prevMbSkipped"))))))
              (.block [
                .read (.name "mb_field_decoding_flag") (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_mb_field_decoding_flag" []) (.call "read_bits" [.num 1]))),
                .block [
                  .step (.call "decode_waiting" [])]]) .skip,
            .step (.call "macroblock_layer" []),
            .block [
              .assign (.name "prevMbAddr") .is (.name "CurrMbAddr")],
            .block [
              .branch (.between .and (.name "entropy_coding_mode_flag") (.between .eq (.name "mb_type") (.name "I_PCM")))
                (.step (.call "process_9_3_1_2" [])) .skip,
              .assign (.at (.name "DeltaOf") (.name "CurrMbAddr")) .is (.name "mb_qp_delta")],
            .block [
              .assign (.at (.name "QpOf") (.name "CurrMbAddr")) .is (.name "QP_Y")],
            .block [
              .step (.call "decode_macroblock" []),
              .assign (.name "QP_Y_PREV") .is (.name "QP_Y")],
            .block [
              .step (.call "take_partition" [.num 2])]]) .skip,
        .branch (.before .not (.name "entropy_coding_mode_flag"))
          (.assign (.name "moreDataFlag") .is (.call "more_rbsp_data" []))
          (.block [
            .branch (.between .and (.paren (.between .and (.between .ne (.name "slice_type") (.name "I")) (.between .ne (.name "slice_type") (.num 7)))) (.paren (.between .and (.between .ne (.name "slice_type") (.name "SI")) (.between .ne (.name "slice_type") (.num 9)))))
              (.assign (.name "prevMbSkipped") .is (.name "mb_skip_flag")) .skip,
            .branch (.between .and (.name "MbaffFrameFlag") (.between .eq (.between .mod (.name "CurrMbAddr") (.num 2)) (.num 0)))
              (.assign (.name "moreDataFlag") .is (.num 1))
              (.block [
                .read (.name "end_of_slice_flag") (some (.call "ae_end_of_slice_flag" [])),
                .assign (.name "moreDataFlag") .is (.before .not (.name "end_of_slice_flag"))])]),
        .assign (.name "CurrMbAddr") .is (.call "NextMbAddress" [.name "CurrMbAddr"])])
      (.name "moreDataFlag")]

/-- H264 7.3.5, with what its words say. -/
def Meant.macroblock_layer : Function where
  name := "macroblock_layer"
  «section» := "7.3.5"
  parameters := []
  body := [
    .forget (.name "coded_block_pattern"),
    .forget (.name "intra_chroma_pred_mode"),
    .forget (.name "mb_qp_delta"),
    .forget (.name "mvd_l"),
    .forget (.name "pcm_alignment_zero_bit"),
    .forget (.name "pcm_sample_chroma"),
    .forget (.name "pcm_sample_luma"),
    .forget (.name "prev_intra4x4_pred_mode_flag"),
    .forget (.name "prev_intra8x8_pred_mode_flag"),
    .forget (.name "ref_idx_l"),
    .forget (.name "rem_intra4x4_pred_mode"),
    .forget (.name "rem_intra8x8_pred_mode"),
    .forget (.name "sub_mb_type"),
    .read (.name "mb_type") (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_mb_type" []) (.call "ue" []))),
    .block [
      .require (.before .not (.there (.at (.name "SliceOf") (.name "CurrMbAddr")))),
      .assign (.name "mb_type") .is (.call "type_of_slice" [.name "mb_type"]),
      .step (.call "begin_macroblock" []),
      .branch (.between .and (.between .gt (.name "mb_type") (.num 0)) (.between .lt (.name "mb_type") (.num 25)))
        (.block [
          .assign (.name "Intra16x16PredMode") .is (.at (.name "PredModeOfI") (.name "mb_type")),
          .assign (.name "CodedBlockPatternChroma") .is (.at (.name "ChromaOfI") (.name "mb_type")),
          .assign (.name "CodedBlockPatternLuma") .is (.at (.name "LumaOfI") (.name "mb_type"))]) .skip],
    .block [
      .branch (.between .eq (.name "mb_type") (.name "I_PCM"))
        (.step (.call "take_partition" [.num 3])) .skip],
    .assign (.name "transform_size_8x8_flag") .is (.num 0),
    .block [
      .assign (.at (.name "Has8x8Of") (.name "CurrMbAddr")) .is (.name "transform_size_8x8_flag")],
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
              (.block [
                .read (.name "transform_size_8x8_flag") (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_transform_size_8x8_flag" []) (.call "read_bits" [.num 1]))),
                .block [
                  .assign (.at (.name "Has8x8Of") (.name "CurrMbAddr")) .is (.name "transform_size_8x8_flag")]]) .skip,
            .step (.call "mb_pred" [.name "mb_type"])]),
        .branch (.between .ne (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_16x16"))
          (.block [
            .read (.name "coded_block_pattern") (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_coded_block_pattern" []) (.call "me" []))),
            .assign (.name "CodedBlockPatternChroma") .is (.between .over (.name "coded_block_pattern") (.num 16)),
            .assign (.name "CodedBlockPatternLuma") .is (.between .mod (.name "coded_block_pattern") (.num 16)),
            .branch (.between .and (.between .and (.between .and (.between .and (.between .gt (.name "CodedBlockPatternLuma") (.num 0)) (.name "transform_8x8_mode_flag")) (.between .ne (.name "mb_type") (.name "I_NxN"))) (.name "noSubMbPartSizeLessThan8x8Flag")) (.paren (.between .or (.between .ne (.name "mb_type") (.name "B_Direct_16x16")) (.name "direct_8x8_inference_flag"))))
              (.block [
                .read (.name "transform_size_8x8_flag") (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_transform_size_8x8_flag" []) (.call "read_bits" [.num 1]))),
                .block [
                  .assign (.at (.name "Has8x8Of") (.name "CurrMbAddr")) .is (.name "transform_size_8x8_flag")]]) .skip]) .skip,
        .branch (.between .or (.between .or (.between .gt (.name "CodedBlockPatternLuma") (.num 0)) (.between .gt (.name "CodedBlockPatternChroma") (.num 0))) (.between .eq (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_16x16")))
          (.block [
            .block [
              .step (.call "keep_patterns" [])],
            .read (.name "mb_qp_delta") (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_mb_qp_delta" []) (.call "se" []))),
            .assign (.name "QP_Y") .is (.between .minus (.paren (.between .mod (.paren (.between .plus (.between .plus (.between .plus (.name "QP_Y_PREV") (.name "mb_qp_delta")) (.num 52)) (.between .times (.num 2) (.name "QpBdOffset_Y")))) (.paren (.between .plus (.num 52) (.name "QpBdOffset_Y"))))) (.name "QpBdOffset_Y")),
            .assign (.name "QPprime_Y") .is (.between .plus (.name "QP_Y") (.name "QpBdOffset_Y")),
            .branch (.between .and (.between .eq (.name "qpprime_y_zero_transform_bypass_flag") (.num 1)) (.between .eq (.name "QPprime_Y") (.num 0)))
              (.block [
                .assign (.name "TransformBypassModeFlag") .is (.num 1)])
              (.block [
                .assign (.name "TransformBypassModeFlag") .is (.num 0)]),
            .block [
              .step (.call "take_partition" [.choice (.call "MbIsInter" [.name "CurrMbAddr"]) (.num 4) (.num 3)])],
            .step (.call "residual" [.num 0, .num 15])]) .skip])]

/-- H264 7.3.5.1, with what its words say. -/
def Meant.mb_pred : Function where
  name := "mb_pred"
  «section» := "7.3.5.1"
  parameters := ["mb_type"]
  body := [
    .forget (.name "intra_chroma_pred_mode"),
    .forget (.name "mvd_l"),
    .forget (.name "prev_intra4x4_pred_mode_flag"),
    .forget (.name "prev_intra8x8_pred_mode_flag"),
    .forget (.name "ref_idx_l"),
    .forget (.name "rem_intra4x4_pred_mode"),
    .forget (.name "rem_intra8x8_pred_mode"),
    .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .lt (.name "mbPartIdx") (.call "NumMbPart" [.name "mb_type"])) (.step (.after (.name "mbPartIdx") true))
      (.assign (.at (.at (.name "ref_idx_l") (.num 0)) (.name "mbPartIdx")) .is (.num 0)),
    .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .lt (.name "mbPartIdx") (.call "NumMbPart" [.name "mb_type"])) (.step (.after (.name "mbPartIdx") true))
      (.assign (.at (.at (.name "ref_idx_l") (.num 1)) (.name "mbPartIdx")) .is (.num 0)),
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

/-- H264 7.3.5.2, with what its words say. -/
def Meant.sub_mb_pred : Function where
  name := "sub_mb_pred"
  «section» := "7.3.5.2"
  parameters := ["mb_type"]
  body := [
    .forget (.name "mvd_l"),
    .forget (.name "ref_idx_l"),
    .forget (.name "sub_mb_type"),
    .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .lt (.name "mbPartIdx") (.num 4)) (.step (.after (.name "mbPartIdx") true))
      (.block [
        .read (.at (.name "sub_mb_type") (.name "mbPartIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_sub_mb_type" [.name "mbPartIdx"]) (.call "ue" []))),
        .block [
          .assign (.at (.name "sub_mb_type") (.name "mbPartIdx")) .is (.call "type_of_sub" [.at (.name "sub_mb_type") (.name "mbPartIdx")])]]),
    .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .lt (.name "mbPartIdx") (.num 4)) (.step (.after (.name "mbPartIdx") true))
      (.block [
        .assign (.at (.at (.name "ref_idx_l") (.num 0)) (.name "mbPartIdx")) .is (.num 0),
        .branch (.between .and (.between .and (.between .and (.paren (.between .or (.between .gt (.at (.name "num_ref_idx_l_active_minus1") (.num 0)) (.num 0)) (.between .ne (.name "mb_field_decoding_flag") (.name "field_pic_flag")))) (.between .ne (.name "mb_type") (.name "P_8x8ref0"))) (.between .ne (.at (.name "sub_mb_type") (.name "mbPartIdx")) (.name "B_Direct_8x8"))) (.between .ne (.call "SubMbPredMode" [.at (.name "sub_mb_type") (.name "mbPartIdx")]) (.name "Pred_L1")))
          (.read (.at (.at (.name "ref_idx_l") (.num 0)) (.name "mbPartIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_ref_idx_l" [.num 0, .name "mbPartIdx"]) (.call "te" [.call "range_of_ref_idx_l" [.num 0, .name "mbPartIdx"]])))) .skip]),
    .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .lt (.name "mbPartIdx") (.num 4)) (.step (.after (.name "mbPartIdx") true))
      (.block [
        .assign (.at (.at (.name "ref_idx_l") (.num 1)) (.name "mbPartIdx")) .is (.num 0),
        .branch (.between .and (.between .and (.paren (.between .or (.between .gt (.at (.name "num_ref_idx_l_active_minus1") (.num 1)) (.num 0)) (.between .ne (.name "mb_field_decoding_flag") (.name "field_pic_flag")))) (.between .ne (.at (.name "sub_mb_type") (.name "mbPartIdx")) (.name "B_Direct_8x8"))) (.between .ne (.call "SubMbPredMode" [.at (.name "sub_mb_type") (.name "mbPartIdx")]) (.name "Pred_L0")))
          (.read (.at (.at (.name "ref_idx_l") (.num 1)) (.name "mbPartIdx")) (some (.choice (.name "entropy_coding_mode_flag") (.call "ae_ref_idx_l" [.num 1, .name "mbPartIdx"]) (.call "te" [.call "range_of_ref_idx_l" [.num 1, .name "mbPartIdx"]])))) .skip]),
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

/-- H264 7.3.5.3, with what its words say. -/
def Meant.residual : Function where
  name := "residual"
  «section» := "7.3.5.3"
  parameters := ["startIdx", "endIdx"]
  body := [
    .branch (.before .not (.name "entropy_coding_mode_flag"))
      (.assign (.name "residual_block") .is (.name "residual_block_cavlc"))
      (.assign (.name "residual_block") .is (.name "residual_block_cabac")),
    .block [
      .assign (.name "LumaPlane") .is (.between .plus (.name "LumaPlane") (.num 1)),
      .assign (.name "BlockPlane") .is (.name "LumaPlane")],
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
            (.block [
              .block [
                .assign (.name "BlockKind") .is (.num 3),
                .assign (.name "BlockPlane") .is (.between .plus (.num 1) (.name "iCbCr")),
                .assign (.name "BlockIdx") .is (.num 0)],
              .step (.call "residual_block" [.at (.name "ChromaDCLevel") (.name "iCbCr"), .num 0, .between .minus (.between .times (.num 4) (.name "NumC8x8")) (.num 1), .between .times (.num 4) (.name "NumC8x8")])])
            (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.between .times (.num 4) (.name "NumC8x8"))) (.step (.after (.name "i") true))
              (.assign (.at (.at (.name "ChromaDCLevel") (.name "iCbCr")) (.name "i")) .is (.num 0)))),
        .forLoop (.assign (.name "iCbCr") .is (.num 0)) (.between .lt (.name "iCbCr") (.num 2)) (.step (.after (.name "iCbCr") true))
          (.forLoop (.assign (.name "i8x8") .is (.num 0)) (.between .lt (.name "i8x8") (.name "NumC8x8")) (.step (.after (.name "i8x8") true))
            (.forLoop (.assign (.name "i4x4") .is (.num 0)) (.between .lt (.name "i4x4") (.num 4)) (.step (.after (.name "i4x4") true))
              (.branch (.between .bitAnd (.name "CodedBlockPatternChroma") (.num 2))
                (.block [
                  .block [
                    .assign (.name "BlockKind") .is (.num 4),
                    .assign (.name "BlockPlane") .is (.between .plus (.num 1) (.name "iCbCr")),
                    .assign (.name "BlockIdx") .is (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4"))],
                  .step (.call "residual_block" [.at (.at (.name "ChromaACLevel") (.name "iCbCr")) (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4")), .call "Max" [.num 0, .between .minus (.name "startIdx") (.num 1)], .between .minus (.name "endIdx") (.num 1), .num 15])])
                (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 15)) (.step (.after (.name "i") true))
                  (.assign (.at (.at (.at (.name "ChromaACLevel") (.name "iCbCr")) (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4"))) (.name "i")) .is (.num 0))))))])
      (.branch (.between .eq (.name "ChromaArrayType") (.num 3))
        (.block [
          .block [
            .assign (.name "LumaPlane") .is (.between .plus (.name "LumaPlane") (.num 1)),
            .assign (.name "BlockPlane") .is (.name "LumaPlane")],
          .step (.call "residual_luma" [.name "i16x16DClevel", .name "i16x16AClevel", .name "level4x4", .name "level8x8", .name "startIdx", .name "endIdx"]),
          .assign (.at (.name "Intra16x16DCLevel_C") (.num 1)) .is (.name "i16x16DClevel"),
          .assign (.at (.name "Intra16x16ACLevel_C") (.num 1)) .is (.name "i16x16AClevel"),
          .assign (.at (.name "Level4x4_C") (.num 1)) .is (.name "level4x4"),
          .assign (.at (.name "Level8x8_C") (.num 1)) .is (.name "level8x8"),
          .block [
            .assign (.name "LumaPlane") .is (.between .plus (.name "LumaPlane") (.num 1)),
            .assign (.name "BlockPlane") .is (.name "LumaPlane")],
          .step (.call "residual_luma" [.name "i16x16DClevel", .name "i16x16AClevel", .name "level4x4", .name "level8x8", .name "startIdx", .name "endIdx"]),
          .assign (.at (.name "Intra16x16DCLevel_C") (.num 2)) .is (.name "i16x16DClevel"),
          .assign (.at (.name "Intra16x16ACLevel_C") (.num 2)) .is (.name "i16x16AClevel"),
          .assign (.at (.name "Level4x4_C") (.num 2)) .is (.name "level4x4"),
          .assign (.at (.name "Level8x8_C") (.num 2)) .is (.name "level8x8")]) .skip)]

/-- H264 7.3.5.3.1, with what its words say. -/
def Meant.residual_luma : Function where
  name := "residual_luma"
  «section» := "7.3.5.3.1"
  parameters := ["i16x16DClevel", "i16x16AClevel", "level4x4", "level8x8", "startIdx", "endIdx"]
  body := [
    .branch (.between .and (.between .eq (.name "startIdx") (.num 0)) (.between .eq (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_16x16")))
      (.block [
        .block [
          .assign (.name "BlockKind") .is (.num 0),
          .assign (.name "BlockIdx") .is (.num 0)],
        .step (.call "residual_block" [.name "i16x16DClevel", .num 0, .num 15, .num 16])]) .skip,
    .forLoop (.assign (.name "i8x8") .is (.num 0)) (.between .lt (.name "i8x8") (.num 4)) (.step (.after (.name "i8x8") true))
      (.branch (.between .or (.before .not (.name "transform_size_8x8_flag")) (.before .not (.name "entropy_coding_mode_flag")))
        (.forLoop (.assign (.name "i4x4") .is (.num 0)) (.between .lt (.name "i4x4") (.num 4)) (.step (.after (.name "i4x4") true))
          (.block [
            .branch (.between .bitAnd (.name "CodedBlockPatternLuma") (.paren (.between .left (.num 1) (.name "i8x8"))))
              (.branch (.between .eq (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_16x16"))
                (.block [
                  .block [
                    .assign (.name "BlockKind") .is (.num 1),
                    .assign (.name "BlockIdx") .is (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4"))],
                  .step (.call "residual_block" [.at (.name "i16x16AClevel") (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4")), .call "Max" [.num 0, .between .minus (.name "startIdx") (.num 1)], .between .minus (.name "endIdx") (.num 1), .num 15])])
                (.block [
                  .block [
                    .assign (.name "BlockKind") .is (.num 2),
                    .assign (.name "BlockIdx") .is (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4"))],
                  .step (.call "residual_block" [.at (.name "level4x4") (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4")), .name "startIdx", .name "endIdx", .num 16])]))
              (.branch (.between .eq (.call "MbPartPredMode" [.name "mb_type", .num 0]) (.name "Intra_16x16"))
                (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 15)) (.step (.after (.name "i") true))
                  (.assign (.at (.at (.name "i16x16AClevel") (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4"))) (.name "i")) .is (.num 0)))
                (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 16)) (.step (.after (.name "i") true))
                  (.assign (.at (.at (.name "level4x4") (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4"))) (.name "i")) .is (.num 0)))),
            .branch (.between .and (.before .not (.name "entropy_coding_mode_flag")) (.name "transform_size_8x8_flag"))
              (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 16)) (.step (.after (.name "i") true))
                (.assign (.at (.at (.name "level8x8") (.name "i8x8")) (.between .plus (.between .times (.num 4) (.name "i")) (.name "i4x4"))) .is (.at (.at (.name "level4x4") (.between .plus (.between .times (.name "i8x8") (.num 4)) (.name "i4x4"))) (.name "i")))) .skip]))
        (.branch (.between .bitAnd (.name "CodedBlockPatternLuma") (.paren (.between .left (.num 1) (.name "i8x8"))))
          (.block [
            .block [
              .assign (.name "BlockKind") .is (.num 5),
              .assign (.name "BlockIdx") .is (.between .times (.name "i8x8") (.num 4))],
            .step (.call "residual_block" [.at (.name "level8x8") (.name "i8x8"), .between .times (.num 4) (.name "startIdx"), .between .plus (.between .times (.num 4) (.name "endIdx")) (.num 3), .num 64])])
          (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 64)) (.step (.after (.name "i") true))
            (.assign (.at (.at (.name "level8x8") (.name "i8x8")) (.name "i")) .is (.num 0)))))]

/-- H264 7.3.5.3.2, with what its words say. -/
def Meant.residual_block_cavlc : Function where
  name := "residual_block_cavlc"
  «section» := "7.3.5.3.2"
  parameters := ["coeffLevel", "startIdx", "endIdx", "maxNumCoeff"]
  body := [
    .forget (.name "level_prefix"),
    .forget (.name "level_suffix"),
    .forget (.name "run_before"),
    .forget (.name "total_zeros"),
    .forget (.name "trailing_ones_sign_flag"),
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

/-- H264 7.3.5.3.3, with what its words say. -/
def Meant.residual_block_cabac : Function where
  name := "residual_block_cabac"
  «section» := "7.3.5.3.3"
  parameters := ["coeffLevel", "startIdx", "endIdx", "maxNumCoeff"]
  body := [
    .forget (.name "coeff_abs_level_minus1"),
    .forget (.name "coeff_sign_flag"),
    .forget (.name "last_significant_coeff_flag"),
    .forget (.name "significant_coeff_flag"),
    .assign (.name "coded_block_flag") .is (.num 1),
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

/-- H264 B.1.1, with what its words say. -/
def Meant.byte_stream_nal_unit : Function where
  name := "byte_stream_nal_unit"
  «section» := "B.1.1"
  parameters := ["NumBytesInNALunit"]
  body := [
    .forget (.name "emulation_prevention_three_byte"),
    .forget (.name "leading_zero_8bits"),
    .forget (.name "rbsp_byte"),
    .forget (.name "trailing_zero_8bits"),
    .forget (.name "zero_byte"),
    .whileLoop (.between .and (.between .ne (.call "next_bits" [.num 24]) (.num 1)) (.between .ne (.call "next_bits" [.num 32]) (.num 1)))
      (.read (.name "leading_zero_8bits") (some (.call "read_bits" [.num 8]))),
    .branch (.between .ne (.call "next_bits" [.num 24]) (.num 1))
      (.read (.name "zero_byte") (some (.call "read_bits" [.num 8]))) .skip,
    .read (.name "start_code_prefix_one_3bytes") (some (.call "read_bits" [.num 24])),
    .step (.call "nal_unit" [.name "NumBytesInNALunit"]),
    .whileLoop (.between .and (.between .and (.call "more_data_in_byte_stream" []) (.between .ne (.call "next_bits" [.num 24]) (.num 1))) (.between .ne (.call "next_bits" [.num 32]) (.num 1)))
      (.read (.name "trailing_zero_8bits") (some (.call "read_bits" [.num 8])))]

/-- H264 D.1.1, with what its words say. -/
def Meant.sei_payload : Function where
  name := "sei_payload"
  «section» := "D.1.1"
  parameters := ["payloadType", "payloadSize"]
  body := [
    .forget (.name "accurate_statistics_flag"),
    .forget (.name "adaptive_ref_pic_marking_mode_flag"),
    .forget (.name "additional_extension_flag"),
    .forget (.name "ambient_illuminance"),
    .forget (.name "ambient_light_x"),
    .forget (.name "ambient_light_y"),
    .forget (.name "anticlockwise_rotation"),
    .forget (.name "average_bit_rate"),
    .forget (.name "average_frame_rate"),
    .forget (.name "average_rate_flag"),
    .forget (.name "bit_equal_to_one"),
    .forget (.name "bit_equal_to_zero"),
    .forget (.name "blending_mode_id"),
    .forget (.name "bottom_gb_height"),
    .forget (.name "broken_link_flag"),
    .forget (.name "byte_alignment_bit_equal_to_one"),
    .forget (.name "camera_iso_speed_idc"),
    .forget (.name "camera_iso_speed_value"),
    .forget (.name "ccv_avg_luminance_value"),
    .forget (.name "ccv_avg_luminance_value_present_flag"),
    .forget (.name "ccv_cancel_flag"),
    .forget (.name "ccv_max_luminance_value"),
    .forget (.name "ccv_max_luminance_value_present_flag"),
    .forget (.name "ccv_min_luminance_value"),
    .forget (.name "ccv_min_luminance_value_present_flag"),
    .forget (.name "ccv_persistence_flag"),
    .forget (.name "ccv_primaries_present_flag"),
    .forget (.name "ccv_primaries_x"),
    .forget (.name "ccv_primaries_y"),
    .forget (.name "ccv_reserved_zero_2bits"),
    .forget (.name "changing_slice_group_idc"),
    .forget (.name "clock_timestamp_flag"),
    .forget (.name "cmp_cancel_flag"),
    .forget (.name "cmp_persistence_flag"),
    .forget (.name "cnt_dropped_flag"),
    .forget (.name "coded_data_bit_depth"),
    .forget (.name "coded_pivot_value"),
    .forget (.name "colour_remap_cancel_flag"),
    .forget (.name "colour_remap_coeffs"),
    .forget (.name "colour_remap_full_range_flag"),
    .forget (.name "colour_remap_id"),
    .forget (.name "colour_remap_input_bit_depth"),
    .forget (.name "colour_remap_matrix_coefficients"),
    .forget (.name "colour_remap_matrix_present_flag"),
    .forget (.name "colour_remap_output_bit_depth"),
    .forget (.name "colour_remap_primaries"),
    .forget (.name "colour_remap_repetition_period"),
    .forget (.name "colour_remap_transfer_function"),
    .forget (.name "colour_remap_video_signal_info_present_flag"),
    .forget (.name "comp_model_present_flag"),
    .forget (.name "comp_model_value"),
    .forget (.name "constituent_picture_matching_flag"),
    .forget (.name "content_interpretation_type"),
    .forget (.name "counting_type"),
    .forget (.name "cpb_removal_delay"),
    .forget (.name "ct_type"),
    .forget (.name "current_frame_is_frame0_flag"),
    .forget (.name "current_frame_is_left_view_flag"),
    .forget (.name "deblocking_display_preference_cancel_flag"),
    .forget (.name "deblocking_display_preference_repetition_period"),
    .forget (.name "dec_frame_buffering_constraint_flag"),
    .forget (.name "delta_spare_frame_num"),
    .forget (.name "difference_of_pic_nums_minus1"),
    .forget (.name "discontinuity_flag"),
    .forget (.name "display_orientation_cancel_flag"),
    .forget (.name "display_orientation_extension_flag"),
    .forget (.name "display_orientation_repetition_period"),
    .forget (.name "display_primaries_x"),
    .forget (.name "display_primaries_y"),
    .forget (.name "display_prior_to_deblocking_preferred_flag"),
    .forget (.name "dpb_output_delay"),
    .forget (.name "duration_flag"),
    .forget (.name "exact_match_flag"),
    .forget (.name "exact_sample_value_match_flag"),
    .forget (.name "exposure_compensation_value_denom_idc"),
    .forget (.name "exposure_compensation_value_numerator"),
    .forget (.name "exposure_compensation_value_sign_flag"),
    .forget (.name "exposure_index_idc"),
    .forget (.name "exposure_index_value"),
    .forget (.name "extended_range_white_level"),
    .forget (.name "extended_white_level_luma_code_value"),
    .forget (.name "ff_byte"),
    .forget (.name "field_views_flag"),
    .forget (.name "film_grain_characteristics_cancel_flag"),
    .forget (.name "film_grain_characteristics_repetition_period"),
    .forget (.name "film_grain_model_id"),
    .forget (.name "filter_hint_size_x"),
    .forget (.name "filter_hint_size_y"),
    .forget (.name "filter_hint_type"),
    .forget (.name "filter_hint_value"),
    .forget (.name "first_ref_pic_flag"),
    .forget (.name "fixed_shutter_interval_within_cvs_flag"),
    .forget (.name "frame0_flipped_flag"),
    .forget (.name "frame0_grid_position_x"),
    .forget (.name "frame0_grid_position_y"),
    .forget (.name "frame0_self_contained_flag"),
    .forget (.name "frame1_grid_position_x"),
    .forget (.name "frame1_grid_position_y"),
    .forget (.name "frame1_self_contained_flag"),
    .forget (.name "frame_packing_arrangement_cancel_flag"),
    .forget (.name "frame_packing_arrangement_extension_flag"),
    .forget (.name "frame_packing_arrangement_id"),
    .forget (.name "frame_packing_arrangement_repetition_period"),
    .forget (.name "frame_packing_arrangement_reserved_byte"),
    .forget (.name "frame_packing_arrangement_type"),
    .forget (.name "full_frame_freeze_repetition_period"),
    .forget (.name "full_timestamp_flag"),
    .forget (.name "gb_not_used_for_pred_flag"),
    .forget (.name "gb_type"),
    .forget (.name "guard_band_flag"),
    .forget (.name "hor_flip"),
    .forget (.name "hours_flag"),
    .forget (.name "hours_value"),
    .forget (.name "initial_cpb_removal_delay"),
    .forget (.name "initial_cpb_removal_delay_offset"),
    .forget (.name "intensity_interval_lower_bound"),
    .forget (.name "intensity_interval_upper_bound"),
    .forget (.name "itu_t_t35_country_code"),
    .forget (.name "itu_t_t35_country_code_extension_byte"),
    .forget (.name "itu_t_t35_payload_byte"),
    .forget (.name "last_pic_flag"),
    .forget (.name "leading_non_ref_pic_flag"),
    .forget (.name "left_gb_width"),
    .forget (.name "left_view_self_contained_flag"),
    .forget (.name "log2_matrix_denom"),
    .forget (.name "log2_scale_factor"),
    .forget (.name "long_term_frame_idx"),
    .forget (.name "long_term_pic_num"),
    .forget (.name "long_term_reference_flag"),
    .forget (.name "manifest_num_sei_msg_types"),
    .forget (.name "manifest_sei_description"),
    .forget (.name "manifest_sei_payload_type"),
    .forget (.name "max_content_light_level"),
    .forget (.name "max_display_mastering_luminance"),
    .forget (.name "max_long_term_frame_idx_plus1"),
    .forget (.name "max_pic_average_light_level"),
    .forget (.name "max_value"),
    .forget (.name "memory_management_control_operation"),
    .forget (.name "min_display_mastering_luminance"),
    .forget (.name "min_value"),
    .forget (.name "minutes_flag"),
    .forget (.name "minutes_value"),
    .forget (.name "n_frames"),
    .forget (.name "next_frame_is_second_view_flag"),
    .forget (.name "no_output_of_prior_pics_flag"),
    .forget (.name "nominal_black_level_luma_code_value"),
    .forget (.name "nominal_white_level_luma_code_value"),
    .forget (.name "nuit_field_based_flag"),
    .forget (.name "num_bits_in_prefix_indication_minus1"),
    .forget (.name "num_intensity_intervals_minus1"),
    .forget (.name "num_model_values_minus1"),
    .forget (.name "num_packed_regions"),
    .forget (.name "num_pivots"),
    .forget (.name "num_referenced_subseqs"),
    .forget (.name "num_refinement_steps_minus1"),
    .forget (.name "num_sei_prefix_indications_minus1"),
    .forget (.name "num_slice_groups_in_set_minus1"),
    .forget (.name "num_spare_pics_minus1"),
    .forget (.name "num_sub_seq_layers_minus1"),
    .forget (.name "omni_viewport_azimuth_centre"),
    .forget (.name "omni_viewport_cancel_flag"),
    .forget (.name "omni_viewport_cnt_minus1"),
    .forget (.name "omni_viewport_elevation_centre"),
    .forget (.name "omni_viewport_hor_range"),
    .forget (.name "omni_viewport_id"),
    .forget (.name "omni_viewport_persistence_flag"),
    .forget (.name "omni_viewport_tilt_centre"),
    .forget (.name "omni_viewport_ver_range"),
    .forget (.name "original_bottom_field_flag"),
    .forget (.name "original_field_pic_flag"),
    .forget (.name "original_frame_num"),
    .forget (.name "original_idr_flag"),
    .forget (.name "packed_picture_height"),
    .forget (.name "packed_picture_width"),
    .forget (.name "packed_region_height"),
    .forget (.name "packed_region_left"),
    .forget (.name "packed_region_top"),
    .forget (.name "packed_region_width"),
    .forget (.name "pan_scan_cnt_minus1"),
    .forget (.name "pan_scan_rect_bottom_offset"),
    .forget (.name "pan_scan_rect_cancel_flag"),
    .forget (.name "pan_scan_rect_flag"),
    .forget (.name "pan_scan_rect_id"),
    .forget (.name "pan_scan_rect_left_offset"),
    .forget (.name "pan_scan_rect_repetition_period"),
    .forget (.name "pan_scan_rect_right_offset"),
    .forget (.name "pan_scan_rect_top_offset"),
    .forget (.name "pic_struct"),
    .forget (.name "pitch_rotation"),
    .forget (.name "post_lut_coded_value"),
    .forget (.name "post_lut_num_val_minus1"),
    .forget (.name "post_lut_target_value"),
    .forget (.name "pre_lut_coded_value"),
    .forget (.name "pre_lut_num_val_minus1"),
    .forget (.name "pre_lut_target_value"),
    .forget (.name "preferred_transfer_characteristics"),
    .forget (.name "prefix_sei_payload_type"),
    .forget (.name "progressive_refinement_id"),
    .forget (.name "proj_picture_height"),
    .forget (.name "proj_picture_width"),
    .forget (.name "proj_region_height"),
    .forget (.name "proj_region_left"),
    .forget (.name "proj_region_top"),
    .forget (.name "proj_region_width"),
    .forget (.name "quincunx_sampling_flag"),
    .forget (.name "recovery_frame_cnt"),
    .forget (.name "ref_screen_luminance_white"),
    .forget (.name "ref_sub_seq_direction"),
    .forget (.name "ref_sub_seq_id"),
    .forget (.name "ref_sub_seq_layer_num"),
    .forget (.name "reserved_sei_message_payload_byte"),
    .forget (.name "right_gb_width"),
    .forget (.name "right_view_self_contained_flag"),
    .forget (.name "roll_rotation"),
    .forget (.name "rwp_cancel_flag"),
    .forget (.name "rwp_gb_reserved_zero_3bits"),
    .forget (.name "rwp_persistence_flag"),
    .forget (.name "rwp_reserved_zero_4bits"),
    .forget (.name "rwp_reserved_zero_5bits"),
    .forget (.name "scene_id"),
    .forget (.name "scene_info_present_flag"),
    .forget (.name "scene_transition_type"),
    .forget (.name "second_scene_id"),
    .forget (.name "seconds_flag"),
    .forget (.name "seconds_value"),
    .forget (.name "sei_prefix_data_bit"),
    .forget (.name "sei_reserved_payload_extension_data"),
    .forget (.name "separate_colour_description_present_flag"),
    .forget (.name "seq_parameter_set_id"),
    .forget (.name "shutter_interval_info_present_flag"),
    .forget (.name "sigmoid_midpoint"),
    .forget (.name "sigmoid_width"),
    .forget (.name "sii_max_sub_layers_minus1"),
    .forget (.name "sii_num_units_in_shutter_interval"),
    .forget (.name "sii_sub_layer_idx"),
    .forget (.name "sii_time_scale"),
    .forget (.name "slice_group_id"),
    .forget (.name "snapshot_id"),
    .forget (.name "spare_area_idc"),
    .forget (.name "spare_bottom_field_flag"),
    .forget (.name "spare_field_flag"),
    .forget (.name "spare_unit_flag"),
    .forget (.name "spatial_flipping_flag"),
    .forget (.name "sphere_rotation_cancel_flag"),
    .forget (.name "sphere_rotation_persistence_flag"),
    .forget (.name "sphere_rotation_reserved_zero_6bits"),
    .forget (.name "start_of_coded_interval"),
    .forget (.name "sub_layer_num_units_in_shutter_interval"),
    .forget (.name "sub_seq_duration"),
    .forget (.name "sub_seq_frame_num"),
    .forget (.name "sub_seq_frame_num_flag"),
    .forget (.name "sub_seq_id"),
    .forget (.name "sub_seq_layer_num"),
    .forget (.name "target_bit_depth"),
    .forget (.name "target_bottom_field_flag"),
    .forget (.name "target_frame_num"),
    .forget (.name "target_pivot_value"),
    .forget (.name "time_offset"),
    .forget (.name "tone_map_cancel_flag"),
    .forget (.name "tone_map_id"),
    .forget (.name "tone_map_model_id"),
    .forget (.name "tone_map_repetition_period"),
    .forget (.name "top_field_is_left_view_flag"),
    .forget (.name "top_gb_height"),
    .forget (.name "transform_type"),
    .forget (.name "user_data_payload_byte"),
    .forget (.name "uuid_iso_iec_11578"),
    .forget (.name "ver_flip"),
    .forget (.name "white_point_x"),
    .forget (.name "white_point_y"),
    .forget (.name "yaw_rotation"),
    .forget (.name "zero_run_length"),
    .assign (.name "SeiExtensionBitsPresentFlag") .is (.num 0),
    .assign (.name "film_grain_bit_depth_luma_minus8") .is (.name "bit_depth_luma_minus8"),
    .assign (.name "film_grain_bit_depth_chroma_minus8") .is (.name "bit_depth_chroma_minus8"),
    .assign (.name "film_grain_full_range_flag") .is (.name "video_full_range_flag"),
    .assign (.name "film_grain_colour_primaries") .is (.name "colour_primaries"),
    .assign (.name "film_grain_transfer_characteristics") .is (.name "transfer_characteristics"),
    .assign (.name "film_grain_matrix_coefficients") .is (.name "matrix_coefficients"),
    .branch (.between .eq (.name "payloadType") (.num 0))
      (.step (.call "buffering_period" [.name "payloadSize"]))
      (.branch (.between .eq (.name "payloadType") (.num 1))
        (.step (.call "pic_timing" [.name "payloadSize"]))
        (.branch (.between .eq (.name "payloadType") (.num 2))
          (.step (.call "pan_scan_rect" [.name "payloadSize"]))
          (.branch (.between .eq (.name "payloadType") (.num 3))
            (.step (.call "filler_payload" [.name "payloadSize"]))
            (.branch (.between .eq (.name "payloadType") (.num 4))
              (.step (.call "user_data_registered_itu_t_t35" [.name "payloadSize"]))
              (.branch (.between .eq (.name "payloadType") (.num 5))
                (.step (.call "user_data_unregistered" [.name "payloadSize"]))
                (.branch (.between .eq (.name "payloadType") (.num 6))
                  (.step (.call "recovery_point" [.name "payloadSize"]))
                  (.branch (.between .eq (.name "payloadType") (.num 7))
                    (.step (.call "dec_ref_pic_marking_repetition" [.name "payloadSize"]))
                    (.branch (.between .eq (.name "payloadType") (.num 8))
                      (.step (.call "spare_pic" [.name "payloadSize"]))
                      (.branch (.between .eq (.name "payloadType") (.num 9))
                        (.step (.call "scene_info" [.name "payloadSize"]))
                        (.branch (.between .eq (.name "payloadType") (.num 10))
                          (.step (.call "sub_seq_info" [.name "payloadSize"]))
                          (.branch (.between .eq (.name "payloadType") (.num 11))
                            (.step (.call "sub_seq_layer_characteristics" [.name "payloadSize"]))
                            (.branch (.between .eq (.name "payloadType") (.num 12))
                              (.step (.call "sub_seq_characteristics" [.name "payloadSize"]))
                              (.branch (.between .eq (.name "payloadType") (.num 13))
                                (.step (.call "full_frame_freeze" [.name "payloadSize"]))
                                (.branch (.between .eq (.name "payloadType") (.num 14))
                                  (.step (.call "full_frame_freeze_release" [.name "payloadSize"]))
                                  (.branch (.between .eq (.name "payloadType") (.num 15))
                                    (.step (.call "full_frame_snapshot" [.name "payloadSize"]))
                                    (.branch (.between .eq (.name "payloadType") (.num 16))
                                      (.step (.call "progressive_refinement_segment_start" [.name "payloadSize"]))
                                      (.branch (.between .eq (.name "payloadType") (.num 17))
                                        (.step (.call "progressive_refinement_segment_end" [.name "payloadSize"]))
                                        (.branch (.between .eq (.name "payloadType") (.num 18))
                                          (.step (.call "motion_constrained_slice_group_set" [.name "payloadSize"]))
                                          (.branch (.between .eq (.name "payloadType") (.num 19))
                                            (.step (.call "film_grain_characteristics" [.name "payloadSize"]))
                                            (.branch (.between .eq (.name "payloadType") (.num 20))
                                              (.step (.call "deblocking_filter_display_preference" [.name "payloadSize"]))
                                              (.branch (.between .eq (.name "payloadType") (.num 21))
                                                (.step (.call "stereo_video_info" [.name "payloadSize"]))
                                                (.branch (.between .eq (.name "payloadType") (.num 22))
                                                  (.step (.call "post_filter_hint" [.name "payloadSize"]))
                                                  (.branch (.between .eq (.name "payloadType") (.num 23))
                                                    (.step (.call "tone_mapping_info" [.name "payloadSize"]))
                                                    (.branch (.between .eq (.name "payloadType") (.num 24))
                                                      (.step (.call "scalability_info" [.name "payloadSize"]))
                                                      (.branch (.between .eq (.name "payloadType") (.num 25))
                                                        (.step (.call "sub_pic_scalable_layer" [.name "payloadSize"]))
                                                        (.branch (.between .eq (.name "payloadType") (.num 26))
                                                          (.step (.call "non_required_layer_rep" [.name "payloadSize"]))
                                                          (.branch (.between .eq (.name "payloadType") (.num 27))
                                                            (.step (.call "priority_layer_info" [.name "payloadSize"]))
                                                            (.branch (.between .eq (.name "payloadType") (.num 28))
                                                              (.step (.call "layers_not_present" [.name "payloadSize"]))
                                                              (.branch (.between .eq (.name "payloadType") (.num 29))
                                                                (.step (.call "layer_dependency_change" [.name "payloadSize"]))
                                                                (.branch (.between .eq (.name "payloadType") (.num 30))
                                                                  (.step (.call "scalable_nesting" [.name "payloadSize"]))
                                                                  (.branch (.between .eq (.name "payloadType") (.num 31))
                                                                    (.step (.call "base_layer_temporal_hrd" [.name "payloadSize"]))
                                                                    (.branch (.between .eq (.name "payloadType") (.num 32))
                                                                      (.step (.call "quality_layer_integrity_check" [.name "payloadSize"]))
                                                                      (.branch (.between .eq (.name "payloadType") (.num 33))
                                                                        (.step (.call "redundant_pic_property" [.name "payloadSize"]))
                                                                        (.branch (.between .eq (.name "payloadType") (.num 34))
                                                                          (.step (.call "tl0_dep_rep_index" [.name "payloadSize"]))
                                                                          (.branch (.between .eq (.name "payloadType") (.num 35))
                                                                            (.step (.call "tl_switching_point" [.name "payloadSize"]))
                                                                            (.branch (.between .eq (.name "payloadType") (.num 36))
                                                                              (.step (.call "parallel_decoding_info" [.name "payloadSize"]))
                                                                              (.branch (.between .eq (.name "payloadType") (.num 37))
                                                                                (.step (.call "mvc_scalable_nesting" [.name "payloadSize"]))
                                                                                (.branch (.between .eq (.name "payloadType") (.num 38))
                                                                                  (.step (.call "view_scalability_info" [.name "payloadSize"]))
                                                                                  (.branch (.between .eq (.name "payloadType") (.num 39))
                                                                                    (.step (.call "multiview_scene_info" [.name "payloadSize"]))
                                                                                    (.branch (.between .eq (.name "payloadType") (.num 40))
                                                                                      (.step (.call "multiview_acquisition_info" [.name "payloadSize"]))
                                                                                      (.branch (.between .eq (.name "payloadType") (.num 41))
                                                                                        (.step (.call "non_required_view_component" [.name "payloadSize"]))
                                                                                        (.branch (.between .eq (.name "payloadType") (.num 42))
                                                                                          (.step (.call "view_dependency_change" [.name "payloadSize"]))
                                                                                          (.branch (.between .eq (.name "payloadType") (.num 43))
                                                                                            (.step (.call "operation_points_not_present" [.name "payloadSize"]))
                                                                                            (.branch (.between .eq (.name "payloadType") (.num 44))
                                                                                              (.step (.call "base_view_temporal_hrd" [.name "payloadSize"]))
                                                                                              (.branch (.between .eq (.name "payloadType") (.num 45))
                                                                                                (.step (.call "frame_packing_arrangement" [.name "payloadSize"]))
                                                                                                (.branch (.between .eq (.name "payloadType") (.num 46))
                                                                                                  (.step (.call "multiview_view_position" [.name "payloadSize"]))
                                                                                                  (.branch (.between .eq (.name "payloadType") (.num 47))
                                                                                                    (.step (.call "display_orientation" [.name "payloadSize"]))
                                                                                                    (.branch (.between .eq (.name "payloadType") (.num 48))
                                                                                                      (.step (.call "mvcd_scalable_nesting" [.name "payloadSize"]))
                                                                                                      (.branch (.between .eq (.name "payloadType") (.num 49))
                                                                                                        (.step (.call "mvcd_view_scalability_info" [.name "payloadSize"]))
                                                                                                        (.branch (.between .eq (.name "payloadType") (.num 50))
                                                                                                          (.step (.call "depth_representation_info" [.name "payloadSize"]))
                                                                                                          (.branch (.between .eq (.name "payloadType") (.num 51))
                                                                                                            (.step (.call "three_dimensional_reference_displays_info" [.name "payloadSize"]))
                                                                                                            (.branch (.between .eq (.name "payloadType") (.num 52))
                                                                                                              (.step (.call "depth_timing" [.name "payloadSize"]))
                                                                                                              (.branch (.between .eq (.name "payloadType") (.num 53))
                                                                                                                (.step (.call "depth_sampling_info" [.name "payloadSize"]))
                                                                                                                (.branch (.between .eq (.name "payloadType") (.num 54))
                                                                                                                  (.step (.call "constrained_depth_parameter_set_identifier" [.name "payloadSize"]))
                                                                                                                  (.branch (.between .eq (.name "payloadType") (.num 56))
                                                                                                                    (.step (.call "green_metadata" [.name "payloadSize"]))
                                                                                                                    (.branch (.between .eq (.name "payloadType") (.num 64))
                                                                                                                      (.step (.call "film_grain_characteristics" [.name "payloadSize"]))
                                                                                                                      (.branch (.between .eq (.name "payloadType") (.num 65))
                                                                                                                        (.step (.call "nn_post_filter_activation" [.name "payloadSize"]))
                                                                                                                        (.branch (.between .eq (.name "payloadType") (.num 137))
                                                                                                                          (.step (.call "mastering_display_colour_volume" [.name "payloadSize"]))
                                                                                                                          (.branch (.between .eq (.name "payloadType") (.num 142))
                                                                                                                            (.step (.call "colour_remapping_info" [.name "payloadSize"]))
                                                                                                                            (.branch (.between .eq (.name "payloadType") (.num 144))
                                                                                                                              (.step (.call "content_light_level_info" [.name "payloadSize"]))
                                                                                                                              (.branch (.between .eq (.name "payloadType") (.num 147))
                                                                                                                                (.step (.call "alternative_transfer_characteristics" [.name "payloadSize"]))
                                                                                                                                (.branch (.between .eq (.name "payloadType") (.num 148))
                                                                                                                                  (.step (.call "ambient_viewing_environment" [.name "payloadSize"]))
                                                                                                                                  (.branch (.between .eq (.name "payloadType") (.num 149))
                                                                                                                                    (.step (.call "content_colour_volume" [.name "payloadSize"]))
                                                                                                                                    (.branch (.between .eq (.name "payloadType") (.num 150))
                                                                                                                                      (.step (.call "equirectangular_projection" [.name "payloadSize"]))
                                                                                                                                      (.branch (.between .eq (.name "payloadType") (.num 151))
                                                                                                                                        (.step (.call "cubemap_projection" [.name "payloadSize"]))
                                                                                                                                        (.branch (.between .eq (.name "payloadType") (.num 154))
                                                                                                                                          (.step (.call "sphere_rotation" [.name "payloadSize"]))
                                                                                                                                          (.branch (.between .eq (.name "payloadType") (.num 155))
                                                                                                                                            (.step (.call "regionwise_packing" [.name "payloadSize"]))
                                                                                                                                            (.branch (.between .eq (.name "payloadType") (.num 156))
                                                                                                                                              (.step (.call "omni_viewport" [.name "payloadSize"]))
                                                                                                                                              (.branch (.between .eq (.name "payloadType") (.num 181))
                                                                                                                                                (.step (.call "alternative_depth_info" [.name "payloadSize"]))
                                                                                                                                                (.branch (.between .eq (.name "payloadType") (.num 200))
                                                                                                                                                  (.step (.call "sei_manifest" [.name "payloadSize"]))
                                                                                                                                                  (.branch (.between .eq (.name "payloadType") (.num 201))
                                                                                                                                                    (.step (.call "sei_prefix_indication" [.name "payloadSize"]))
                                                                                                                                                    (.branch (.between .eq (.name "payloadType") (.num 202))
                                                                                                                                                      (.step (.call "annotated_regions" [.name "payloadSize"]))
                                                                                                                                                      (.branch (.between .eq (.name "payloadType") (.num 205))
                                                                                                                                                        (.step (.call "shutter_interval_info" [.name "payloadSize"]))
                                                                                                                                                        (.branch (.between .eq (.name "payloadType") (.num 210))
                                                                                                                                                          (.step (.call "nn_post_filter_characteristics" [.name "payloadSize"]))
                                                                                                                                                          (.branch (.between .eq (.name "payloadType") (.num 211))
                                                                                                                                                            (.step (.call "nn_post_filter_activation" [.name "payloadSize"]))
                                                                                                                                                            (.branch (.between .eq (.name "payloadType") (.num 212))
                                                                                                                                                              (.step (.call "phase_indication" [.name "payloadSize"]))
                                                                                                                                                              (.branch (.between .eq (.name "payloadType") (.num 213))
                                                                                                                                                                (.step (.call "sei_processing_order" [.name "payloadSize"]))
                                                                                                                                                                (.branch (.between .eq (.name "payloadType") (.num 214))
                                                                                                                                                                  (.step (.call "processing_order_nesting" [.name "payloadSize"]))
                                                                                                                                                                  (.branch (.between .eq (.name "payloadType") (.num 215))
                                                                                                                                                                    (.step (.call "encoder_optimization_info" [.name "payloadSize"]))
                                                                                                                                                                    (.branch (.between .eq (.name "payloadType") (.num 216))
                                                                                                                                                                      (.step (.call "source_picture_timing_info" [.name "payloadSize"]))
                                                                                                                                                                      (.branch (.between .eq (.name "payloadType") (.num 218))
                                                                                                                                                                        (.step (.call "modality_info" [.name "payloadSize"]))
                                                                                                                                                                        (.branch (.between .eq (.name "payloadType") (.num 220))
                                                                                                                                                                          (.step (.call "digitally_signed_content_initialization" [.name "payloadSize"]))
                                                                                                                                                                          (.branch (.between .eq (.name "payloadType") (.num 221))
                                                                                                                                                                            (.step (.call "digitally_signed_content_selection" [.name "payloadSize"]))
                                                                                                                                                                            (.branch (.between .eq (.name "payloadType") (.num 222))
                                                                                                                                                                              (.step (.call "digitally_signed_content_verification" [.name "payloadSize"]))
                                                                                                                                                                              (.branch (.between .eq (.name "payloadType") (.num 223))
                                                                                                                                                                                (.step (.call "generative_face_video" [.name "payloadSize"]))
                                                                                                                                                                                (.branch (.between .eq (.name "payloadType") (.num 224))
                                                                                                                                                                                  (.step (.call "generative_enhancement_face_video" [.name "payloadSize"]))
                                                                                                                                                                                  (.branch (.between .eq (.name "payloadType") (.num 225))
                                                                                                                                                                                    (.step (.call "ai_usage_restrictions_request" [.name "payloadSize"]))
                                                                                                                                                                                    (.step (.call "reserved_sei_message" [.name "payloadSize"]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))),
    .branch (.between .eq (.call "SeiExtensiblePayloadType" [.name "payloadType"]) (.num 0))
      (.block [
        .branch (.before .not (.call "byte_aligned" []))
          (.read (.name "bit_equal_to_one") (some (.call "read_bits" [.num 1]))) .skip])
      (.branch (.between .or (.name "SeiExtensionBitsPresentFlag") (.call "more_data_in_payload" []))
        (.block [
          .branch (.call "payload_extension_present" [])
            (.read (.name "sei_reserved_payload_extension_data") (some (.call "read_bits" [.call "bits_of_sei_reserved_payload_extension_data" []]))) .skip,
          .read (.name "bit_equal_to_one") (some (.call "read_bits" [.num 1]))]) .skip),
    .whileLoop (.before .not (.call "byte_aligned" []))
      (.read (.name "bit_equal_to_zero") (some (.call "read_bits" [.num 1])))]

/-- H264 D.1.2, with what its words say. -/
def Meant.buffering_period : Function where
  name := "buffering_period"
  «section» := "D.1.2"
  parameters := ["payloadSize"]
  body := [
    .forget (.name "initial_cpb_removal_delay"),
    .forget (.name "initial_cpb_removal_delay_offset"),
    .read (.name "seq_parameter_set_id") (some (.call "ue" [])),
    .block [
      .assign (.name "Is_Vcl_Set") .is (.before .not (.name "NalHrdBpPresentFlag"))],
    .branch (.name "NalHrdBpPresentFlag")
      (.forLoop (.assign (.name "SchedSelIdx") .is (.num 0)) (.between .le (.name "SchedSelIdx") (.name "LastNalBuffer")) (.step (.after (.name "SchedSelIdx") true))
        (.block [
          .read (.at (.name "initial_cpb_removal_delay") (.name "SchedSelIdx")) (some (.call "read_bits" [.call "bits_of_initial_cpb_removal_delay" [.name "SchedSelIdx"]])),
          .block [
            .branch (.name "Is_Vcl_Set")
              (.assign (.at (.name "VclDelay") (.name "SchedSelIdx")) .is (.at (.name "initial_cpb_removal_delay") (.name "SchedSelIdx")))
              (.assign (.at (.name "NalDelay") (.name "SchedSelIdx")) .is (.at (.name "initial_cpb_removal_delay") (.name "SchedSelIdx")))],
          .read (.at (.name "initial_cpb_removal_delay_offset") (.name "SchedSelIdx")) (some (.call "read_bits" [.call "bits_of_initial_cpb_removal_delay_offset" [.name "SchedSelIdx"]])),
          .block [
            .branch (.name "Is_Vcl_Set")
              (.assign (.at (.name "VclOffset") (.name "SchedSelIdx")) .is (.at (.name "initial_cpb_removal_delay_offset") (.name "SchedSelIdx")))
              (.assign (.at (.name "NalOffset") (.name "SchedSelIdx")) .is (.at (.name "initial_cpb_removal_delay_offset") (.name "SchedSelIdx"))),
            .branch (.between .eq (.name "SchedSelIdx") (.name "LastNalBuffer"))
              (.assign (.name "Is_Vcl_Set") .is (.num 1)) .skip]])) .skip,
    .branch (.name "VclHrdBpPresentFlag")
      (.forLoop (.assign (.name "SchedSelIdx") .is (.num 0)) (.between .le (.name "SchedSelIdx") (.name "LastVclBuffer")) (.step (.after (.name "SchedSelIdx") true))
        (.block [
          .read (.at (.name "initial_cpb_removal_delay") (.name "SchedSelIdx")) (some (.call "read_bits" [.call "bits_of_initial_cpb_removal_delay" [.name "SchedSelIdx"]])),
          .block [
            .branch (.name "Is_Vcl_Set")
              (.assign (.at (.name "VclDelay") (.name "SchedSelIdx")) .is (.at (.name "initial_cpb_removal_delay") (.name "SchedSelIdx")))
              (.assign (.at (.name "NalDelay") (.name "SchedSelIdx")) .is (.at (.name "initial_cpb_removal_delay") (.name "SchedSelIdx")))],
          .read (.at (.name "initial_cpb_removal_delay_offset") (.name "SchedSelIdx")) (some (.call "read_bits" [.call "bits_of_initial_cpb_removal_delay_offset" [.name "SchedSelIdx"]])),
          .block [
            .branch (.name "Is_Vcl_Set")
              (.assign (.at (.name "VclOffset") (.name "SchedSelIdx")) .is (.at (.name "initial_cpb_removal_delay_offset") (.name "SchedSelIdx")))
              (.assign (.at (.name "NalOffset") (.name "SchedSelIdx")) .is (.at (.name "initial_cpb_removal_delay_offset") (.name "SchedSelIdx"))),
            .branch (.between .eq (.name "SchedSelIdx") (.name "LastNalBuffer"))
              (.assign (.name "Is_Vcl_Set") .is (.num 1)) .skip]])) .skip]

/-- H264 D.1.3, with what its words say. -/
def Meant.pic_timing : Function where
  name := "pic_timing"
  «section» := "D.1.3"
  parameters := ["payloadSize"]
  body := [
    .forget (.name "clock_timestamp_flag"),
    .forget (.name "cnt_dropped_flag"),
    .forget (.name "counting_type"),
    .forget (.name "cpb_removal_delay"),
    .forget (.name "ct_type"),
    .forget (.name "discontinuity_flag"),
    .forget (.name "dpb_output_delay"),
    .forget (.name "full_timestamp_flag"),
    .forget (.name "hours_flag"),
    .forget (.name "hours_value"),
    .forget (.name "minutes_flag"),
    .forget (.name "minutes_value"),
    .forget (.name "n_frames"),
    .forget (.name "nuit_field_based_flag"),
    .forget (.name "pic_struct"),
    .forget (.name "seconds_flag"),
    .forget (.name "seconds_value"),
    .forget (.name "time_offset"),
    .branch (.name "CpbDpbDelaysPresentFlag")
      (.block [
        .read (.name "cpb_removal_delay") (some (.call "read_bits" [.call "bits_of_cpb_removal_delay" []])),
        .read (.name "dpb_output_delay") (some (.call "read_bits" [.call "bits_of_dpb_output_delay" []]))]) .skip,
    .branch (.name "pic_struct_present_flag")
      (.block [
        .read (.name "pic_struct") (some (.call "read_bits" [.num 4])),
        .block [
          .assign (.name "NumClockTS") .is (.choice (.between .lt (.name "pic_struct") (.num 9)) (.at (.name "NumClockTSOf") (.name "pic_struct")) (.num 0))],
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NumClockTS")) (.step (.after (.name "i") true))
          (.block [
            .read (.at (.name "clock_timestamp_flag") (.name "i")) (some (.call "read_bits" [.num 1])),
            .branch (.at (.name "clock_timestamp_flag") (.name "i"))
              (.block [
                .read (.name "ct_type") (some (.call "read_bits" [.num 2])),
                .block [
                  .assign (.at (.name "ClockScan") (.name "i")) .is (.name "ct_type"),
                  .assign (.at (.name "ClockSeconds") (.name "i")) .is (.before .minus (.num 1)),
                  .assign (.at (.name "ClockMinutes") (.name "i")) .is (.before .minus (.num 1)),
                  .assign (.at (.name "ClockHours") (.name "i")) .is (.before .minus (.num 1)),
                  .assign (.at (.name "ClockOffset") (.name "i")) .is (.num 0)],
                .read (.name "nuit_field_based_flag") (some (.call "read_bits" [.num 1])),
                .block [
                  .assign (.at (.name "ClockInFields") (.name "i")) .is (.name "nuit_field_based_flag")],
                .read (.name "counting_type") (some (.call "read_bits" [.num 5])),
                .block [
                  .assign (.at (.name "ClockCounting") (.name "i")) .is (.name "counting_type")],
                .read (.name "full_timestamp_flag") (some (.call "read_bits" [.num 1])),
                .read (.name "discontinuity_flag") (some (.call "read_bits" [.num 1])),
                .block [
                  .assign (.at (.name "ClockApart") (.name "i")) .is (.name "discontinuity_flag")],
                .read (.name "cnt_dropped_flag") (some (.call "read_bits" [.num 1])),
                .block [
                  .assign (.at (.name "ClockDropped") (.name "i")) .is (.name "cnt_dropped_flag")],
                .read (.name "n_frames") (some (.call "read_bits" [.num 8])),
                .block [
                  .assign (.at (.name "ClockFrames") (.name "i")) .is (.name "n_frames")],
                .branch (.name "full_timestamp_flag")
                  (.block [
                    .read (.name "seconds_value") (some (.call "read_bits" [.num 6])),
                    .block [
                      .assign (.at (.name "ClockSeconds") (.name "i")) .is (.name "seconds_value")],
                    .read (.name "minutes_value") (some (.call "read_bits" [.num 6])),
                    .block [
                      .assign (.at (.name "ClockMinutes") (.name "i")) .is (.name "minutes_value")],
                    .read (.name "hours_value") (some (.call "read_bits" [.num 5])),
                    .block [
                      .assign (.at (.name "ClockHours") (.name "i")) .is (.name "hours_value")]])
                  (.block [
                    .read (.name "seconds_flag") (some (.call "read_bits" [.num 1])),
                    .branch (.name "seconds_flag")
                      (.block [
                        .read (.name "seconds_value") (some (.call "read_bits" [.num 6])),
                        .block [
                          .assign (.at (.name "ClockSeconds") (.name "i")) .is (.name "seconds_value")],
                        .read (.name "minutes_flag") (some (.call "read_bits" [.num 1])),
                        .branch (.name "minutes_flag")
                          (.block [
                            .read (.name "minutes_value") (some (.call "read_bits" [.num 6])),
                            .block [
                              .assign (.at (.name "ClockMinutes") (.name "i")) .is (.name "minutes_value")],
                            .read (.name "hours_flag") (some (.call "read_bits" [.num 1])),
                            .branch (.name "hours_flag")
                              (.block [
                                .read (.name "hours_value") (some (.call "read_bits" [.num 5])),
                                .block [
                                  .assign (.at (.name "ClockHours") (.name "i")) .is (.name "hours_value")]]) .skip]) .skip]) .skip]),
                .branch (.between .gt (.name "time_offset_length") (.num 0))
                  (.block [
                    .read (.name "time_offset") (some (.call "i" [.call "bits_of_time_offset" []])),
                    .block [
                      .assign (.at (.name "ClockOffset") (.name "i")) .is (.name "time_offset")]]) .skip]) .skip])]) .skip]

/-- H264 D.1.6, with what its words say. -/
def Meant.user_data_registered_itu_t_t35 : Function where
  name := "user_data_registered_itu_t_t35"
  «section» := "D.1.6"
  parameters := ["payloadSize"]
  body := [
    .forget (.name "itu_t_t35_country_code_extension_byte"),
    .read (.name "itu_t_t35_country_code") (some (.call "read_bits" [.num 8])),
    .branch (.between .ne (.name "itu_t_t35_country_code") (.num 255))
      (.assign (.name "i") .is (.num 1))
      (.block [
        .read (.name "itu_t_t35_country_code_extension_byte") (some (.call "read_bits" [.num 8])),
        .assign (.name "i") .is (.num 2)]),
    .doLoop
      (.block [
        .read (.name "itu_t_t35_payload_byte") (some (.call "read_bits" [.num 8])),
        .step (.after (.name "i") true)])
      (.between .lt (.name "i") (.name "payloadSize"))]

/-- H264 D.1.7, with what its words say. -/
def Meant.user_data_unregistered : Function where
  name := "user_data_unregistered"
  «section» := "D.1.7"
  parameters := ["payloadSize"]
  body := [
    .forget (.name "user_data_payload_byte"),
    .read (.name "uuid_iso_iec_11578") (some (.call "read_bits" [.num 128])),
    .forLoop (.assign (.name "i") .is (.num 16)) (.between .lt (.name "i") (.name "payloadSize")) (.step (.after (.name "i") true))
      (.read (.name "user_data_payload_byte") (some (.call "read_bits" [.num 8])))]

/-- H264 D.1.21, with what its words say. -/
def Meant.film_grain_characteristics : Function where
  name := "film_grain_characteristics"
  «section» := "D.1.21"
  parameters := ["payloadSize"]
  body := [
    .forget (.name "blending_mode_id"),
    .forget (.name "comp_model_present_flag"),
    .forget (.name "comp_model_value"),
    .forget (.name "film_grain_characteristics_repetition_period"),
    .forget (.name "film_grain_model_id"),
    .forget (.name "intensity_interval_lower_bound"),
    .forget (.name "intensity_interval_upper_bound"),
    .forget (.name "log2_scale_factor"),
    .forget (.name "num_intensity_intervals_minus1"),
    .forget (.name "num_model_values_minus1"),
    .forget (.name "separate_colour_description_present_flag"),
    .read (.name "film_grain_characteristics_cancel_flag") (some (.call "read_bits" [.num 1])),
    .assign (.name "film_grain_bit_depth_luma_minus8") .is (.name "bit_depth_luma_minus8"),
    .assign (.name "film_grain_bit_depth_chroma_minus8") .is (.name "bit_depth_chroma_minus8"),
    .assign (.name "film_grain_full_range_flag") .is (.name "video_full_range_flag"),
    .assign (.name "film_grain_colour_primaries") .is (.name "colour_primaries"),
    .assign (.name "film_grain_transfer_characteristics") .is (.name "transfer_characteristics"),
    .assign (.name "film_grain_matrix_coefficients") .is (.name "matrix_coefficients"),
    .branch (.before .not (.name "film_grain_characteristics_cancel_flag"))
      (.block [
        .read (.name "film_grain_model_id") (some (.call "read_bits" [.num 2])),
        .read (.name "separate_colour_description_present_flag") (some (.call "read_bits" [.num 1])),
        .branch (.name "separate_colour_description_present_flag")
          (.block [
            .read (.name "film_grain_bit_depth_luma_minus8") (some (.call "read_bits" [.num 3])),
            .read (.name "film_grain_bit_depth_chroma_minus8") (some (.call "read_bits" [.num 3])),
            .read (.name "film_grain_full_range_flag") (some (.call "read_bits" [.num 1])),
            .read (.name "film_grain_colour_primaries") (some (.call "read_bits" [.num 8])),
            .read (.name "film_grain_transfer_characteristics") (some (.call "read_bits" [.num 8])),
            .read (.name "film_grain_matrix_coefficients") (some (.call "read_bits" [.num 8]))]) .skip,
        .read (.name "blending_mode_id") (some (.call "read_bits" [.num 2])),
        .read (.name "log2_scale_factor") (some (.call "read_bits" [.num 4])),
        .forLoop (.assign (.name "c") .is (.num 0)) (.between .lt (.name "c") (.num 3)) (.step (.after (.name "c") true))
          (.read (.at (.name "comp_model_present_flag") (.name "c")) (some (.call "read_bits" [.num 1]))),
        .forLoop (.assign (.name "c") .is (.num 0)) (.between .lt (.name "c") (.num 3)) (.step (.after (.name "c") true))
          (.branch (.at (.name "comp_model_present_flag") (.name "c"))
            (.block [
              .read (.at (.name "num_intensity_intervals_minus1") (.name "c")) (some (.call "read_bits" [.num 8])),
              .read (.at (.name "num_model_values_minus1") (.name "c")) (some (.call "read_bits" [.num 3])),
              .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.at (.name "num_intensity_intervals_minus1") (.name "c"))) (.step (.after (.name "i") true))
                (.block [
                  .read (.at (.at (.name "intensity_interval_lower_bound") (.name "c")) (.name "i")) (some (.call "read_bits" [.num 8])),
                  .read (.at (.at (.name "intensity_interval_upper_bound") (.name "c")) (.name "i")) (some (.call "read_bits" [.num 8])),
                  .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.at (.name "num_model_values_minus1") (.name "c"))) (.step (.after (.name "j") true))
                    (.read (.at (.at (.at (.name "comp_model_value") (.name "c")) (.name "i")) (.name "j")) (some (.call "se" [])))])]) .skip),
        .read (.name "film_grain_characteristics_repetition_period") (some (.call "ue" []))]) .skip]

/-- H264 D.1.29, with what its words say. -/
def Meant.mastering_display_colour_volume : Function where
  name := "mastering_display_colour_volume"
  «section» := "D.1.29"
  parameters := ["payloadSize"]
  body := [
    .forget (.name "display_primaries_x"),
    .forget (.name "display_primaries_y"),
    .forLoop (.assign (.name "c") .is (.num 0)) (.between .lt (.name "c") (.num 3)) (.step (.after (.name "c") true))
      (.block [
        .read (.at (.name "display_primaries_x") (.name "c")) (some (.call "read_bits" [.num 16])),
        .read (.at (.name "display_primaries_y") (.name "c")) (some (.call "read_bits" [.num 16]))]),
    .read (.name "white_point_x") (some (.call "read_bits" [.num 16])),
    .read (.name "white_point_y") (some (.call "read_bits" [.num 16])),
    .read (.name "max_display_mastering_luminance") (some (.call "read_bits" [.num 32])),
    .read (.name "min_display_mastering_luminance") (some (.call "read_bits" [.num 32]))]

/-- H264 D.1.39, with what its words say. -/
def Meant.reserved_sei_message : Function where
  name := "reserved_sei_message"
  «section» := "D.1.39"
  parameters := ["payloadSize"]
  body := [
    .forget (.name "reserved_sei_message_payload_byte"),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "payloadSize")) (.step (.after (.name "i") true))
      (.read (.name "reserved_sei_message_payload_byte") (some (.call "read_bits" [.num 8])))]

/-- H264 E.1.1, with what its words say. -/
def Meant.vui_parameters : Function where
  name := "vui_parameters"
  «section» := "E.1.1"
  parameters := []
  body := [
    .forget (.name "bit_rate_scale"),
    .forget (.name "bit_rate_value_minus1"),
    .forget (.name "cbr_flag"),
    .forget (.name "colour_description_present_flag"),
    .forget (.name "cpb_size_scale"),
    .forget (.name "cpb_size_value_minus1"),
    .forget (.name "num_units_in_tick"),
    .forget (.name "overscan_appropriate_flag"),
    .forget (.name "sar_height"),
    .forget (.name "sar_width"),
    .forget (.name "time_scale"),
    .read (.name "aspect_ratio_info_present_flag") (some (.call "read_bits" [.num 1])),
    .assign (.name "aspect_ratio_idc") .is (.num 0),
    .branch (.name "aspect_ratio_info_present_flag")
      (.block [
        .read (.name "aspect_ratio_idc") (some (.call "read_bits" [.num 8])),
        .branch (.between .eq (.name "aspect_ratio_idc") (.name "Extended_SAR"))
          (.block [
            .read (.name "sar_width") (some (.call "read_bits" [.num 16])),
            .read (.name "sar_height") (some (.call "read_bits" [.num 16]))]) .skip]) .skip,
    .read (.name "overscan_info_present_flag") (some (.call "read_bits" [.num 1])),
    .block [
      .assign (.name "SampleWidth") .is (.num 0),
      .assign (.name "SampleHeight") .is (.num 0),
      .branch (.between .eq (.name "aspect_ratio_idc") (.name "Extended_SAR"))
        (.block [
          .branch (.between .and (.name "sar_width") (.name "sar_height"))
            (.block [
              .assign (.name "SampleWidth") .is (.name "sar_width"),
              .assign (.name "SampleHeight") .is (.name "sar_height")]) .skip])
        (.branch (.between .le (.name "aspect_ratio_idc") (.num 16))
          (.block [
            .assign (.name "SampleWidth") .is (.at (.name "SampleShapes_1") (.name "aspect_ratio_idc")),
            .assign (.name "SampleHeight") .is (.at (.name "SampleShapes_2") (.name "aspect_ratio_idc"))]) .skip)],
    .branch (.name "overscan_info_present_flag")
      (.read (.name "overscan_appropriate_flag") (some (.call "read_bits" [.num 1]))) .skip,
    .read (.name "video_signal_type_present_flag") (some (.call "read_bits" [.num 1])),
    .assign (.name "video_format") .is (.num 5),
    .assign (.name "video_full_range_flag") .is (.num 0),
    .assign (.name "colour_primaries") .is (.num 2),
    .assign (.name "transfer_characteristics") .is (.num 2),
    .assign (.name "matrix_coefficients") .is (.num 2),
    .branch (.name "video_signal_type_present_flag")
      (.block [
        .read (.name "video_format") (some (.call "read_bits" [.num 3])),
        .read (.name "video_full_range_flag") (some (.call "read_bits" [.num 1])),
        .read (.name "colour_description_present_flag") (some (.call "read_bits" [.num 1])),
        .branch (.name "colour_description_present_flag")
          (.block [
            .read (.name "colour_primaries") (some (.call "read_bits" [.num 8])),
            .read (.name "transfer_characteristics") (some (.call "read_bits" [.num 8])),
            .read (.name "matrix_coefficients") (some (.call "read_bits" [.num 8]))]) .skip]) .skip,
    .read (.name "chroma_loc_info_present_flag") (some (.call "read_bits" [.num 1])),
    .assign (.name "chroma_sample_loc_type_top_field") .is (.num 0),
    .assign (.name "chroma_sample_loc_type_bottom_field") .is (.num 0),
    .branch (.name "chroma_loc_info_present_flag")
      (.block [
        .read (.name "chroma_sample_loc_type_top_field") (some (.call "ue" [])),
        .read (.name "chroma_sample_loc_type_bottom_field") (some (.call "ue" []))]) .skip,
    .read (.name "timing_info_present_flag") (some (.call "read_bits" [.num 1])),
    .assign (.name "fixed_frame_rate_flag") .is (.num 0),
    .branch (.name "timing_info_present_flag")
      (.block [
        .read (.name "num_units_in_tick") (some (.call "read_bits" [.num 32])),
        .read (.name "time_scale") (some (.call "read_bits" [.num 32])),
        .read (.name "fixed_frame_rate_flag") (some (.call "read_bits" [.num 1]))]) .skip,
    .read (.name "nal_hrd_parameters_present_flag") (some (.call "read_bits" [.num 1])),
    .block [
      .assign (.name "BufferKind") .is (.num 0)],
    .assign (.name "cpb_cnt_minus1") .is (.num 0),
    .assign (.name "initial_cpb_removal_delay_length_minus1") .is (.num 23),
    .assign (.name "cpb_removal_delay_length_minus1") .is (.num 23),
    .assign (.name "dpb_output_delay_length_minus1") .is (.num 23),
    .assign (.name "time_offset_length") .is (.num 24),
    .branch (.name "nal_hrd_parameters_present_flag")
      (.step (.call "hrd_parameters" [])) .skip,
    .read (.name "vcl_hrd_parameters_present_flag") (some (.call "read_bits" [.num 1])),
    .block [
      .assign (.name "NalHrdBpPresentFlag") .is (.name "nal_hrd_parameters_present_flag"),
      .assign (.name "VclHrdBpPresentFlag") .is (.name "vcl_hrd_parameters_present_flag"),
      .assign (.name "CpbDpbDelaysPresentFlag") .is (.between .or (.name "nal_hrd_parameters_present_flag") (.name "vcl_hrd_parameters_present_flag"))],
    .block [
      .assign (.name "BufferKind") .is (.num 1)],
    .branch (.name "vcl_hrd_parameters_present_flag")
      (.step (.call "hrd_parameters" [])) .skip,
    .assign (.name "low_delay_hrd_flag") .is (.between .minus (.num 1) (.name "fixed_frame_rate_flag")),
    .branch (.between .or (.name "nal_hrd_parameters_present_flag") (.name "vcl_hrd_parameters_present_flag"))
      (.read (.name "low_delay_hrd_flag") (some (.call "read_bits" [.num 1]))) .skip,
    .read (.name "pic_struct_present_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "bitstream_restriction_flag") (some (.call "read_bits" [.num 1])),
    .assign (.name "motion_vectors_over_pic_boundaries_flag") .is (.num 1),
    .assign (.name "max_bytes_per_pic_denom") .is (.num 2),
    .assign (.name "max_bits_per_mb_denom") .is (.num 1),
    .assign (.name "log2_max_mv_length_horizontal") .is (.num 15),
    .assign (.name "log2_max_mv_length_vertical") .is (.num 15),
    .assign (.name "max_num_reorder_frames") .is (.choice (.call "has_no_references" []) (.num 0) (.call "MaxDpbFrames" [])),
    .assign (.name "max_dec_frame_buffering") .is (.choice (.call "has_no_references" []) (.num 0) (.call "MaxDpbFrames" [])),
    .branch (.name "bitstream_restriction_flag")
      (.block [
        .read (.name "motion_vectors_over_pic_boundaries_flag") (some (.call "read_bits" [.num 1])),
        .read (.name "max_bytes_per_pic_denom") (some (.call "ue" [])),
        .read (.name "max_bits_per_mb_denom") (some (.call "ue" [])),
        .read (.name "log2_max_mv_length_horizontal") (some (.call "ue" [])),
        .read (.name "log2_max_mv_length_vertical") (some (.call "ue" [])),
        .read (.name "max_num_reorder_frames") (some (.call "ue" [])),
        .read (.name "max_dec_frame_buffering") (some (.call "ue" []))]) .skip]

/-- H264 E.1.2, with what its words say. -/
def Meant.hrd_parameters : Function where
  name := "hrd_parameters"
  «section» := "E.1.2"
  parameters := []
  body := [
    .forget (.name "bit_rate_value_minus1"),
    .forget (.name "cbr_flag"),
    .forget (.name "cpb_size_value_minus1"),
    .read (.name "cpb_cnt_minus1") (some (.call "ue" [])),
    .block [
      .branch (.name "BufferKind")
        (.assign (.name "LastVclBuffer") .is (.name "cpb_cnt_minus1"))
        (.assign (.name "LastNalBuffer") .is (.name "cpb_cnt_minus1"))],
    .read (.name "bit_rate_scale") (some (.call "read_bits" [.num 4])),
    .read (.name "cpb_size_scale") (some (.call "read_bits" [.num 4])),
    .forLoop (.assign (.name "SchedSelIdx") .is (.num 0)) (.between .le (.name "SchedSelIdx") (.name "cpb_cnt_minus1")) (.step (.after (.name "SchedSelIdx") true))
      (.block [
        .read (.at (.name "bit_rate_value_minus1") (.name "SchedSelIdx")) (some (.call "ue" [])),
        .assign (.at (.name "BitRate") (.name "SchedSelIdx")) .is (.between .times (.paren (.between .plus (.at (.name "bit_rate_value_minus1") (.name "SchedSelIdx")) (.num 1))) (.paren (.between .left (.num 1) (.paren (.paren (.between .plus (.num 6) (.name "bit_rate_scale"))))))),
        .read (.at (.name "cpb_size_value_minus1") (.name "SchedSelIdx")) (some (.call "ue" [])),
        .assign (.at (.name "CpbSize") (.name "SchedSelIdx")) .is (.between .times (.paren (.between .plus (.at (.name "cpb_size_value_minus1") (.name "SchedSelIdx")) (.num 1))) (.paren (.between .left (.num 1) (.paren (.paren (.between .plus (.num 4) (.name "cpb_size_scale"))))))),
        .read (.at (.name "cbr_flag") (.name "SchedSelIdx")) (some (.call "read_bits" [.num 1])),
        .block [
          .assign (.at (.at (.name "RatesOf") (.name "BufferKind")) (.name "SchedSelIdx")) .is (.at (.name "BitRate") (.name "SchedSelIdx")),
          .assign (.at (.at (.name "SizesOf") (.name "BufferKind")) (.name "SchedSelIdx")) .is (.at (.name "CpbSize") (.name "SchedSelIdx"))]]),
    .read (.name "initial_cpb_removal_delay_length_minus1") (some (.call "read_bits" [.num 5])),
    .read (.name "cpb_removal_delay_length_minus1") (some (.call "read_bits" [.num 5])),
    .read (.name "dpb_output_delay_length_minus1") (some (.call "read_bits" [.num 5])),
    .read (.name "time_offset_length") (some (.call "read_bits" [.num 5]))]

/-- H264 8, with what its words say. -/
def Meant.process_8 : Function where
  name := "process_8"
  «section» := "8"
  parameters := []
  body := [
    .step (.call "section 8, 3" [])]

/-- H264 8.2.4.3, with what its words say. -/
def Meant.process_8_2_4_3 : Function where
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
    .branch (.between .and (.paren (.between .or (.between .eq (.name "slice_type") (.name "B")) (.between .eq (.name "slice_type") (.num 6)))) (.between .eq (.at (.name "ref_pic_list_modification_flag_l") (.num 1)) (.num 1)))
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

/-- H264 8.6, with what its words say. -/
def Meant.process_8_6 : Function where
  name := "process_8_6"
  «section» := "8.6"
  parameters := []
  body := [
    .step (.call "section 8.6, 10" [])]

/-- Every function with what its names are. -/
def routines : List Routine := [
  { function := Clip1_Y, parameters := [{ name := "x", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Clip1_C, parameters := [{ name := "x", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Median, parameters := [{ name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "z", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Round, parameters := [{ name := "x", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Meant.nal_unit, parameters := [{ name := "NumBytesInNALunit", levels := 0 }], locals := [⟨"nalUnitHeaderBytes", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Meant.seq_parameter_set_rbsp, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.seq_parameter_set_data, parameters := [], locals := [⟨"k", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Meant.scaling_list, parameters := [{ name := "scalingList", levels := 1, isReference := true }, { name := "sizeOfScalingList", levels := 0 }, { name := "useDefaultScalingMatrixFlag", levels := 0 }], locals := [⟨"lastScale", 0⟩, ⟨"nextScale", 0⟩, ⟨"j", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := Meant.seq_parameter_set_extension_rbsp, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.subset_seq_parameter_set_rbsp, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.pic_parameter_set_rbsp, parameters := [], locals := [⟨"iGroup", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Meant.sei_rbsp, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.sei_message, parameters := [], locals := [⟨"payloadType", 0⟩, ⟨"payloadSize", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Meant.access_unit_delimiter_rbsp, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := end_of_seq_rbsp, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := end_of_stream_rbsp, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.filler_data_rbsp, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.slice_layer_without_partitioning_rbsp, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.slice_data_partition_a_layer_rbsp, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.slice_data_partition_b_layer_rbsp, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.slice_data_partition_c_layer_rbsp, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.rbsp_slice_trailing_bits, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.rbsp_trailing_bits, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := prefix_nal_unit_rbsp, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.slice_layer_extension_rbsp, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.slice_header, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.ref_pic_list_modification, parameters := [], locals := [], outer := [], gives := none, outputs := [], before := [
    .assign (.name "ChangedList") .is (.before .minus (.num 1)),
    .assign (.at (.name "ChangeCount") (.num 0)) .is (.num 0),
    .assign (.at (.name "ChangeCount") (.num 1)) .is (.num 0)] },
  { function := Meant.pred_weight_table, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Meant.dec_ref_pic_marking, parameters := [], locals := [], outer := [], gives := none, outputs := [], before := [
    .assign (.name "OperationCount") .is (.num 0)] },
  { function := Meant.slice_data, parameters := [], locals := [⟨"moreDataFlag", 0⟩, ⟨"prevMbSkipped", 0⟩, ⟨"address", 0⟩, ⟨"skipped", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [], before := [
    .branch (.between .or (.between .or (.between .eq (.name "nal_unit_type") (.num 3)) (.between .eq (.name "nal_unit_type") (.num 4))) (.between .and (.between .eq (.name "nal_unit_type") (.num 2)) (.before .not (.name "IsJoined"))))
      (.block [
        .step (.call "keep_partition" []),
        .give none]) .skip,
    .step (.call "begin_slice" []),
    .assign (.name "QP_Y_PREV") .is (.name "SliceQP_Y"),
    .assign (.at (.name "OffsetAOf") (.name "SliceNumber")) .is (.name "FilterOffsetA"),
    .assign (.at (.name "OffsetBOf") (.name "SliceNumber")) .is (.name "FilterOffsetB"),
    .assign (.at (.name "DisableOf") (.name "SliceNumber")) .is (.name "disable_deblocking_filter_idc"),
    .assign (.at (.name "SliceTypeOf") (.name "SliceNumber")) .is (.name "slice_type"),
    .branch (.between .and (.between .ne (.between .mod (.name "slice_type") (.num 5)) (.num 2)) (.between .ne (.between .mod (.name "slice_type") (.num 5)) (.num 4)))
      (.step (.call "process_8_2_4" [])) .skip,
    .assign (.name "TopWaits") .is (.num 0),
    .branch (.between .or (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 0)) (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 3)))
      (.assign (.at (.name "num_ref_idx_l_active_minus1") (.num 1)) .is (.num 0)) .skip,
    .step (.call "process_8_2_2" []),
    .forget (.name "prevMbAddr")] },
  { function := Meant.macroblock_layer, parameters := [], locals := [⟨"i", 0⟩, ⟨"noSubMbPartSizeLessThan8x8Flag", 0⟩, ⟨"mbPartIdx", 0⟩], outer := [], gives := none, outputs := [], before := [
    .step (.call "set_field" [])] },
  { function := Meant.mb_pred, parameters := [{ name := "mb_type", levels := 0 }], locals := [⟨"mbPartIdx", 0⟩, ⟨"luma4x4BlkIdx", 0⟩, ⟨"luma8x8BlkIdx", 0⟩, ⟨"compIdx", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Meant.sub_mb_pred, parameters := [{ name := "mb_type", levels := 0 }], locals := [⟨"mbPartIdx", 0⟩, ⟨"subMbPartIdx", 0⟩, ⟨"compIdx", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Meant.residual, parameters := [{ name := "startIdx", levels := 0 }, { name := "endIdx", levels := 0 }], locals := [⟨"i16x16DClevel", 1⟩, ⟨"i16x16AClevel", 2⟩, ⟨"level4x4", 2⟩, ⟨"level8x8", 2⟩, ⟨"iCbCr", 0⟩, ⟨"i", 0⟩, ⟨"i8x8", 0⟩, ⟨"i4x4", 0⟩], outer := [], gives := none, outputs := [], before := [
    .assign (.name "LumaPlane") .is (.before .minus (.num 1))] },
  { function := Meant.residual_luma, parameters := [{ name := "i16x16DClevel", levels := 1, isReference := true }, { name := "i16x16AClevel", levels := 2, isReference := true }, { name := "level4x4", levels := 2, isReference := true }, { name := "level8x8", levels := 2, isReference := true }, { name := "startIdx", levels := 0 }, { name := "endIdx", levels := 0 }], locals := [⟨"i8x8", 0⟩, ⟨"i4x4", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Meant.residual_block_cavlc, parameters := [{ name := "coeffLevel", levels := 1, isReference := true }, { name := "startIdx", levels := 0 }, { name := "endIdx", levels := 0 }, { name := "maxNumCoeff", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"levelVal", 1⟩, ⟨"levelCode", 0⟩, ⟨"runVal", 1⟩, ⟨"coeffNum", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Meant.residual_block_cabac, parameters := [{ name := "coeffLevel", levels := 1, isReference := true }, { name := "startIdx", levels := 0 }, { name := "endIdx", levels := 0 }, { name := "maxNumCoeff", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"numCoeff", 0⟩], outer := [], gives := none, outputs := [], before := [
    .step (.call "begin_levels" [])] },
  { function := DiffPicOrderCnt, parameters := [{ name := "picA", levels := 0 }, { name := "picB", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := LevelScale4x4, parameters := [{ name := "m", levels := 0 }, { name := "i", levels := 0 }, { name := "j", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := LevelScale8x8, parameters := [{ name := "m", levels := 0 }, { name := "i", levels := 0 }, { name := "j", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ctxIdxInc, parameters := [{ name := "ctxBlockCat", levels := 0 }], locals := [], outer := [("condTermFlagN", "9.3.3.1.1.9: condTermFlagN")], gives := some 0, outputs := [] },
  { function := Meant.byte_stream_nal_unit, parameters := [{ name := "NumBytesInNALunit", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.sei_payload, parameters := [{ name := "payloadType", levels := 0 }, { name := "payloadSize", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.buffering_period, parameters := [{ name := "payloadSize", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.pic_timing, parameters := [{ name := "payloadSize", levels := 0 }], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Meant.user_data_registered_itu_t_t35, parameters := [{ name := "payloadSize", levels := 0 }], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Meant.user_data_unregistered, parameters := [{ name := "payloadSize", levels := 0 }], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := recovery_point, parameters := [{ name := "payloadSize", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.film_grain_characteristics, parameters := [{ name := "payloadSize", levels := 0 }], locals := [⟨"c", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Meant.mastering_display_colour_volume, parameters := [{ name := "payloadSize", levels := 0 }], locals := [⟨"c", 0⟩], outer := [], gives := none, outputs := [] },
  { function := content_light_level_info, parameters := [{ name := "payloadSize", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := alternative_transfer_characteristics, parameters := [{ name := "payloadSize", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.reserved_sei_message, parameters := [{ name := "payloadSize", levels := 0 }], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Meant.vui_parameters, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.hrd_parameters, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := NextMbAddress, parameters := [{ name := "n", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"nextMbAddress", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := rbsp, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := bits_for, parameters := [{ name := "n", levels := 0 }], locals := [⟨"bits", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := Clip3, parameters := [{ name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "z", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := InverseRasterScan, parameters := [{ name := "a", levels := 0 }, { name := "b", levels := 0 }, { name := "c", levels := 0 }, { name := "d", levels := 0 }, { name := "e", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Sign, parameters := [{ name := "x", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := HasSubTypes, parameters := [{ name := "type", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := MbPartWidth, parameters := [{ name := "type", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := MbPartHeight, parameters := [{ name := "type", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := SubMbPartWidth, parameters := [{ name := "type", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := SubMbPartHeight, parameters := [{ name := "type", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := IsOfOther, parameters := [{ name := "address", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := is_nxn, parameters := [{ name := "type", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := byte_aligned, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := more_rbsp_data, parameters := [], locals := [⟨"last", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := more_rbsp_trailing_data, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := next_bits, parameters := [{ name := "n", levels := 0 }], locals := [⟨"value", 0⟩, ⟨"i", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := read_bits, parameters := [{ name := "n", levels := 0 }], locals := [⟨"value", 0⟩, ⟨"i", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := i, parameters := [{ name := "n", levels := 0 }], locals := [⟨"value", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := picture_of_slice, parameters := [], locals := [⟨"address", 0⟩, ⟨"type", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := sequence_of_picture, parameters := [], locals := [⟨"own", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := use_default_list, parameters := [{ name := "i", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := use_list_before, parameters := [{ name := "i", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := is_first_list, parameters := [{ name := "i", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := bits_of_slice_group_id, parameters := [{ name := "i", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := knows_message, parameters := [{ name := "type", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := is_reserved_message, parameters := [{ name := "type", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := bits_of_frame_num, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := is_second_field, parameters := [], locals := [⟨"n", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := bits_of_pic_order_cnt_lsb, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := bits_of_slice_group_change_cycle, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := has_place, parameters := [{ name := "mark", levels := 0 }, { name := "number", levels := 0 }], locals := [⟨"s", 0⟩, ⟨"f", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := place_of, parameters := [{ name := "mark", levels := 0 }, { name := "number", levels := 0 }], locals := [⟨"s", 0⟩, ⟨"f", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := wait_for_field, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := decode_waiting, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := infer_field, parameters := [], locals := [⟨"pair", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := set_field, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := skip_macroblock, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := type_of_slice, parameters := [{ name := "value", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := MbPartPredMode, parameters := [{ name := "type", levels := 0 }, { name := "part", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := MbTypeOf, parameters := [{ name := "address", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := begin_macroblock, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := MbIsInter, parameters := [{ name := "address", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := MbModeIsNxN, parameters := [{ name := "address", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := MbModeOf, parameters := [{ name := "address", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := NumMbPart, parameters := [{ name := "type", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := bits_of_pcm_sample_luma, parameters := [{ name := "i", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := put_raw, parameters := [{ name := "own", levels := 2, isReference := true }, { name := "left", levels := 0 }, { name := "top", levels := 0 }, { name := "step", levels := 0 }, { name := "first", levels := 0 }], locals := [⟨"j", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := bits_of_pcm_sample_chroma, parameters := [{ name := "i", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := begin_quantization, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := range_of_ref_idx_l, parameters := [{ name := "X", levels := 0 }, { name := "mbPartIdx", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := type_of_sub, parameters := [{ name := "value", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := NumSubMbPart, parameters := [{ name := "type", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := SubMbPredMode, parameters := [{ name := "type", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := TotalCoeff, parameters := [{ name := "token", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := TrailingOnes, parameters := [{ name := "token", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := residual_block, parameters := [{ name := "coeffLevel", levels := 1, isReference := true }, { name := "startIdx", levels := 0 }, { name := "endIdx", levels := 0 }, { name := "maxNumCoeff", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := put_blocks, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := decode_macroblock, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := begin_picture, parameters := [], locals := [⟨"s", 0⟩], outer := [], gives := none, outputs := [] },
  { function := end_picture, parameters := [], locals := [⟨"tempPicOrderCnt", 0⟩], outer := [], gives := none, outputs := [] },
  { function := IsTopField, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := PicOrderCnt, parameters := [{ name := "picX", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := begin_slice, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := keep_partition, parameters := [], locals := [⟨"last", 0⟩], outer := [], gives := none, outputs := [] },
  { function := take_partition, parameters := [{ name := "kind", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := slice_in_parts, parameters := [{ name := "sizeOfIntra", levels := 0 }, { name := "sizeOfInter", levels := 0 }, { name := "size", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := close_partitions, parameters := [], locals := [⟨"kind", 0⟩], outer := [], gives := none, outputs := [] },
  { function := IsEntry, parameters := [{ name := "s", levels := 0 }, { name := "mark", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := is_placed, parameters := [{ name := "kind", levels := 0 }, { name := "s", levels := 0 }], locals := [⟨"n", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := KeyOf, parameters := [{ name := "s", levels := 0 }, { name := "mark", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := put_places, parameters := [{ name := "kind", levels := 0 }, { name := "mark", levels := 0 }, { name := "isDown", levels := 0 }, { name := "part", levels := 0 }], locals := [⟨"best", 0⟩, ⟨"s", 0⟩], outer := [], gives := none, outputs := [] },
  { function := put_entry, parameters := [{ name := "X", levels := 0 }, { name := "entry", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := put_frames, parameters := [{ name := "X", levels := 0 }], locals := [⟨"n", 0⟩], outer := [], gives := none, outputs := [] },
  { function := fill_list, parameters := [{ name := "X", levels := 0 }], locals := [⟨"n", 0⟩], outer := [], gives := none, outputs := [] },
  { function := HasReference, parameters := [], locals := [⟨"s", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := is_in_part, parameters := [{ name := "s", levels := 0 }, { name := "part", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := turn_second_list, parameters := [], locals := [⟨"isSame", 0⟩, ⟨"n", 0⟩, ⟨"entry", 0⟩], outer := [], gives := none, outputs := [] },
  { function := next_field, parameters := [{ name := "kind", levels := 0 }, { name := "parity", levels := 0 }], locals := [⟨"n", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := put_fields, parameters := [{ name := "X", levels := 0 }, { name := "kind", levels := 0 }], locals := [⟨"parity", 0⟩, ⟨"n", 0⟩], outer := [], gives := none, outputs := [] },
  { function := begin_change, parameters := [{ name := "X", levels := 0 }, { name := "n", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := move_entry, parameters := [{ name := "X", levels := 0 }, { name := "mark", levels := 0 }, { name := "number", levels := 0 }], locals := [⟨"at", 0⟩, ⟨"cIdx", 0⟩, ⟨"nIdx", 0⟩], outer := [], gives := none, outputs := [] },
  { function := IsSecondOfShort, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := mark_current, parameters := [{ name := "mark", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := IsReference, parameters := [{ name := "s", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := mark_frame, parameters := [{ name := "s", levels := 0 }, { name := "mark", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := IsFrameMarked, parameters := [{ name := "s", levels := 0 }, { name := "mark", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := free_index, parameters := [{ name := "but", levels := 0 }], locals := [⟨"s", 0⟩, ⟨"f", 0⟩], outer := [], gives := none, outputs := [] },
  { function := sum_above, parameters := [{ name := "p", levels := 2 }, { name := "first", levels := 0 }, { name := "count", levels := 0 }], locals := [⟨"sum", 0⟩, ⟨"i", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := sum_left, parameters := [{ name := "p", levels := 2 }, { name := "first", levels := 0 }, { name := "count", levels := 0 }], locals := [⟨"sum", 0⟩, ⟨"i", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := fill_block, parameters := [{ name := "own", levels := 2, isReference := true }, { name := "xFrom", levels := 0 }, { name := "yFrom", levels := 0 }, { name := "size", levels := 0 }, { name := "value", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := LastSubPart, parameters := [{ name := "part", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := LastPart, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := IsDirect, parameters := [{ name := "part", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := UsesList, parameters := [{ name := "X", levels := 0 }, { name := "part", levels := 0 }], locals := [⟨"mode", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := skipped_motion, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := keep_motion, parameters := [{ name := "at", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := PicCodingStruct, parameters := [{ name := "picture", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := IsStill, parameters := [{ name := "mv", levels := 1 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := IsShortTerm, parameters := [{ name := "entry", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := spatial_motion, parameters := [{ name := "X", levels := 0 }, { name := "currSubMbType", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := MinPositive, parameters := [{ name := "x", levels := 0 }, { name := "y", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := field_beside, parameters := [{ name := "entry", levels := 0 }, { name := "isOther", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := picture_of, parameters := [{ name := "entry", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := IsMarked, parameters := [{ name := "picture", levels := 0 }, { name := "mark", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := MapColToList0, parameters := [{ name := "refIdxCol", levels := 0 }], locals := [⟨"refIdxL0Frm", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := index_of_number, parameters := [{ name := "number", levels := 0 }, { name := "parity", levels := 0 }], locals := [⟨"n", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := ListedCount, parameters := [{ name := "X", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := IsMoved, parameters := [{ name := "X", levels := 0 }, { name := "mbAddrN", levels := 1 }, { name := "mbPartIdxN", levels := 1 }, { name := "N", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := chroma_of_field, parameters := [{ name := "X", levels := 0 }], locals := [⟨"isBottom", 0⟩, ⟨"isOfBottom", 0⟩], outer := [], gives := none, outputs := [] },
  { function := entry_of, parameters := [{ name := "X", levels := 0 }], locals := [⟨"entry", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := take_picture, parameters := [{ name := "X", levels := 0 }], locals := [⟨"entry", 0⟩], outer := [], gives := none, outputs := [] },
  { function := field_of_picture, parameters := [{ name := "X", levels := 0 }], locals := [⟨"entry", 0⟩], outer := [], gives := none, outputs := [] },
  { function := join_fields, parameters := [{ name := "s", levels := 0 }], locals := [⟨"plane", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := split_frame, parameters := [{ name := "s", levels := 0 }], locals := [⟨"parts", 0⟩, ⟨"f", 0⟩, ⟨"plane", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := SampleAt, parameters := [{ name := "X", levels := 0 }, { name := "whichPlane", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := across, parameters := [{ name := "X", levels := 0 }, { name := "whichPlane", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := down, parameters := [{ name := "X", levels := 0 }, { name := "whichPlane", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := no_levels, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"k", 0⟩], outer := [], gives := none, outputs := [] },
  { function := HasOwnDc, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := QpOfChroma, parameters := [{ name := "value", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := weightScale4x4, parameters := [{ name := "i", levels := 0 }, { name := "j", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := weightScale8x8, parameters := [{ name := "i", levels := 0 }, { name := "j", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := normAdjust4x4, parameters := [{ name := "m", levels := 0 }, { name := "i", levels := 0 }, { name := "j", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := normAdjust8x8, parameters := [{ name := "m", levels := 0 }, { name := "i", levels := 0 }, { name := "j", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := IsInterInSp, parameters := [{ name := "address", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := IsPrimary, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := predicted_block, parameters := [{ name := "own", levels := 2, isReference := true }, { name := "plane", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := transform_block, parameters := [{ name := "own", levels := 2 }, { name := "to", levels := 2, isReference := true }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"half", 2⟩, ⟨"k", 0⟩], outer := [], gives := none, outputs := [] },
  { function := A_ij, parameters := [{ name := "i", levels := 0 }, { name := "j", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := LevelScale2, parameters := [{ name := "m", levels := 0 }, { name := "i", levels := 0 }, { name := "j", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := begin_chroma, parameters := [{ name := "number", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := transform_twice, parameters := [{ name := "a", levels := 0 }, { name := "b", levels := 0 }, { name := "c", levels := 0 }, { name := "d", levels := 0 }, { name := "to", levels := 2, isReference := true }], locals := [], outer := [], gives := none, outputs := [] },
  { function := IsSwitching, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := begin_filtering, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := begin_edge, parameters := [{ name := "isVertical", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "step", levels := 0 }], locals := [⟨"side", 0⟩], outer := [], gives := none, outputs := [] },
  { function := LineOfSide, parameters := [{ name := "side", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := find_side, parameters := [{ name := "side", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"pair", 0⟩, ⟨"isField", 0⟩], outer := [], gives := none, outputs := [] },
  { function := MbOfSide, parameters := [{ name := "side", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := LineOfLuma, parameters := [{ name := "y", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := BothAreFrames, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := EitherIsIntra, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := EitherSwitches, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := HasLevels, parameters := [{ name := "side", levels := 0 }, { name := "count", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"first", 0⟩, ⟨"i", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := BlockOfSide, parameters := [{ name := "side", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := PictureOfSide, parameters := [{ name := "side", levels := 0 }, { name := "X", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := CountOfSide, parameters := [{ name := "side", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := IsFar, parameters := [{ name := "a", levels := 0 }, { name := "b", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := HaveSamePictures, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := MotionDiffers, parameters := [{ name := "how", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Clip1, parameters := [{ name := "x", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := code_num, parameters := [], locals := [⟨"leadingZeroBits", 0⟩, ⟨"b", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := ue, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := se, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := te, parameters := [{ name := "range", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := signed_code, parameters := [{ name := "k", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := me, parameters := [], locals := [⟨"k", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := read_code, parameters := [{ name := "own", levels := 1 }, { name := "root", levels := 0 }], locals := [⟨"at", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := ce_coeff_token, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := IsKeptApart, parameters := [{ name := "address", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := HasNoLevels, parameters := [{ name := "address", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := HasOnlyZeros, parameters := [{ name := "address", levels := 0 }, { name := "block", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := bits_of_level_suffix, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ce_level_prefix, parameters := [], locals := [⟨"count", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := ce_total_zeros, parameters := [], locals := [⟨"k", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := ce_run_before, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := begin_for_contexts, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := keep_patterns, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := LumaBitOf, parameters := [{ name := "address", levels := 0 }, { name := "block", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := HasLumaBeside, parameters := [{ name := "address", levels := 0 }, { name := "block", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := HasNoBlocks, parameters := [{ name := "address", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := IsDirect16x16, parameters := [{ name := "address", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := sub_type_of, parameters := [{ name := "part", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := IsModeOf, parameters := [{ name := "mode", levels := 0 }, { name := "X", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ae_mb_skip_flag, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ae_mb_field_decoding_flag, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ae_end_of_slice_flag, parameters := [], locals := [⟨"flag", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := ae_transform_size_8x8_flag, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ae_intra_chroma_pred_mode, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ae_prev_intra4x4_pred_mode_flag, parameters := [{ name := "block", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ae_prev_intra8x8_pred_mode_flag, parameters := [{ name := "block", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ae_rem_intra4x4_pred_mode, parameters := [{ name := "block", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ae_rem_intra8x8_pred_mode, parameters := [{ name := "block", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ae_ref_idx_l, parameters := [{ name := "X", levels := 0 }, { name := "mbPartIdx", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := keep_sub_types, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := begin_contexts, parameters := [], locals := [⟨"way", 0⟩, ⟨"ctxIdx", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_unary, parameters := [{ name := "element", levels := 0 }, { name := "most", levels := 0 }], locals := [⟨"value", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := read_rest, parameters := [{ name := "k", levels := 0 }], locals := [⟨"value", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := ae_mvd_l, parameters := [{ name := "X", levels := 0 }, { name := "mbPartIdx", levels := 0 }, { name := "subMbPartIdx", levels := 0 }, { name := "compIdx", levels := 0 }], locals := [⟨"at", 0⟩, ⟨"size", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := read_fixed, parameters := [{ name := "element", levels := 0 }, { name := "count", levels := 0 }], locals := [⟨"value", 0⟩, ⟨"n", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := ae_mb_type, parameters := [], locals := [⟨"type", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := ae_sub_mb_type, parameters := [{ name := "mbPartIdx", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ae_coded_block_pattern, parameters := [], locals := [⟨"pattern", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := ae_mb_qp_delta, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := read_bins, parameters := [{ name := "own", levels := 1 }, { name := "element", levels := 0 }, { name := "part", levels := 0 }], locals := [⟨"at", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := read_bin, parameters := [{ name := "element", levels := 0 }, { name := "part", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := read_bypass, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ae_coded_block_flag, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ae_significant_coeff_flag, parameters := [{ name := "i", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ae_last_significant_coeff_flag, parameters := [{ name := "i", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ae_coeff_abs_level_minus1, parameters := [{ name := "i", levels := 0 }], locals := [⟨"size", 0⟩, ⟨"context", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := ae_coeff_sign_flag, parameters := [{ name := "i", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := keep_coded, parameters := [], locals := [⟨"n", 0⟩], outer := [], gives := none, outputs := [] },
  { function := increment, parameters := [{ name := "bin", levels := 0 }], locals := [⟨"added", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := HasBlocksOf, parameters := [{ name := "address", levels := 0 }, { name := "block", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := HasChromaOf, parameters := [{ name := "address", levels := 0 }, { name := "least", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := increment_by_prior, parameters := [{ name := "bin", levels := 0 }], locals := [⟨"row", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := kind_of_category, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := begin_levels, parameters := [], locals := [⟨"kind", 0⟩], outer := [], gives := none, outputs := [] },
  { function := decide, parameters := [{ name := "ctxIdx", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := transIdxMPS, parameters := [{ name := "state", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := transIdxLPS, parameters := [{ name := "state", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := is_of_first_profiles, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := LevelOf, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := MaxDpbFrames, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := dpb_size, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := row_of_factors, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := begin_place, parameters := [{ name := "s", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := fullness, parameters := [], locals := [⟨"count", 0⟩, ⟨"s", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := empty_place, parameters := [], locals := [⟨"s", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := keep_samples, parameters := [{ name := "at", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := store_missing, parameters := [], locals := [⟨"isField", 0⟩, ⟨"isBottom", 0⟩, ⟨"reference", 0⟩, ⟨"first", 0⟩, ⟨"second", 0⟩, ⟨"at", 0⟩], outer := [], gives := none, outputs := [] },
  { function := empty_unneeded, parameters := [], locals := [⟨"s", 0⟩], outer := [], gives := none, outputs := [] },
  { function := drop_all, parameters := [], locals := [⟨"s", 0⟩], outer := [], gives := none, outputs := [] },
  { function := store_current, parameters := [], locals := [⟨"at", 0⟩], outer := [], gives := none, outputs := [] },
  { function := store_second, parameters := [{ name := "at", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := store_unreferenced, parameters := [], locals := [⟨"first", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := first_needed, parameters := [], locals := [⟨"first", 0⟩, ⟨"s", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := bump, parameters := [], locals := [⟨"first", 0⟩], outer := [], gives := none, outputs := [] },
  { function := make_room, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := flush, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := more_data_in_payload, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := payload_extension_present, parameters := [], locals := [⟨"last", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := bits_of_sei_reserved_payload_extension_data, parameters := [], locals := [⟨"last", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := SeiExtensiblePayloadType, parameters := [{ name := "plType", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := bits_of_initial_cpb_removal_delay, parameters := [{ name := "n", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := bits_of_initial_cpb_removal_delay_offset, parameters := [{ name := "n", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := bits_of_cpb_removal_delay, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := bits_of_dpb_output_delay, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := bits_of_time_offset, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := begin_at_recovery, parameters := [], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"n", 0⟩, ⟨"at", 0⟩], outer := [], gives := none, outputs := [] },
  { function := has_no_references, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := factor_of, parameters := [{ name := "kind", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := most_rate, parameters := [{ name := "kind", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := most_size, parameters := [{ name := "kind", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := infer_buffers, parameters := [], locals := [⟨"kind", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_6_4, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_6_4_1, parameters := [{ name := "mbAddr", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"xO", 0⟩, ⟨"yO", 0⟩], outer := [], gives := none, outputs := ["x", "y"] },
  { function := process_6_4_2, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_6_4_2_1, parameters := [{ name := "mbPartIdx", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := ["x", "y"] },
  { function := process_6_4_2_2, parameters := [{ name := "mbPartIdx", levels := 0 }, { name := "subMbPartIdx", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := ["x", "y"] },
  { function := process_6_4_3, parameters := [{ name := "luma4x4BlkIdx", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := ["x", "y"] },
  { function := process_6_4_4, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_6_4_5, parameters := [{ name := "luma8x8BlkIdx", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := ["x", "y"] },
  { function := process_6_4_6, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_6_4_7, parameters := [{ name := "chroma4x4BlkIdx", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := ["x", "y"] },
  { function := process_6_4_8, parameters := [{ name := "mbAddr", levels := 0 }], locals := [], outer := [], gives := none, outputs := ["mbAddr"] },
  { function := process_6_4_9, parameters := [], locals := [⟨"mbAddrN", 1⟩], outer := [], gives := none, outputs := ["mbAddrN"] },
  { function := process_6_4_10, parameters := [], locals := [⟨"mbAddrN", 1⟩], outer := [], gives := none, outputs := ["mbAddrN"] },
  { function := process_6_4_11, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_6_4_11_1, parameters := [], locals := [⟨"xD", 0⟩, ⟨"yD", 0⟩, ⟨"mbAddrN", 1⟩], outer := [], gives := none, outputs := ["mbAddrN"] },
  { function := process_6_4_11_2, parameters := [{ name := "luma8x8BlkIdx", levels := 0 }], locals := [⟨"xD", 0⟩, ⟨"yD", 0⟩, ⟨"xN", 0⟩, ⟨"yN", 0⟩, ⟨"mbAddrN", 1⟩, ⟨"xW", 0⟩, ⟨"yW", 0⟩, ⟨"luma8x8BlkIdxN", 1⟩], outer := [], gives := none, outputs := ["mbAddrN", "luma8x8BlkIdxN"] },
  { function := process_6_4_11_3, parameters := [{ name := "luma8x8BlkIdx", levels := 0 }], locals := [⟨"mbAddrN", 1⟩, ⟨"luma8x8BlkIdxN", 1⟩], outer := [], gives := none, outputs := ["mbAddrN", "luma8x8BlkIdxN"] },
  { function := process_6_4_11_4, parameters := [{ name := "luma4x4BlkIdx", levels := 0 }], locals := [⟨"xD", 0⟩, ⟨"yD", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"xN", 0⟩, ⟨"yN", 0⟩, ⟨"mbAddrN", 1⟩, ⟨"xW", 0⟩, ⟨"yW", 0⟩, ⟨"luma4x4BlkIdxN", 1⟩], outer := [], gives := none, outputs := ["mbAddrN", "luma4x4BlkIdxN"] },
  { function := process_6_4_11_5, parameters := [{ name := "chroma4x4BlkIdx", levels := 0 }], locals := [⟨"xD", 0⟩, ⟨"yD", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"xN", 0⟩, ⟨"yN", 0⟩, ⟨"mbAddrN", 1⟩, ⟨"xW", 0⟩, ⟨"yW", 0⟩, ⟨"chroma4x4BlkIdxN", 1⟩], outer := [], gives := none, outputs := ["mbAddrN", "chroma4x4BlkIdxN"] },
  { function := process_6_4_11_6, parameters := [{ name := "luma4x4BlkIdx", levels := 0 }], locals := [⟨"mbAddrN", 1⟩, ⟨"luma4x4BlkIdxN", 1⟩], outer := [], gives := none, outputs := ["mbAddrN", "luma4x4BlkIdxN"] },
  { function := process_6_4_11_7, parameters := [{ name := "mbPartIdx", levels := 0 }, { name := "currSubMbType", levels := 0 }, { name := "subMbPartIdx", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"xS", 0⟩, ⟨"yS", 0⟩, ⟨"predPartWidth", 0⟩, ⟨"xD", 0⟩, ⟨"yD", 0⟩, ⟨"xN", 0⟩, ⟨"yN", 0⟩, ⟨"mbAddrN", 1⟩, ⟨"xW", 0⟩, ⟨"yW", 0⟩, ⟨"mbPartIdxN", 1⟩, ⟨"subMbPartIdxN", 1⟩], outer := [], gives := none, outputs := ["mbAddrN", "mbPartIdxN", "subMbPartIdxN"] },
  { function := process_6_4_12, parameters := [{ name := "isChroma", levels := 0 }, { name := "xN", levels := 0 }, { name := "yN", levels := 0 }], locals := [⟨"maxW", 0⟩, ⟨"maxH", 0⟩, ⟨"mbAddrAt", 0⟩, ⟨"xW", 0⟩, ⟨"yW", 0⟩], outer := [], gives := none, outputs := ["mbAddrAt", "xW", "yW"] },
  { function := process_6_4_12_1, parameters := [{ name := "xN", levels := 0 }, { name := "yN", levels := 0 }, { name := "maxW", levels := 0 }, { name := "maxH", levels := 0 }], locals := [⟨"mbAddrN", 1⟩, ⟨"mbAddrAt", 0⟩, ⟨"xW", 0⟩, ⟨"yW", 0⟩], outer := [], gives := none, outputs := ["mbAddrAt", "xW", "yW"] },
  { function := process_6_4_12_2, parameters := [{ name := "xN", levels := 0 }, { name := "yN", levels := 0 }, { name := "maxW", levels := 0 }, { name := "maxH", levels := 0 }], locals := [⟨"mbAddrN", 1⟩, ⟨"currMbFrameFlag", 0⟩, ⟨"mbIsTopMbFlag", 0⟩, ⟨"yM", 0⟩, ⟨"mbAddrX", 0⟩, ⟨"mbAddrAt", 0⟩, ⟨"mbAddrXFrameFlag", 0⟩, ⟨"xW", 0⟩, ⟨"yW", 0⟩], outer := [], gives := none, outputs := ["mbAddrAt", "xW", "yW"] },
  { function := process_6_4_13, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_6_4_13_1, parameters := [{ name := "xP", levels := 0 }, { name := "yP", levels := 0 }], locals := [⟨"luma4x4BlkIdx", 0⟩], outer := [], gives := none, outputs := ["luma4x4BlkIdx"] },
  { function := process_6_4_13_2, parameters := [{ name := "xP", levels := 0 }, { name := "yP", levels := 0 }], locals := [⟨"chroma4x4BlkIdx", 0⟩], outer := [], gives := none, outputs := ["chroma4x4BlkIdx"] },
  { function := process_6_4_13_3, parameters := [{ name := "xP", levels := 0 }, { name := "yP", levels := 0 }], locals := [⟨"luma8x8BlkIdx", 0⟩], outer := [], gives := none, outputs := ["luma8x8BlkIdx"] },
  { function := process_6_4_13_4, parameters := [{ name := "xP", levels := 0 }, { name := "yP", levels := 0 }, { name := "mbType", levels := 0 }, { name := "subMbType", levels := 1 }], locals := [⟨"mbPartIdx", 0⟩, ⟨"subMbPartIdx", 0⟩], outer := [], gives := none, outputs := ["mbPartIdx", "subMbPartIdx"] },
  { function := Meant.process_8, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_1, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_2_1, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_2_1_1, parameters := [], locals := [⟨"prevPicOrderCntMsb", 0⟩, ⟨"prevPicOrderCntLsb", 0⟩], outer := [], gives := none, outputs := ["BottomFieldOrderCnt"] },
  { function := process_8_2_1_2, parameters := [], locals := [⟨"prevFrameNum", 0⟩, ⟨"prevFrameNumOffset", 0⟩, ⟨"absFrameNum", 0⟩, ⟨"picOrderCntCycleCnt", 0⟩, ⟨"frameNumInPicOrderCntCycle", 0⟩, ⟨"expectedPicOrderCnt", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := ["BottomFieldOrderCnt"] },
  { function := process_8_2_1_3, parameters := [], locals := [⟨"prevFrameNum", 0⟩, ⟨"prevFrameNumOffset", 0⟩, ⟨"tempPicOrderCnt", 0⟩], outer := [], gives := none, outputs := ["BottomFieldOrderCnt"] },
  { function := process_8_2_2, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_2_1, parameters := [], locals := [⟨"i", 0⟩, ⟨"iGroup", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_2_2, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_2_3, parameters := [], locals := [⟨"i", 0⟩, ⟨"iGroup", 0⟩, ⟨"yTopLeft", 0⟩, ⟨"xTopLeft", 0⟩, ⟨"yBottomRight", 0⟩, ⟨"xBottomRight", 0⟩, ⟨"y", 0⟩, ⟨"x", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_2_4, parameters := [], locals := [⟨"i", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"leftBound", 0⟩, ⟨"topBound", 0⟩, ⟨"rightBound", 0⟩, ⟨"bottomBound", 0⟩, ⟨"xDir", 0⟩, ⟨"yDir", 0⟩, ⟨"k", 0⟩, ⟨"mapUnitVacant", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_2_5, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_2_6, parameters := [], locals := [⟨"k", 0⟩, ⟨"j", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_2_7, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_2_8, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_4, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_2_4_1, parameters := [], locals := [⟨"s", 0⟩, ⟨"f", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_4_2, parameters := [], locals := [⟨"n", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_4_2_1, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_2_4_2_2, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_2_4_2_3, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_2_4_2_4, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_2_4_2_5, parameters := [{ name := "X", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := Meant.process_8_2_4_3, parameters := [], locals := [⟨"n", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_4_3_1, parameters := [{ name := "X", levels := 0 }], locals := [⟨"picNumLNoWrap", 1⟩, ⟨"picNumL", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_4_3_2, parameters := [{ name := "X", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_2_5, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_2_5_1, parameters := [], locals := [⟨"s", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_5_2, parameters := [], locals := [⟨"number", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_5_3, parameters := [], locals := [⟨"numShortTerm", 0⟩, ⟨"numLongTerm", 0⟩, ⟨"s", 0⟩, ⟨"isFull", 0⟩, ⟨"least", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_5_4, parameters := [], locals := [⟨"n", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_5_4_1, parameters := [], locals := [⟨"picNumX", 0⟩, ⟨"at", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_5_4_2, parameters := [], locals := [⟨"at", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_5_4_3, parameters := [], locals := [⟨"picNumX", 0⟩, ⟨"at", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_5_4_4, parameters := [], locals := [⟨"s", 0⟩, ⟨"f", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_5_4_5, parameters := [], locals := [⟨"s", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_5_4_6, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_3, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_3_1, parameters := [], locals := [⟨"luma4x4BlkIdx", 0⟩, ⟨"xO", 0⟩, ⟨"yO", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_1_1, parameters := [{ name := "luma4x4BlkIdx", levels := 0 }], locals := [⟨"mbAddrN", 1⟩, ⟨"luma4x4BlkIdxN", 1⟩, ⟨"dcPredModePredictedFlag", 0⟩, ⟨"intraMxMPredModeN", 1⟩, ⟨"predIntra4x4PredMode", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_1_2, parameters := [{ name := "luma4x4BlkIdx", levels := 0 }, { name := "cS_L", levels := 2 }], locals := [⟨"xO", 0⟩, ⟨"yO", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"xN", 0⟩, ⟨"yN", 0⟩, ⟨"mbAddrN", 1⟩, ⟨"xW", 0⟩, ⟨"yW", 0⟩, ⟨"p", 2⟩, ⟨"xM", 0⟩, ⟨"yM", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_1_2_1, parameters := [{ name := "p", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_1_2_2, parameters := [{ name := "p", levels := 2 }], locals := [⟨"y", 0⟩, ⟨"x", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_1_2_3, parameters := [{ name := "p", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_1_2_4, parameters := [{ name := "p", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_1_2_5, parameters := [{ name := "p", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_1_2_6, parameters := [{ name := "p", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"zVR", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_1_2_7, parameters := [{ name := "p", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"zHD", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_1_2_8, parameters := [{ name := "p", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_1_2_9, parameters := [{ name := "p", levels := 2 }], locals := [⟨"y", 0⟩, ⟨"x", 0⟩, ⟨"zHU", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_2, parameters := [], locals := [⟨"luma8x8BlkIdx", 0⟩, ⟨"xO", 0⟩, ⟨"yO", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_2_1, parameters := [{ name := "luma8x8BlkIdx", levels := 0 }], locals := [⟨"mbAddrN", 1⟩, ⟨"luma8x8BlkIdxN", 1⟩, ⟨"dcPredModePredictedFlag", 0⟩, ⟨"intraMxMPredModeN", 1⟩, ⟨"n", 0⟩, ⟨"predIntra8x8PredMode", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_2_2, parameters := [{ name := "luma8x8BlkIdx", levels := 0 }, { name := "cS_L", levels := 2 }], locals := [⟨"xO", 0⟩, ⟨"yO", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"xN", 0⟩, ⟨"yN", 0⟩, ⟨"mbAddrN", 1⟩, ⟨"xW", 0⟩, ⟨"yW", 0⟩, ⟨"p", 2⟩, ⟨"xM", 0⟩, ⟨"yM", 0⟩, ⟨"pprime", 2⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_2_2_1, parameters := [{ name := "p", levels := 2 }], locals := [⟨"pprime", 2⟩, ⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := ["pprime"] },
  { function := process_8_3_2_2_2, parameters := [{ name := "p", levels := 2 }, { name := "pprime", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_2_2_3, parameters := [{ name := "p", levels := 2 }, { name := "pprime", levels := 2 }], locals := [⟨"y", 0⟩, ⟨"x", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_2_2_4, parameters := [{ name := "p", levels := 2 }, { name := "pprime", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_2_2_5, parameters := [{ name := "p", levels := 2 }, { name := "pprime", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_2_2_6, parameters := [{ name := "p", levels := 2 }, { name := "pprime", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_2_2_7, parameters := [{ name := "p", levels := 2 }, { name := "pprime", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"zVR", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_2_2_8, parameters := [{ name := "p", levels := 2 }, { name := "pprime", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"zHD", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_2_2_9, parameters := [{ name := "p", levels := 2 }, { name := "pprime", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_2_2_10, parameters := [{ name := "p", levels := 2 }, { name := "pprime", levels := 2 }], locals := [⟨"y", 0⟩, ⟨"x", 0⟩, ⟨"zHU", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_3, parameters := [{ name := "cS_L", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"mbAddrN", 1⟩, ⟨"xW", 0⟩, ⟨"yW", 0⟩, ⟨"p", 2⟩, ⟨"xM", 0⟩, ⟨"yM", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_3_1, parameters := [{ name := "p", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_3_2, parameters := [{ name := "p", levels := 2 }], locals := [⟨"y", 0⟩, ⟨"x", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_3_3, parameters := [{ name := "p", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_3_4, parameters := [{ name := "p", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"a", 0⟩, ⟨"H", 0⟩, ⟨"i", 0⟩, ⟨"b", 0⟩, ⟨"V", 0⟩, ⟨"c", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_4, parameters := [{ name := "cS_C", levels := 3 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"mbAddrN", 1⟩, ⟨"xW", 0⟩, ⟨"yW", 0⟩, ⟨"p", 2⟩, ⟨"xL", 0⟩, ⟨"yL", 0⟩, ⟨"xM", 0⟩, ⟨"yM", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_4_1, parameters := [{ name := "C", levels := 0 }, { name := "p", levels := 2 }], locals := [⟨"chroma4x4BlkIdx", 0⟩, ⟨"xO", 0⟩, ⟨"yO", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_4_2, parameters := [{ name := "C", levels := 0 }, { name := "p", levels := 2 }], locals := [⟨"y", 0⟩, ⟨"x", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_4_3, parameters := [{ name := "C", levels := 0 }, { name := "p", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_4_4, parameters := [{ name := "C", levels := 0 }, { name := "p", levels := 2 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"xCF", 0⟩, ⟨"yCF", 0⟩, ⟨"a", 0⟩, ⟨"H", 0⟩, ⟨"i", 0⟩, ⟨"b", 0⟩, ⟨"V", 0⟩, ⟨"c", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_4_5, parameters := [], locals := [⟨"iCbCr", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3_5, parameters := [], locals := [⟨"dy", 0⟩, ⟨"xP", 0⟩, ⟨"yP", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_4, parameters := [], locals := [⟨"mbPartIdx", 0⟩, ⟨"subMbPartIdx", 0⟩, ⟨"xP", 0⟩, ⟨"yP", 0⟩, ⟨"xS", 0⟩, ⟨"yS", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_4_1, parameters := [{ name := "mbPartIdx", levels := 0 }, { name := "subMbPartIdx", levels := 0 }], locals := [⟨"currSubMbType", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_4_1_1, parameters := [], locals := [⟨"mbAddrN", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_4_1_2, parameters := [{ name := "mbPartIdx", levels := 0 }, { name := "subMbPartIdx", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_4_1_2_1, parameters := [{ name := "mbPartIdx", levels := 0 }, { name := "subMbPartIdx", levels := 0 }], locals := [⟨"firstRefPicL1Top", 0⟩, ⟨"firstRefPicL1Bottom", 0⟩, ⟨"topAbsDiffPOC", 0⟩, ⟨"bottomAbsDiffPOC", 0⟩, ⟨"isColOfFields", 0⟩, ⟨"luma4x4BlkIdx", 0⟩, ⟨"xCol", 0⟩, ⟨"yCol", 0⟩, ⟨"mbAddrX", 0⟩, ⟨"fieldDecodingFlagX", 0⟩, ⟨"mbAddrCol1", 0⟩, ⟨"mbAddrCol2", 0⟩, ⟨"mbAddrCol3", 0⟩, ⟨"mbAddrCol4", 0⟩, ⟨"mbAddrCol5", 0⟩, ⟨"mbAddrCol6", 0⟩, ⟨"mbAddrCol7", 0⟩, ⟨"yM", 0⟩, ⟨"mbTypeCol", 0⟩, ⟨"mbPartIdxCol", 0⟩, ⟨"subMbPartIdxCol", 0⟩, ⟨"predFlagLCol", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_4_1_2_2, parameters := [{ name := "mbPartIdx", levels := 0 }, { name := "subMbPartIdx", levels := 0 }], locals := [⟨"currSubMbType", 0⟩, ⟨"mbAddrN", 1⟩, ⟨"directZeroPredictionFlag", 0⟩, ⟨"colZeroFlag", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_4_1_2_3, parameters := [{ name := "mbPartIdx", levels := 0 }, { name := "subMbPartIdx", levels := 0 }], locals := [⟨"currPicOrField", 0⟩, ⟨"pic1", 0⟩, ⟨"pic0", 0⟩, ⟨"td", 0⟩, ⟨"tx", 0⟩, ⟨"tb", 0⟩, ⟨"compIdx", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_4_1_3, parameters := [{ name := "mbPartIdx", levels := 0 }, { name := "subMbPartIdx", levels := 0 }, { name := "currSubMbType", levels := 0 }, { name := "X", levels := 0 }], locals := [⟨"mbAddrN", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_4_1_3_1, parameters := [{ name := "X", levels := 0 }, { name := "mbAddrN", levels := 1 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_4_1_3_2, parameters := [{ name := "mbPartIdx", levels := 0 }, { name := "subMbPartIdx", levels := 0 }, { name := "currSubMbType", levels := 0 }, { name := "X", levels := 0 }, { name := "mbAddrN", levels := 1, isReference := true }], locals := [⟨"mbPartIdxN", 1⟩, ⟨"subMbPartIdxN", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_4_1_4, parameters := [{ name := "X", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_4_2, parameters := [{ name := "mbPartIdx", levels := 0 }, { name := "subMbPartIdx", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_4_2_1, parameters := [{ name := "X", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_4_2_2, parameters := [{ name := "mbPartIdx", levels := 0 }, { name := "subMbPartIdx", levels := 0 }, { name := "X", levels := 0 }], locals := [⟨"xM", 0⟩, ⟨"yM", 0⟩, ⟨"xP", 0⟩, ⟨"yP", 0⟩, ⟨"xS", 0⟩, ⟨"yS", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_4_2_2_1, parameters := [{ name := "X", levels := 0 }, { name := "whichPlane", levels := 0 }, { name := "xInt_L", levels := 0 }, { name := "yInt_L", levels := 0 }, { name := "xFrac_L", levels := 0 }, { name := "yFrac_L", levels := 0 }], locals := [⟨"G", 0⟩, ⟨"predicted", 0⟩, ⟨"A", 0⟩, ⟨"C", 0⟩, ⟨"M", 0⟩, ⟨"R", 0⟩, ⟨"T", 0⟩, ⟨"h1", 0⟩, ⟨"h", 0⟩, ⟨"d", 0⟩, ⟨"n", 0⟩, ⟨"E", 0⟩, ⟨"F", 0⟩, ⟨"H", 0⟩, ⟨"I", 0⟩, ⟨"J", 0⟩, ⟨"b1", 0⟩, ⟨"b", 0⟩, ⟨"a", 0⟩, ⟨"e", 0⟩, ⟨"cc", 0⟩, ⟨"dd", 0⟩, ⟨"m1", 0⟩, ⟨"ee", 0⟩, ⟨"ff", 0⟩, ⟨"j1", 0⟩, ⟨"j", 0⟩, ⟨"i", 0⟩, ⟨"s1", 0⟩, ⟨"s", 0⟩, ⟨"p", 0⟩, ⟨"f", 0⟩, ⟨"q", 0⟩, ⟨"c", 0⟩, ⟨"m", 0⟩, ⟨"g", 0⟩, ⟨"k", 0⟩, ⟨"r", 0⟩], outer := [], gives := none, outputs := ["predicted"] },
  { function := process_8_4_2_2_2, parameters := [{ name := "X", levels := 0 }, { name := "C", levels := 0 }, { name := "xInt_C", levels := 0 }, { name := "yInt_C", levels := 0 }, { name := "xFrac_C", levels := 0 }, { name := "yFrac_C", levels := 0 }], locals := [⟨"predicted", 0⟩], outer := [], gives := none, outputs := ["predicted"] },
  { function := process_8_4_2_3, parameters := [{ name := "C", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_4_2_3_1, parameters := [{ name := "C", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_4_2_3_2, parameters := [{ name := "C", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_4_3, parameters := [], locals := [⟨"implicitModeFlag", 0⟩, ⟨"explicitModeFlag", 0⟩, ⟨"currPicOrField", 0⟩, ⟨"pic0", 0⟩, ⟨"pic1", 0⟩, ⟨"tb", 0⟩, ⟨"td", 0⟩, ⟨"tx", 0⟩, ⟨"refIdxLWP", 1⟩, ⟨"iCbCr", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_5, parameters := [{ name := "blkIdx", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_5_1, parameters := [{ name := "luma4x4BlkIdx", levels := 0 }], locals := [⟨"c", 2⟩, ⟨"r", 2⟩, ⟨"xO", 0⟩, ⟨"yO", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"u", 2⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_5_2, parameters := [], locals := [⟨"c", 2⟩, ⟨"dcY", 2⟩, ⟨"luma4x4BlkIdx", 0⟩, ⟨"lumaList", 1⟩, ⟨"k", 0⟩, ⟨"r", 2⟩, ⟨"xO", 0⟩, ⟨"yO", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"rMb", 2⟩, ⟨"u", 2⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_5_3, parameters := [{ name := "luma8x8BlkIdx", levels := 0 }], locals := [⟨"c", 2⟩, ⟨"r", 2⟩, ⟨"xO", 0⟩, ⟨"yO", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"u", 2⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_5_4, parameters := [], locals := [⟨"iCbCr", 0⟩, ⟨"numChroma4x4Blks", 0⟩, ⟨"i", 0⟩, ⟨"c", 2⟩, ⟨"dcC", 2⟩, ⟨"chroma4x4BlkIdx", 0⟩, ⟨"chromaList", 1⟩, ⟨"k", 0⟩, ⟨"r", 2⟩, ⟨"xO", 0⟩, ⟨"yO", 0⟩, ⟨"j", 0⟩, ⟨"rMb", 2⟩, ⟨"u", 2⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_5_5, parameters := [], locals := [⟨"iCbCr", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_5_6, parameters := [{ name := "list", levels := 1 }, { name := "isScaling", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"c", 2⟩], outer := [], gives := none, outputs := ["c"] },
  { function := process_8_5_7, parameters := [{ name := "list", levels := 1 }, { name := "isScaling", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"c", 2⟩], outer := [], gives := none, outputs := ["c"] },
  { function := process_8_5_8, parameters := [], locals := [], outer := [], gives := none, outputs := ["QP_C", "QS_C"] },
  { function := process_8_5_9, parameters := [], locals := [⟨"mbIsInterFlag", 0⟩, ⟨"iYCbCr", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_5_10, parameters := [{ name := "bitDepth", levels := 0 }, { name := "qP", levels := 0 }, { name := "c", levels := 2 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"dcY", 2⟩, ⟨"e", 2⟩, ⟨"k", 0⟩, ⟨"f", 2⟩], outer := [], gives := none, outputs := ["dcY"] },
  { function := process_8_5_11, parameters := [{ name := "c", levels := 2 }], locals := [⟨"bitDepth", 0⟩, ⟨"qP", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"dcC", 2⟩, ⟨"f", 2⟩], outer := [], gives := none, outputs := ["dcC"] },
  { function := process_8_5_11_1, parameters := [{ name := "bitDepth", levels := 0 }, { name := "c", levels := 2 }], locals := [⟨"i", 0⟩, ⟨"f", 2⟩, ⟨"left", 0⟩, ⟨"right", 0⟩, ⟨"k", 0⟩], outer := [], gives := none, outputs := ["f"] },
  { function := process_8_5_11_2, parameters := [{ name := "bitDepth", levels := 0 }, { name := "qP", levels := 0 }, { name := "f", levels := 2 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"dcC", 2⟩], outer := [], gives := none, outputs := ["dcC"] },
  { function := process_8_5_12, parameters := [{ name := "c", levels := 2 }], locals := [⟨"bitDepth", 0⟩, ⟨"sMbFlag", 0⟩, ⟨"qP", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"r", 2⟩, ⟨"d", 2⟩], outer := [], gives := none, outputs := ["r"] },
  { function := process_8_5_12_1, parameters := [{ name := "bitDepth", levels := 0 }, { name := "qP", levels := 0 }, { name := "c", levels := 2 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"d", 2⟩], outer := [], gives := none, outputs := ["d"] },
  { function := process_8_5_12_2, parameters := [{ name := "bitDepth", levels := 0 }, { name := "d", levels := 2 }], locals := [⟨"i", 0⟩, ⟨"e", 2⟩, ⟨"f", 2⟩, ⟨"j", 0⟩, ⟨"g", 2⟩, ⟨"h", 2⟩, ⟨"r", 2⟩], outer := [], gives := none, outputs := ["r"] },
  { function := process_8_5_13, parameters := [{ name := "c", levels := 2 }], locals := [⟨"bitDepth", 0⟩, ⟨"qP", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"r", 2⟩, ⟨"d", 2⟩], outer := [], gives := none, outputs := ["r"] },
  { function := process_8_5_13_1, parameters := [{ name := "bitDepth", levels := 0 }, { name := "qP", levels := 0 }, { name := "c", levels := 2 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"d", 2⟩], outer := [], gives := none, outputs := ["d"] },
  { function := process_8_5_13_2, parameters := [{ name := "bitDepth", levels := 0 }, { name := "d", levels := 2 }], locals := [⟨"i", 0⟩, ⟨"e", 2⟩, ⟨"f", 2⟩, ⟨"g", 2⟩, ⟨"j", 0⟩, ⟨"h", 2⟩, ⟨"k", 2⟩, ⟨"m", 2⟩, ⟨"r", 2⟩], outer := [], gives := none, outputs := ["r"] },
  { function := process_8_5_14, parameters := [{ name := "u", levels := 2 }, { name := "blkSize", levels := 0 }, { name := "blkIdx", levels := 0 }], locals := [⟨"xP", 0⟩, ⟨"yP", 0⟩, ⟨"xO", 0⟩, ⟨"yO", 0⟩, ⟨"nE", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"nW", 0⟩, ⟨"nH", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_5_15, parameters := [{ name := "nW", levels := 0 }, { name := "nH", levels := 0 }, { name := "horPredFlag", levels := 0 }, { name := "r", levels := 2, isReference := true }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"f", 2⟩], outer := [], gives := none, outputs := ["r"] },
  { function := Meant.process_8_6, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_6_1, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_6_1_1, parameters := [{ name := "luma4x4BlkIdx", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"p", 2⟩, ⟨"c_p", 2⟩, ⟨"c_r", 2⟩, ⟨"c_s", 2⟩, ⟨"c", 2⟩, ⟨"r", 2⟩, ⟨"u", 2⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_6_1_2, parameters := [], locals := [⟨"iCbCr", 0⟩, ⟨"chroma4x4BlkIdx", 0⟩, ⟨"xO", 0⟩, ⟨"yO", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"p", 2⟩, ⟨"c_p", 3⟩, ⟨"chromaList", 1⟩, ⟨"k", 0⟩, ⟨"c_r", 2⟩, ⟨"c_s", 2⟩, ⟨"c", 3⟩, ⟨"dc_p", 2⟩, ⟨"dc_s", 2⟩, ⟨"dc_r", 2⟩, ⟨"f", 2⟩, ⟨"r", 2⟩, ⟨"u", 2⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_6_2, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_6_2_1, parameters := [{ name := "luma4x4BlkIdx", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"p", 2⟩, ⟨"c_p", 2⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"c_s", 2⟩, ⟨"c_r", 2⟩, ⟨"c", 2⟩, ⟨"r", 2⟩, ⟨"u", 2⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_6_2_2, parameters := [], locals := [⟨"iCbCr", 0⟩, ⟨"chroma4x4BlkIdx", 0⟩, ⟨"xO", 0⟩, ⟨"yO", 0⟩, ⟨"p", 2⟩, ⟨"c_p", 3⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"c_s", 2⟩, ⟨"chromaList", 1⟩, ⟨"k", 0⟩, ⟨"c_r", 3⟩, ⟨"c", 3⟩, ⟨"dc_p", 2⟩, ⟨"dc_s", 2⟩, ⟨"dc_r", 2⟩, ⟨"f", 2⟩, ⟨"r", 2⟩, ⟨"u", 2⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_7, parameters := [], locals := [⟨"mbAddrN", 1⟩, ⟨"fieldMbInFrameFlag", 0⟩, ⟨"filterInternalEdgesFlag", 0⟩, ⟨"filterLeftMbEdgeFlag", 0⟩, ⟨"filterTopMbEdgeFlag", 0⟩, ⟨"k", 0⟩, ⟨"xE", 1⟩, ⟨"yE", 1⟩, ⟨"iCbCr", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_7_1, parameters := [{ name := "chromaEdgeFlag", levels := 0 }, { name := "iCbCr", levels := 0 }, { name := "verticalEdgeFlag", levels := 0 }, { name := "fieldModeInFrameFilteringFlag", levels := 0 }, { name := "xE", levels := 1 }, { name := "yE", levels := 1 }], locals := [⟨"nE", 0⟩, ⟨"dy", 0⟩, ⟨"xI", 0⟩, ⟨"yI", 0⟩, ⟨"xP", 0⟩, ⟨"yP", 0⟩, ⟨"k", 0⟩, ⟨"line", 0⟩, ⟨"i", 0⟩, ⟨"q", 1⟩, ⟨"p", 1⟩, ⟨"pprime", 1⟩, ⟨"qprime", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_7_2, parameters := [{ name := "p", levels := 1 }, { name := "q", levels := 1 }, { name := "chromaEdgeFlag", levels := 0 }, { name := "verticalEdgeFlag", levels := 0 }], locals := [⟨"bS", 0⟩, ⟨"filterOffsetA", 0⟩, ⟨"filterOffsetB", 0⟩, ⟨"z", 0⟩, ⟨"filterSamplesFlag", 0⟩, ⟨"indexA", 0⟩, ⟨"alpha", 0⟩, ⟨"beta", 0⟩, ⟨"chromaStyleFilteringFlag", 0⟩, ⟨"pprime", 1⟩, ⟨"qprime", 1⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := ["pprime", "qprime"] },
  { function := process_8_7_2_1, parameters := [{ name := "p", levels := 1 }, { name := "q", levels := 1 }, { name := "verticalEdgeFlag", levels := 0 }], locals := [⟨"mixedModeEdgeFlag", 0⟩, ⟨"bS", 0⟩], outer := [], gives := none, outputs := ["bS"] },
  { function := process_8_7_2_2, parameters := [{ name := "p", levels := 1 }, { name := "q", levels := 1 }, { name := "chromaEdgeFlag", levels := 0 }, { name := "bS", levels := 0 }, { name := "filterOffsetA", levels := 0 }, { name := "filterOffsetB", levels := 0 }, { name := "qP_z", levels := 1 }], locals := [⟨"indexA", 0⟩, ⟨"indexB", 0⟩, ⟨"alphaprime", 0⟩, ⟨"betaprime", 0⟩, ⟨"alpha", 0⟩, ⟨"beta", 0⟩, ⟨"filterSamplesFlag", 0⟩], outer := [], gives := none, outputs := ["filterSamplesFlag", "indexA", "alpha", "beta"] },
  { function := process_8_7_2_3, parameters := [{ name := "p", levels := 1 }, { name := "q", levels := 1 }, { name := "chromaEdgeFlag", levels := 0 }, { name := "chromaStyleFilteringFlag", levels := 0 }, { name := "bS", levels := 0 }, { name := "beta", levels := 0 }, { name := "indexA", levels := 0 }], locals := [⟨"delta", 0⟩, ⟨"pprime", 1⟩, ⟨"qprime", 1⟩], outer := [], gives := none, outputs := ["pprime", "qprime"] },
  { function := process_8_7_2_4, parameters := [{ name := "p", levels := 1 }, { name := "q", levels := 1 }, { name := "chromaEdgeFlag", levels := 0 }, { name := "chromaStyleFilteringFlag", levels := 0 }, { name := "alpha", levels := 0 }, { name := "beta", levels := 0 }], locals := [⟨"pprime", 1⟩, ⟨"qprime", 1⟩], outer := [], gives := none, outputs := ["pprime", "qprime"] },
  { function := process_9, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_2_1, parameters := [], locals := [⟨"mbAddrN", 1⟩, ⟨"luma4x4BlkIdxN", 1⟩, ⟨"chroma4x4BlkIdxN", 1⟩, ⟨"availableFlagN", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_9_3, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_1, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_1_1, parameters := [{ name := "m", levels := 0 }, { name := "n", levels := 0 }], locals := [⟨"preCtxState", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_9_3_1_2, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_2, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_2_1, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_2_2, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_2_3, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_2_4, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_2_5, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_2_6, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_2_7, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_1, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_1_1, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_1_1_1, parameters := [], locals := [⟨"mbAddrN", 1⟩, ⟨"condTermFlagN", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_1_1_2, parameters := [], locals := [⟨"mbAddrN", 1⟩, ⟨"condTermFlagN", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_1_1_3, parameters := [], locals := [⟨"mbAddrN", 1⟩, ⟨"condTermFlagN", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_1_1_4, parameters := [], locals := [⟨"mbAddrN", 1⟩, ⟨"luma8x8BlkIdxN", 1⟩, ⟨"condTermFlagN", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_1_1_5, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_1_1_6, parameters := [{ name := "mbPartIdx", levels := 0 }, { name := "currSubMbType", levels := 0 }, { name := "subMbPartIdx", levels := 0 }, { name := "X", levels := 0 }], locals := [⟨"mbAddrN", 1⟩, ⟨"mbPartIdxN", 1⟩, ⟨"subMbPartIdxN", 1⟩, ⟨"refIdxZeroFlagN", 1⟩, ⟨"predModeEqualFlagN", 1⟩, ⟨"condTermFlagN", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_1_1_7, parameters := [{ name := "mbPartIdx", levels := 0 }, { name := "currSubMbType", levels := 0 }, { name := "subMbPartIdx", levels := 0 }, { name := "X", levels := 0 }], locals := [⟨"mbAddrN", 1⟩, ⟨"mbPartIdxN", 1⟩, ⟨"subMbPartIdxN", 1⟩, ⟨"compIdx", 0⟩, ⟨"predModeEqualFlagN", 1⟩, ⟨"absMvdCompN", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_1_1_8, parameters := [], locals := [⟨"mbAddrN", 1⟩, ⟨"condTermFlagN", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_1_1_9, parameters := [{ name := "luma4x4BlkIdx", levels := 0 }, { name := "chroma4x4BlkIdx", levels := 0 }, { name := "luma8x8BlkIdx", levels := 0 }, { name := "cb4x4BlkIdx", levels := 0 }, { name := "cb8x8BlkIdx", levels := 0 }, { name := "cr4x4BlkIdx", levels := 0 }, { name := "cr8x8BlkIdx", levels := 0 }], locals := [⟨"N", 0⟩, ⟨"mbAddrN", 1⟩, ⟨"transBlockN", 1⟩, ⟨"luma4x4BlkIdxN", 1⟩, ⟨"chroma4x4BlkIdxN", 1⟩, ⟨"luma8x8BlkIdxN", 1⟩, ⟨"cb4x4BlkIdxN", 1⟩, ⟨"cb8x8BlkIdxN", 1⟩, ⟨"cr4x4BlkIdxN", 1⟩, ⟨"cr8x8BlkIdxN", 1⟩], outer := [("condTermFlagN", "9.3.3.1.1.9: condTermFlagN")], gives := none, outputs := [] },
  { function := process_9_3_3_1_1_10, parameters := [], locals := [⟨"mbAddrN", 1⟩, ⟨"condTermFlagN", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_1_2, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_1_3, parameters := [{ name := "IsOfMap", levels := 0 }, { name := "IsLast", levels := 0 }, { name := "levelListIdx", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_2, parameters := [{ name := "ctxIdx", levels := 0 }, { name := "bypassFlag", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_2_1, parameters := [], locals := [⟨"qCodIRangeIdx", 0⟩, ⟨"codIRangeLPS", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_2_1_1, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_2_2, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_2_3, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_9_3_3_2_4, parameters := [], locals := [], outer := [], gives := none, outputs := [] }]

/-- The calls that start a process. -/
def calls : List (String × String) := [
  ]

/-- What stays for all that follows. -/
def shared : List Variable :=
  [⟨"9.3.3.1.1.9: condTermFlagN", 1⟩, ⟨"Assumed_Cycles", 0⟩, ⟨"Assumed_Order", 0⟩, ⟨"BitDepth_C", 0⟩, ⟨"BitDepth_Y", 0⟩, ⟨"BitRate", 1⟩, ⟨"BlockIdx", 0⟩, ⟨"BlockKind", 0⟩, ⟨"BlockPlane", 0⟩, ⟨"BlockSize", 0⟩, ⟨"BottomFieldOrderCnt", 0⟩, ⟨"BottomOf", 1⟩, ⟨"BufferKind", 0⟩, ⟨"C", 0⟩, ⟨"ChangeBy", 2⟩, ⟨"ChangeCount", 1⟩, ⟨"ChangeOf", 2⟩, ⟨"ChangedList", 0⟩, ⟨"ChromaACLevel", 3⟩, ⟨"ChromaArrayType", 0⟩, ⟨"ChromaDCLevel", 2⟩, ⟨"ChromaModeOf", 1⟩, ⟨"ChromaPatternOf", 1⟩, ⟨"ClockApart", 1⟩, ⟨"ClockCounting", 1⟩, ⟨"ClockDropped", 1⟩, ⟨"ClockFrames", 1⟩, ⟨"ClockHours", 1⟩, ⟨"ClockInFields", 1⟩, ⟨"ClockMinutes", 1⟩, ⟨"ClockOffset", 1⟩, ⟨"ClockScan", 1⟩, ⟨"ClockSeconds", 1⟩, ⟨"CodedBlockPatternChroma", 0⟩, ⟨"CodedBlockPatternLuma", 0⟩, ⟨"CodedFrom", 0⟩, ⟨"CodedOf", 3⟩, ⟨"Component", 0⟩, ⟨"CountOf", 3⟩, ⟨"CpbDpbDelaysPresentFlag", 0⟩, ⟨"CpbSize", 1⟩, ⟨"CropUnitX", 0⟩, ⟨"CropUnitY", 0⟩, ⟨"CroppedHeight", 0⟩, ⟨"CroppedWidth", 0⟩, ⟨"CurrMbAddr", 0⟩, ⟨"CurrPic", 0⟩, ⟨"CurrPicNum", 0⟩, ⟨"DeltaOf", 1⟩, ⟨"DepthFlag", 0⟩, ⟨"DifferenceOf", 1⟩, ⟨"DisableOf", 1⟩, ⟨"DistScaleFactor", 0⟩, ⟨"EdgeIsVertical", 0⟩, ⟨"EdgeStep", 0⟩, ⟨"EdgeX", 0⟩, ⟨"EdgeY", 0⟩, ⟨"ExpectedDeltaPerPicOrderCntCycle", 0⟩, ⟨"FieldsKept", 2⟩, ⟨"FieldsOf", 5⟩, ⟨"FilterOffsetA", 0⟩, ⟨"FilterOffsetB", 0⟩, ⟨"FirstIsBottom", 0⟩, ⟨"FirstIsOpen", 0⟩, ⟨"FirstIsReference", 0⟩, ⟨"FlagsKept", 4⟩, ⟨"FlagsOf", 3⟩, ⟨"Flat_4x4_16", 1⟩, ⟨"Flat_8x8_16", 1⟩, ⟨"FrameHeightInMbs", 0⟩, ⟨"FrameNum", 0⟩, ⟨"FrameNumOf", 1⟩, ⟨"FrameNumOfGap", 0⟩, ⟨"FrameNumOfReference", 0⟩, ⟨"FrameNumOffset", 0⟩, ⟨"FrameNumWrap", 0⟩, ⟨"FrameNumWrapOf", 1⟩, ⟨"Gray", 3⟩, ⟨"Has8x8Of", 1⟩, ⟨"HasBottom", 1⟩, ⟨"HasFields", 1⟩, ⟨"HasGapBehind", 0⟩, ⟨"HasOperation5", 0⟩, ⟨"HasPlanes", 1⟩, ⟨"HasTop", 1⟩, ⟨"IdrFlagOfPicture", 0⟩, ⟨"IdrPicFlag", 0⟩, ⟨"IndexReadOf", 3⟩, ⟨"IndicesKept", 4⟩, ⟨"IndicesOf", 3⟩, ⟨"Input_Size", 0⟩, ⟨"Intra16x16ACLevel_C", 3⟩, ⟨"Intra16x16DCLevel_C", 2⟩, ⟨"Intra16x16PredMode", 0⟩, ⟨"Intra4x4PredMode", 1⟩, ⟨"Intra8x8PredMode", 1⟩, ⟨"IsJoined", 0⟩, ⟨"IsMissing", 1⟩, ⟨"IsNeeded", 1⟩, ⟨"IsOfFields", 1⟩, ⟨"IsOfPairs", 1⟩, ⟨"IsSameParity", 0⟩, ⟨"IsSecond", 0⟩, ⟨"IsUsed", 1⟩, ⟨"Is_Vcl_Set", 0⟩, ⟨"Joined", 3⟩, ⟨"LastFrom", 0⟩, ⟨"LastNalBuffer", 0⟩, ⟨"LastVclBuffer", 0⟩, ⟨"Level4x4_C", 3⟩, ⟨"Level8x8_C", 3⟩, ⟨"LevelsFrom", 0⟩, ⟨"ListCount", 0⟩, ⟨"ListRead", 0⟩, ⟨"LongIndexOf", 1⟩, ⟨"LongMostOf", 1⟩, ⟨"LongNumberOf", 1⟩, ⟨"LongTermFrameIdx", 0⟩, ⟨"LongTermFrameIdxOf", 1⟩, ⟨"LongTermPicNum", 0⟩, ⟨"LumaPatternOf", 1⟩, ⟨"LumaPlane", 0⟩, ⟨"MapFrom", 0⟩, ⟨"MapUnitsInSliceGroup0", 0⟩, ⟨"MarkOf", 2⟩, ⟨"MaxFrameNum", 0⟩, ⟨"MaxLongTermFrameIdx", 0⟩, ⟨"MaxPicNum", 0⟩, ⟨"MaxPicOrderCntLsb", 0⟩, ⟨"MbHeightC", 0⟩, ⟨"MbIsField", 1⟩, ⟨"MbSide", 1⟩, ⟨"MbToSliceGroupMap", 1⟩, ⟨"MbWidthC", 0⟩, ⟨"MbaffFrameFlag", 0⟩, ⟨"ModesOf4x4", 2⟩, ⟨"ModesOf8x8", 2⟩, ⟨"MotionAt", 4⟩, ⟨"MotionKept", 6⟩, ⟨"MotionOf", 5⟩, ⟨"MvCnt", 0⟩, ⟨"MvL", 4⟩, ⟨"MvdOf", 3⟩, ⟨"N", 0⟩, ⟨"NalDelay", 1⟩, ⟨"NalHrdBpPresentFlag", 0⟩, ⟨"NalOffset", 1⟩, ⟨"NextOf", 1⟩, ⟨"NoPicture", 0⟩, ⟨"NumBytesInRBSP", 0⟩, ⟨"NumC8x8", 0⟩, ⟨"NumClockTS", 0⟩, ⟨"NumberOf", 1⟩, ⟨"NumbersKept", 4⟩, ⟨"NumbersOf", 3⟩, ⟨"OffsetAOf", 1⟩, ⟨"OffsetBOf", 1⟩, ⟨"OperationCount", 0⟩, ⟨"OperationOf", 1⟩, ⟨"PairOf", 0⟩, ⟨"Part", 0⟩, ⟨"PartBegin", 1⟩, ⟨"PartEnd", 1⟩, ⟨"PartRead", 0⟩, ⟨"PayloadEnd", 0⟩, ⟨"PicHeightInMapUnits", 0⟩, ⟨"PicHeightInMbs", 0⟩, ⟨"PicHeightInSamples_C", 0⟩, ⟨"PicHeightInSamples_L", 0⟩, ⟨"PicNum", 0⟩, ⟨"PicNumOf", 2⟩, ⟨"PicOrderCntMsb", 0⟩, ⟨"PicSizeInMapUnits", 0⟩, ⟨"PicSizeInMbs", 0⟩, ⟨"PicWidthInMbs", 0⟩, ⟨"PicWidthInSamples_C", 0⟩, ⟨"PicWidthInSamples_L", 0⟩, ⟨"PictureAt", 3⟩, ⟨"PictureCount", 0⟩, ⟨"PlaceCount", 1⟩, ⟨"PlaceOf", 2⟩, ⟨"PlanesOf", 4⟩, ⟨"PredFlagL", 2⟩, ⟨"PrevFrameNum", 0⟩, ⟨"PrevFrameNumOffset", 0⟩, ⟨"PrevHasOperation5", 0⟩, ⟨"PrevRefFrameNum", 0⟩, ⟨"PrevRefHasOperation5", 0⟩, ⟨"PrevRefIsBottom", 0⟩, ⟨"PrevRefPicOrderCntLsb", 0⟩, ⟨"PrevRefPicOrderCntMsb", 0⟩, ⟨"PrevRefTopFieldOrderCnt", 0⟩, ⟨"Prior", 1⟩, ⟨"QP_C", 0⟩, ⟨"QP_Y", 0⟩, ⟨"QP_Y_PREV", 0⟩, ⟨"QPprime_C", 0⟩, ⟨"QPprime_Y", 0⟩, ⟨"QS_C", 0⟩, ⟨"QS_Y", 0⟩, ⟨"QpBdOffset_C", 0⟩, ⟨"QpBdOffset_Y", 0⟩, ⟨"QpOf", 1⟩, ⟨"RatesOf", 2⟩, ⟨"RawMbBits", 0⟩, ⟨"RefIdxL", 2⟩, ⟨"RefPicList", 2⟩, ⟨"ReferenceOfPicture", 0⟩, ⟨"S", 3⟩, ⟨"SampleHeight", 0⟩, ⟨"SampleWidth", 0⟩, ⟨"ScalingList4x4", 2⟩, ⟨"ScalingList8x8", 2⟩, ⟨"SchedSelIdx", 0⟩, ⟨"SeiExtensionBitsPresentFlag", 0⟩, ⟨"SizesOf", 2⟩, ⟨"SliceGroupChangeRate", 0⟩, ⟨"SliceNumber", 0⟩, ⟨"SliceOf", 1⟩, ⟨"SliceQP_Y", 0⟩, ⟨"SliceTypeOf", 1⟩, ⟨"Sprime", 3⟩, ⟨"SubHeightC", 0⟩, ⟨"SubPartRead", 0⟩, ⟨"SubTypesKept", 3⟩, ⟨"SubTypesOf", 2⟩, ⟨"SubWidthC", 0⟩, ⟨"TopFieldOrderCnt", 0⟩, ⟨"TopOf", 1⟩, ⟨"TopWaits", 0⟩, ⟨"TransformBypassModeFlag", 0⟩, ⟨"TypeOf", 1⟩, ⟨"TypesKept", 2⟩, ⟨"UnusedShortTermFrameNum", 0⟩, ⟨"UseDefaultScalingMatrix4x4Flag", 1⟩, ⟨"UseDefaultScalingMatrix8x8Flag", 1⟩, ⟨"VclDelay", 1⟩, ⟨"VclHrdBpPresentFlag", 0⟩, ⟨"VclOffset", 1⟩, ⟨"WeightScale4x4", 2⟩, ⟨"WeightScale8x8", 2⟩, ⟨"X", 0⟩, ⟨"XInSide", 1⟩, ⟨"YInSide", 1⟩, ⟨"a_p", 0⟩, ⟨"a_q", 0⟩, ⟨"abs_diff_pic_num_minus1", 0⟩, ⟨"accurate_statistics_flag", 0⟩, ⟨"adaptive_ref_pic_marking_mode_flag", 0⟩, ⟨"additional_extension2_data_flag", 0⟩, ⟨"additional_extension2_flag", 0⟩, ⟨"additional_extension_flag", 0⟩, ⟨"alpha_incr_flag", 0⟩, ⟨"alpha_opaque_value", 0⟩, ⟨"alpha_transparent_value", 0⟩, ⟨"ambient_illuminance", 0⟩, ⟨"ambient_light_x", 0⟩, ⟨"ambient_light_y", 0⟩, ⟨"anticlockwise_rotation", 0⟩, ⟨"aspect_ratio_idc", 0⟩, ⟨"aspect_ratio_info_present_flag", 0⟩, ⟨"aux_format_idc", 0⟩, ⟨"avc_3d_extension_flag", 0⟩, ⟨"average_bit_rate", 0⟩, ⟨"average_frame_rate", 0⟩, ⟨"average_rate_flag", 0⟩, ⟨"binIdx", 0⟩, ⟨"binVal", 0⟩, ⟨"bit_depth_aux_minus8", 0⟩, ⟨"bit_depth_chroma_minus8", 0⟩, ⟨"bit_depth_luma_minus8", 0⟩, ⟨"bit_equal_to_one", 0⟩, ⟨"bit_equal_to_zero", 0⟩, ⟨"bit_rate_scale", 0⟩, ⟨"bit_rate_value_minus1", 1⟩, ⟨"bitstream_restriction_flag", 0⟩, ⟨"blending_mode_id", 0⟩, ⟨"bottom_field_flag", 0⟩, ⟨"bottom_field_pic_order_in_frame_present_flag", 0⟩, ⟨"bottom_gb_height", 0⟩, ⟨"bottom_right", 1⟩, ⟨"broken_link_flag", 0⟩, ⟨"byte_alignment_bit_equal_to_one", 0⟩, ⟨"cabac_alignment_one_bit", 0⟩, ⟨"cabac_init_idc", 0⟩, ⟨"cabac_zero_word", 0⟩, ⟨"camera_iso_speed_idc", 0⟩, ⟨"camera_iso_speed_value", 0⟩, ⟨"cbr_flag", 1⟩, ⟨"ccv_avg_luminance_value", 0⟩, ⟨"ccv_avg_luminance_value_present_flag", 0⟩, ⟨"ccv_cancel_flag", 0⟩, ⟨"ccv_max_luminance_value", 0⟩, ⟨"ccv_max_luminance_value_present_flag", 0⟩, ⟨"ccv_min_luminance_value", 0⟩, ⟨"ccv_min_luminance_value_present_flag", 0⟩, ⟨"ccv_persistence_flag", 0⟩, ⟨"ccv_primaries_present_flag", 0⟩, ⟨"ccv_primaries_x", 0⟩, ⟨"ccv_primaries_y", 0⟩, ⟨"ccv_reserved_zero_2bits", 0⟩, ⟨"changing_slice_group_idc", 0⟩, ⟨"chroma_format_idc", 0⟩, ⟨"chroma_loc_info_present_flag", 0⟩, ⟨"chroma_log2_weight_denom", 0⟩, ⟨"chroma_offset_l", 3⟩, ⟨"chroma_qp_index_offset", 0⟩, ⟨"chroma_sample_loc_type_bottom_field", 0⟩, ⟨"chroma_sample_loc_type_top_field", 0⟩, ⟨"chroma_weight_l", 3⟩, ⟨"chroma_weight_l_flag", 1⟩, ⟨"clock_timestamp_flag", 1⟩, ⟨"cmp_cancel_flag", 0⟩, ⟨"cmp_persistence_flag", 0⟩, ⟨"cnt_dropped_flag", 0⟩, ⟨"codIOffset", 0⟩, ⟨"codIRange", 0⟩, ⟨"coded_block_flag", 0⟩, ⟨"coded_block_pattern", 0⟩, ⟨"coded_data_bit_depth", 0⟩, ⟨"coded_pivot_value", 0⟩, ⟨"coeff_abs_level_minus1", 1⟩, ⟨"coeff_sign_flag", 1⟩, ⟨"coeff_token", 0⟩, ⟨"colPic", 0⟩, ⟨"colour_description_present_flag", 0⟩, ⟨"colour_plane_id", 0⟩, ⟨"colour_primaries", 0⟩, ⟨"colour_remap_cancel_flag", 0⟩, ⟨"colour_remap_coeffs", 0⟩, ⟨"colour_remap_full_range_flag", 0⟩, ⟨"colour_remap_id", 0⟩, ⟨"colour_remap_input_bit_depth", 0⟩, ⟨"colour_remap_matrix_coefficients", 0⟩, ⟨"colour_remap_matrix_present_flag", 0⟩, ⟨"colour_remap_output_bit_depth", 0⟩, ⟨"colour_remap_primaries", 0⟩, ⟨"colour_remap_repetition_period", 0⟩, ⟨"colour_remap_transfer_function", 0⟩, ⟨"colour_remap_video_signal_info_present_flag", 0⟩, ⟨"comp_model_present_flag", 1⟩, ⟨"comp_model_value", 3⟩, ⟨"constituent_picture_matching_flag", 0⟩, ⟨"constrained_intra_pred_flag", 0⟩, ⟨"constraint_set0_flag", 0⟩, ⟨"constraint_set1_flag", 0⟩, ⟨"constraint_set2_flag", 0⟩, ⟨"constraint_set3_flag", 0⟩, ⟨"constraint_set4_flag", 0⟩, ⟨"constraint_set5_flag", 0⟩, ⟨"content_interpretation_type", 0⟩, ⟨"counting_type", 0⟩, ⟨"cpb_cnt_minus1", 0⟩, ⟨"cpb_removal_delay", 0⟩, ⟨"cpb_removal_delay_length_minus1", 0⟩, ⟨"cpb_size_scale", 0⟩, ⟨"cpb_size_value_minus1", 1⟩, ⟨"ct_type", 0⟩, ⟨"ctxBlockCat", 0⟩, ⟨"ctxIdxInc", 0⟩, ⟨"ctxIdxOffset", 0⟩, ⟨"current_frame_is_frame0_flag", 0⟩, ⟨"current_frame_is_left_view_flag", 0⟩, ⟨"deblocking_display_preference_cancel_flag", 0⟩, ⟨"deblocking_display_preference_repetition_period", 0⟩, ⟨"deblocking_filter_control_present_flag", 0⟩, ⟨"dec_frame_buffering_constraint_flag", 0⟩, ⟨"delta_pic_order_always_zero_flag", 0⟩, ⟨"delta_pic_order_cnt", 1⟩, ⟨"delta_pic_order_cnt_bottom", 0⟩, ⟨"delta_scale", 0⟩, ⟨"delta_spare_frame_num", 0⟩, ⟨"depth_flag", 0⟩, ⟨"difference_of_pic_nums_minus1", 0⟩, ⟨"direct_8x8_inference_flag", 0⟩, ⟨"direct_spatial_mv_pred_flag", 0⟩, ⟨"disable_deblocking_filter_idc", 0⟩, ⟨"discontinuity_flag", 0⟩, ⟨"display_orientation_cancel_flag", 0⟩, ⟨"display_orientation_extension_flag", 0⟩, ⟨"display_orientation_repetition_period", 0⟩, ⟨"display_primaries_x", 1⟩, ⟨"display_primaries_y", 1⟩, ⟨"display_prior_to_deblocking_preferred_flag", 0⟩, ⟨"dpb_output_delay", 0⟩, ⟨"dpb_output_delay_length_minus1", 0⟩, ⟨"duration_flag", 0⟩, ⟨"emulation_prevention_three_byte", 0⟩, ⟨"end_of_slice_flag", 0⟩, ⟨"entropy_coding_mode_flag", 0⟩, ⟨"exact_match_flag", 0⟩, ⟨"exact_sample_value_match_flag", 0⟩, ⟨"exposure_compensation_value_denom_idc", 0⟩, ⟨"exposure_compensation_value_numerator", 0⟩, ⟨"exposure_compensation_value_sign_flag", 0⟩, ⟨"exposure_index_idc", 0⟩, ⟨"exposure_index_value", 0⟩, ⟨"extended_range_white_level", 0⟩, ⟨"extended_white_level_luma_code_value", 0⟩, ⟨"ff_byte", 0⟩, ⟨"field_pic_flag", 0⟩, ⟨"field_views_flag", 0⟩, ⟨"film_grain_bit_depth_chroma_minus8", 0⟩, ⟨"film_grain_bit_depth_luma_minus8", 0⟩, ⟨"film_grain_characteristics_cancel_flag", 0⟩, ⟨"film_grain_characteristics_repetition_period", 0⟩, ⟨"film_grain_colour_primaries", 0⟩, ⟨"film_grain_full_range_flag", 0⟩, ⟨"film_grain_matrix_coefficients", 0⟩, ⟨"film_grain_model_id", 0⟩, ⟨"film_grain_transfer_characteristics", 0⟩, ⟨"filter_hint_size_x", 0⟩, ⟨"filter_hint_size_y", 0⟩, ⟨"filter_hint_type", 0⟩, ⟨"filter_hint_value", 0⟩, ⟨"first_mb_in_slice", 0⟩, ⟨"first_ref_pic_flag", 0⟩, ⟨"fixed_frame_rate_flag", 0⟩, ⟨"fixed_shutter_interval_within_cvs_flag", 0⟩, ⟨"forbidden_zero_bit", 0⟩, ⟨"frame0_flipped_flag", 0⟩, ⟨"frame0_grid_position_x", 0⟩, ⟨"frame0_grid_position_y", 0⟩, ⟨"frame0_self_contained_flag", 0⟩, ⟨"frame1_grid_position_x", 0⟩, ⟨"frame1_grid_position_y", 0⟩, ⟨"frame1_self_contained_flag", 0⟩, ⟨"frame_crop_bottom_offset", 0⟩, ⟨"frame_crop_left_offset", 0⟩, ⟨"frame_crop_right_offset", 0⟩, ⟨"frame_crop_top_offset", 0⟩, ⟨"frame_cropping_flag", 0⟩, ⟨"frame_mbs_only_flag", 0⟩, ⟨"frame_num", 0⟩, ⟨"frame_packing_arrangement_cancel_flag", 0⟩, ⟨"frame_packing_arrangement_extension_flag", 0⟩, ⟨"frame_packing_arrangement_id", 0⟩, ⟨"frame_packing_arrangement_repetition_period", 0⟩, ⟨"frame_packing_arrangement_reserved_byte", 0⟩, ⟨"frame_packing_arrangement_type", 0⟩, ⟨"full_frame_freeze_repetition_period", 0⟩, ⟨"full_timestamp_flag", 0⟩, ⟨"gaps_in_frame_num_value_allowed_flag", 0⟩, ⟨"gb_not_used_for_pred_flag", 0⟩, ⟨"gb_type", 0⟩, ⟨"guard_band_flag", 0⟩, ⟨"hor_flip", 0⟩, ⟨"hours_flag", 0⟩, ⟨"hours_value", 0⟩, ⟨"idr_pic_id", 0⟩, ⟨"initial_cpb_removal_delay", 1⟩, ⟨"initial_cpb_removal_delay_length_minus1", 0⟩, ⟨"initial_cpb_removal_delay_offset", 1⟩, ⟨"intensity_interval_lower_bound", 2⟩, ⟨"intensity_interval_upper_bound", 2⟩, ⟨"intra_chroma_pred_mode", 0⟩, ⟨"itu_t_t35_country_code", 0⟩, ⟨"itu_t_t35_country_code_extension_byte", 0⟩, ⟨"itu_t_t35_payload_byte", 0⟩, ⟨"last_payload_size_byte", 0⟩, ⟨"last_payload_type_byte", 0⟩, ⟨"last_pic_flag", 0⟩, ⟨"last_significant_coeff_flag", 1⟩, ⟨"leading_non_ref_pic_flag", 0⟩, ⟨"leading_zero_8bits", 0⟩, ⟨"left_gb_width", 0⟩, ⟨"left_view_self_contained_flag", 0⟩, ⟨"level_idc", 0⟩, ⟨"level_prefix", 0⟩, ⟨"level_suffix", 0⟩, ⟨"log2_matrix_denom", 0⟩, ⟨"log2_max_frame_num_minus4", 0⟩, ⟨"log2_max_mv_length_horizontal", 0⟩, ⟨"log2_max_mv_length_vertical", 0⟩, ⟨"log2_max_pic_order_cnt_lsb_minus4", 0⟩, ⟨"log2_scale_factor", 0⟩, ⟨"logWD", 1⟩, ⟨"long_term_frame_idx", 0⟩, ⟨"long_term_pic_num", 0⟩, ⟨"long_term_reference_flag", 0⟩, ⟨"low_delay_hrd_flag", 0⟩, ⟨"luma_log2_weight_denom", 0⟩, ⟨"luma_offset_l", 2⟩, ⟨"luma_weight_l", 2⟩, ⟨"luma_weight_l_flag", 1⟩, ⟨"manifest_num_sei_msg_types", 0⟩, ⟨"manifest_sei_description", 0⟩, ⟨"manifest_sei_payload_type", 0⟩, ⟨"mapUnitToSliceGroupMap", 1⟩, ⟨"matrix_coefficients", 0⟩, ⟨"max_bits_per_mb_denom", 0⟩, ⟨"max_bytes_per_pic_denom", 0⟩, ⟨"max_content_light_level", 0⟩, ⟨"max_dec_frame_buffering", 0⟩, ⟨"max_display_mastering_luminance", 0⟩, ⟨"max_long_term_frame_idx_plus1", 0⟩, ⟨"max_num_ref_frames", 0⟩, ⟨"max_num_reorder_frames", 0⟩, ⟨"max_pic_average_light_level", 0⟩, ⟨"max_value", 0⟩, ⟨"mbAddrCol", 0⟩, ⟨"mb_adaptive_frame_field_flag", 0⟩, ⟨"mb_field_decoding_flag", 0⟩, ⟨"mb_qp_delta", 0⟩, ⟨"mb_skip_flag", 0⟩, ⟨"mb_skip_run", 0⟩, ⟨"mb_type", 0⟩, ⟨"memory_management_control_operation", 0⟩, ⟨"min_display_mastering_luminance", 0⟩, ⟨"min_value", 0⟩, ⟨"minutes_flag", 0⟩, ⟨"minutes_value", 0⟩, ⟨"modification_of_pic_nums_idc", 0⟩, ⟨"motion_vectors_over_pic_boundaries_flag", 0⟩, ⟨"mvCL", 2⟩, ⟨"mvCol", 1⟩, ⟨"mvL", 2⟩, ⟨"mvLN", 3⟩, ⟨"mvc_vui_parameters_present_flag", 0⟩, ⟨"mvd_l", 4⟩, ⟨"mvpL", 2⟩, ⟨"nC", 0⟩, ⟨"n_N", 1⟩, ⟨"n_frames", 0⟩, ⟨"nal_hrd_parameters_present_flag", 0⟩, ⟨"nal_ref_idc", 0⟩, ⟨"nal_unit_type", 0⟩, ⟨"next_frame_is_second_view_flag", 0⟩, ⟨"no_output_of_prior_pics_flag", 0⟩, ⟨"nominal_black_level_luma_code_value", 0⟩, ⟨"nominal_white_level_luma_code_value", 0⟩, ⟨"nuit_field_based_flag", 0⟩, ⟨"numDecodAbsLevelEq1", 0⟩, ⟨"numDecodAbsLevelGt1", 0⟩, ⟨"num_bits_in_prefix_indication_minus1", 0⟩, ⟨"num_intensity_intervals_minus1", 1⟩, ⟨"num_model_values_minus1", 1⟩, ⟨"num_packed_regions", 0⟩, ⟨"num_pivots", 0⟩, ⟨"num_ref_frames_in_pic_order_cnt_cycle", 0⟩, ⟨"num_ref_idx_active_override_flag", 0⟩, ⟨"num_ref_idx_l0_default_active_minus1", 0⟩, ⟨"num_ref_idx_l1_default_active_minus1", 0⟩, ⟨"num_ref_idx_l_active_minus1", 1⟩, ⟨"num_referenced_subseqs", 0⟩, ⟨"num_refinement_steps_minus1", 0⟩, ⟨"num_sei_prefix_indications_minus1", 0⟩, ⟨"num_slice_groups_in_set_minus1", 0⟩, ⟨"num_slice_groups_minus1", 0⟩, ⟨"num_spare_pics_minus1", 0⟩, ⟨"num_sub_seq_layers_minus1", 0⟩, ⟨"num_units_in_tick", 0⟩, ⟨"numberCol", 0⟩, ⟨"o_C", 2⟩, ⟨"offset_for_non_ref_pic", 0⟩, ⟨"offset_for_ref_frame", 1⟩, ⟨"offset_for_top_to_bottom_field", 0⟩, ⟨"omni_viewport_azimuth_centre", 0⟩, ⟨"omni_viewport_cancel_flag", 0⟩, ⟨"omni_viewport_cnt_minus1", 0⟩, ⟨"omni_viewport_elevation_centre", 0⟩, ⟨"omni_viewport_hor_range", 0⟩, ⟨"omni_viewport_id", 0⟩, ⟨"omni_viewport_persistence_flag", 0⟩, ⟨"omni_viewport_tilt_centre", 0⟩, ⟨"omni_viewport_ver_range", 0⟩, ⟨"original_bottom_field_flag", 0⟩, ⟨"original_field_pic_flag", 0⟩, ⟨"original_frame_num", 0⟩, ⟨"original_idr_flag", 0⟩, ⟨"overscan_appropriate_flag", 0⟩, ⟨"overscan_info_present_flag", 0⟩, ⟨"pStateIdx", 0⟩, ⟨"pStateIdxOf", 1⟩, ⟨"packed_picture_height", 0⟩, ⟨"packed_picture_width", 0⟩, ⟨"packed_region_height", 0⟩, ⟨"packed_region_left", 0⟩, ⟨"packed_region_top", 0⟩, ⟨"packed_region_width", 0⟩, ⟨"pan_scan_cnt_minus1", 0⟩, ⟨"pan_scan_rect_bottom_offset", 0⟩, ⟨"pan_scan_rect_cancel_flag", 0⟩, ⟨"pan_scan_rect_flag", 0⟩, ⟨"pan_scan_rect_id", 0⟩, ⟨"pan_scan_rect_left_offset", 0⟩, ⟨"pan_scan_rect_repetition_period", 0⟩, ⟨"pan_scan_rect_right_offset", 0⟩, ⟨"pan_scan_rect_top_offset", 0⟩, ⟨"partHeight", 0⟩, ⟨"partHeightC", 0⟩, ⟨"partWidth", 0⟩, ⟨"partWidthC", 0⟩, ⟨"pcm_alignment_zero_bit", 0⟩, ⟨"pcm_sample_chroma", 1⟩, ⟨"pcm_sample_luma", 1⟩, ⟨"picNumLPred", 1⟩, ⟨"pic_height_in_map_units_minus1", 0⟩, ⟨"pic_init_qp_minus26", 0⟩, ⟨"pic_init_qs_minus26", 0⟩, ⟨"pic_order_cnt_lsb", 0⟩, ⟨"pic_order_cnt_type", 0⟩, ⟨"pic_parameter_set_id", 0⟩, ⟨"pic_scaling_list_present_flag", 1⟩, ⟨"pic_scaling_matrix_present_flag", 0⟩, ⟨"pic_size_in_map_units_minus1", 0⟩, ⟨"pic_struct", 0⟩, ⟨"pic_struct_present_flag", 0⟩, ⟨"pic_width_in_mbs_minus1", 0⟩, ⟨"pitch_rotation", 0⟩, ⟨"post_lut_coded_value", 0⟩, ⟨"post_lut_num_val_minus1", 0⟩, ⟨"post_lut_target_value", 0⟩, ⟨"pre_lut_coded_value", 0⟩, ⟨"pre_lut_num_val_minus1", 0⟩, ⟨"pre_lut_target_value", 0⟩, ⟨"pred4x4_L", 2⟩, ⟨"pred8x8_L", 2⟩, ⟨"predFlagL", 1⟩, ⟨"predPart", 3⟩, ⟨"predPartL", 4⟩, ⟨"pred_C", 3⟩, ⟨"preferred_transfer_characteristics", 0⟩, ⟨"prefix_sei_payload_type", 0⟩, ⟨"prevMbAddr", 0⟩, ⟨"prev_intra4x4_pred_mode_flag", 1⟩, ⟨"prev_intra8x8_pred_mode_flag", 1⟩, ⟨"primary_pic_type", 0⟩, ⟨"profile_idc", 0⟩, ⟨"progressive_refinement_id", 0⟩, ⟨"proj_picture_height", 0⟩, ⟨"proj_picture_width", 0⟩, ⟨"proj_region_height", 0⟩, ⟨"proj_region_left", 0⟩, ⟨"proj_region_top", 0⟩, ⟨"proj_region_width", 0⟩, ⟨"qP_DC", 0⟩, ⟨"qP_I", 0⟩, ⟨"qP_Offset", 0⟩, ⟨"qP_av", 0⟩, ⟨"qP_z", 1⟩, ⟨"qS_I", 0⟩, ⟨"qpprime_y_zero_transform_bypass_flag", 0⟩, ⟨"quincunx_sampling_flag", 0⟩, ⟨"rbsp_alignment_zero_bit", 0⟩, ⟨"rbsp_byte", 1⟩, ⟨"rbsp_stop_one_bit", 0⟩, ⟨"recovery_frame_cnt", 0⟩, ⟨"redundant_pic_cnt", 0⟩, ⟨"redundant_pic_cnt_present_flag", 0⟩, ⟨"refIdxCol", 0⟩, ⟨"refIdxL", 1⟩, ⟨"refIdxLN", 2⟩, ⟨"refPicHeightEffective_C", 0⟩, ⟨"refPicHeightEffective_L", 0⟩, ⟨"refPicL", 4⟩, ⟨"ref_idx_l", 2⟩, ⟨"ref_pic_list_modification_flag_l", 1⟩, ⟨"ref_screen_luminance_white", 0⟩, ⟨"ref_sub_seq_direction", 0⟩, ⟨"ref_sub_seq_id", 0⟩, ⟨"ref_sub_seq_layer_num", 0⟩, ⟨"rem_intra4x4_pred_mode", 1⟩, ⟨"rem_intra8x8_pred_mode", 1⟩, ⟨"reserved_sei_message_payload_byte", 0⟩, ⟨"reserved_zero_2bits", 0⟩, ⟨"residual_block", 0⟩, ⟨"right_gb_width", 0⟩, ⟨"right_view_self_contained_flag", 0⟩, ⟨"roll_rotation", 0⟩, ⟨"run_before", 0⟩, ⟨"run_length_minus1", 1⟩, ⟨"rwp_cancel_flag", 0⟩, ⟨"rwp_gb_reserved_zero_3bits", 0⟩, ⟨"rwp_persistence_flag", 0⟩, ⟨"rwp_reserved_zero_4bits", 0⟩, ⟨"rwp_reserved_zero_5bits", 0⟩, ⟨"sar_height", 0⟩, ⟨"sar_width", 0⟩, ⟨"scene_id", 0⟩, ⟨"scene_info_present_flag", 0⟩, ⟨"scene_transition_type", 0⟩, ⟨"second_chroma_qp_index_offset", 0⟩, ⟨"second_scene_id", 0⟩, ⟨"seconds_flag", 0⟩, ⟨"seconds_value", 0⟩, ⟨"sei_prefix_data_bit", 0⟩, ⟨"sei_reserved_payload_extension_data", 0⟩, ⟨"separate_colour_description_present_flag", 0⟩, ⟨"separate_colour_plane_flag", 0⟩, ⟨"seq_parameter_set_id", 0⟩, ⟨"seq_scaling_list_present_flag", 1⟩, ⟨"seq_scaling_matrix_present_flag", 0⟩, ⟨"shutter_interval_info_present_flag", 0⟩, ⟨"sigmoid_midpoint", 0⟩, ⟨"sigmoid_width", 0⟩, ⟨"significant_coeff_flag", 1⟩, ⟨"sii_max_sub_layers_minus1", 0⟩, ⟨"sii_num_units_in_shutter_interval", 0⟩, ⟨"sii_sub_layer_idx", 0⟩, ⟨"sii_time_scale", 0⟩, ⟨"sizeOfUpperLeftGroup", 0⟩, ⟨"slice_alpha_c0_offset_div2", 0⟩, ⟨"slice_beta_offset_div2", 0⟩, ⟨"slice_group_change_cycle", 0⟩, ⟨"slice_group_change_direction_flag", 0⟩, ⟨"slice_group_change_rate_minus1", 0⟩, ⟨"slice_group_id", 1⟩, ⟨"slice_group_map_type", 0⟩, ⟨"slice_id", 0⟩, ⟨"slice_qp_delta", 0⟩, ⟨"slice_qs_delta", 0⟩, ⟨"slice_skip_flag", 0⟩, ⟨"slice_type", 0⟩, ⟨"snapshot_id", 0⟩, ⟨"sp_for_switch_flag", 0⟩, ⟨"spare_area_idc", 0⟩, ⟨"spare_bottom_field_flag", 0⟩, ⟨"spare_field_flag", 0⟩, ⟨"spare_unit_flag", 0⟩, ⟨"spatial_flipping_flag", 0⟩, ⟨"sphere_rotation_cancel_flag", 0⟩, ⟨"sphere_rotation_persistence_flag", 0⟩, ⟨"sphere_rotation_reserved_zero_6bits", 0⟩, ⟨"start_code_prefix_one_3bytes", 0⟩, ⟨"start_of_coded_interval", 0⟩, ⟨"subMvCnt", 0⟩, ⟨"sub_layer_num_units_in_shutter_interval", 0⟩, ⟨"sub_mb_type", 1⟩, ⟨"sub_seq_duration", 0⟩, ⟨"sub_seq_frame_num", 0⟩, ⟨"sub_seq_frame_num_flag", 0⟩, ⟨"sub_seq_id", 0⟩, ⟨"sub_seq_layer_num", 0⟩, ⟨"suffixLength", 0⟩, ⟨"svc_extension_flag", 0⟩, ⟨"svc_vui_parameters_present_flag", 0⟩, ⟨"t_C", 0⟩, ⟨"t_C0", 0⟩, ⟨"target_bit_depth", 0⟩, ⟨"target_bottom_field_flag", 0⟩, ⟨"target_frame_num", 0⟩, ⟨"target_pivot_value", 0⟩, ⟨"time_offset", 0⟩, ⟨"time_offset_length", 0⟩, ⟨"time_scale", 0⟩, ⟨"timing_info_present_flag", 0⟩, ⟨"tone_map_cancel_flag", 0⟩, ⟨"tone_map_id", 0⟩, ⟨"tone_map_model_id", 0⟩, ⟨"tone_map_repetition_period", 0⟩, ⟨"top_field_is_left_view_flag", 0⟩, ⟨"top_gb_height", 0⟩, ⟨"top_left", 1⟩, ⟨"total_zeros", 0⟩, ⟨"tprime_C0", 0⟩, ⟨"trailing_ones_sign_flag", 0⟩, ⟨"trailing_zero_8bits", 0⟩, ⟨"transfer_characteristics", 0⟩, ⟨"transform_8x8_mode_flag", 0⟩, ⟨"transform_size_8x8_flag", 0⟩, ⟨"transform_type", 0⟩, ⟨"user_data_payload_byte", 0⟩, ⟨"uuid_iso_iec_11578", 0⟩, ⟨"valMPS", 0⟩, ⟨"valMPSOf", 1⟩, ⟨"vcl_hrd_parameters_present_flag", 0⟩, ⟨"ver_flip", 0⟩, ⟨"vertMvScale", 0⟩, ⟨"video_format", 0⟩, ⟨"video_full_range_flag", 0⟩, ⟨"video_signal_type_present_flag", 0⟩, ⟨"vui_parameters_present_flag", 0⟩, ⟨"w_C", 2⟩, ⟨"weighted_bipred_idc", 0⟩, ⟨"weighted_pred_flag", 0⟩, ⟨"white_point_x", 0⟩, ⟨"white_point_y", 0⟩, ⟨"xA_C", 0⟩, ⟨"xA_L", 0⟩, ⟨"xB_C", 0⟩, ⟨"xC_C", 0⟩, ⟨"xD_C", 0⟩, ⟨"xFrac_C", 0⟩, ⟨"xFrac_L", 0⟩, ⟨"xInt_C", 0⟩, ⟨"xInt_L", 0⟩, ⟨"x_C", 0⟩, ⟨"x_L", 0⟩, ⟨"yA_C", 0⟩, ⟨"yA_L", 0⟩, ⟨"yB_C", 0⟩, ⟨"yC_C", 0⟩, ⟨"yD_C", 0⟩, ⟨"yFrac_C", 0⟩, ⟨"yFrac_L", 0⟩, ⟨"yInt_C", 0⟩, ⟨"yInt_L", 0⟩, ⟨"y_C", 0⟩, ⟨"y_L", 0⟩, ⟨"yaw_rotation", 0⟩, ⟨"zero_byte", 0⟩, ⟨"zero_run_length", 0⟩, ⟨"zerosLeft", 0⟩]

/-- All of it, to run. -/
def program : Program := { routines, shared, tables, constants, calls, given := [("Input_Size", 0), ("PayloadEnd", 0), ("BufferKind", 0), ("LastNalBuffer", 0), ("LastVclBuffer", 0), ("SampleWidth", 0), ("SampleHeight", 0), ("IsJoined", 0), ("Part", 2), ("SliceNumber", 0), ("QS_C", 0), ("CurrPic", 16), ("PictureCount", 0), ("HasOperation5", 0), ("FrameNumOfReference", 0), ("FrameNumOfGap", 0), ("HasGapBehind", 0), ("PrevRefHasOperation5", 0), ("PrevRefIsBottom", 0), ("PrevRefPicOrderCntMsb", 0), ("PrevRefPicOrderCntLsb", 0), ("PrevRefTopFieldOrderCnt", 0), ("PrevHasOperation5", 0), ("PrevFrameNumOffset", 0), ("PrevFrameNum", 0), ("MaxLongTermFrameIdx", -1), ("FrameNumOffset", 0), ("PicOrderCntMsb", 0), ("Assumed_Order", 0), ("Assumed_Cycles", 0), ("FirstIsOpen", 0), ("FirstIsBottom", 0), ("FirstIsReference", 0), ("IsSecond", 0), ("NoPicture", -1), ("ListCount", 0), ("ChangedList", 0)], forgets := true }

end Codecs.H264
