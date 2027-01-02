-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section D.1 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 D.1.1. -/
def sei_payload : Function where
  name := "sei_payload"
  «section» := "D.1.1"
  parameters := ["payloadType", "payloadSize"]
  body := [
    .assign (.name "SeiExtensionBitsPresentFlag") .is (.num 0),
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

/-- H264 D.1.2. -/
def buffering_period : Function where
  name := "buffering_period"
  «section» := "D.1.2"
  parameters := ["payloadSize"]
  body := [
    .read (.name "seq_parameter_set_id") (some (.call "ue" [])),
    .branch (.name "NalHrdBpPresentFlag")
      (.forLoop (.assign (.name "SchedSelIdx") .is (.num 0)) (.between .le (.name "SchedSelIdx") (.name "LastNalBuffer")) (.step (.after (.name "SchedSelIdx") true))
        (.block [
          .read (.at (.name "initial_cpb_removal_delay") (.name "SchedSelIdx")) (some (.call "read_bits" [.call "bits_of_initial_cpb_removal_delay" [.name "SchedSelIdx"]])),
          .read (.at (.name "initial_cpb_removal_delay_offset") (.name "SchedSelIdx")) (some (.call "read_bits" [.call "bits_of_initial_cpb_removal_delay_offset" [.name "SchedSelIdx"]]))])) .skip,
    .branch (.name "VclHrdBpPresentFlag")
      (.forLoop (.assign (.name "SchedSelIdx") .is (.num 0)) (.between .le (.name "SchedSelIdx") (.name "LastVclBuffer")) (.step (.after (.name "SchedSelIdx") true))
        (.block [
          .read (.at (.name "initial_cpb_removal_delay") (.name "SchedSelIdx")) (some (.call "read_bits" [.call "bits_of_initial_cpb_removal_delay" [.name "SchedSelIdx"]])),
          .read (.at (.name "initial_cpb_removal_delay_offset") (.name "SchedSelIdx")) (some (.call "read_bits" [.call "bits_of_initial_cpb_removal_delay_offset" [.name "SchedSelIdx"]]))])) .skip]

/-- H264 D.1.3. -/
def pic_timing : Function where
  name := "pic_timing"
  «section» := "D.1.3"
  parameters := ["payloadSize"]
  body := [
    .branch (.name "CpbDpbDelaysPresentFlag")
      (.block [
        .read (.name "cpb_removal_delay") (some (.call "read_bits" [.call "bits_of_cpb_removal_delay" []])),
        .read (.name "dpb_output_delay") (some (.call "read_bits" [.call "bits_of_dpb_output_delay" []]))]) .skip,
    .branch (.name "pic_struct_present_flag")
      (.block [
        .read (.name "pic_struct") (some (.call "read_bits" [.num 4])),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NumClockTS")) (.step (.after (.name "i") true))
          (.block [
            .read (.at (.name "clock_timestamp_flag") (.name "i")) (some (.call "read_bits" [.num 1])),
            .branch (.at (.name "clock_timestamp_flag") (.name "i"))
              (.block [
                .read (.name "ct_type") (some (.call "read_bits" [.num 2])),
                .read (.name "nuit_field_based_flag") (some (.call "read_bits" [.num 1])),
                .read (.name "counting_type") (some (.call "read_bits" [.num 5])),
                .read (.name "full_timestamp_flag") (some (.call "read_bits" [.num 1])),
                .read (.name "discontinuity_flag") (some (.call "read_bits" [.num 1])),
                .read (.name "cnt_dropped_flag") (some (.call "read_bits" [.num 1])),
                .read (.name "n_frames") (some (.call "read_bits" [.num 8])),
                .branch (.name "full_timestamp_flag")
                  (.block [
                    .read (.name "seconds_value") (some (.call "read_bits" [.num 6])),
                    .read (.name "minutes_value") (some (.call "read_bits" [.num 6])),
                    .read (.name "hours_value") (some (.call "read_bits" [.num 5]))])
                  (.block [
                    .read (.name "seconds_flag") (some (.call "read_bits" [.num 1])),
                    .branch (.name "seconds_flag")
                      (.block [
                        .read (.name "seconds_value") (some (.call "read_bits" [.num 6])),
                        .read (.name "minutes_flag") (some (.call "read_bits" [.num 1])),
                        .branch (.name "minutes_flag")
                          (.block [
                            .read (.name "minutes_value") (some (.call "read_bits" [.num 6])),
                            .read (.name "hours_flag") (some (.call "read_bits" [.num 1])),
                            .branch (.name "hours_flag")
                              (.read (.name "hours_value") (some (.call "read_bits" [.num 5]))) .skip]) .skip]) .skip]),
                .branch (.between .gt (.name "time_offset_length") (.num 0))
                  (.read (.name "time_offset") (some (.call "i" [.call "bits_of_time_offset" []]))) .skip]) .skip])]) .skip]

/-- H264 D.1.6. -/
def user_data_registered_itu_t_t35 : Function where
  name := "user_data_registered_itu_t_t35"
  «section» := "D.1.6"
  parameters := ["payloadSize"]
  body := [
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

/-- H264 D.1.7. -/
def user_data_unregistered : Function where
  name := "user_data_unregistered"
  «section» := "D.1.7"
  parameters := ["payloadSize"]
  body := [
    .read (.name "uuid_iso_iec_11578") (some (.call "read_bits" [.num 128])),
    .forLoop (.assign (.name "i") .is (.num 16)) (.between .lt (.name "i") (.name "payloadSize")) (.step (.after (.name "i") true))
      (.read (.name "user_data_payload_byte") (some (.call "read_bits" [.num 8])))]

/-- H264 D.1.8. -/
def recovery_point : Function where
  name := "recovery_point"
  «section» := "D.1.8"
  parameters := ["payloadSize"]
  body := [
    .read (.name "recovery_frame_cnt") (some (.call "ue" [])),
    .read (.name "exact_match_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "broken_link_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "changing_slice_group_idc") (some (.call "read_bits" [.num 2]))]

/-- H264 D.1.21. -/
def film_grain_characteristics : Function where
  name := "film_grain_characteristics"
  «section» := "D.1.21"
  parameters := ["payloadSize"]
  body := [
    .read (.name "film_grain_characteristics_cancel_flag") (some (.call "read_bits" [.num 1])),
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

/-- H264 D.1.29. -/
def mastering_display_colour_volume : Function where
  name := "mastering_display_colour_volume"
  «section» := "D.1.29"
  parameters := ["payloadSize"]
  body := [
    .forLoop (.assign (.name "c") .is (.num 0)) (.between .lt (.name "c") (.num 3)) (.step (.after (.name "c") true))
      (.block [
        .read (.at (.name "display_primaries_x") (.name "c")) (some (.call "read_bits" [.num 16])),
        .read (.at (.name "display_primaries_y") (.name "c")) (some (.call "read_bits" [.num 16]))]),
    .read (.name "white_point_x") (some (.call "read_bits" [.num 16])),
    .read (.name "white_point_y") (some (.call "read_bits" [.num 16])),
    .read (.name "max_display_mastering_luminance") (some (.call "read_bits" [.num 32])),
    .read (.name "min_display_mastering_luminance") (some (.call "read_bits" [.num 32]))]

/-- H264 D.1.31. -/
def content_light_level_info : Function where
  name := "content_light_level_info"
  «section» := "D.1.31"
  parameters := ["payloadSize"]
  body := [
    .read (.name "max_content_light_level") (some (.call "read_bits" [.num 16])),
    .read (.name "max_pic_average_light_level") (some (.call "read_bits" [.num 16]))]

/-- H264 D.1.32. -/
def alternative_transfer_characteristics : Function where
  name := "alternative_transfer_characteristics"
  «section» := "D.1.32"
  parameters := ["payloadSize"]
  body := [
    .read (.name "preferred_transfer_characteristics") (some (.call "read_bits" [.num 8]))]

/-- H264 D.1.39. -/
def reserved_sei_message : Function where
  name := "reserved_sei_message"
  «section» := "D.1.39"
  parameters := ["payloadSize"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "payloadSize")) (.step (.after (.name "i") true))
      (.read (.name "reserved_sei_message_payload_byte") (some (.call "read_bits" [.num 8])))]

end Codecs.H264
