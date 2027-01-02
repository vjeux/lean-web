-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section D.2 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 D.2.1, from its words. -/
def more_data_in_payload : Function where
  name := "more_data_in_payload"
  «section» := "D.2.1"
  parameters := []
  body := [
    .give (some (.between .lt (.call "get_position" []) (.name "PayloadEnd")))]

/-- H264 D.2.1, from its words. -/
def payload_extension_present : Function where
  name := "payload_extension_present"
  «section» := "D.2.1"
  parameters := []
  body := [
    .assign (.name "last") .is (.between .minus (.name "PayloadEnd") (.num 1)),
    .whileLoop (.between .and (.between .gt (.name "last") (.call "get_position" [])) (.before .not (.call "bit_at" [.name "last"])))
      (.step (.after (.name "last") false)),
    .give (some (.between .gt (.name "last") (.call "get_position" [])))]

/-- H264 D.2.1, from its words. -/
def bits_of_sei_reserved_payload_extension_data : Function where
  name := "bits_of_sei_reserved_payload_extension_data"
  «section» := "D.2.1"
  parameters := []
  body := [
    .assign (.name "last") .is (.between .minus (.name "PayloadEnd") (.num 1)),
    .whileLoop (.between .and (.between .gt (.name "last") (.call "get_position" [])) (.before .not (.call "bit_at" [.name "last"])))
      (.step (.after (.name "last") false)),
    .give (some (.between .minus (.name "last") (.call "get_position" [])))]

/-- H264 D.2.1, from its words. -/
def SeiExtensiblePayloadType : Function where
  name := "SeiExtensiblePayloadType"
  «section» := "D.2.1"
  parameters := ["plType"]
  body := [
    .give (some (.choice (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .and (.between .ge (.name "plType") (.num 0)) (.between .le (.name "plType") (.num 54))) (.between .eq (.name "plType") (.num 56))) (.between .eq (.name "plType") (.num 137))) (.between .eq (.name "plType") (.num 142))) (.between .eq (.name "plType") (.num 144))) (.between .and (.between .ge (.name "plType") (.num 147)) (.between .le (.name "plType") (.num 151)))) (.between .eq (.name "plType") (.num 154))) (.between .eq (.name "plType") (.num 155))) (.between .eq (.name "plType") (.num 156))) (.between .eq (.name "plType") (.num 181))) (.between .eq (.name "plType") (.num 200))) (.between .eq (.name "plType") (.num 201))) (.between .eq (.name "plType") (.num 202))) (.between .eq (.name "plType") (.num 205))) (.between .eq (.name "plType") (.num 210))) (.between .eq (.name "plType") (.num 211))) (.num 0) (.num 1)))]

/-- H264 D.2.2, from its words. -/
def bits_of_initial_cpb_removal_delay : Function where
  name := "bits_of_initial_cpb_removal_delay"
  «section» := "D.2.2"
  parameters := ["n"]
  body := [
    .give (some (.between .plus (.name "initial_cpb_removal_delay_length_minus1") (.num 1)))]

/-- H264 D.2.2, from its words. -/
def bits_of_initial_cpb_removal_delay_offset : Function where
  name := "bits_of_initial_cpb_removal_delay_offset"
  «section» := "D.2.2"
  parameters := ["n"]
  body := [
    .give (some (.between .plus (.name "initial_cpb_removal_delay_length_minus1") (.num 1)))]

/-- H264 D.2.3, from its words. -/
def bits_of_cpb_removal_delay : Function where
  name := "bits_of_cpb_removal_delay"
  «section» := "D.2.3"
  parameters := []
  body := [
    .give (some (.between .plus (.name "cpb_removal_delay_length_minus1") (.num 1)))]

/-- H264 D.2.3, from its words. -/
def bits_of_dpb_output_delay : Function where
  name := "bits_of_dpb_output_delay"
  «section» := "D.2.3"
  parameters := []
  body := [
    .give (some (.between .plus (.name "dpb_output_delay_length_minus1") (.num 1)))]

/-- H264 D.2.3, from its words. -/
def bits_of_time_offset : Function where
  name := "bits_of_time_offset"
  «section» := "D.2.3"
  parameters := []
  body := [
    .give (some (.name "time_offset_length"))]

/-- H264 D.2.8, from its words. -/
def begin_at_recovery : Function where
  name := "begin_at_recovery"
  «section» := "D.2.8"
  parameters := []
  body := [
    .assign (.name "PrevRefPicOrderCntMsb") .is (.between .times (.name "Assumed_Cycles") (.num 65536)),
    .assign (.name "PrevRefPicOrderCntLsb") .is (.num 0),
    .assign (.name "PrevFrameNumOffset") .is (.between .times (.name "Assumed_Cycles") (.name "MaxFrameNum")),
    .assign (.name "PrevFrameNum") .is (.name "frame_num"),
    .assign (.name "FrameNumOfReference") .is (.between .mod (.paren (.between .minus (.between .plus (.name "frame_num") (.name "MaxFrameNum")) (.num 1))) (.name "MaxFrameNum")),
    .assign (.name "PrevRefFrameNum") .is (.name "FrameNumOfReference"),
    .forLoop (.assign (.name "C") .is (.num 0)) (.between .lt (.name "C") (.paren (.choice (.between .ne (.name "ChromaArrayType") (.num 0)) (.num 3) (.num 1)))) (.step (.after (.name "C") true))
      (.forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.paren (.choice (.between .eq (.name "C") (.num 0)) (.name "PicWidthInSamples_L") (.name "PicWidthInSamples_C")))) (.step (.after (.name "x") true))
        (.forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.paren (.choice (.between .eq (.name "C") (.num 0)) (.between .times (.name "FrameHeightInMbs") (.num 16)) (.between .over (.paren (.between .times (.name "FrameHeightInMbs") (.num 16))) (.name "SubHeightC"))))) (.step (.after (.name "y") true))
          (.assign (.at (.at (.at (.name "Gray") (.choice (.name "separate_colour_plane_flag") (.name "colour_plane_id") (.name "C"))) (.name "x")) (.name "y")) .is (.between .left (.num 1) (.paren (.between .minus (.paren (.choice (.between .eq (.name "C") (.num 0)) (.name "BitDepth_Y") (.name "BitDepth_C"))) (.num 1))))))),
    .forLoop (.assign (.name "n") .is (.num 0)) (.between .lt (.name "n") (.name "max_num_ref_frames")) (.step (.after (.name "n") true))
      (.block [
        .assign (.at (.name "IsUsed") (.name "n")) .is (.num 1),
        .assign (.at (.name "HasTop") (.name "n")) .is (.num 1),
        .assign (.at (.name "HasBottom") (.name "n")) .is (.num 1),
        .assign (.at (.name "TopOf") (.name "n")) .is (.between .minus (.name "Assumed_Order") (.name "n")),
        .assign (.at (.name "BottomOf") (.name "n")) .is (.between .minus (.name "Assumed_Order") (.name "n")),
        .assign (.at (.name "FrameNumOf") (.name "n")) .is (.between .mod (.paren (.between .minus (.between .minus (.between .plus (.name "frame_num") (.between .times (.num 2) (.name "MaxFrameNum"))) (.num 1)) (.name "n"))) (.name "MaxFrameNum")),
        .assign (.at (.name "NumberOf") (.name "n")) .is (.between .minus (.before .minus (.num 1)) (.name "n")),
        .step (.call "mark_frame" [.name "n", .num 1]),
        .assign (.at (.name "IsOfFields") (.name "n")) .is (.num 0),
        .assign (.at (.name "HasPlanes") (.name "n")) .is (.num 1),
        .assign (.at (.name "PlanesOf") (.name "n")) .is (.name "Gray"),
        .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.between .times (.name "PicWidthInMbs") (.name "FrameHeightInMbs"))) (.step (.after (.name "at") true))
          (.block [
            .assign (.at (.at (.name "TypesKept") (.name "n")) (.name "at")) .is (.name "I_NxN"),
            .assign (.at (.at (.name "FieldsKept") (.name "n")) (.name "at")) .is (.num 0)])])]

/-- H264 D.2.3, from the rows of its tables. -/
def NumClockTSOf : Table where
  name := "NumClockTSOf"
  «section» := "D.2.3"
  sizes := [.num 9]
  values := .numbers [9] 2 (1) [
    0x26940]

end Codecs.H264
