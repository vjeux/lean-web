-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 8.4 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 8.4, from its words. -/
def LastSubPart : Function where
  name := "LastSubPart"
  «section» := "8.4"
  parameters := ["part"]
  body := [
    .give (some (.choice (.call "IsDirect" [.name "part"]) (.num 3) (.choice (.call "HasSubTypes" [.name "mb_type"]) (.between .minus (.call "NumSubMbPart" [.at (.name "sub_mb_type") (.name "part")]) (.num 1)) (.num 0))))]

/-- H264 8.4, from its words. -/
def LastPart : Function where
  name := "LastPart"
  «section» := "8.4"
  parameters := []
  body := [
    .give (some (.choice (.between .or (.between .eq (.name "mb_type") (.name "B_Skip")) (.between .eq (.name "mb_type") (.name "B_Direct_16x16"))) (.num 3) (.between .minus (.call "NumMbPart" [.name "mb_type"]) (.num 1))))]

/-- H264 8.4.1, from its words. -/
def IsDirect : Function where
  name := "IsDirect"
  «section» := "8.4.1"
  parameters := ["part"]
  body := [
    .give (some (.between .or (.between .or (.between .eq (.name "mb_type") (.name "B_Skip")) (.between .eq (.name "mb_type") (.name "B_Direct_16x16"))) (.between .and (.between .eq (.name "mb_type") (.name "B_8x8")) (.between .eq (.at (.name "sub_mb_type") (.name "part")) (.name "B_Direct_8x8")))))]

/-- H264 8.4.1, from its words. -/
def UsesList : Function where
  name := "UsesList"
  «section» := "8.4.1"
  parameters := ["X", "part"]
  body := [
    .assign (.name "mode") .is (.choice (.call "HasSubTypes" [.name "mb_type"]) (.call "SubMbPredMode" [.at (.name "sub_mb_type") (.name "part")]) (.call "MbPartPredMode" [.name "mb_type", .name "part"])),
    .give (some (.between .or (.between .eq (.name "mode") (.between .plus (.name "Pred_L0") (.name "X"))) (.between .eq (.name "mode") (.name "BiPred"))))]

/-- H264 8.4.1.1, from its words. -/
def skipped_motion : Function where
  name := "skipped_motion"
  «section» := "8.4.1.1"
  parameters := []
  body := [
    .step (.call "process_8_4_1_3" [.num 0, .num 0, .name "na", .num 0]),
    .assign (.at (.name "mvL") (.num 0)) .is (.at (.name "mvpL") (.num 0))]

/-- H264 8.4.1.2.1, from its words. -/
def keep_motion : Function where
  name := "keep_motion"
  «section» := "8.4.1.2.1"
  parameters := ["at"]
  body := [
    .assign (.at (.name "TypesKept") (.name "at")) .is (.name "TypeOf"),
    .assign (.at (.name "SubTypesKept") (.name "at")) .is (.name "SubTypesOf"),
    .assign (.at (.name "MotionKept") (.name "at")) .is (.name "MotionOf"),
    .assign (.at (.name "IndicesKept") (.name "at")) .is (.name "IndicesOf"),
    .assign (.at (.name "FlagsKept") (.name "at")) .is (.name "FlagsOf"),
    .assign (.at (.name "NumbersKept") (.name "at")) .is (.name "NumbersOf"),
    .assign (.at (.name "FieldsKept") (.name "at")) .is (.name "MbIsField"),
    .branch (.between .lt (.name "at") (.num 32))
      (.assign (.at (.name "IsOfPairs") (.name "at")) .is (.name "MbaffFrameFlag")) .skip]

/-- H264 8.4.1.2.1, from its words. -/
def PicCodingStruct : Function where
  name := "PicCodingStruct"
  «section» := "8.4.1.2.1"
  parameters := ["picture"]
  body := [
    .branch (.between .eq (.name "picture") (.name "CurrPic"))
      (.give (some (.choice (.name "field_pic_flag") (.name "FLD") (.choice (.name "mb_adaptive_frame_field_flag") (.name "AFRM") (.name "FRM"))))) .skip,
    .give (some (.choice (.between .ge (.name "picture") (.num 32)) (.name "FLD") (.choice (.at (.name "IsOfPairs") (.name "picture")) (.name "AFRM") (.name "FRM"))))]

/-- H264 8.4.1.2.2, from its words. -/
def IsStill : Function where
  name := "IsStill"
  «section» := "8.4.1.2.2"
  parameters := ["mv"]
  body := [
    .give (some (.between .and (.between .le (.call "Abs" [.at (.name "mv") (.num 0)]) (.num 1)) (.between .le (.call "Abs" [.at (.name "mv") (.num 1)]) (.num 1))))]

/-- H264 8.4.1.2.2, from its words. -/
def IsShortTerm : Function where
  name := "IsShortTerm"
  «section» := "8.4.1.2.2"
  parameters := ["entry"]
  body := [
    .give (some (.choice (.name "field_pic_flag") (.between .eq (.at (.at (.name "MarkOf") (.between .over (.name "entry") (.num 2))) (.between .mod (.name "entry") (.num 2))) (.num 1)) (.call "IsFrameMarked" [.between .over (.name "entry") (.num 2), .num 1])))]

/-- H264 8.4.1.2.2, from its words. -/
def spatial_motion : Function where
  name := "spatial_motion"
  «section» := "8.4.1.2.2"
  parameters := ["X", "currSubMbType"]
  body := [
    .step (.call "process_8_4_1_3" [.num 0, .num 0, .name "currSubMbType", .name "X"]),
    .assign (.at (.name "mvL") (.name "X")) .is (.at (.name "mvpL") (.name "X"))]

/-- H264 8.4.1.2.2, from its words. -/
def MinPositive : Function where
  name := "MinPositive"
  «section» := "8.4.1.2.2"
  parameters := ["x", "y"]
  body := [
    .give (some (.choice (.between .and (.between .ge (.name "x") (.num 0)) (.between .ge (.name "y") (.num 0))) (.call "Min" [.name "x", .name "y"]) (.call "Max" [.name "x", .name "y"])))]

/-- H264 8.4.1.2.3, from its words. -/
def field_beside : Function where
  name := "field_beside"
  «section» := "8.4.1.2.3"
  parameters := ["entry", "isOther"]
  body := [
    .give (some (.between .plus (.between .plus (.num 32) (.name "entry")) (.between .mod (.paren (.between .plus (.name "CurrMbAddr") (.name "isOther"))) (.num 2))))]

/-- H264 8.4.1.2.3, from its words. -/
def picture_of : Function where
  name := "picture_of"
  «section» := "8.4.1.2.3"
  parameters := ["entry"]
  body := [
    .give (some (.choice (.name "field_pic_flag") (.between .plus (.num 32) (.name "entry")) (.between .over (.name "entry") (.num 2))))]

/-- H264 8.4.1.2.3, from its words. -/
def IsMarked : Function where
  name := "IsMarked"
  «section» := "8.4.1.2.3"
  parameters := ["picture", "mark"]
  body := [
    .give (some (.choice (.between .ge (.name "picture") (.num 32)) (.between .eq (.at (.at (.name "MarkOf") (.between .minus (.between .over (.name "picture") (.num 2)) (.num 16))) (.between .mod (.name "picture") (.num 2))) (.name "mark")) (.call "IsFrameMarked" [.name "picture", .name "mark"])))]

/-- H264 8.4.1.2.3, from its words. -/
def MapColToList0 : Function where
  name := "MapColToList0"
  «section» := "8.4.1.2.3"
  parameters := ["refIdxCol"]
  body := [
    .branch (.name "field_pic_flag")
      (.give (some (.call "index_of_number" [.between .over (.name "numberCol") (.num 2), .choice (.between .eq (.name "vertMvScale") (.name "Frm_To_Fld")) (.name "bottom_field_flag") (.between .mod (.name "numberCol") (.num 2))]))) .skip,
    .assign (.name "refIdxL0Frm") .is (.call "index_of_number" [.between .over (.name "numberCol") (.num 2), .num 0]),
    .branch (.between .or (.between .lt (.name "refIdxL0Frm") (.num 0)) (.before .not (.at (.name "MbIsField") (.name "CurrMbAddr"))))
      (.give (some (.name "refIdxL0Frm"))) .skip,
    .give (some (.between .plus (.paren (.between .left (.name "refIdxL0Frm") (.num 1))) (.paren (.between .and (.between .eq (.name "vertMvScale") (.name "One_To_One")) (.between .ne (.between .mod (.name "numberCol") (.num 2)) (.between .mod (.name "CurrMbAddr") (.num 2)))))))]

/-- H264 8.4.1.2.3, from its words. -/
def index_of_number : Function where
  name := "index_of_number"
  «section» := "8.4.1.2.3"
  parameters := ["number", "parity"]
  body := [
    .forLoop (.assign (.name "n") .is (.num 0)) (.between .le (.name "n") (.at (.name "num_ref_idx_l_active_minus1") (.num 0))) (.step (.after (.name "n") true))
      (.branch (.between .ge (.at (.at (.name "RefPicList") (.num 0)) (.name "n")) (.num 0))
        (.branch (.between .and (.between .eq (.at (.name "NumberOf") (.between .over (.at (.at (.name "RefPicList") (.num 0)) (.name "n")) (.num 2))) (.name "number")) (.between .eq (.between .mod (.at (.at (.name "RefPicList") (.num 0)) (.name "n")) (.num 2)) (.name "parity")))
          (.give (some (.name "n"))) .skip) .skip),
    .give (some (.before .minus (.num 1)))]

/-- H264 8.4.1.3.1, from its words. -/
def ListedCount : Function where
  name := "ListedCount"
  «section» := "8.4.1.3.1"
  parameters := ["X"]
  body := [
    .give (some (.between .plus (.between .plus (.paren (.between .eq (.at (.at (.name "refIdxLN") (.name "X")) (.num 0)) (.at (.name "refIdxL") (.name "X")))) (.paren (.between .eq (.at (.at (.name "refIdxLN") (.name "X")) (.num 1)) (.at (.name "refIdxL") (.name "X"))))) (.paren (.between .eq (.at (.at (.name "refIdxLN") (.name "X")) (.num 2)) (.at (.name "refIdxL") (.name "X"))))))]

/-- H264 8.4.1.3.2, from its words. -/
def IsMoved : Function where
  name := "IsMoved"
  «section» := "8.4.1.3.2"
  parameters := ["X", "mbAddrN", "mbPartIdxN", "N"]
  body := [
    .branch (.there (.at (.name "mbAddrN") (.name "N")))
      (.branch (.call "MbIsInter" [.at (.name "mbAddrN") (.name "N")])
        (.give (some (.at (.at (.at (.name "FlagsOf") (.at (.name "mbAddrN") (.name "N"))) (.name "X")) (.at (.name "mbPartIdxN") (.name "N"))))) .skip) .skip,
    .give (some (.num 0))]

/-- H264 8.4.1.4, from its words. -/
def chroma_of_field : Function where
  name := "chroma_of_field"
  «section» := "8.4.1.4"
  parameters := ["X"]
  body := [
    .assign (.name "isBottom") .is (.choice (.name "MbaffFrameFlag") (.between .mod (.name "CurrMbAddr") (.num 2)) (.name "bottom_field_flag")),
    .assign (.name "isOfBottom") .is (.choice (.name "field_pic_flag") (.between .mod (.at (.at (.name "RefPicList") (.name "X")) (.at (.name "refIdxL") (.name "X"))) (.num 2)) (.between .mod (.paren (.between .plus (.name "isBottom") (.at (.name "refIdxL") (.name "X")))) (.num 2))),
    .assign (.at (.at (.name "mvCL") (.name "X")) (.num 0)) .is (.at (.at (.name "mvL") (.name "X")) (.num 0)),
    .assign (.at (.at (.name "mvCL") (.name "X")) (.num 1)) .is (.between .plus (.at (.at (.name "mvL") (.name "X")) (.num 1)) (.between .times (.num 2) (.paren (.between .minus (.name "isBottom") (.name "isOfBottom")))))]

/-- H264 8.4.2.1, from its words. -/
def entry_of : Function where
  name := "entry_of"
  «section» := "8.4.2.1"
  parameters := ["X"]
  body := [
    .branch (.between .and (.name "MbaffFrameFlag") (.at (.name "MbIsField") (.name "CurrMbAddr")))
      (.block [
        .assign (.name "entry") .is (.at (.at (.name "RefPicList") (.name "X")) (.between .over (.at (.name "refIdxL") (.name "X")) (.num 2))),
        .give (some (.choice (.between .lt (.name "entry") (.num 0)) (.name "entry") (.between .plus (.name "entry") (.between .mod (.paren (.between .plus (.name "CurrMbAddr") (.at (.name "refIdxL") (.name "X")))) (.num 2)))))]) .skip,
    .give (some (.at (.at (.name "RefPicList") (.name "X")) (.at (.name "refIdxL") (.name "X"))))]

/-- H264 8.4.2.1, from its words. -/
def take_picture : Function where
  name := "take_picture"
  «section» := "8.4.2.1"
  parameters := ["X"]
  body := [
    .assign (.name "entry") .is (.at (.at (.name "RefPicList") (.name "X")) (.at (.name "refIdxL") (.name "X"))),
    .require (.between .ge (.name "entry") (.num 0)),
    .branch (.before .not (.at (.name "HasPlanes") (.between .over (.name "entry") (.num 2))))
      (.step (.call "join_fields" [.between .over (.name "entry") (.num 2)])) .skip,
    .assign (.at (.name "refPicL") (.name "X")) .is (.at (.name "PlanesOf") (.between .over (.name "entry") (.num 2)))]

/-- H264 8.4.2.1, from its words. -/
def field_of_picture : Function where
  name := "field_of_picture"
  «section» := "8.4.2.1"
  parameters := ["X"]
  body := [
    .assign (.name "entry") .is (.call "entry_of" [.name "X"]),
    .require (.between .ge (.name "entry") (.num 0)),
    .branch (.before .not (.at (.name "HasFields") (.between .over (.name "entry") (.num 2))))
      (.step (.call "split_frame" [.between .over (.name "entry") (.num 2)])) .skip,
    .assign (.at (.name "refPicL") (.name "X")) .is (.at (.at (.name "FieldsOf") (.between .over (.name "entry") (.num 2))) (.between .mod (.name "entry") (.num 2)))]

/-- H264 8.4.2.1, from its words. -/
def join_fields : Function where
  name := "join_fields"
  «section» := "8.4.2.1"
  parameters := ["s"]
  body := [
    .forget (.name "Joined"),
    .forLoop (.assign (.name "C") .is (.num 0)) (.between .lt (.name "C") (.paren (.choice (.between .ne (.name "ChromaArrayType") (.num 0)) (.num 3) (.num 1)))) (.step (.after (.name "C") true))
      (.block [
        .assign (.name "plane") .is (.choice (.name "separate_colour_plane_flag") (.name "colour_plane_id") (.name "C")),
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.paren (.choice (.between .eq (.name "C") (.num 0)) (.name "PicWidthInSamples_L") (.name "PicWidthInSamples_C")))) (.step (.after (.name "x") true))
          (.forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.paren (.choice (.between .eq (.name "C") (.num 0)) (.name "PicHeightInSamples_L") (.name "PicHeightInSamples_C")))) (.step (.after (.name "y") true))
            (.assign (.at (.at (.at (.name "Joined") (.name "plane")) (.name "x")) (.name "y")) .is (.at (.at (.at (.at (.at (.name "FieldsOf") (.name "s")) (.between .mod (.name "y") (.num 2))) (.name "plane")) (.name "x")) (.between .over (.name "y") (.num 2)))))]),
    .assign (.at (.name "PlanesOf") (.name "s")) .is (.name "Joined"),
    .assign (.at (.name "HasPlanes") (.name "s")) .is (.num 1)]

/-- H264 8.4.2.1, from its words. -/
def split_frame : Function where
  name := "split_frame"
  «section» := "8.4.2.1"
  parameters := ["s"]
  body := [
    .assign (.name "parts") .is (.choice (.name "field_pic_flag") (.num 1) (.num 2)),
    .forLoop (.assign (.name "f") .is (.num 0)) (.between .lt (.name "f") (.num 2)) (.step (.after (.name "f") true))
      (.block [
        .forget (.name "Joined"),
        .forLoop (.assign (.name "C") .is (.num 0)) (.between .lt (.name "C") (.paren (.choice (.between .ne (.name "ChromaArrayType") (.num 0)) (.num 3) (.num 1)))) (.step (.after (.name "C") true))
          (.block [
            .assign (.name "plane") .is (.choice (.name "separate_colour_plane_flag") (.name "colour_plane_id") (.name "C")),
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.paren (.choice (.between .eq (.name "C") (.num 0)) (.name "PicWidthInSamples_L") (.name "PicWidthInSamples_C")))) (.step (.after (.name "x") true))
              (.forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.between .over (.paren (.choice (.between .eq (.name "C") (.num 0)) (.name "PicHeightInSamples_L") (.name "PicHeightInSamples_C"))) (.name "parts"))) (.step (.after (.name "y") true))
                (.assign (.at (.at (.at (.name "Joined") (.name "plane")) (.name "x")) (.name "y")) .is (.at (.at (.at (.at (.name "PlanesOf") (.name "s")) (.name "plane")) (.name "x")) (.between .plus (.between .times (.num 2) (.name "y")) (.name "f")))))]),
        .assign (.at (.at (.name "FieldsOf") (.name "s")) (.name "f")) .is (.name "Joined")]),
    .assign (.at (.name "HasFields") (.name "s")) .is (.num 1)]

/-- H264 8.4.2.2.1, from its words. -/
def SampleAt : Function where
  name := "SampleAt"
  «section» := "8.4.2.2.1"
  parameters := ["X", "whichPlane", "x", "y"]
  body := [
    .give (some (.at (.at (.at (.at (.name "refPicL") (.name "X")) (.name "whichPlane")) (.call "Clip3" [.num 0, .between .minus (.name "PicWidthInSamples_L") (.num 1), .name "x"])) (.call "Clip3" [.num 0, .between .minus (.name "refPicHeightEffective_L") (.num 1), .name "y"])))]

/-- H264 8.4.2.2.1, from its words. -/
def across : Function where
  name := "across"
  «section» := "8.4.2.2.1"
  parameters := ["X", "whichPlane", "x", "y"]
  body := [
    .give (some (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.call "SampleAt" [.name "X", .name "whichPlane", .between .minus (.name "x") (.num 2), .name "y"]) (.between .times (.num 5) (.call "SampleAt" [.name "X", .name "whichPlane", .between .minus (.name "x") (.num 1), .name "y"]))) (.between .times (.num 20) (.call "SampleAt" [.name "X", .name "whichPlane", .name "x", .name "y"]))) (.between .times (.num 20) (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "x") (.num 1), .name "y"]))) (.between .times (.num 5) (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "x") (.num 2), .name "y"]))) (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "x") (.num 3), .name "y"])))]

/-- H264 8.4.2.2.1, from its words. -/
def down : Function where
  name := "down"
  «section» := "8.4.2.2.1"
  parameters := ["X", "whichPlane", "x", "y"]
  body := [
    .give (some (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.call "SampleAt" [.name "X", .name "whichPlane", .name "x", .between .minus (.name "y") (.num 2)]) (.between .times (.num 5) (.call "SampleAt" [.name "X", .name "whichPlane", .name "x", .between .minus (.name "y") (.num 1)]))) (.between .times (.num 20) (.call "SampleAt" [.name "X", .name "whichPlane", .name "x", .name "y"]))) (.between .times (.num 20) (.call "SampleAt" [.name "X", .name "whichPlane", .name "x", .between .plus (.name "y") (.num 1)]))) (.between .times (.num 5) (.call "SampleAt" [.name "X", .name "whichPlane", .name "x", .between .plus (.name "y") (.num 2)]))) (.call "SampleAt" [.name "X", .name "whichPlane", .name "x", .between .plus (.name "y") (.num 3)])))]

/-- H264 8.4, from its words. -/
def process_8_4 : Function where
  name := "process_8_4"
  «section» := "8.4"
  parameters := []
  body := [
    .block [
      .block [
        .assign (.name "MvCnt") .is (.num 0),
        .branch (.call "HasSubTypes" [.name "mb_type"])
          (.assign (.at (.name "SubTypesOf") (.name "CurrMbAddr")) .is (.name "sub_mb_type")) .skip]],
    .forLoop (.assign (.name "mbPartIdx") .is (.num 0)) (.between .le (.name "mbPartIdx") (.call "LastPart" [])) (.step (.after (.name "mbPartIdx") true))
      (.block [
        .branch (.paren (.between .and (.between .and (.between .and (.between .and (.between .ne (.name "mb_type") (.name "P_8x8")) (.between .ne (.name "mb_type") (.name "P_8x8ref0"))) (.between .ne (.name "mb_type") (.name "B_Skip"))) (.between .ne (.name "mb_type") (.name "B_Direct_16x16"))) (.between .ne (.name "mb_type") (.name "B_8x8"))))
          (.block [
            .assign (.name "partWidth") .is (.call "MbPartWidth" [.name "mb_type"]),
            .assign (.name "partHeight") .is (.call "MbPartHeight" [.name "mb_type"])])
          (.branch (.between .or (.paren (.paren (.between .or (.between .eq (.name "mb_type") (.name "P_8x8")) (.between .eq (.name "mb_type") (.name "P_8x8ref0"))))) (.paren (.between .and (.between .eq (.name "mb_type") (.name "B_8x8")) (.between .ne (.at (.name "sub_mb_type") (.name "mbPartIdx")) (.name "B_Direct_8x8")))))
            (.block [
              .assign (.name "partWidth") .is (.call "SubMbPartWidth" [.at (.name "sub_mb_type") (.name "mbPartIdx")]),
              .assign (.name "partHeight") .is (.call "SubMbPartHeight" [.at (.name "sub_mb_type") (.name "mbPartIdx")])])
            (.block [
              .assign (.name "partWidth") .is (.num 4),
              .assign (.name "partHeight") .is (.num 4)])),
        .branch (.between .ne (.name "ChromaArrayType") (.num 0))
          (.block [
            .assign (.name "partWidthC") .is (.between .over (.name "partWidth") (.name "SubWidthC")),
            .assign (.name "partHeightC") .is (.between .over (.name "partHeight") (.name "SubHeightC"))]) .skip,
        .forLoop (.assign (.name "subMbPartIdx") .is (.num 0)) (.between .le (.name "subMbPartIdx") (.call "LastSubPart" [.name "mbPartIdx"])) (.step (.after (.name "subMbPartIdx") true))
          (.block [
            .invoke "process_8_4_1" [.name "mbPartIdx", .name "subMbPartIdx"] [],
            .assign (.name "MvCnt") .plus (.name "subMvCnt"),
            .branch (.between .or (.between .and (.between .eq (.name "weighted_pred_flag") (.num 1)) (.paren (.between .or (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 0)) (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 3))))) (.between .and (.between .gt (.name "weighted_bipred_idc") (.num 0)) (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1))))
              (.block [
                .invoke "process_8_4_3" [] []]) .skip,
            .invoke "process_8_4_2" [.name "mbPartIdx", .name "subMbPartIdx"] [],
            .assign (.at (.at (.at (.name "MvL") (.num 0)) (.name "mbPartIdx")) (.name "subMbPartIdx")) .is (.at (.name "mvL") (.num 0)),
            .assign (.at (.at (.at (.name "MvL") (.num 1)) (.name "mbPartIdx")) (.name "subMbPartIdx")) .is (.at (.name "mvL") (.num 1)),
            .assign (.at (.at (.name "RefIdxL") (.num 0)) (.name "mbPartIdx")) .is (.at (.name "refIdxL") (.num 0)),
            .assign (.at (.at (.name "RefIdxL") (.num 1)) (.name "mbPartIdx")) .is (.at (.name "refIdxL") (.num 1)),
            .assign (.at (.at (.name "PredFlagL") (.num 0)) (.name "mbPartIdx")) .is (.at (.name "predFlagL") (.num 0)),
            .assign (.at (.at (.name "PredFlagL") (.num 1)) (.name "mbPartIdx")) .is (.at (.name "predFlagL") (.num 1)),
            .invoke "process_6_4_2_1" [.name "mbPartIdx"] [{ name := some "x", to := .name "xP", merged := false }, { name := some "y", to := .name "yP", merged := false }],
            .invoke "process_6_4_2_2" [.name "mbPartIdx", .name "subMbPartIdx"] [{ name := some "x", to := .name "xS", merged := false }, { name := some "y", to := .name "yS", merged := false }],
            .block [
              .block [
                .assign (.at (.name "MotionOf") (.name "CurrMbAddr")) .is (.name "MvL"),
                .assign (.at (.name "IndicesOf") (.name "CurrMbAddr")) .is (.name "RefIdxL"),
                .assign (.at (.name "FlagsOf") (.name "CurrMbAddr")) .is (.name "PredFlagL"),
                .forLoop (.assign (.name "X") .is (.num 0)) (.between .lt (.name "X") (.num 2)) (.step (.after (.name "X") true))
                  (.branch (.at (.name "predFlagL") (.name "X"))
                    (.assign (.at (.at (.at (.name "NumbersOf") (.name "CurrMbAddr")) (.name "X")) (.name "mbPartIdx")) .is (.between .plus (.between .times (.num 2) (.at (.name "NumberOf") (.between .over (.call "entry_of" [.name "X"]) (.num 2)))) (.between .mod (.call "entry_of" [.name "X"]) (.num 2)))) .skip),
                .forLoop (.assign (.name "X") .is (.num 0)) (.between .lt (.name "X") (.num 2)) (.step (.after (.name "X") true))
                  (.forLoop (.assign (.name "i") .is (.between .over (.paren (.between .plus (.name "xP") (.name "xS"))) (.num 4))) (.between .lt (.name "i") (.between .over (.paren (.between .plus (.between .plus (.name "xP") (.name "xS")) (.name "partWidth"))) (.num 4))) (.step (.after (.name "i") true))
                    (.forLoop (.assign (.name "j") .is (.between .over (.paren (.between .plus (.name "yP") (.name "yS"))) (.num 4))) (.between .lt (.name "j") (.between .over (.paren (.between .plus (.between .plus (.name "yP") (.name "yS")) (.name "partHeight"))) (.num 4))) (.step (.after (.name "j") true))
                      (.branch (.at (.name "predFlagL") (.name "X"))
                        (.block [
                          .assign (.at (.at (.at (.name "PictureAt") (.name "CurrMbAddr")) (.name "X")) (.between .plus (.between .times (.num 4) (.name "j")) (.name "i"))) .is (.call "entry_of" [.name "X"]),
                          .assign (.at (.at (.at (.name "MotionAt") (.name "CurrMbAddr")) (.name "X")) (.between .plus (.between .times (.num 4) (.name "j")) (.name "i"))) .is (.at (.name "mvL") (.name "X"))])
                        (.assign (.at (.at (.at (.name "PictureAt") (.name "CurrMbAddr")) (.name "X")) (.between .plus (.between .times (.num 4) (.name "j")) (.name "i"))) .is (.before .minus (.num 1))))))]],
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.name "partWidth") (.num 1))) (.step (.after (.name "x") true))
              (.block [
                .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.name "partHeight") (.num 1))) (.step (.after (.name "y") true))
                  (.block [
                    .assign (.at (.at (.at (.name "pred_C") (.num 0)) (.between .plus (.between .plus (.name "xP") (.name "xS")) (.name "x"))) (.between .plus (.between .plus (.name "yP") (.name "yS")) (.name "y"))) .is (.at (.at (.at (.name "predPart") (.num 0)) (.name "x")) (.name "y"))])]),
            .branch (.between .ne (.name "ChromaArrayType") (.num 0))
              (.block [
                .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.name "partWidthC") (.num 1))) (.step (.after (.name "x") true))
                  (.block [
                    .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.name "partHeightC") (.num 1))) (.step (.after (.name "y") true))
                      (.block [
                        .forLoop (.assign (.name "C") .is (.num 1)) (.between .le (.name "C") (.num 2)) (.step (.after (.name "C") true))
                          (.block [
                            .assign (.at (.at (.at (.name "pred_C") (.name "C")) (.between .plus (.between .plus (.between .over (.name "xP") (.name "SubWidthC")) (.between .over (.name "xS") (.name "SubWidthC"))) (.name "x"))) (.between .plus (.between .plus (.between .over (.name "yP") (.name "SubHeightC")) (.between .over (.name "yS") (.name "SubHeightC"))) (.name "y"))) .is (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y"))])])])]) .skip])])]

/-- H264 8.4.1, from its words. -/
def process_8_4_1 : Function where
  name := "process_8_4_1"
  «section» := "8.4.1"
  parameters := ["mbPartIdx", "subMbPartIdx"]
  body := [
    .branch (.between .eq (.name "mb_type") (.name "P_Skip"))
      (.block [
        .step (.call "process_8_4_1_1" []),
        .assign (.at (.name "predFlagL") (.num 0)) .is (.num 1),
        .forget (.at (.name "mvL") (.num 1)),
        .assign (.at (.name "refIdxL") (.num 1)) .is (.before .minus (.num 1)),
        .assign (.at (.name "predFlagL") (.num 1)) .is (.num 0),
        .assign (.name "subMvCnt") .is (.num 1)]) .skip,
    .branch (.call "IsDirect" [.name "mbPartIdx"])
      (.step (.call "process_8_4_1_2" [.name "mbPartIdx", .name "subMbPartIdx"])) .skip,
    .branch (.between .and (.between .ne (.name "mb_type") (.name "P_Skip")) (.before .not (.call "IsDirect" [.name "mbPartIdx"])))
      (.forLoop (.assign (.name "X") .is (.num 0)) (.between .lt (.name "X") (.num 2)) (.step (.after (.name "X") true))
        (.block [
          .branch (.between .eq (.call "UsesList" [.name "X", .name "mbPartIdx"]) (.num 1))
            (.block [
              .assign (.at (.name "refIdxL") (.name "X")) .is (.at (.at (.name "ref_idx_l") (.name "X")) (.name "mbPartIdx")),
              .assign (.at (.name "predFlagL") (.name "X")) .is (.num 1)])
            (.block [
              .assign (.at (.name "refIdxL") (.name "X")) .is (.before .minus (.num 1)),
              .assign (.at (.name "predFlagL") (.name "X")) .is (.num 0)]),
          .branch (.between .eq (.name "X") (.num 1))
            (.assign (.name "subMvCnt") .is (.between .plus (.at (.name "predFlagL") (.num 0)) (.at (.name "predFlagL") (.num 1)))) .skip,
          .assign (.name "currSubMbType") .is (.choice (.between .eq (.name "mb_type") (.name "B_8x8")) (.at (.name "sub_mb_type") (.name "mbPartIdx")) (.name "na")),
          .branch (.between .eq (.at (.name "predFlagL") (.name "X")) (.num 1))
            (.block [
              .step (.call "process_8_4_1_3" [.name "mbPartIdx", .name "subMbPartIdx", .name "currSubMbType", .name "X"]),
              .block [
                .assign (.at (.at (.name "mvL") (.name "X")) (.num 0)) .is (.between .plus (.at (.at (.name "mvpL") (.name "X")) (.num 0)) (.at (.at (.at (.at (.name "mvd_l") (.name "X")) (.name "mbPartIdx")) (.name "subMbPartIdx")) (.num 0))),
                .assign (.at (.at (.name "mvL") (.name "X")) (.num 1)) .is (.between .plus (.at (.at (.name "mvpL") (.name "X")) (.num 1)) (.at (.at (.at (.at (.name "mvd_l") (.name "X")) (.name "mbPartIdx")) (.name "subMbPartIdx")) (.num 1)))]]) .skip])) .skip,
    .forLoop (.assign (.name "X") .is (.num 0)) (.between .lt (.name "X") (.num 2)) (.step (.after (.name "X") true))
      (.branch (.between .and (.between .ne (.name "ChromaArrayType") (.num 0)) (.between .eq (.at (.name "predFlagL") (.name "X")) (.num 1)))
        (.step (.call "process_8_4_1_4" [.name "X"])) .skip)]

/-- H264 8.4.1.1, from its words. -/
def process_8_4_1_1 : Function where
  name := "process_8_4_1_1"
  «section» := "8.4.1.1"
  parameters := []
  body := [
    .assign (.at (.name "refIdxL") (.num 0)) .is (.num 0),
    .step (.call "process_8_4_1_3_2" [.num 0, .num 0, .name "na", .num 0, .name "mbAddrN"]),
    .branch (.between .or (.between .or (.between .or (.before .not (.there (.at (.name "mbAddrN") (.num 0)))) (.before .not (.there (.at (.name "mbAddrN") (.num 1))))) (.paren (.between .and (.between .and (.between .eq (.at (.at (.name "refIdxLN") (.num 0)) (.num 0)) (.num 0)) (.between .eq (.at (.at (.at (.name "mvLN") (.num 0)) (.num 0)) (.num 0)) (.num 0))) (.between .eq (.at (.at (.at (.name "mvLN") (.num 0)) (.num 0)) (.num 1)) (.num 0))))) (.paren (.between .and (.between .and (.between .eq (.at (.at (.name "refIdxLN") (.num 0)) (.num 1)) (.num 0)) (.between .eq (.at (.at (.at (.name "mvLN") (.num 0)) (.num 1)) (.num 0)) (.num 0))) (.between .eq (.at (.at (.at (.name "mvLN") (.num 0)) (.num 1)) (.num 1)) (.num 0)))))
      (.block [
        .assign (.at (.at (.name "mvL") (.num 0)) (.num 0)) .is (.num 0),
        .assign (.at (.at (.name "mvL") (.num 0)) (.num 1)) .is (.num 0)])
      (.block [
        .step (.call "skipped_motion" [])])]

/-- H264 8.4.1.2, from its words. -/
def process_8_4_1_2 : Function where
  name := "process_8_4_1_2"
  «section» := "8.4.1.2"
  parameters := ["mbPartIdx", "subMbPartIdx"]
  body := [
    .branch (.name "direct_spatial_mv_pred_flag")
      (.step (.call "process_8_4_1_2_2" [.name "mbPartIdx", .name "subMbPartIdx"])) .skip,
    .branch (.before .not (.name "direct_spatial_mv_pred_flag"))
      (.block [
        .step (.call "process_8_4_1_2_3" [.name "mbPartIdx", .name "subMbPartIdx"]),
        .block [
          .branch (.between .eq (.name "subMbPartIdx") (.num 0))
            (.block [
              .assign (.name "subMvCnt") .is (.num 2)])
            (.block [
              .assign (.name "subMvCnt") .is (.num 0)])]]) .skip]

/-- H264 8.4.1.2.1, from its words. -/
def process_8_4_1_2_1 : Function where
  name := "process_8_4_1_2_1"
  «section» := "8.4.1.2.1"
  parameters := ["mbPartIdx", "subMbPartIdx"]
  body := [
    .block [
      .block [
        .require (.between .ge (.at (.at (.name "RefPicList") (.num 1)) (.num 0)) (.num 0)),
        .assign (.name "firstRefPicL1Top") .is (.between .plus (.num 32) (.at (.at (.name "RefPicList") (.num 1)) (.num 0))),
        .assign (.name "firstRefPicL1Bottom") .is (.between .plus (.name "firstRefPicL1Top") (.before .not (.name "field_pic_flag")))]],
    .assign (.name "topAbsDiffPOC") .is (.call "Abs" [.call "DiffPicOrderCnt" [.name "firstRefPicL1Top", .name "CurrPic"]]),
    .assign (.name "bottomAbsDiffPOC") .is (.call "Abs" [.call "DiffPicOrderCnt" [.name "firstRefPicL1Bottom", .name "CurrPic"]]),
    .block [
      .block [
        .assign (.name "isColOfFields") .is (.at (.name "IsOfFields") (.between .over (.at (.at (.name "RefPicList") (.num 1)) (.num 0)) (.num 2))),
        .branch (.name "field_pic_flag")
          (.assign (.name "colPic") .is (.choice (.name "isColOfFields") (.between .plus (.num 32) (.at (.at (.name "RefPicList") (.num 1)) (.num 0))) (.between .over (.at (.at (.name "RefPicList") (.num 1)) (.num 0)) (.num 2))))
          (.branch (.before .not (.name "isColOfFields"))
            (.assign (.name "colPic") .is (.between .over (.at (.at (.name "RefPicList") (.num 1)) (.num 0)) (.num 2)))
            (.branch (.at (.name "MbIsField") (.name "CurrMbAddr"))
              (.assign (.name "colPic") .is (.choice (.between .eq (.paren (.between .bitAnd (.name "CurrMbAddr") (.num 1))) (.num 0)) (.name "firstRefPicL1Top") (.name "firstRefPicL1Bottom")))
              (.assign (.name "colPic") .is (.choice (.between .lt (.name "topAbsDiffPOC") (.name "bottomAbsDiffPOC")) (.name "firstRefPicL1Top") (.name "firstRefPicL1Bottom")))))]],
    .branch (.between .eq (.name "direct_8x8_inference_flag") (.num 0))
      (.block [
        .assign (.name "luma4x4BlkIdx") .is (.paren (.between .plus (.between .times (.num 4) (.name "mbPartIdx")) (.name "subMbPartIdx")))])
      (.block [
        .assign (.name "luma4x4BlkIdx") .is (.paren (.between .times (.num 5) (.name "mbPartIdx")))]),
    .invoke "process_6_4_3" [.name "luma4x4BlkIdx"] [{ name := some "x", to := .name "xCol", merged := false }, { name := some "y", to := .name "yCol", merged := false }],
    .block [
      .block [
        .assign (.name "mbAddrX") .is (.num 0),
        .branch (.between .and (.between .eq (.call "PicCodingStruct" [.name "CurrPic"]) (.name "FLD")) (.between .eq (.call "PicCodingStruct" [.name "colPic"]) (.name "AFRM")))
          (.block [
            .assign (.name "mbAddrX") .is (.between .times (.num 2) (.name "CurrMbAddr"))])
          (.branch (.between .and (.between .eq (.call "PicCodingStruct" [.name "CurrPic"]) (.name "AFRM")) (.between .eq (.call "PicCodingStruct" [.name "colPic"]) (.name "AFRM")))
            (.block [
              .assign (.name "mbAddrX") .is (.name "CurrMbAddr")]) .skip)]],
    .branch (.between .eq (.at (.at (.name "FieldsKept") (.name "colPic")) (.name "mbAddrX")) (.num 1))
      (.block [
        .assign (.name "fieldDecodingFlagX") .is (.num 1)])
      (.block [
        .assign (.name "fieldDecodingFlagX") .is (.num 0)]),
    .assign (.name "mbAddrCol1") .is (.between .plus (.between .plus (.between .times (.between .times (.num 2) (.name "PicWidthInMbs")) (.paren (.between .over (.name "CurrMbAddr") (.name "PicWidthInMbs")))) (.paren (.between .mod (.name "CurrMbAddr") (.name "PicWidthInMbs")))) (.between .times (.name "PicWidthInMbs") (.paren (.between .over (.name "yCol") (.num 8))))),
    .assign (.name "mbAddrCol2") .is (.between .plus (.between .times (.num 2) (.name "CurrMbAddr")) (.paren (.between .over (.name "yCol") (.num 8)))),
    .assign (.name "mbAddrCol3") .is (.between .plus (.between .times (.num 2) (.name "CurrMbAddr")) (.name "bottom_field_flag")),
    .assign (.name "mbAddrCol4") .is (.between .plus (.between .times (.name "PicWidthInMbs") (.paren (.between .over (.name "CurrMbAddr") (.paren (.between .times (.num 2) (.name "PicWidthInMbs")))))) (.paren (.between .mod (.name "CurrMbAddr") (.name "PicWidthInMbs")))),
    .assign (.name "mbAddrCol5") .is (.between .over (.name "CurrMbAddr") (.num 2)),
    .assign (.name "mbAddrCol6") .is (.between .plus (.between .times (.num 2) (.paren (.between .over (.name "CurrMbAddr") (.num 2)))) (.paren (.choice (.paren (.between .lt (.name "topAbsDiffPOC") (.name "bottomAbsDiffPOC"))) (.num 0) (.num 1)))),
    .assign (.name "mbAddrCol7") .is (.between .plus (.between .times (.num 2) (.paren (.between .over (.name "CurrMbAddr") (.num 2)))) (.paren (.between .over (.name "yCol") (.num 8)))),
    .branch (.between .and (.between .eq (.call "PicCodingStruct" [.name "CurrPic"]) (.name "FLD")) (.between .eq (.call "PicCodingStruct" [.name "colPic"]) (.name "FLD")))
      (.block [
        .assign (.name "mbAddrCol") .is (.name "CurrMbAddr"),
        .assign (.name "yM") .is (.name "yCol"),
        .assign (.name "vertMvScale") .is (.name "One_To_One")])
      (.branch (.between .and (.between .eq (.call "PicCodingStruct" [.name "CurrPic"]) (.name "FLD")) (.between .eq (.call "PicCodingStruct" [.name "colPic"]) (.name "FRM")))
        (.block [
          .assign (.name "mbAddrCol") .is (.name "mbAddrCol1"),
          .assign (.name "yM") .is (.between .mod (.paren (.between .times (.num 2) (.name "yCol"))) (.num 16)),
          .assign (.name "vertMvScale") .is (.name "Frm_To_Fld")])
        (.branch (.between .and (.between .and (.between .eq (.call "PicCodingStruct" [.name "CurrPic"]) (.name "FLD")) (.between .eq (.call "PicCodingStruct" [.name "colPic"]) (.name "AFRM"))) (.between .eq (.name "fieldDecodingFlagX") (.num 0)))
          (.block [
            .assign (.name "mbAddrCol") .is (.name "mbAddrCol2"),
            .assign (.name "yM") .is (.between .mod (.paren (.between .times (.num 2) (.name "yCol"))) (.num 16)),
            .assign (.name "vertMvScale") .is (.name "Frm_To_Fld")])
          (.branch (.between .and (.between .and (.between .eq (.call "PicCodingStruct" [.name "CurrPic"]) (.name "FLD")) (.between .eq (.call "PicCodingStruct" [.name "colPic"]) (.name "AFRM"))) (.between .eq (.name "fieldDecodingFlagX") (.num 1)))
            (.block [
              .assign (.name "mbAddrCol") .is (.name "mbAddrCol3"),
              .assign (.name "yM") .is (.name "yCol"),
              .assign (.name "vertMvScale") .is (.name "One_To_One")])
            (.branch (.between .and (.between .eq (.call "PicCodingStruct" [.name "CurrPic"]) (.name "FRM")) (.between .eq (.call "PicCodingStruct" [.name "colPic"]) (.name "FLD")))
              (.block [
                .assign (.name "mbAddrCol") .is (.name "mbAddrCol4"),
                .assign (.name "yM") .is (.between .plus (.between .times (.num 8) (.paren (.between .mod (.paren (.between .over (.name "CurrMbAddr") (.name "PicWidthInMbs"))) (.num 2)))) (.between .times (.num 4) (.paren (.between .over (.name "yCol") (.num 8))))),
                .assign (.name "vertMvScale") .is (.name "Fld_To_Frm")])
              (.branch (.between .and (.between .eq (.call "PicCodingStruct" [.name "CurrPic"]) (.name "FRM")) (.between .eq (.call "PicCodingStruct" [.name "colPic"]) (.name "FRM")))
                (.block [
                  .assign (.name "mbAddrCol") .is (.name "CurrMbAddr"),
                  .assign (.name "yM") .is (.name "yCol"),
                  .assign (.name "vertMvScale") .is (.name "One_To_One")])
                (.branch (.between .and (.between .and (.between .eq (.call "PicCodingStruct" [.name "CurrPic"]) (.name "AFRM")) (.between .eq (.call "PicCodingStruct" [.name "colPic"]) (.name "FLD"))) (.between .eq (.name "mb_field_decoding_flag") (.num 0)))
                  (.block [
                    .assign (.name "mbAddrCol") .is (.name "mbAddrCol5"),
                    .assign (.name "yM") .is (.between .plus (.between .times (.num 8) (.paren (.between .mod (.name "CurrMbAddr") (.num 2)))) (.between .times (.num 4) (.paren (.between .over (.name "yCol") (.num 8))))),
                    .assign (.name "vertMvScale") .is (.name "Fld_To_Frm")])
                  (.branch (.between .and (.between .and (.between .eq (.call "PicCodingStruct" [.name "CurrPic"]) (.name "AFRM")) (.between .eq (.call "PicCodingStruct" [.name "colPic"]) (.name "FLD"))) (.between .eq (.name "mb_field_decoding_flag") (.num 1)))
                    (.block [
                      .assign (.name "mbAddrCol") .is (.name "mbAddrCol5"),
                      .assign (.name "yM") .is (.name "yCol"),
                      .assign (.name "vertMvScale") .is (.name "One_To_One")])
                    (.branch (.between .and (.between .and (.between .and (.between .eq (.call "PicCodingStruct" [.name "CurrPic"]) (.name "AFRM")) (.between .eq (.call "PicCodingStruct" [.name "colPic"]) (.name "AFRM"))) (.between .eq (.name "mb_field_decoding_flag") (.num 0))) (.between .eq (.name "fieldDecodingFlagX") (.num 0)))
                      (.block [
                        .assign (.name "mbAddrCol") .is (.name "CurrMbAddr"),
                        .assign (.name "yM") .is (.name "yCol"),
                        .assign (.name "vertMvScale") .is (.name "One_To_One")])
                      (.branch (.between .and (.between .and (.between .and (.between .eq (.call "PicCodingStruct" [.name "CurrPic"]) (.name "AFRM")) (.between .eq (.call "PicCodingStruct" [.name "colPic"]) (.name "AFRM"))) (.between .eq (.name "mb_field_decoding_flag") (.num 0))) (.between .eq (.name "fieldDecodingFlagX") (.num 1)))
                        (.block [
                          .assign (.name "mbAddrCol") .is (.name "mbAddrCol6"),
                          .assign (.name "yM") .is (.between .plus (.between .times (.num 8) (.paren (.between .mod (.name "CurrMbAddr") (.num 2)))) (.between .times (.num 4) (.paren (.between .over (.name "yCol") (.num 8))))),
                          .assign (.name "vertMvScale") .is (.name "Fld_To_Frm")])
                        (.branch (.between .and (.between .and (.between .and (.between .eq (.call "PicCodingStruct" [.name "CurrPic"]) (.name "AFRM")) (.between .eq (.call "PicCodingStruct" [.name "colPic"]) (.name "AFRM"))) (.between .eq (.name "mb_field_decoding_flag") (.num 1))) (.between .eq (.name "fieldDecodingFlagX") (.num 0)))
                          (.block [
                            .assign (.name "mbAddrCol") .is (.name "mbAddrCol7"),
                            .assign (.name "yM") .is (.between .mod (.paren (.between .times (.num 2) (.name "yCol"))) (.num 16)),
                            .assign (.name "vertMvScale") .is (.name "Frm_To_Fld")])
                          (.branch (.between .and (.between .and (.between .and (.between .eq (.call "PicCodingStruct" [.name "CurrPic"]) (.name "AFRM")) (.between .eq (.call "PicCodingStruct" [.name "colPic"]) (.name "AFRM"))) (.between .eq (.name "mb_field_decoding_flag") (.num 1))) (.between .eq (.name "fieldDecodingFlagX") (.num 1)))
                            (.block [
                              .assign (.name "mbAddrCol") .is (.name "CurrMbAddr"),
                              .assign (.name "yM") .is (.name "yCol"),
                              .assign (.name "vertMvScale") .is (.name "One_To_One")]) .skip))))))))))),
    .assign (.name "mbTypeCol") .is (.at (.at (.name "TypesKept") (.name "colPic")) (.name "mbAddrCol")),
    .invoke "process_6_4_13_4" [.name "xCol", .name "yM", .name "mbTypeCol", .at (.at (.name "SubTypesKept") (.name "colPic")) (.name "mbAddrCol")] [{ name := some "mbPartIdx", to := .name "mbPartIdxCol", merged := false }, { name := some "subMbPartIdx", to := .name "subMbPartIdxCol", merged := false }],
    .branch (.between .or (.between .lt (.name "mbTypeCol") (.num 100)) (.between .eq (.name "mbTypeCol") (.num 300)))
      (.block [
        .assign (.name "refIdxCol") .is (.before .minus (.num 1)),
        .assign (.at (.name "mvCol") (.num 1)) .is (.num 0),
        .assign (.at (.name "mvCol") (.num 0)) .is (.num 0)])
      (.block [
        .assign (.at (.name "predFlagLCol") (.num 0)) .is (.at (.at (.at (.at (.name "FlagsKept") (.name "colPic")) (.name "mbAddrCol")) (.num 0)) (.name "mbPartIdxCol")),
        .assign (.at (.name "predFlagLCol") (.num 1)) .is (.at (.at (.at (.at (.name "FlagsKept") (.name "colPic")) (.name "mbAddrCol")) (.num 1)) (.name "mbPartIdxCol")),
        .branch (.between .eq (.at (.name "predFlagLCol") (.num 0)) (.num 1))
          (.block [
            .assign (.name "mvCol") .is (.at (.at (.at (.at (.at (.name "MotionKept") (.name "colPic")) (.name "mbAddrCol")) (.num 0)) (.name "mbPartIdxCol")) (.name "subMbPartIdxCol")),
            .assign (.name "refIdxCol") .is (.at (.at (.at (.at (.name "IndicesKept") (.name "colPic")) (.name "mbAddrCol")) (.num 0)) (.name "mbPartIdxCol")),
            .assign (.name "numberCol") .is (.at (.at (.at (.at (.name "NumbersKept") (.name "colPic")) (.name "mbAddrCol")) (.num 0)) (.name "mbPartIdxCol"))])
          (.block [
            .assign (.name "mvCol") .is (.at (.at (.at (.at (.at (.name "MotionKept") (.name "colPic")) (.name "mbAddrCol")) (.num 1)) (.name "mbPartIdxCol")) (.name "subMbPartIdxCol")),
            .assign (.name "refIdxCol") .is (.at (.at (.at (.at (.name "IndicesKept") (.name "colPic")) (.name "mbAddrCol")) (.num 1)) (.name "mbPartIdxCol")),
            .assign (.name "numberCol") .is (.at (.at (.at (.at (.name "NumbersKept") (.name "colPic")) (.name "mbAddrCol")) (.num 1)) (.name "mbPartIdxCol"))])])]

/-- H264 8.4.1.2.2, from its words. -/
def process_8_4_1_2_2 : Function where
  name := "process_8_4_1_2_2"
  «section» := "8.4.1.2.2"
  parameters := ["mbPartIdx", "subMbPartIdx"]
  body := [
    .assign (.name "currSubMbType") .is (.choice (.between .eq (.name "mb_type") (.name "B_8x8")) (.at (.name "sub_mb_type") (.name "mbPartIdx")) (.name "na")),
    .step (.call "process_8_4_1_3_2" [.num 0, .num 0, .name "currSubMbType", .num 0, .name "mbAddrN"]),
    .step (.call "process_8_4_1_3_2" [.num 0, .num 0, .name "currSubMbType", .num 1, .name "mbAddrN"]),
    .assign (.at (.name "refIdxL") (.num 0)) .is (.call "MinPositive" [.at (.at (.name "refIdxLN") (.num 0)) (.num 0), .call "MinPositive" [.at (.at (.name "refIdxLN") (.num 0)) (.num 1), .at (.at (.name "refIdxLN") (.num 0)) (.num 2)]]),
    .assign (.at (.name "refIdxL") (.num 1)) .is (.call "MinPositive" [.at (.at (.name "refIdxLN") (.num 1)) (.num 0), .call "MinPositive" [.at (.at (.name "refIdxLN") (.num 1)) (.num 1), .at (.at (.name "refIdxLN") (.num 1)) (.num 2)]]),
    .assign (.name "directZeroPredictionFlag") .is (.num 0),
    .branch (.between .and (.paren (.between .lt (.at (.name "refIdxL") (.num 0)) (.num 0))) (.paren (.between .lt (.at (.name "refIdxL") (.num 1)) (.num 0))))
      (.block [
        .assign (.at (.name "refIdxL") (.num 0)) .is (.num 0),
        .assign (.at (.name "refIdxL") (.num 1)) .is (.num 0),
        .assign (.name "directZeroPredictionFlag") .is (.num 1)]) .skip,
    .invoke "process_8_4_1_2_1" [.name "mbPartIdx", .name "subMbPartIdx"] [],
    .assign (.name "colZeroFlag") .is (.between .and (.between .and (.between .eq (.name "refIdxCol") (.num 0)) (.call "IsShortTerm" [.at (.at (.name "RefPicList") (.num 1)) (.num 0)])) (.call "IsStill" [.name "mvCol"])),
    .forLoop (.assign (.name "X") .is (.num 0)) (.between .le (.name "X") (.num 1)) (.step (.after (.name "X") true))
      (.block [
        .branch (.between .or (.between .or (.between .eq (.name "directZeroPredictionFlag") (.num 1)) (.between .lt (.at (.name "refIdxL") (.name "X")) (.num 0))) (.paren (.between .and (.between .eq (.at (.name "refIdxL") (.name "X")) (.num 0)) (.between .eq (.name "colZeroFlag") (.num 1)))))
          (.block [
            .assign (.at (.at (.name "mvL") (.name "X")) (.num 0)) .is (.num 0),
            .assign (.at (.at (.name "mvL") (.name "X")) (.num 1)) .is (.num 0)])
          (.block [
            .step (.call "spatial_motion" [.name "X", .name "currSubMbType"])])]),
    .block [
      .block [
        .assign (.at (.name "predFlagL") (.num 0)) .is (.between .ge (.at (.name "refIdxL") (.num 0)) (.num 0)),
        .assign (.at (.name "predFlagL") (.num 1)) .is (.between .ge (.at (.name "refIdxL") (.num 1)) (.num 0))]],
    .branch (.between .ne (.name "subMbPartIdx") (.num 0))
      (.block [
        .assign (.name "subMvCnt") .is (.num 0)])
      (.block [
        .assign (.name "subMvCnt") .is (.between .plus (.at (.name "predFlagL") (.num 0)) (.at (.name "predFlagL") (.num 1)))])]

/-- H264 8.4.1.2.3, from its words. -/
def process_8_4_1_2_3 : Function where
  name := "process_8_4_1_2_3"
  «section» := "8.4.1.2.3"
  parameters := ["mbPartIdx", "subMbPartIdx"]
  body := [
    .invoke "process_8_4_1_2_1" [.name "mbPartIdx", .name "subMbPartIdx"] [],
    .assign (.at (.name "refIdxL") (.num 0)) .is (.paren (.choice (.paren (.between .lt (.name "refIdxCol") (.num 0))) (.num 0) (.call "MapColToList0" [.name "refIdxCol"]))),
    .assign (.at (.name "refIdxL") (.num 1)) .is (.num 0),
    .branch (.between .eq (.name "vertMvScale") (.name "Frm_To_Fld"))
      (.block [
        .assign (.at (.name "mvCol") (.num 1)) .is (.between .over (.at (.name "mvCol") (.num 1)) (.num 2))])
      (.branch (.between .eq (.name "vertMvScale") (.name "Fld_To_Frm"))
        (.block [
          .assign (.at (.name "mvCol") (.num 1)) .is (.between .times (.at (.name "mvCol") (.num 1)) (.num 2))]) .skip),
    .branch (.between .and (.between .eq (.name "field_pic_flag") (.num 0)) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 1)))
      (.block [
        .assign (.name "currPicOrField") .is (.between .plus (.num 64) (.between .mod (.name "CurrMbAddr") (.num 2))),
        .assign (.name "pic1") .is (.call "field_beside" [.at (.at (.name "RefPicList") (.num 1)) (.num 0), .num 0]),
        .branch (.between .eq (.between .mod (.at (.name "refIdxL") (.num 0)) (.num 2)) (.num 0))
          (.assign (.name "pic0") .is (.call "field_beside" [.at (.at (.name "RefPicList") (.num 0)) (.between .over (.at (.name "refIdxL") (.num 0)) (.num 2)), .num 0])) .skip,
        .branch (.between .ne (.between .mod (.at (.name "refIdxL") (.num 0)) (.num 2)) (.num 0))
          (.assign (.name "pic0") .is (.call "field_beside" [.at (.at (.name "RefPicList") (.num 0)) (.between .over (.at (.name "refIdxL") (.num 0)) (.num 2)), .num 1])) .skip])
      (.block [
        .assign (.name "currPicOrField") .is (.name "CurrPic"),
        .assign (.name "pic1") .is (.call "picture_of" [.at (.at (.name "RefPicList") (.num 1)) (.num 0)]),
        .assign (.name "pic0") .is (.call "picture_of" [.at (.at (.name "RefPicList") (.num 0)) (.at (.name "refIdxL") (.num 0))])]),
    .branch (.between .or (.call "IsMarked" [.name "pic0", .num 2]) (.between .eq (.call "DiffPicOrderCnt" [.name "pic1", .name "pic0"]) (.num 0)))
      (.block [
        .assign (.at (.name "mvL") (.num 0)) .is (.name "mvCol"),
        .block [
          .block [
            .assign (.at (.at (.name "mvL") (.num 1)) (.num 0)) .is (.num 0),
            .assign (.at (.at (.name "mvL") (.num 1)) (.num 1)) .is (.num 0)]]])
      (.block [
        .assign (.name "td") .is (.call "Clip3" [.before .minus (.num 128), .num 127, .call "DiffPicOrderCnt" [.name "pic1", .name "pic0"]]),
        .assign (.name "tx") .is (.between .over (.paren (.between .plus (.num 16384) (.call "Abs" [.between .over (.name "td") (.num 2)]))) (.name "td")),
        .assign (.name "tb") .is (.call "Clip3" [.before .minus (.num 128), .num 127, .call "DiffPicOrderCnt" [.name "currPicOrField", .name "pic0"]]),
        .assign (.name "DistScaleFactor") .is (.call "Clip3" [.before .minus (.num 1024), .num 1023, .between .right (.paren (.between .plus (.between .times (.name "tb") (.name "tx")) (.num 32))) (.num 6)]),
        .forLoop (.assign (.name "compIdx") .is (.num 0)) (.between .lt (.name "compIdx") (.num 2)) (.step (.after (.name "compIdx") true))
          (.assign (.at (.at (.name "mvL") (.num 0)) (.name "compIdx")) .is (.between .right (.paren (.between .plus (.between .times (.name "DistScaleFactor") (.at (.name "mvCol") (.name "compIdx"))) (.num 128))) (.num 8))),
        .forLoop (.assign (.name "compIdx") .is (.num 0)) (.between .lt (.name "compIdx") (.num 2)) (.step (.after (.name "compIdx") true))
          (.assign (.at (.at (.name "mvL") (.num 1)) (.name "compIdx")) .is (.between .minus (.at (.at (.name "mvL") (.num 0)) (.name "compIdx")) (.at (.name "mvCol") (.name "compIdx"))))]),
    .assign (.at (.name "predFlagL") (.num 0)) .is (.num 1),
    .assign (.at (.name "predFlagL") (.num 1)) .is (.num 1)]

/-- H264 8.4.1.3, from its words. -/
def process_8_4_1_3 : Function where
  name := "process_8_4_1_3"
  «section» := "8.4.1.3"
  parameters := ["mbPartIdx", "subMbPartIdx", "currSubMbType", "X"]
  body := [
    .step (.call "process_8_4_1_3_2" [.name "mbPartIdx", .name "subMbPartIdx", .name "currSubMbType", .name "X", .name "mbAddrN"]),
    .branch (.between .and (.between .and (.between .and (.between .eq (.call "MbPartWidth" [.name "mb_type"]) (.num 16)) (.between .eq (.call "MbPartHeight" [.name "mb_type"]) (.num 8))) (.between .eq (.name "mbPartIdx") (.num 0))) (.between .eq (.at (.at (.name "refIdxLN") (.name "X")) (.num 1)) (.at (.name "refIdxL") (.name "X"))))
      (.block [
        .assign (.at (.name "mvpL") (.name "X")) .is (.at (.at (.name "mvLN") (.name "X")) (.num 1))])
      (.branch (.between .and (.between .and (.between .and (.between .eq (.call "MbPartWidth" [.name "mb_type"]) (.num 16)) (.between .eq (.call "MbPartHeight" [.name "mb_type"]) (.num 8))) (.between .eq (.name "mbPartIdx") (.num 1))) (.between .eq (.at (.at (.name "refIdxLN") (.name "X")) (.num 0)) (.at (.name "refIdxL") (.name "X"))))
        (.block [
          .assign (.at (.name "mvpL") (.name "X")) .is (.at (.at (.name "mvLN") (.name "X")) (.num 0))])
        (.branch (.between .and (.between .and (.between .and (.between .eq (.call "MbPartWidth" [.name "mb_type"]) (.num 8)) (.between .eq (.call "MbPartHeight" [.name "mb_type"]) (.num 16))) (.between .eq (.name "mbPartIdx") (.num 0))) (.between .eq (.at (.at (.name "refIdxLN") (.name "X")) (.num 0)) (.at (.name "refIdxL") (.name "X"))))
          (.block [
            .assign (.at (.name "mvpL") (.name "X")) .is (.at (.at (.name "mvLN") (.name "X")) (.num 0))])
          (.branch (.between .and (.between .and (.between .and (.between .eq (.call "MbPartWidth" [.name "mb_type"]) (.num 8)) (.between .eq (.call "MbPartHeight" [.name "mb_type"]) (.num 16))) (.between .eq (.name "mbPartIdx") (.num 1))) (.between .eq (.at (.at (.name "refIdxLN") (.name "X")) (.num 2)) (.at (.name "refIdxL") (.name "X"))))
            (.block [
              .assign (.at (.name "mvpL") (.name "X")) .is (.at (.at (.name "mvLN") (.name "X")) (.num 2))])
            (.block [
              .invoke "process_8_4_1_3_1" [.name "X", .name "mbAddrN"] []]))))]

/-- H264 8.4.1.3.1, from its words. -/
def process_8_4_1_3_1 : Function where
  name := "process_8_4_1_3_1"
  «section» := "8.4.1.3.1"
  parameters := ["X", "mbAddrN"]
  body := [
    .branch (.between .and (.between .and (.before .not (.there (.at (.name "mbAddrN") (.num 1)))) (.before .not (.there (.at (.name "mbAddrN") (.num 2))))) (.there (.at (.name "mbAddrN") (.num 0))))
      (.block [
        .assign (.at (.at (.name "mvLN") (.name "X")) (.num 1)) .is (.at (.at (.name "mvLN") (.name "X")) (.num 0)),
        .assign (.at (.at (.name "mvLN") (.name "X")) (.num 2)) .is (.at (.at (.name "mvLN") (.name "X")) (.num 0)),
        .assign (.at (.at (.name "refIdxLN") (.name "X")) (.num 1)) .is (.at (.at (.name "refIdxLN") (.name "X")) (.num 0)),
        .assign (.at (.at (.name "refIdxLN") (.name "X")) (.num 2)) .is (.at (.at (.name "refIdxLN") (.name "X")) (.num 0))]) .skip,
    .branch (.between .eq (.call "ListedCount" [.name "X"]) (.num 1))
      (.forLoop (.assign (.name "N") .is (.num 0)) (.between .lt (.name "N") (.num 3)) (.step (.after (.name "N") true))
        (.branch (.between .eq (.at (.at (.name "refIdxLN") (.name "X")) (.name "N")) (.at (.name "refIdxL") (.name "X")))
          (.block [
            .assign (.at (.name "mvpL") (.name "X")) .is (.at (.at (.name "mvLN") (.name "X")) (.name "N"))]) .skip)) .skip,
    .branch (.between .ne (.call "ListedCount" [.name "X"]) (.num 1))
      (.block [
        .assign (.at (.at (.name "mvpL") (.name "X")) (.num 0)) .is (.call "Median" [.at (.at (.at (.name "mvLN") (.name "X")) (.num 0)) (.num 0), .at (.at (.at (.name "mvLN") (.name "X")) (.num 1)) (.num 0), .at (.at (.at (.name "mvLN") (.name "X")) (.num 2)) (.num 0)]),
        .assign (.at (.at (.name "mvpL") (.name "X")) (.num 1)) .is (.call "Median" [.at (.at (.at (.name "mvLN") (.name "X")) (.num 0)) (.num 1), .at (.at (.at (.name "mvLN") (.name "X")) (.num 1)) (.num 1), .at (.at (.at (.name "mvLN") (.name "X")) (.num 2)) (.num 1)])]) .skip]

/-- H264 8.4.1.3.2, from its words. -/
def process_8_4_1_3_2 : Function where
  name := "process_8_4_1_3_2"
  «section» := "8.4.1.3.2"
  parameters := ["mbPartIdx", "subMbPartIdx", "currSubMbType", "X", "mbAddrN"]
  body := [
    .invoke "process_6_4_11_7" [.name "mbPartIdx", .name "currSubMbType", .name "subMbPartIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "mbPartIdxN", to := .name "mbPartIdxN", merged := false }, { name := some "subMbPartIdxN", to := .name "subMbPartIdxN", merged := false }],
    .branch (.before .not (.there (.at (.name "mbAddrN") (.num 2))))
      (.block [
        .assign (.at (.name "mbAddrN") (.num 2)) .is (.at (.name "mbAddrN") (.num 3)),
        .assign (.at (.name "mbPartIdxN") (.num 2)) .is (.at (.name "mbPartIdxN") (.num 3)),
        .assign (.at (.name "subMbPartIdxN") (.num 2)) .is (.at (.name "subMbPartIdxN") (.num 3))]) .skip,
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .lt (.name "N") (.num 3)) (.step (.after (.name "N") true))
      (.branch (.before .not (.call "IsMoved" [.name "X", .name "mbAddrN", .name "mbPartIdxN", .name "N"]))
        (.block [
          .assign (.at (.at (.at (.name "mvLN") (.name "X")) (.name "N")) (.num 0)) .is (.num 0),
          .assign (.at (.at (.at (.name "mvLN") (.name "X")) (.name "N")) (.num 1)) .is (.num 0),
          .assign (.at (.at (.name "refIdxLN") (.name "X")) (.name "N")) .is (.before .minus (.num 1))]) .skip),
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .lt (.name "N") (.num 3)) (.step (.after (.name "N") true))
      (.branch (.call "IsMoved" [.name "X", .name "mbAddrN", .name "mbPartIdxN", .name "N"])
        (.block [
          .block [
            .block [
              .assign (.at (.at (.name "mvLN") (.name "X")) (.name "N")) .is (.at (.at (.at (.at (.name "MotionOf") (.at (.name "mbAddrN") (.name "N"))) (.name "X")) (.at (.name "mbPartIdxN") (.name "N"))) (.at (.name "subMbPartIdxN") (.name "N"))),
              .assign (.at (.at (.name "refIdxLN") (.name "X")) (.name "N")) .is (.at (.at (.at (.name "IndicesOf") (.at (.name "mbAddrN") (.name "N"))) (.name "X")) (.at (.name "mbPartIdxN") (.name "N")))]],
          .branch (.between .and (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 1)) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 0)))
            (.block [
              .assign (.at (.at (.at (.name "mvLN") (.name "X")) (.name "N")) (.num 1)) .is (.between .over (.at (.at (.at (.name "mvLN") (.name "X")) (.name "N")) (.num 1)) (.num 2)),
              .assign (.at (.at (.name "refIdxLN") (.name "X")) (.name "N")) .is (.between .times (.at (.at (.name "refIdxLN") (.name "X")) (.name "N")) (.num 2))])
            (.branch (.between .and (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 0)) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))
              (.block [
                .assign (.at (.at (.at (.name "mvLN") (.name "X")) (.name "N")) (.num 1)) .is (.between .times (.at (.at (.at (.name "mvLN") (.name "X")) (.name "N")) (.num 1)) (.num 2)),
                .assign (.at (.at (.name "refIdxLN") (.name "X")) (.name "N")) .is (.between .over (.at (.at (.name "refIdxLN") (.name "X")) (.name "N")) (.num 2))]) .skip)]) .skip)]

/-- H264 8.4.1.4, from its words. -/
def process_8_4_1_4 : Function where
  name := "process_8_4_1_4"
  «section» := "8.4.1.4"
  parameters := ["X"]
  body := [
    .branch (.between .or (.paren (.between .ne (.name "ChromaArrayType") (.num 1))) (.paren (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 0))))
      (.block [
        .assign (.at (.at (.name "mvCL") (.name "X")) (.num 0)) .is (.at (.at (.name "mvL") (.name "X")) (.num 0)),
        .assign (.at (.at (.name "mvCL") (.name "X")) (.num 1)) .is (.at (.at (.name "mvL") (.name "X")) (.num 1))]) .skip,
    .branch (.between .and (.between .eq (.name "ChromaArrayType") (.num 1)) (.at (.name "MbIsField") (.name "CurrMbAddr")))
      (.step (.call "chroma_of_field" [.name "X"])) .skip]

/-- H264 8.4.2, from its words. -/
def process_8_4_2 : Function where
  name := "process_8_4_2"
  «section» := "8.4.2"
  parameters := ["mbPartIdx", "subMbPartIdx"]
  body := [
    .forLoop (.assign (.name "X") .is (.num 0)) (.between .lt (.name "X") (.num 2)) (.step (.after (.name "X") true))
      (.branch (.between .eq (.at (.name "predFlagL") (.name "X")) (.num 1))
        (.block [
          .step (.call "process_8_4_2_1" [.name "X"]),
          .step (.call "process_8_4_2_2" [.name "mbPartIdx", .name "subMbPartIdx", .name "X"])]) .skip),
    .forLoop (.assign (.name "C") .is (.num 0)) (.between .lt (.name "C") (.paren (.choice (.between .ne (.name "ChromaArrayType") (.num 0)) (.num 3) (.num 1)))) (.step (.after (.name "C") true))
      (.block [
        .assign (.name "Component") .is (.name "C"),
        .step (.call "process_8_4_2_3" [.name "C"])])]

/-- H264 8.4.2.1, from its words. -/
def process_8_4_2_1 : Function where
  name := "process_8_4_2_1"
  «section» := "8.4.2.1"
  parameters := ["X"]
  body := [
    .branch (.between .eq (.name "field_pic_flag") (.num 1))
      (.block [
        .step (.call "field_of_picture" [.name "X"])])
      (.block [
        .branch (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 0))
          (.block [
            .step (.call "take_picture" [.name "X"])])
          (.block [
            .step (.call "field_of_picture" [.name "X"])])]),
    .branch (.between .eq (.name "separate_colour_plane_flag") (.num 0))
      (.block [])
      (.block [
        .branch (.between .eq (.name "colour_plane_id") (.num 0))
          (.assign (.at (.at (.name "refPicL") (.name "X")) (.num 0)) .is (.at (.at (.name "refPicL") (.name "X")) (.num 0))) .skip,
        .branch (.between .eq (.name "colour_plane_id") (.num 1))
          (.assign (.at (.at (.name "refPicL") (.name "X")) (.num 0)) .is (.at (.at (.name "refPicL") (.name "X")) (.num 1))) .skip,
        .branch (.between .eq (.name "colour_plane_id") (.num 2))
          (.assign (.at (.at (.name "refPicL") (.name "X")) (.num 0)) .is (.at (.at (.name "refPicL") (.name "X")) (.num 2))) .skip])]

/-- H264 8.4.2.2, from its words. -/
def process_8_4_2_2 : Function where
  name := "process_8_4_2_2"
  «section» := "8.4.2.2"
  parameters := ["mbPartIdx", "subMbPartIdx", "X"]
  body := [
    .invoke "process_6_4_1" [.name "CurrMbAddr"] [{ name := some "x", to := .name "xM", merged := false }, { name := some "y", to := .name "yM", merged := false }],
    .invoke "process_6_4_2_1" [.name "mbPartIdx"] [{ name := some "x", to := .name "xP", merged := false }, { name := some "y", to := .name "yP", merged := false }],
    .invoke "process_6_4_2_2" [.name "mbPartIdx", .name "subMbPartIdx"] [{ name := some "x", to := .name "xS", merged := false }, { name := some "y", to := .name "yS", merged := false }],
    .assign (.name "xA_L") .is (.between .plus (.between .plus (.name "xM") (.name "xP")) (.name "xS")),
    .assign (.name "yA_L") .is (.between .plus (.between .plus (.paren (.choice (.between .and (.name "MbaffFrameFlag") (.at (.name "MbIsField") (.name "CurrMbAddr"))) (.between .over (.name "yM") (.num 2)) (.name "yM"))) (.name "yP")) (.name "yS")),
    .assign (.name "Component") .is (.num 0),
    .forLoop (.assign (.name "x_L") .is (.num 0)) (.between .le (.name "x_L") (.between .minus (.name "partWidth") (.num 1))) (.step (.after (.name "x_L") true))
      (.block [
        .forLoop (.assign (.name "y_L") .is (.num 0)) (.between .le (.name "y_L") (.between .minus (.name "partHeight") (.num 1))) (.step (.after (.name "y_L") true))
          (.block [
            .assign (.name "xInt_L") .is (.between .plus (.between .plus (.name "xA_L") (.paren (.between .right (.at (.at (.name "mvL") (.name "X")) (.num 0)) (.num 2)))) (.name "x_L")),
            .assign (.name "yInt_L") .is (.between .plus (.between .plus (.name "yA_L") (.paren (.between .right (.at (.at (.name "mvL") (.name "X")) (.num 1)) (.num 2)))) (.name "y_L")),
            .assign (.name "xFrac_L") .is (.between .bitAnd (.at (.at (.name "mvL") (.name "X")) (.num 0)) (.num 3)),
            .assign (.name "yFrac_L") .is (.between .bitAnd (.at (.at (.name "mvL") (.name "X")) (.num 1)) (.num 3)),
            .invoke "process_8_4_2_2_1" [.name "X", .num 0, .name "xInt_L", .name "yInt_L", .name "xFrac_L", .name "yFrac_L"] [{ name := some "predicted", to := .at (.at (.at (.at (.name "predPartL") (.name "X")) (.num 0)) (.name "x_L")) (.name "y_L"), merged := false }]])]),
    .branch (.between .ne (.name "ChromaArrayType") (.num 0))
      (.block [
        .forLoop (.assign (.name "x_C") .is (.num 0)) (.between .le (.name "x_C") (.between .minus (.name "partWidthC") (.num 1))) (.step (.after (.name "x_C") true))
          (.block [
            .forLoop (.assign (.name "y_C") .is (.num 0)) (.between .le (.name "y_C") (.between .minus (.name "partHeightC") (.num 1))) (.step (.after (.name "y_C") true))
              (.block [
                .branch (.between .eq (.name "ChromaArrayType") (.num 1))
                  (.block [
                    .assign (.name "xInt_C") .is (.between .plus (.between .plus (.paren (.between .over (.name "xA_L") (.name "SubWidthC"))) (.paren (.between .right (.at (.at (.name "mvCL") (.name "X")) (.num 0)) (.num 3)))) (.name "x_C")),
                    .assign (.name "yInt_C") .is (.between .plus (.between .plus (.paren (.between .over (.name "yA_L") (.name "SubHeightC"))) (.paren (.between .right (.at (.at (.name "mvCL") (.name "X")) (.num 1)) (.num 3)))) (.name "y_C")),
                    .assign (.name "xFrac_C") .is (.between .bitAnd (.at (.at (.name "mvCL") (.name "X")) (.num 0)) (.num 7)),
                    .assign (.name "yFrac_C") .is (.between .bitAnd (.at (.at (.name "mvCL") (.name "X")) (.num 1)) (.num 7))])
                  (.branch (.between .eq (.name "ChromaArrayType") (.num 2))
                    (.block [
                      .assign (.name "xInt_C") .is (.between .plus (.between .plus (.paren (.between .over (.name "xA_L") (.name "SubWidthC"))) (.paren (.between .right (.at (.at (.name "mvCL") (.name "X")) (.num 0)) (.num 3)))) (.name "x_C")),
                      .assign (.name "yInt_C") .is (.between .plus (.between .plus (.paren (.between .over (.name "yA_L") (.name "SubHeightC"))) (.paren (.between .right (.at (.at (.name "mvCL") (.name "X")) (.num 1)) (.num 2)))) (.name "y_C")),
                      .assign (.name "xFrac_C") .is (.between .bitAnd (.at (.at (.name "mvCL") (.name "X")) (.num 0)) (.num 7)),
                      .assign (.name "yFrac_C") .is (.between .left (.paren (.between .bitAnd (.at (.at (.name "mvCL") (.name "X")) (.num 1)) (.num 3))) (.num 1))])
                    (.block [
                      .assign (.name "xInt_C") .is (.between .plus (.between .plus (.name "xA_L") (.paren (.between .right (.at (.at (.name "mvL") (.name "X")) (.num 0)) (.num 2)))) (.name "x_C")),
                      .assign (.name "yInt_C") .is (.between .plus (.between .plus (.name "yA_L") (.paren (.between .right (.at (.at (.name "mvL") (.name "X")) (.num 1)) (.num 2)))) (.name "y_C")),
                      .assign (.name "xFrac_C") .is (.paren (.between .bitAnd (.at (.at (.name "mvCL") (.name "X")) (.num 0)) (.num 3))),
                      .assign (.name "yFrac_C") .is (.paren (.between .bitAnd (.at (.at (.name "mvCL") (.name "X")) (.num 1)) (.num 3)))])),
                .branch (.between .ne (.name "ChromaArrayType") (.num 3))
                  (.block [
                    .invoke "process_8_4_2_2_2" [.name "X", .num 1, .name "xInt_C", .name "yInt_C", .name "xFrac_C", .name "yFrac_C"] [{ name := some "predicted", to := .at (.at (.at (.at (.name "predPartL") (.name "X")) (.num 1)) (.name "x_C")) (.name "y_C"), merged := false }],
                    .invoke "process_8_4_2_2_2" [.name "X", .num 2, .name "xInt_C", .name "yInt_C", .name "xFrac_C", .name "yFrac_C"] [{ name := some "predicted", to := .at (.at (.at (.at (.name "predPartL") (.name "X")) (.num 2)) (.name "x_C")) (.name "y_C"), merged := false }]])
                  (.block [
                    .assign (.name "Component") .is (.num 1),
                    .invoke "process_8_4_2_2_1" [.name "X", .num 1, .name "xInt_C", .name "yInt_C", .name "xFrac_C", .name "yFrac_C"] [{ name := some "predicted", to := .at (.at (.at (.at (.name "predPartL") (.name "X")) (.num 1)) (.name "x_C")) (.name "y_C"), merged := false }],
                    .assign (.name "Component") .is (.num 2),
                    .invoke "process_8_4_2_2_1" [.name "X", .num 2, .name "xInt_C", .name "yInt_C", .name "xFrac_C", .name "yFrac_C"] [{ name := some "predicted", to := .at (.at (.at (.at (.name "predPartL") (.name "X")) (.num 2)) (.name "x_C")) (.name "y_C"), merged := false }]])])])]) .skip]

/-- H264 8.4.2.2.1, from its words. -/
def process_8_4_2_2_1 : Function where
  name := "process_8_4_2_2_1"
  «section» := "8.4.2.2.1"
  parameters := ["X", "whichPlane", "xInt_L", "yInt_L", "xFrac_L", "yFrac_L"]
  body := [
    .branch (.between .or (.paren (.between .eq (.name "MbaffFrameFlag") (.num 0))) (.paren (.between .eq (.name "mb_field_decoding_flag") (.num 0))))
      (.block [
        .assign (.name "refPicHeightEffective_L") .is (.name "PicHeightInSamples_L")])
      (.block [
        .assign (.name "refPicHeightEffective_L") .is (.between .over (.name "PicHeightInSamples_L") (.num 2))]),
    .branch (.between .and (.between .eq (.name "xFrac_L") (.num 0)) (.between .eq (.name "yFrac_L") (.num 0)))
      (.block [
        .assign (.name "G") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 6)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 6))]),
        .assign (.name "predicted") .is (.name "G")])
      (.branch (.between .and (.between .eq (.name "xFrac_L") (.num 0)) (.between .eq (.name "yFrac_L") (.num 1)))
        (.block [
          .assign (.name "G") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 6)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 6))]),
          .assign (.name "A") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 0)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 0))]),
          .assign (.name "C") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 2)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 2))]),
          .assign (.name "M") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 12)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 12))]),
          .assign (.name "R") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 16)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 16))]),
          .assign (.name "T") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 18)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 18))]),
          .assign (.name "h1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "A") (.between .times (.num 5) (.name "C"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "M"))) (.between .times (.num 5) (.name "R"))) (.name "T"))),
          .assign (.name "h") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "h1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "h1") (.num 16))) (.num 5)]))),
          .assign (.name "d") .is (.between .right (.paren (.between .plus (.between .plus (.name "G") (.name "h")) (.num 1))) (.num 1)),
          .assign (.name "predicted") .is (.name "d")])
        (.branch (.between .and (.between .eq (.name "xFrac_L") (.num 0)) (.between .eq (.name "yFrac_L") (.num 2)))
          (.block [
            .assign (.name "A") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 0)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 0))]),
            .assign (.name "C") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 2)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 2))]),
            .assign (.name "G") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 6)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 6))]),
            .assign (.name "M") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 12)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 12))]),
            .assign (.name "R") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 16)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 16))]),
            .assign (.name "T") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 18)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 18))]),
            .assign (.name "h1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "A") (.between .times (.num 5) (.name "C"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "M"))) (.between .times (.num 5) (.name "R"))) (.name "T"))),
            .assign (.name "h") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "h1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "h1") (.num 16))) (.num 5)]))),
            .assign (.name "predicted") .is (.name "h")])
          (.branch (.between .and (.between .eq (.name "xFrac_L") (.num 0)) (.between .eq (.name "yFrac_L") (.num 3)))
            (.block [
              .assign (.name "M") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 12)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 12))]),
              .assign (.name "A") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 0)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 0))]),
              .assign (.name "C") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 2)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 2))]),
              .assign (.name "G") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 6)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 6))]),
              .assign (.name "R") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 16)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 16))]),
              .assign (.name "T") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 18)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 18))]),
              .assign (.name "h1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "A") (.between .times (.num 5) (.name "C"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "M"))) (.between .times (.num 5) (.name "R"))) (.name "T"))),
              .assign (.name "h") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "h1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "h1") (.num 16))) (.num 5)]))),
              .assign (.name "n") .is (.between .right (.paren (.between .plus (.between .plus (.name "M") (.name "h")) (.num 1))) (.num 1)),
              .assign (.name "predicted") .is (.name "n")])
            (.branch (.between .and (.between .eq (.name "xFrac_L") (.num 1)) (.between .eq (.name "yFrac_L") (.num 0)))
              (.block [
                .assign (.name "G") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 6)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 6))]),
                .assign (.name "E") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 4)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 4))]),
                .assign (.name "F") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 5)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 5))]),
                .assign (.name "H") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 7)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 7))]),
                .assign (.name "I") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 8)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 8))]),
                .assign (.name "J") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 9)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 9))]),
                .assign (.name "b1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "E") (.between .times (.num 5) (.name "F"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "H"))) (.between .times (.num 5) (.name "I"))) (.name "J"))),
                .assign (.name "b") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "b1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "b1") (.num 16))) (.num 5)]))),
                .assign (.name "a") .is (.between .right (.paren (.between .plus (.between .plus (.name "G") (.name "b")) (.num 1))) (.num 1)),
                .assign (.name "predicted") .is (.name "a")])
              (.branch (.between .and (.between .eq (.name "xFrac_L") (.num 1)) (.between .eq (.name "yFrac_L") (.num 1)))
                (.block [
                  .assign (.name "E") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 4)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 4))]),
                  .assign (.name "F") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 5)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 5))]),
                  .assign (.name "G") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 6)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 6))]),
                  .assign (.name "H") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 7)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 7))]),
                  .assign (.name "I") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 8)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 8))]),
                  .assign (.name "J") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 9)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 9))]),
                  .assign (.name "b1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "E") (.between .times (.num 5) (.name "F"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "H"))) (.between .times (.num 5) (.name "I"))) (.name "J"))),
                  .assign (.name "b") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "b1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "b1") (.num 16))) (.num 5)]))),
                  .assign (.name "A") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 0)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 0))]),
                  .assign (.name "C") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 2)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 2))]),
                  .assign (.name "M") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 12)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 12))]),
                  .assign (.name "R") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 16)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 16))]),
                  .assign (.name "T") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 18)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 18))]),
                  .assign (.name "h1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "A") (.between .times (.num 5) (.name "C"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "M"))) (.between .times (.num 5) (.name "R"))) (.name "T"))),
                  .assign (.name "h") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "h1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "h1") (.num 16))) (.num 5)]))),
                  .assign (.name "e") .is (.between .right (.paren (.between .plus (.between .plus (.name "b") (.name "h")) (.num 1))) (.num 1)),
                  .assign (.name "predicted") .is (.name "e")])
                (.branch (.between .and (.between .eq (.name "xFrac_L") (.num 1)) (.between .eq (.name "yFrac_L") (.num 2)))
                  (.block [
                    .assign (.name "A") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 0)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 0))]),
                    .assign (.name "C") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 2)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 2))]),
                    .assign (.name "G") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 6)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 6))]),
                    .assign (.name "M") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 12)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 12))]),
                    .assign (.name "R") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 16)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 16))]),
                    .assign (.name "T") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 18)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 18))]),
                    .assign (.name "h1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "A") (.between .times (.num 5) (.name "C"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "M"))) (.between .times (.num 5) (.name "R"))) (.name "T"))),
                    .assign (.name "h") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "h1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "h1") (.num 16))) (.num 5)]))),
                    .assign (.name "cc") .is (.call "down" [.name "X", .name "whichPlane", .between .minus (.name "xInt_L") (.num 2), .name "yInt_L"]),
                    .assign (.name "dd") .is (.call "down" [.name "X", .name "whichPlane", .between .minus (.name "xInt_L") (.num 1), .name "yInt_L"]),
                    .assign (.name "m1") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 1), .name "yInt_L"]),
                    .assign (.name "ee") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 2), .name "yInt_L"]),
                    .assign (.name "ff") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 3), .name "yInt_L"]),
                    .assign (.name "j1") .is (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "cc") (.between .times (.num 5) (.name "dd"))) (.between .times (.num 20) (.name "h1"))) (.between .times (.num 20) (.name "m1"))) (.between .times (.num 5) (.name "ee"))) (.name "ff")),
                    .assign (.name "j") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "j1") (.num 512))) (.num 10)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "j1") (.num 512))) (.num 10)]))),
                    .assign (.name "i") .is (.between .right (.paren (.between .plus (.between .plus (.name "h") (.name "j")) (.num 1))) (.num 1)),
                    .assign (.name "predicted") .is (.name "i")])
                  (.branch (.between .and (.between .eq (.name "xFrac_L") (.num 1)) (.between .eq (.name "yFrac_L") (.num 3)))
                    (.block [
                      .assign (.name "A") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 0)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 0))]),
                      .assign (.name "C") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 2)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 2))]),
                      .assign (.name "G") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 6)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 6))]),
                      .assign (.name "M") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 12)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 12))]),
                      .assign (.name "R") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 16)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 16))]),
                      .assign (.name "T") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 18)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 18))]),
                      .assign (.name "h1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "A") (.between .times (.num 5) (.name "C"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "M"))) (.between .times (.num 5) (.name "R"))) (.name "T"))),
                      .assign (.name "h") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "h1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "h1") (.num 16))) (.num 5)]))),
                      .assign (.name "s1") .is (.call "across" [.name "X", .name "whichPlane", .name "xInt_L", .between .plus (.name "yInt_L") (.num 1)]),
                      .assign (.name "s") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "s1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "s1") (.num 16))) (.num 5)]))),
                      .assign (.name "p") .is (.between .right (.paren (.between .plus (.between .plus (.name "h") (.name "s")) (.num 1))) (.num 1)),
                      .assign (.name "predicted") .is (.name "p")])
                    (.branch (.between .and (.between .eq (.name "xFrac_L") (.num 2)) (.between .eq (.name "yFrac_L") (.num 0)))
                      (.block [
                        .assign (.name "E") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 4)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 4))]),
                        .assign (.name "F") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 5)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 5))]),
                        .assign (.name "G") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 6)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 6))]),
                        .assign (.name "H") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 7)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 7))]),
                        .assign (.name "I") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 8)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 8))]),
                        .assign (.name "J") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 9)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 9))]),
                        .assign (.name "b1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "E") (.between .times (.num 5) (.name "F"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "H"))) (.between .times (.num 5) (.name "I"))) (.name "J"))),
                        .assign (.name "b") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "b1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "b1") (.num 16))) (.num 5)]))),
                        .assign (.name "predicted") .is (.name "b")])
                      (.branch (.between .and (.between .eq (.name "xFrac_L") (.num 2)) (.between .eq (.name "yFrac_L") (.num 1)))
                        (.block [
                          .assign (.name "E") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 4)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 4))]),
                          .assign (.name "F") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 5)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 5))]),
                          .assign (.name "G") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 6)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 6))]),
                          .assign (.name "H") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 7)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 7))]),
                          .assign (.name "I") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 8)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 8))]),
                          .assign (.name "J") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 9)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 9))]),
                          .assign (.name "b1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "E") (.between .times (.num 5) (.name "F"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "H"))) (.between .times (.num 5) (.name "I"))) (.name "J"))),
                          .assign (.name "b") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "b1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "b1") (.num 16))) (.num 5)]))),
                          .assign (.name "cc") .is (.call "down" [.name "X", .name "whichPlane", .between .minus (.name "xInt_L") (.num 2), .name "yInt_L"]),
                          .assign (.name "dd") .is (.call "down" [.name "X", .name "whichPlane", .between .minus (.name "xInt_L") (.num 1), .name "yInt_L"]),
                          .assign (.name "A") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 0)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 0))]),
                          .assign (.name "C") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 2)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 2))]),
                          .assign (.name "M") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 12)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 12))]),
                          .assign (.name "R") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 16)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 16))]),
                          .assign (.name "T") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 18)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 18))]),
                          .assign (.name "h1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "A") (.between .times (.num 5) (.name "C"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "M"))) (.between .times (.num 5) (.name "R"))) (.name "T"))),
                          .assign (.name "m1") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 1), .name "yInt_L"]),
                          .assign (.name "ee") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 2), .name "yInt_L"]),
                          .assign (.name "ff") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 3), .name "yInt_L"]),
                          .assign (.name "j1") .is (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "cc") (.between .times (.num 5) (.name "dd"))) (.between .times (.num 20) (.name "h1"))) (.between .times (.num 20) (.name "m1"))) (.between .times (.num 5) (.name "ee"))) (.name "ff")),
                          .assign (.name "j") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "j1") (.num 512))) (.num 10)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "j1") (.num 512))) (.num 10)]))),
                          .assign (.name "f") .is (.between .right (.paren (.between .plus (.between .plus (.name "b") (.name "j")) (.num 1))) (.num 1)),
                          .assign (.name "predicted") .is (.name "f")])
                        (.branch (.between .and (.between .eq (.name "xFrac_L") (.num 2)) (.between .eq (.name "yFrac_L") (.num 2)))
                          (.block [
                            .assign (.name "cc") .is (.call "down" [.name "X", .name "whichPlane", .between .minus (.name "xInt_L") (.num 2), .name "yInt_L"]),
                            .assign (.name "dd") .is (.call "down" [.name "X", .name "whichPlane", .between .minus (.name "xInt_L") (.num 1), .name "yInt_L"]),
                            .assign (.name "A") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 0)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 0))]),
                            .assign (.name "C") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 2)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 2))]),
                            .assign (.name "G") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 6)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 6))]),
                            .assign (.name "M") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 12)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 12))]),
                            .assign (.name "R") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 16)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 16))]),
                            .assign (.name "T") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 18)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 18))]),
                            .assign (.name "h1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "A") (.between .times (.num 5) (.name "C"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "M"))) (.between .times (.num 5) (.name "R"))) (.name "T"))),
                            .assign (.name "m1") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 1), .name "yInt_L"]),
                            .assign (.name "ee") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 2), .name "yInt_L"]),
                            .assign (.name "ff") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 3), .name "yInt_L"]),
                            .assign (.name "j1") .is (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "cc") (.between .times (.num 5) (.name "dd"))) (.between .times (.num 20) (.name "h1"))) (.between .times (.num 20) (.name "m1"))) (.between .times (.num 5) (.name "ee"))) (.name "ff")),
                            .assign (.name "j") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "j1") (.num 512))) (.num 10)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "j1") (.num 512))) (.num 10)]))),
                            .assign (.name "predicted") .is (.name "j")])
                          (.branch (.between .and (.between .eq (.name "xFrac_L") (.num 2)) (.between .eq (.name "yFrac_L") (.num 3)))
                            (.block [
                              .assign (.name "cc") .is (.call "down" [.name "X", .name "whichPlane", .between .minus (.name "xInt_L") (.num 2), .name "yInt_L"]),
                              .assign (.name "dd") .is (.call "down" [.name "X", .name "whichPlane", .between .minus (.name "xInt_L") (.num 1), .name "yInt_L"]),
                              .assign (.name "A") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 0)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 0))]),
                              .assign (.name "C") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 2)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 2))]),
                              .assign (.name "G") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 6)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 6))]),
                              .assign (.name "M") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 12)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 12))]),
                              .assign (.name "R") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 16)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 16))]),
                              .assign (.name "T") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 18)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 18))]),
                              .assign (.name "h1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "A") (.between .times (.num 5) (.name "C"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "M"))) (.between .times (.num 5) (.name "R"))) (.name "T"))),
                              .assign (.name "m1") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 1), .name "yInt_L"]),
                              .assign (.name "ee") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 2), .name "yInt_L"]),
                              .assign (.name "ff") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 3), .name "yInt_L"]),
                              .assign (.name "j1") .is (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "cc") (.between .times (.num 5) (.name "dd"))) (.between .times (.num 20) (.name "h1"))) (.between .times (.num 20) (.name "m1"))) (.between .times (.num 5) (.name "ee"))) (.name "ff")),
                              .assign (.name "j") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "j1") (.num 512))) (.num 10)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "j1") (.num 512))) (.num 10)]))),
                              .assign (.name "s1") .is (.call "across" [.name "X", .name "whichPlane", .name "xInt_L", .between .plus (.name "yInt_L") (.num 1)]),
                              .assign (.name "s") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "s1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "s1") (.num 16))) (.num 5)]))),
                              .assign (.name "q") .is (.between .right (.paren (.between .plus (.between .plus (.name "j") (.name "s")) (.num 1))) (.num 1)),
                              .assign (.name "predicted") .is (.name "q")])
                            (.branch (.between .and (.between .eq (.name "xFrac_L") (.num 3)) (.between .eq (.name "yFrac_L") (.num 0)))
                              (.block [
                                .assign (.name "H") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 7)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 7))]),
                                .assign (.name "E") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 4)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 4))]),
                                .assign (.name "F") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 5)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 5))]),
                                .assign (.name "G") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 6)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 6))]),
                                .assign (.name "I") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 8)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 8))]),
                                .assign (.name "J") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 9)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 9))]),
                                .assign (.name "b1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "E") (.between .times (.num 5) (.name "F"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "H"))) (.between .times (.num 5) (.name "I"))) (.name "J"))),
                                .assign (.name "b") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "b1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "b1") (.num 16))) (.num 5)]))),
                                .assign (.name "c") .is (.between .right (.paren (.between .plus (.between .plus (.name "H") (.name "b")) (.num 1))) (.num 1)),
                                .assign (.name "predicted") .is (.name "c")])
                              (.branch (.between .and (.between .eq (.name "xFrac_L") (.num 3)) (.between .eq (.name "yFrac_L") (.num 1)))
                                (.block [
                                  .assign (.name "E") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 4)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 4))]),
                                  .assign (.name "F") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 5)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 5))]),
                                  .assign (.name "G") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 6)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 6))]),
                                  .assign (.name "H") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 7)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 7))]),
                                  .assign (.name "I") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 8)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 8))]),
                                  .assign (.name "J") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 9)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 9))]),
                                  .assign (.name "b1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "E") (.between .times (.num 5) (.name "F"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "H"))) (.between .times (.num 5) (.name "I"))) (.name "J"))),
                                  .assign (.name "b") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "b1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "b1") (.num 16))) (.num 5)]))),
                                  .assign (.name "m1") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 1), .name "yInt_L"]),
                                  .assign (.name "m") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "m1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "m1") (.num 16))) (.num 5)]))),
                                  .assign (.name "g") .is (.between .right (.paren (.between .plus (.between .plus (.name "b") (.name "m")) (.num 1))) (.num 1)),
                                  .assign (.name "predicted") .is (.name "g")])
                                (.branch (.between .and (.between .eq (.name "xFrac_L") (.num 3)) (.between .eq (.name "yFrac_L") (.num 2)))
                                  (.block [
                                    .assign (.name "cc") .is (.call "down" [.name "X", .name "whichPlane", .between .minus (.name "xInt_L") (.num 2), .name "yInt_L"]),
                                    .assign (.name "dd") .is (.call "down" [.name "X", .name "whichPlane", .between .minus (.name "xInt_L") (.num 1), .name "yInt_L"]),
                                    .assign (.name "A") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 0)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 0))]),
                                    .assign (.name "C") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 2)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 2))]),
                                    .assign (.name "G") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 6)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 6))]),
                                    .assign (.name "M") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 12)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 12))]),
                                    .assign (.name "R") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 16)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 16))]),
                                    .assign (.name "T") .is (.call "SampleAt" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.at (.name "XDZ") (.num 18)), .between .plus (.name "yInt_L") (.at (.name "YDZ") (.num 18))]),
                                    .assign (.name "h1") .is (.paren (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "A") (.between .times (.num 5) (.name "C"))) (.between .times (.num 20) (.name "G"))) (.between .times (.num 20) (.name "M"))) (.between .times (.num 5) (.name "R"))) (.name "T"))),
                                    .assign (.name "m1") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 1), .name "yInt_L"]),
                                    .assign (.name "ee") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 2), .name "yInt_L"]),
                                    .assign (.name "ff") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 3), .name "yInt_L"]),
                                    .assign (.name "j1") .is (.between .plus (.between .minus (.between .plus (.between .plus (.between .minus (.name "cc") (.between .times (.num 5) (.name "dd"))) (.between .times (.num 20) (.name "h1"))) (.between .times (.num 20) (.name "m1"))) (.between .times (.num 5) (.name "ee"))) (.name "ff")),
                                    .assign (.name "j") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "j1") (.num 512))) (.num 10)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "j1") (.num 512))) (.num 10)]))),
                                    .assign (.name "m") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "m1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "m1") (.num 16))) (.num 5)]))),
                                    .assign (.name "k") .is (.between .right (.paren (.between .plus (.between .plus (.name "j") (.name "m")) (.num 1))) (.num 1)),
                                    .assign (.name "predicted") .is (.name "k")])
                                  (.branch (.between .and (.between .eq (.name "xFrac_L") (.num 3)) (.between .eq (.name "yFrac_L") (.num 3)))
                                    (.block [
                                      .assign (.name "m1") .is (.call "down" [.name "X", .name "whichPlane", .between .plus (.name "xInt_L") (.num 1), .name "yInt_L"]),
                                      .assign (.name "m") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "m1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "m1") (.num 16))) (.num 5)]))),
                                      .assign (.name "s1") .is (.call "across" [.name "X", .name "whichPlane", .name "xInt_L", .between .plus (.name "yInt_L") (.num 1)]),
                                      .assign (.name "s") .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "s1") (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.name "s1") (.num 16))) (.num 5)]))),
                                      .assign (.name "r") .is (.between .right (.paren (.between .plus (.between .plus (.name "m") (.name "s")) (.num 1))) (.num 1)),
                                      .assign (.name "predicted") .is (.name "r")]) .skip)))))))))))))))]

/-- H264 8.4.2.2.2, from its words. -/
def process_8_4_2_2_2 : Function where
  name := "process_8_4_2_2_2"
  «section» := "8.4.2.2.2"
  parameters := ["X", "C", "xInt_C", "yInt_C", "xFrac_C", "yFrac_C"]
  body := [
    .branch (.between .or (.paren (.between .eq (.name "MbaffFrameFlag") (.num 0))) (.paren (.between .eq (.name "mb_field_decoding_flag") (.num 0))))
      (.block [
        .assign (.name "refPicHeightEffective_C") .is (.name "PicHeightInSamples_C")])
      (.block [
        .assign (.name "refPicHeightEffective_C") .is (.between .over (.name "PicHeightInSamples_C") (.num 2))]),
    .assign (.name "xA_C") .is (.call "Clip3" [.num 0, .between .minus (.name "PicWidthInSamples_C") (.num 1), .name "xInt_C"]),
    .assign (.name "xB_C") .is (.call "Clip3" [.num 0, .between .minus (.name "PicWidthInSamples_C") (.num 1), .between .plus (.name "xInt_C") (.num 1)]),
    .assign (.name "xC_C") .is (.call "Clip3" [.num 0, .between .minus (.name "PicWidthInSamples_C") (.num 1), .name "xInt_C"]),
    .assign (.name "xD_C") .is (.call "Clip3" [.num 0, .between .minus (.name "PicWidthInSamples_C") (.num 1), .between .plus (.name "xInt_C") (.num 1)]),
    .assign (.name "yA_C") .is (.call "Clip3" [.num 0, .between .minus (.name "refPicHeightEffective_C") (.num 1), .name "yInt_C"]),
    .assign (.name "yB_C") .is (.call "Clip3" [.num 0, .between .minus (.name "refPicHeightEffective_C") (.num 1), .name "yInt_C"]),
    .assign (.name "yC_C") .is (.call "Clip3" [.num 0, .between .minus (.name "refPicHeightEffective_C") (.num 1), .between .plus (.name "yInt_C") (.num 1)]),
    .assign (.name "yD_C") .is (.call "Clip3" [.num 0, .between .minus (.name "refPicHeightEffective_C") (.num 1), .between .plus (.name "yInt_C") (.num 1)]),
    .assign (.name "predicted") .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.between .plus (.between .times (.between .times (.paren (.between .minus (.num 8) (.name "xFrac_C"))) (.paren (.between .minus (.num 8) (.name "yFrac_C")))) (.at (.at (.at (.at (.name "refPicL") (.name "X")) (.name "C")) (.name "xA_C")) (.name "yA_C"))) (.between .times (.between .times (.name "xFrac_C") (.paren (.between .minus (.num 8) (.name "yFrac_C")))) (.at (.at (.at (.at (.name "refPicL") (.name "X")) (.name "C")) (.name "xB_C")) (.name "yB_C")))) (.between .times (.between .times (.paren (.between .minus (.num 8) (.name "xFrac_C"))) (.name "yFrac_C")) (.at (.at (.at (.at (.name "refPicL") (.name "X")) (.name "C")) (.name "xC_C")) (.name "yC_C")))) (.between .times (.between .times (.name "xFrac_C") (.name "yFrac_C")) (.at (.at (.at (.at (.name "refPicL") (.name "X")) (.name "C")) (.name "xD_C")) (.name "yD_C")))) (.num 32))) (.num 6))]

/-- H264 8.4.2.3, from its words. -/
def process_8_4_2_3 : Function where
  name := "process_8_4_2_3"
  «section» := "8.4.2.3"
  parameters := ["C"]
  body := [
    .branch (.between .ne (.between .mod (.name "slice_type") (.num 5)) (.num 1))
      (.block [
        .branch (.between .eq (.name "weighted_pred_flag") (.num 0))
          (.block [
            .invoke "process_8_4_2_3_1" [.name "C"] []])
          (.block [
            .invoke "process_8_4_2_3_2" [.name "C"] []])]) .skip,
    .branch (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1))
      (.block [
        .branch (.between .eq (.name "weighted_bipred_idc") (.num 0))
          (.block [
            .invoke "process_8_4_2_3_1" [.name "C"] []])
          (.branch (.between .eq (.name "weighted_bipred_idc") (.num 1))
            (.block [
              .invoke "process_8_4_2_3_2" [.name "C"] []])
            (.block [
              .branch (.between .and (.between .eq (.at (.name "predFlagL") (.num 0)) (.num 1)) (.between .eq (.at (.name "predFlagL") (.num 1)) (.num 1)))
                (.block [
                  .invoke "process_8_4_2_3_2" [.name "C"] []])
                (.block [
                  .invoke "process_8_4_2_3_1" [.name "C"] []])]))]) .skip]

/-- H264 8.4.2.3.1, from its words. -/
def process_8_4_2_3_1 : Function where
  name := "process_8_4_2_3_1"
  «section» := "8.4.2.3.1"
  parameters := ["C"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.paren (.choice (.between .eq (.name "C") (.num 0)) (.name "partWidth") (.name "partWidthC")))) (.step (.after (.name "x") true))
      (.forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.paren (.choice (.between .eq (.name "C") (.num 0)) (.name "partHeight") (.name "partHeightC")))) (.step (.after (.name "y") true))
        (.block [
          .branch (.between .and (.between .eq (.at (.name "predFlagL") (.num 0)) (.num 1)) (.between .eq (.at (.name "predFlagL") (.num 1)) (.num 0)))
            (.block [
              .assign (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y")) .is (.at (.at (.at (.at (.name "predPartL") (.num 0)) (.name "C")) (.name "x")) (.name "y"))])
            (.branch (.between .and (.between .eq (.at (.name "predFlagL") (.num 0)) (.num 0)) (.between .eq (.at (.name "predFlagL") (.num 1)) (.num 1)))
              (.block [
                .assign (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y")) .is (.at (.at (.at (.at (.name "predPartL") (.num 1)) (.name "C")) (.name "x")) (.name "y"))])
              (.block [
                .assign (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.at (.at (.name "predPartL") (.num 0)) (.name "C")) (.name "x")) (.name "y")) (.at (.at (.at (.at (.name "predPartL") (.num 1)) (.name "C")) (.name "x")) (.name "y"))) (.num 1))) (.num 1))]))]))]

/-- H264 8.4.2.3.2, from its words. -/
def process_8_4_2_3_2 : Function where
  name := "process_8_4_2_3_2"
  «section» := "8.4.2.3.2"
  parameters := ["C"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.paren (.choice (.between .eq (.name "C") (.num 0)) (.name "partWidth") (.name "partWidthC")))) (.step (.after (.name "x") true))
      (.forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.paren (.choice (.between .eq (.name "C") (.num 0)) (.name "partHeight") (.name "partHeightC")))) (.step (.after (.name "y") true))
        (.block [
          .branch (.between .and (.paren (.between .eq (.at (.name "predFlagL") (.num 0)) (.num 1))) (.paren (.between .eq (.at (.name "predFlagL") (.num 1)) (.num 0))))
            (.block [
              .branch (.between .ge (.at (.name "logWD") (.name "C")) (.num 1))
                (.assign (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y")) .is (.call "Clip1" [.between .plus (.paren (.between .right (.paren (.between .plus (.between .times (.at (.at (.at (.at (.name "predPartL") (.num 0)) (.name "C")) (.name "x")) (.name "y")) (.at (.at (.name "w_C") (.num 0)) (.name "C"))) (.paren (.between .left (.num 1) (.paren (.between .minus (.at (.name "logWD") (.name "C")) (.num 1))))))) (.at (.name "logWD") (.name "C")))) (.at (.at (.name "o_C") (.num 0)) (.name "C"))]))
                (.assign (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y")) .is (.call "Clip1" [.between .plus (.between .times (.at (.at (.at (.at (.name "predPartL") (.num 0)) (.name "C")) (.name "x")) (.name "y")) (.at (.at (.name "w_C") (.num 0)) (.name "C"))) (.at (.at (.name "o_C") (.num 0)) (.name "C"))]))])
            (.branch (.between .and (.paren (.between .eq (.at (.name "predFlagL") (.num 0)) (.num 0))) (.paren (.between .eq (.at (.name "predFlagL") (.num 1)) (.num 1))))
              (.block [
                .branch (.between .ge (.at (.name "logWD") (.name "C")) (.num 1))
                  (.assign (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y")) .is (.call "Clip1" [.between .plus (.paren (.between .right (.paren (.between .plus (.between .times (.at (.at (.at (.at (.name "predPartL") (.num 1)) (.name "C")) (.name "x")) (.name "y")) (.at (.at (.name "w_C") (.num 1)) (.name "C"))) (.paren (.between .left (.num 1) (.paren (.between .minus (.at (.name "logWD") (.name "C")) (.num 1))))))) (.at (.name "logWD") (.name "C")))) (.at (.at (.name "o_C") (.num 1)) (.name "C"))]))
                  (.assign (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y")) .is (.call "Clip1" [.between .plus (.between .times (.at (.at (.at (.at (.name "predPartL") (.num 1)) (.name "C")) (.name "x")) (.name "y")) (.at (.at (.name "w_C") (.num 1)) (.name "C"))) (.at (.at (.name "o_C") (.num 1)) (.name "C"))]))])
              (.block [
                .assign (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y")) .is (.call "Clip1" [.between .plus (.paren (.between .right (.paren (.between .plus (.between .plus (.between .times (.at (.at (.at (.at (.name "predPartL") (.num 0)) (.name "C")) (.name "x")) (.name "y")) (.at (.at (.name "w_C") (.num 0)) (.name "C"))) (.between .times (.at (.at (.at (.at (.name "predPartL") (.num 1)) (.name "C")) (.name "x")) (.name "y")) (.at (.at (.name "w_C") (.num 1)) (.name "C")))) (.paren (.between .left (.num 1) (.paren (.at (.name "logWD") (.name "C"))))))) (.paren (.between .plus (.at (.name "logWD") (.name "C")) (.num 1))))) (.paren (.between .right (.paren (.between .plus (.between .plus (.at (.at (.name "o_C") (.num 0)) (.name "C")) (.at (.at (.name "o_C") (.num 1)) (.name "C"))) (.num 1))) (.num 1)))])]))]))]

/-- H264 8.4.3, from its words. -/
def process_8_4_3 : Function where
  name := "process_8_4_3"
  «section» := "8.4.3"
  parameters := []
  body := [
    .branch (.between .and (.between .and (.between .and (.between .eq (.name "weighted_bipred_idc") (.num 2)) (.between .eq (.paren (.between .mod (.name "slice_type") (.num 5))) (.num 1))) (.between .eq (.at (.name "predFlagL") (.num 0)) (.num 1))) (.between .eq (.at (.name "predFlagL") (.num 1)) (.num 1)))
      (.block [
        .assign (.name "implicitModeFlag") .is (.num 1),
        .assign (.name "explicitModeFlag") .is (.num 0)])
      (.branch (.between .and (.between .and (.between .eq (.name "weighted_bipred_idc") (.num 1)) (.between .eq (.paren (.between .mod (.name "slice_type") (.num 5))) (.num 1))) (.paren (.between .or (.between .eq (.between .plus (.at (.name "predFlagL") (.num 0)) (.at (.name "predFlagL") (.num 1))) (.num 1)) (.between .eq (.between .plus (.at (.name "predFlagL") (.num 0)) (.at (.name "predFlagL") (.num 1))) (.num 2)))))
        (.block [
          .assign (.name "implicitModeFlag") .is (.num 0),
          .assign (.name "explicitModeFlag") .is (.num 1)])
        (.branch (.between .and (.between .and (.between .eq (.name "weighted_pred_flag") (.num 1)) (.paren (.between .or (.between .eq (.paren (.between .mod (.name "slice_type") (.num 5))) (.num 0)) (.between .eq (.paren (.between .mod (.name "slice_type") (.num 5))) (.num 3))))) (.between .eq (.at (.name "predFlagL") (.num 0)) (.num 1)))
          (.block [
            .assign (.name "implicitModeFlag") .is (.num 0),
            .assign (.name "explicitModeFlag") .is (.num 1)])
          (.block [
            .assign (.name "implicitModeFlag") .is (.num 0),
            .assign (.name "explicitModeFlag") .is (.num 0)]))),
    .forLoop (.assign (.name "C") .is (.num 0)) (.between .le (.name "C") (.between .times (.num 2) (.paren (.between .ne (.name "ChromaArrayType") (.num 0))))) (.step (.after (.name "C") true))
      (.block [
        .branch (.between .eq (.name "implicitModeFlag") (.num 1))
          (.block [
            .assign (.at (.name "logWD") (.name "C")) .is (.num 5),
            .assign (.at (.at (.name "o_C") (.num 0)) (.name "C")) .is (.num 0),
            .assign (.at (.at (.name "o_C") (.num 1)) (.name "C")) .is (.num 0),
            .branch (.between .and (.between .eq (.name "field_pic_flag") (.num 0)) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 1)))
              (.block [
                .assign (.name "currPicOrField") .is (.between .plus (.num 64) (.between .mod (.name "CurrMbAddr") (.num 2))),
                .branch (.between .eq (.between .mod (.at (.name "refIdxL") (.num 0)) (.num 2)) (.num 0))
                  (.assign (.name "pic0") .is (.call "field_beside" [.at (.at (.name "RefPicList") (.num 0)) (.between .over (.at (.name "refIdxL") (.num 0)) (.num 2)), .num 0])) .skip,
                .branch (.between .ne (.between .mod (.at (.name "refIdxL") (.num 0)) (.num 2)) (.num 0))
                  (.assign (.name "pic0") .is (.call "field_beside" [.at (.at (.name "RefPicList") (.num 0)) (.between .over (.at (.name "refIdxL") (.num 0)) (.num 2)), .num 1])) .skip,
                .branch (.between .eq (.between .mod (.at (.name "refIdxL") (.num 1)) (.num 2)) (.num 0))
                  (.assign (.name "pic1") .is (.call "field_beside" [.at (.at (.name "RefPicList") (.num 1)) (.between .over (.at (.name "refIdxL") (.num 1)) (.num 2)), .num 0])) .skip,
                .branch (.between .ne (.between .mod (.at (.name "refIdxL") (.num 1)) (.num 2)) (.num 0))
                  (.assign (.name "pic1") .is (.call "field_beside" [.at (.at (.name "RefPicList") (.num 1)) (.between .over (.at (.name "refIdxL") (.num 1)) (.num 2)), .num 1])) .skip])
              (.block [
                .assign (.name "currPicOrField") .is (.name "CurrPic"),
                .assign (.name "pic1") .is (.call "picture_of" [.at (.at (.name "RefPicList") (.num 1)) (.at (.name "refIdxL") (.num 1))]),
                .assign (.name "pic0") .is (.call "picture_of" [.at (.at (.name "RefPicList") (.num 0)) (.at (.name "refIdxL") (.num 0))])]),
            .block [
              .block [
                .assign (.name "tb") .is (.call "Clip3" [.before .minus (.num 128), .num 127, .call "DiffPicOrderCnt" [.name "currPicOrField", .name "pic0"]]),
                .assign (.name "td") .is (.call "Clip3" [.before .minus (.num 128), .num 127, .call "DiffPicOrderCnt" [.name "pic1", .name "pic0"]]),
                .branch (.between .ne (.name "td") (.num 0))
                  (.block [
                    .assign (.name "tx") .is (.between .over (.paren (.between .plus (.num 16384) (.call "Abs" [.between .over (.name "td") (.num 2)]))) (.name "td")),
                    .assign (.name "DistScaleFactor") .is (.call "Clip3" [.before .minus (.num 1024), .num 1023, .between .right (.paren (.between .plus (.between .times (.name "tb") (.name "tx")) (.num 32))) (.num 6)])]) .skip,
                .block [
                  .branch (.between .or (.between .or (.between .or (.between .or (.between .eq (.call "DiffPicOrderCnt" [.name "pic1", .name "pic0"]) (.num 0)) (.call "IsMarked" [.name "pic1", .num 2])) (.call "IsMarked" [.name "pic0", .num 2])) (.between .lt (.paren (.between .right (.name "DistScaleFactor") (.num 2))) (.before .minus (.num 64)))) (.between .gt (.paren (.between .right (.name "DistScaleFactor") (.num 2))) (.num 128)))
                    (.block [
                      .assign (.at (.at (.name "w_C") (.num 0)) (.name "C")) .is (.num 32),
                      .assign (.at (.at (.name "w_C") (.num 1)) (.name "C")) .is (.num 32)])
                    (.block [
                      .assign (.at (.at (.name "w_C") (.num 0)) (.name "C")) .is (.between .minus (.num 64) (.paren (.between .right (.name "DistScaleFactor") (.num 2)))),
                      .assign (.at (.at (.name "w_C") (.num 1)) (.name "C")) .is (.between .right (.name "DistScaleFactor") (.num 2))])]]]])
          (.branch (.between .eq (.name "explicitModeFlag") (.num 1))
            (.block [
              .branch (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 1)))
                (.block [
                  .assign (.at (.name "refIdxLWP") (.num 0)) .is (.between .right (.at (.name "refIdxL") (.num 0)) (.num 1)),
                  .assign (.at (.name "refIdxLWP") (.num 1)) .is (.between .right (.at (.name "refIdxL") (.num 1)) (.num 1))])
                (.block [
                  .assign (.at (.name "refIdxLWP") (.num 0)) .is (.at (.name "refIdxL") (.num 0)),
                  .assign (.at (.name "refIdxLWP") (.num 1)) .is (.at (.name "refIdxL") (.num 1))]),
              .branch (.between .eq (.name "C") (.num 0))
                (.block [
                  .assign (.at (.name "logWD") (.name "C")) .is (.name "luma_log2_weight_denom"),
                  .branch (.at (.name "predFlagL") (.num 0))
                    (.assign (.at (.at (.name "w_C") (.num 0)) (.name "C")) .is (.at (.at (.name "luma_weight_l") (.num 0)) (.at (.name "refIdxLWP") (.num 0)))) .skip,
                  .branch (.at (.name "predFlagL") (.num 1))
                    (.assign (.at (.at (.name "w_C") (.num 1)) (.name "C")) .is (.at (.at (.name "luma_weight_l") (.num 1)) (.at (.name "refIdxLWP") (.num 1)))) .skip,
                  .branch (.at (.name "predFlagL") (.num 0))
                    (.assign (.at (.at (.name "o_C") (.num 0)) (.name "C")) .is (.between .times (.at (.at (.name "luma_offset_l") (.num 0)) (.at (.name "refIdxLWP") (.num 0))) (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth_Y") (.num 8))))))) .skip,
                  .branch (.at (.name "predFlagL") (.num 1))
                    (.assign (.at (.at (.name "o_C") (.num 1)) (.name "C")) .is (.between .times (.at (.at (.name "luma_offset_l") (.num 1)) (.at (.name "refIdxLWP") (.num 1))) (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth_Y") (.num 8))))))) .skip])
                (.block [
                  .assign (.name "iCbCr") .is (.between .minus (.name "C") (.num 1)),
                  .assign (.at (.name "logWD") (.name "C")) .is (.name "chroma_log2_weight_denom"),
                  .branch (.at (.name "predFlagL") (.num 0))
                    (.assign (.at (.at (.name "w_C") (.num 0)) (.name "C")) .is (.at (.at (.at (.name "chroma_weight_l") (.num 0)) (.at (.name "refIdxLWP") (.num 0))) (.name "iCbCr"))) .skip,
                  .branch (.at (.name "predFlagL") (.num 1))
                    (.assign (.at (.at (.name "w_C") (.num 1)) (.name "C")) .is (.at (.at (.at (.name "chroma_weight_l") (.num 1)) (.at (.name "refIdxLWP") (.num 1))) (.name "iCbCr"))) .skip,
                  .branch (.at (.name "predFlagL") (.num 0))
                    (.assign (.at (.at (.name "o_C") (.num 0)) (.name "C")) .is (.between .times (.at (.at (.at (.name "chroma_offset_l") (.num 0)) (.at (.name "refIdxLWP") (.num 0))) (.name "iCbCr")) (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth_C") (.num 8))))))) .skip,
                  .branch (.at (.name "predFlagL") (.num 1))
                    (.assign (.at (.at (.name "o_C") (.num 1)) (.name "C")) .is (.between .times (.at (.at (.at (.name "chroma_offset_l") (.num 1)) (.at (.name "refIdxLWP") (.num 1))) (.name "iCbCr")) (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth_C") (.num 8))))))) .skip])]) .skip)])]

/-- H264 8.4.2.2.1, from the rows of its tables. -/
def XDZ : Table where
  name := "XDZ"
  «section» := "8.4.2.2.1"
  sizes := [.num 20]
  values := .numbers [20] 3 (-2) [
    0x69ab1a22c68869a]

/-- H264 8.4.2.2.1, from the rows of its tables. -/
def YDZ : Table where
  name := "YDZ"
  «section» := "8.4.2.2.1"
  sizes := [.num 20]
  values := .numbers [20] 3 (-2) [
    0xb646db6d2492240]

end Codecs.H264
