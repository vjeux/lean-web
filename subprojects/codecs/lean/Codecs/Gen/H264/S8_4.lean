-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 8.4 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 8.4, from its words. -/
def process_8_4 : Function where
  name := "process_8_4"
  «section» := "8.4"
  parameters := []
  body := [
    .step (.call "section 8.4, 3" []),
    .step (.call "section 8.4, 8" []),
    .step (.call "section 8.4, 11" []),
    .step (.call "section 8.4, 12" []),
    .step (.call "section 8.4, 13" []),
    .branch (.between .ne (.name "ChromaArrayType") (.num 0))
      (.block [
        .assign (.name "partWidthC") .is (.between .over (.name "partWidth") (.name "SubWidthC")),
        .assign (.name "partHeightC") .is (.between .over (.name "partHeight") (.name "SubHeightC"))]) .skip,
    .step (.call "section 8.4, 25" []),
    .invoke "process_8_4_1" [] [],
    .step (.call "section 8.4, 30" []),
    .step (.call "section 8.4, 31" []),
    .step (.call "section 8.4, 33" []),
    .step (.call "section 8.4, 34" []),
    .step (.call "section 8.4, 35" []),
    .step (.call "section 8.4, 36" []),
    .assign (.name "MvCnt") .plus (.name "subMvCnt"),
    .step (.call "section 8.4, 39" []),
    .step (.call "section 8.4, 42" []),
    .step (.call "section 8.4, 43" []),
    .step (.call "section 8.4, 44" []),
    .invoke "process_8_4_2" [] [{ name := some "predPart", to := .name "predPart", merged := false }],
    .step (.call "section 8.4, 48" []),
    .step (.call "section 8.4, 49" []),
    .step (.call "section 8.4, 50" []),
    .step (.call "section 8.4, 51" []),
    .step (.call "section 8.4, 52" []),
    .step (.call "section 8.4, 53" []),
    .step (.call "section 8.4, 54" []),
    .step (.call "section 8.4, 55" []),
    .step (.call "section 8.4, 56" []),
    .step (.call "section 8.4, 63" []),
    .step (.call "section 8.4, 64" []),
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
                .assign (.at (.at (.at (.name "pred_C") (.name "C")) (.between .plus (.between .plus (.between .over (.name "xP") (.name "SubWidthC")) (.between .over (.name "xS") (.name "SubWidthC"))) (.name "x"))) (.between .plus (.between .plus (.between .over (.name "yP") (.name "SubHeightC")) (.between .over (.name "yS") (.name "SubHeightC"))) (.name "y"))) .is (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y"))])])]) .skip]

/-- H264 8.4.1, from its words. -/
def process_8_4_1 : Function where
  name := "process_8_4_1"
  «section» := "8.4.1"
  parameters := []
  body := [
    .step (.call "section 8.4.1, 2" []),
    .step (.call "section 8.4.1, 3" []),
    .step (.call "section 8.4.1, 5" []),
    .step (.call "section 8.4.1, 6" []),
    .step (.call "section 8.4.1, 7" []),
    .step (.call "section 8.4.1, 8" []),
    .step (.call "section 8.4.1, 10" []),
    .step (.call "section 8.4.1, 12" []),
    .step (.call "section 8.4.1, 13" []),
    .step (.call "section 8.4.1, 33" [])]

/-- H264 8.4.1.1, from its words. -/
def process_8_4_1_1 : Function where
  name := "process_8_4_1_1"
  «section» := "8.4.1.1"
  parameters := []
  body := [
    .assign (.at (.name "refIdxL") (.num 0)) .is (.num 0),
    .step (.call "section 8.4.1.1, 6" []),
    .step (.call "section 8.4.1.1, 10" []),
    .step (.call "section 8.4.1.1, 15" [])]

/-- H264 8.4.1.2, from its words. -/
def process_8_4_1_2 : Function where
  name := "process_8_4_1_2"
  «section» := "8.4.1.2"
  parameters := []
  body := [
    .step (.call "section 8.4.1.2, 5" []),
    .step (.call "section 8.4.1.2, 6" []),
    .step (.call "section 8.4.1.2, 7" []),
    .step (.call "section 8.4.1.2, 9" []),
    .step (.call "section 8.4.1.2, 10" [])]

/-- H264 8.4.1.2.1, from its words. -/
def process_8_4_1_2_1 : Function where
  name := "process_8_4_1_2_1"
  «section» := "8.4.1.2.1"
  parameters := []
  body := [
    .step (.call "section 8.4.1.2.1, 3" []),
    .assign (.name "topAbsDiffPOC") .is (.call "Abs" [.call "DiffPicOrderCnt" [.name "firstRefPicL1Top", .name "CurrPic"]]),
    .assign (.name "bottomAbsDiffPOC") .is (.call "Abs" [.call "DiffPicOrderCnt" [.name "firstRefPicL1Bottom", .name "CurrPic"]]),
    .step (.call "section 8.4.1.2.1, 6" []),
    .step (.call "section 8.4.1.2.1, table 7" []),
    .step (.call "section 8.4.1.2.1, 9" []),
    .step (.call "section 8.4.1.2.1, table 11" []),
    .branch (.between .eq (.name "direct_8x8_inference_flag") (.num 0))
      (.block [
        .assign (.name "luma4x4BlkIdx") .is (.paren (.between .plus (.between .times (.num 4) (.name "mbPartIdx")) (.name "subMbPartIdx")))])
      (.block [
        .assign (.name "luma4x4BlkIdx") .is (.paren (.between .times (.num 5) (.name "mbPartIdx")))]),
    .invoke "process_6_4_3" [.name "luma4x4BlkIdx"] [{ name := some "x", to := .name "x", merged := false }, { name := some "y", to := .name "y", merged := false }],
    .step (.call "section 8.4.1.2.1, 17" []),
    .step (.call "section 8.4.1.2.1, 22" []),
    .step (.call "section 8.4.1.2.1, 23" []),
    .step (.call "section 8.4.1.2.1, 25" []),
    .assign (.name "mbAddrCol1") .is (.between .plus (.between .plus (.between .times (.between .times (.num 2) (.name "PicWidthInMbs")) (.paren (.between .over (.name "CurrMbAddr") (.name "PicWidthInMbs")))) (.paren (.between .mod (.name "CurrMbAddr") (.name "PicWidthInMbs")))) (.between .times (.name "PicWidthInMbs") (.paren (.between .over (.name "yCol") (.num 8))))),
    .assign (.name "mbAddrCol2") .is (.between .plus (.between .times (.num 2) (.name "CurrMbAddr")) (.paren (.between .over (.name "yCol") (.num 8)))),
    .assign (.name "mbAddrCol3") .is (.between .plus (.between .times (.num 2) (.name "CurrMbAddr")) (.name "bottom_field_flag")),
    .assign (.name "mbAddrCol4") .is (.between .plus (.between .times (.name "PicWidthInMbs") (.paren (.between .over (.name "CurrMbAddr") (.paren (.between .times (.num 2) (.name "PicWidthInMbs")))))) (.paren (.between .mod (.name "CurrMbAddr") (.name "PicWidthInMbs")))),
    .assign (.name "mbAddrCol5") .is (.between .over (.name "CurrMbAddr") (.num 2)),
    .assign (.name "mbAddrCol6") .is (.between .plus (.between .times (.num 2) (.paren (.between .over (.name "CurrMbAddr") (.num 2)))) (.paren (.choice (.paren (.between .lt (.name "topAbsDiffPOC") (.name "bottomAbsDiffPOC"))) (.num 0) (.num 1)))),
    .assign (.name "mbAddrCol7") .is (.between .plus (.between .times (.num 2) (.paren (.between .over (.name "CurrMbAddr") (.num 2)))) (.paren (.between .over (.name "yCol") (.num 8)))),
    .step (.call "section 8.4.1.2.1, table 33" []),
    .step (.call "section 8.4.1.2.1, 34" []),
    .step (.call "section 8.4.1.2.1, 35" []),
    .step (.call "section 8.4.1.2.1, 38" []),
    .step (.call "section 8.4.1.2.1, 39" [])]

/-- H264 8.4.1.2.2, from its words. -/
def process_8_4_1_2_2 : Function where
  name := "process_8_4_1_2_2"
  «section» := "8.4.1.2.2"
  parameters := []
  body := [
    .step (.call "section 8.4.1.2.2, 7" []),
    .assign (.name "currSubMbType") .is (.at (.name "sub_mb_type") (.name "mbPartIdx")),
    .step (.call "section 8.4.1.2.2, 10" []),
    .step (.call "section 8.4.1.2.2, 12" []),
    .assign (.at (.name "refIdxL") (.num 0)) .is (.call "MinPositive" [.at (.at (.name "refIdxLN") (.num 0)) (.num 0), .call "MinPositive" [.at (.at (.name "refIdxLN") (.num 0)) (.num 1), .at (.at (.name "refIdxLN") (.num 0)) (.num 2)]]),
    .assign (.at (.name "refIdxL") (.num 1)) .is (.call "MinPositive" [.at (.at (.name "refIdxLN") (.num 1)) (.num 0), .call "MinPositive" [.at (.at (.name "refIdxLN") (.num 1)) (.num 1), .at (.at (.name "refIdxLN") (.num 1)) (.num 2)]]),
    .assign (.name "directZeroPredictionFlag") .is (.num 0),
    .step (.call "section 8.4.1.2.2, piece 19" []),
    .step (.call "section 8.4.1.2.2, 21" []),
    .assign (.at (.name "refIdxL") (.num 0)) .is (.num 0),
    .assign (.at (.name "refIdxL") (.num 1)) .is (.num 0),
    .assign (.name "directZeroPredictionFlag") .is (.num 1),
    .step (.call "section 8.4.1.2.2, 24" []),
    .step (.call "section 8.4.1.2.2, 26" []),
    .step (.call "section 8.4.1.2.2, 34" []),
    .forLoop (.assign (.name "X") .is (.num 0)) (.between .le (.name "X") (.num 1)) (.step (.after (.name "X") true))
      (.block [
        .branch (.between .or (.between .or (.between .eq (.name "directZeroPredictionFlag") (.num 1)) (.between .lt (.at (.name "refIdxL") (.name "X")) (.num 0))) (.paren (.between .and (.between .eq (.at (.name "refIdxL") (.name "X")) (.num 0)) (.between .eq (.name "colZeroFlag") (.num 1)))))
          (.block []) .skip,
        .step (.call "section 8.4.1.2.2, 40" [])]),
    .step (.call "section 8.4.1.2.2, 42" []),
    .step (.call "section 8.4.1.2.2, table 43" []),
    .branch (.between .ne (.name "subMbPartIdx") (.num 0))
      (.block [
        .assign (.name "subMvCnt") .is (.num 0)])
      (.block [
        .assign (.name "subMvCnt") .is (.between .plus (.at (.name "predFlagL") (.num 0)) (.name "predFLagL1"))])]

/-- H264 8.4.1.2.3, from its words. -/
def process_8_4_1_2_3 : Function where
  name := "process_8_4_1_2_3"
  «section» := "8.4.1.2.3"
  parameters := []
  body := [
    .step (.call "section 8.4.1.2.3, 7" []),
    .assign (.at (.name "refIdxL") (.num 0)) .is (.paren (.choice (.paren (.between .lt (.name "refIdxCol") (.num 0))) (.num 0) (.call "MapColToList0" [.name "refIdxCol"]))),
    .assign (.at (.name "refIdxL") (.num 1)) .is (.num 0),
    .step (.call "section 8.4.1.2.3, 12" []),
    .branch (.between .eq (.name "vertMvScale") (.name "Frm_To_Fld"))
      (.block [
        .assign (.at (.name "mvCol") (.num 1)) .is (.between .over (.at (.name "mvCol") (.num 1)) (.num 2))])
      (.branch (.between .eq (.name "vertMvScale") (.name "Fld_To_Frm"))
        (.block [
          .assign (.at (.name "mvCol") (.num 1)) .is (.between .times (.at (.name "mvCol") (.num 1)) (.num 2))]) .skip),
    .step (.call "section 8.4.1.2.3, 37" []),
    .branch (.between .and (.between .eq (.name "field_pic_flag") (.num 0)) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 1)))
      (.block [
        .step (.call "section 8.4.1.2.3, 40" []),
        .step (.call "section 8.4.1.2.3, 41" []),
        .step (.call "section 8.4.1.2.3, 44" []),
        .step (.call "section 8.4.1.2.3, 45" [])]) .skip,
    .step (.call "section 8.4.1.2.3, 46" []),
    .step (.call "section 8.4.1.2.3, 51" []),
    .step (.call "section 8.4.1.2.3, 54" []),
    .assign (.name "td") .is (.call "Clip3" [.before .minus (.num 128), .num 127, .call "DiffPicOrderCnt" [.name "pic1", .name "pic0"]]),
    .assign (.name "tx") .is (.between .over (.paren (.between .plus (.num 16384) (.call "Abs" [.between .over (.name "td") (.num 2)]))) (.name "td")),
    .assign (.name "tb") .is (.call "Clip3" [.before .minus (.num 128), .num 127, .call "DiffPicOrderCnt" [.name "currPicOrField", .name "pic0"]]),
    .assign (.name "DistScaleFactor") .is (.call "Clip3" [.before .minus (.num 1024), .num 1023, .between .right (.paren (.between .plus (.between .times (.name "tb") (.name "tx")) (.num 32))) (.num 6)]),
    .assign (.at (.name "mvL") (.num 0)) .is (.between .right (.paren (.between .plus (.between .times (.name "DistScaleFactor") (.name "mvCol")) (.num 128))) (.num 8)),
    .assign (.at (.name "mvL") (.num 1)) .is (.between .minus (.at (.name "mvL") (.num 0)) (.name "mvCol")),
    .step (.call "section 8.4.1.2.3, 63" [])]

/-- H264 8.4.1.3, from its words. -/
def process_8_4_1_3 : Function where
  name := "process_8_4_1_3"
  «section» := "8.4.1.3"
  parameters := []
  body := [
    .step (.call "section 8.4.1.3, 2" []),
    .step (.call "section 8.4.1.3, 3" []),
    .step (.call "section 8.4.1.3, 4" []),
    .step (.call "section 8.4.1.3, 5" []),
    .step (.call "section 8.4.1.3, 7" []),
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
              .assign (.at (.name "mvpL") (.name "X")) .is (.at (.at (.name "mvLN") (.name "X")) (.num 2))]) .skip))),
    .step (.call "section 8.4.1.3, 17" [])]

/-- H264 8.4.1.3.1, from its words. -/
def process_8_4_1_3_1 : Function where
  name := "process_8_4_1_3_1"
  «section» := "8.4.1.3.1"
  parameters := []
  body := [
    .step (.call "section 8.4.1.3.1, 2" []),
    .step (.call "section 8.4.1.3.1, 3" []),
    .step (.call "section 8.4.1.3.1, 4" []),
    .step (.call "section 8.4.1.3.1, 5" []),
    .step (.call "section 8.4.1.3.1, 8" []),
    .assign (.at (.at (.name "mvLN") (.name "X")) (.num 1)) .is (.at (.at (.name "mvLN") (.name "X")) (.num 0)),
    .assign (.at (.at (.name "mvLN") (.name "X")) (.num 2)) .is (.at (.at (.name "mvLN") (.name "X")) (.num 0)),
    .assign (.at (.at (.name "refIdxLN") (.name "X")) (.num 1)) .is (.at (.at (.name "refIdxLN") (.name "X")) (.num 0)),
    .assign (.at (.at (.name "refIdxLN") (.name "X")) (.num 2)) .is (.at (.at (.name "refIdxLN") (.name "X")) (.num 0)),
    .step (.call "section 8.4.1.3.1, 16" []),
    .step (.call "section 8.4.1.3.1, 19" [])]

/-- H264 8.4.1.3.2, from its words. -/
def process_8_4_1_3_2 : Function where
  name := "process_8_4_1_3_2"
  «section» := "8.4.1.3.2"
  parameters := []
  body := [
    .step (.call "section 8.4.1.3.2, 2" []),
    .step (.call "section 8.4.1.3.2, 3" []),
    .step (.call "section 8.4.1.3.2, 4" []),
    .step (.call "section 8.4.1.3.2, 5" []),
    .step (.call "section 8.4.1.3.2, 7" []),
    .step (.call "section 8.4.1.3.2, 8" []),
    .step (.call "section 8.4.1.3.2, 9" []),
    .step (.call "section 8.4.1.3.2, 10" []),
    .step (.call "section 8.4.1.3.2, 12" []),
    .step (.call "section 8.4.1.3.2, 14" []),
    .step (.call "section 8.4.1.3.2, 16" []),
    .step (.call "section 8.4.1.3.2, 22" []),
    .step (.call "section 8.4.1.3.2, 23" [])]

/-- H264 8.4.1.4, from its words. -/
def process_8_4_1_4 : Function where
  name := "process_8_4_1_4"
  «section» := "8.4.1.4"
  parameters := []
  body := [
    .step (.call "section 8.4.1.4, 5" []),
    .branch (.between .or (.paren (.between .ne (.name "ChromaArrayType") (.num 1))) (.paren (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 0))))
      (.block [
        .assign (.at (.at (.name "mvCL") (.name "X")) (.num 0)) .is (.at (.at (.name "mvL") (.name "X")) (.num 0)),
        .assign (.at (.at (.name "mvCL") (.name "X")) (.num 1)) .is (.at (.at (.name "mvL") (.name "X")) (.num 1))]) .skip,
    .step (.call "section 8.4.1.4, 11" []),
    .step (.call "section 8.4.1.4, table 13" [])]

/-- H264 8.4.2, from its words. -/
def process_8_4_2 : Function where
  name := "process_8_4_2"
  «section» := "8.4.2"
  parameters := []
  body := [
    .step (.call "section 8.4.2, 2" []),
    .step (.call "section 8.4.2, 3" []),
    .step (.call "section 8.4.2, 4" []),
    .step (.call "section 8.4.2, 5" []),
    .step (.call "section 8.4.2, 6" []),
    .step (.call "section 8.4.2, 7" []),
    .step (.call "section 8.4.2, 8" []),
    .step (.call "section 8.4.2, 10" []),
    .step (.call "section 8.4.2, 11" []),
    .branch (.between .eq (.at (.name "predFlagL") (.name "X")) (.num 1))
      (.block [
        .step (.call "section 8.4.2, 13" []),
        .step (.call "section 8.4.2, 14" [])]) .skip,
    .step (.call "section 8.4.2, 15" [])]

/-- H264 8.4.2.1, from its words. -/
def process_8_4_2_1 : Function where
  name := "process_8_4_2_1"
  «section» := "8.4.2.1"
  parameters := []
  body := [
    .step (.call "section 8.4.2.1, 7" []),
    .step (.call "section 8.4.2.1, 9" []),
    .step (.call "section 8.4.2.1, 22" []),
    .step (.call "section 8.4.2.1, 23" [])]

/-- H264 8.4.2.2, from its words. -/
def process_8_4_2_2 : Function where
  name := "process_8_4_2_2"
  «section» := "8.4.2.2"
  parameters := []
  body := [
    .step (.call "section 8.4.2.2, 2" []),
    .step (.call "section 8.4.2.2, 3" []),
    .step (.call "section 8.4.2.2, 4" []),
    .step (.call "section 8.4.2.2, 5" []),
    .step (.call "section 8.4.2.2, 6" []),
    .step (.call "section 8.4.2.2, 8" []),
    .step (.call "section 8.4.2.2, 9" []),
    .step (.call "section 8.4.2.2, 10" []),
    .step (.call "section 8.4.2.2, 11" []),
    .step (.call "section 8.4.2.2, 13" []),
    .step (.call "section 8.4.2.2, 20" []),
    .step (.call "section 8.4.2.2, 21" []),
    .step (.call "section 8.4.2.2, 23" [])]

/-- H264 8.4.2.2.1, from its words. -/
def process_8_4_2_2_1 : Function where
  name := "process_8_4_2_2_1"
  «section» := "8.4.2.2.1"
  parameters := []
  body := [
    .step (.call "section 8.4.2.2.1, 2" []),
    .step (.call "section 8.4.2.2.1, 3" []),
    .step (.call "section 8.4.2.2.1, 4" []),
    .branch (.between .or (.paren (.between .eq (.name "MbaffFrameFlag") (.num 0))) (.paren (.between .eq (.name "mb_field_decoding_flag") (.num 0))))
      (.block [
        .assign (.name "refPicHeightEffective_L") .is (.name "PicHeightInSamples_L")])
      (.block [
        .assign (.name "refPicHeightEffective_L") .is (.between .over (.name "PicHeightInSamples_L") (.num 2))]),
    .assign (.name "xZ_L") .is (.call "Clip3" [.num 0, .between .minus (.name "PicWidthInSamples_L") (.num 1), .between .plus (.name "xInt_L") (.name "xDZ_L")]),
    .assign (.name "yZ_L") .is (.call "Clip3" [.num 0, .between .minus (.name "refPicHeightEffective_L") (.num 1), .between .plus (.name "yInt_L") (.name "yDZ_L")]),
    .step (.call "section 8.4.2.2.1, table 15" []),
    .step (.call "section 8.4.2.2.1, 16" []),
    .step (.call "section 8.4.2.2.1, 20" []),
    .step (.call "section 8.4.2.2.1, 26" []),
    .step (.call "section 8.4.2.2.1, 27" []),
    .assign (.name "s") .is (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "s1") (.num 16))) (.num 5)]),
    .assign (.name "m") .is (.call "Clip1_Y" [.between .right (.paren (.between .plus (.name "m1") (.num 16))) (.num 5)]),
    .assign (.name "a") .is (.between .right (.paren (.between .plus (.between .plus (.name "G") (.name "b")) (.num 1))) (.num 1)),
    .assign (.name "c") .is (.between .right (.paren (.between .plus (.between .plus (.name "H") (.name "b")) (.num 1))) (.num 1)),
    .assign (.name "d") .is (.between .right (.paren (.between .plus (.between .plus (.name "G") (.name "h")) (.num 1))) (.num 1)),
    .assign (.name "n") .is (.between .right (.paren (.between .plus (.between .plus (.name "M") (.name "h")) (.num 1))) (.num 1)),
    .assign (.name "f") .is (.between .right (.paren (.between .plus (.between .plus (.name "b") (.name "j")) (.num 1))) (.num 1)),
    .assign (.name "i") .is (.between .right (.paren (.between .plus (.between .plus (.name "h") (.name "j")) (.num 1))) (.num 1)),
    .assign (.name "k") .is (.between .right (.paren (.between .plus (.between .plus (.name "j") (.name "m")) (.num 1))) (.num 1)),
    .assign (.name "q") .is (.between .right (.paren (.between .plus (.between .plus (.name "j") (.name "s")) (.num 1))) (.num 1)),
    .assign (.name "e") .is (.between .right (.paren (.between .plus (.between .plus (.name "b") (.name "h")) (.num 1))) (.num 1)),
    .assign (.name "g") .is (.between .right (.paren (.between .plus (.between .plus (.name "b") (.name "m")) (.num 1))) (.num 1)),
    .assign (.name "p") .is (.between .right (.paren (.between .plus (.between .plus (.name "h") (.name "s")) (.num 1))) (.num 1)),
    .assign (.name "r") .is (.between .right (.paren (.between .plus (.between .plus (.name "m") (.name "s")) (.num 1))) (.num 1)),
    .step (.call "section 8.4.2.2.1, 36" []),
    .step (.call "section 8.4.2.2.1, table 39" [])]

/-- H264 8.4.2.2.2, from its words. -/
def process_8_4_2_2_2 : Function where
  name := "process_8_4_2_2_2"
  «section» := "8.4.2.2.2"
  parameters := []
  body := [
    .step (.call "section 8.4.2.2.2, 3" []),
    .step (.call "section 8.4.2.2.2, 4" []),
    .step (.call "section 8.4.2.2.2, 5" []),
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
    .assign (.at (.at (.at (.at (.name "predPartL") (.name "X")) (.name "C")) (.name "x_C")) (.name "y_C")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.between .plus (.between .times (.between .times (.paren (.between .minus (.num 8) (.name "xFrac_C"))) (.paren (.between .minus (.num 8) (.name "yFrac_C")))) (.name "A")) (.between .times (.between .times (.name "xFrac_C") (.paren (.between .minus (.num 8) (.name "yFrac_C")))) (.name "B"))) (.between .times (.between .times (.paren (.between .minus (.num 8) (.name "xFrac_C"))) (.name "yFrac_C")) (.name "C"))) (.between .times (.between .times (.name "xFrac_C") (.name "yFrac_C")) (.name "D"))) (.num 32))) (.num 6))]

/-- H264 8.4.2.3, from its words. -/
def process_8_4_2_3 : Function where
  name := "process_8_4_2_3"
  «section» := "8.4.2.3"
  parameters := []
  body := [
    .step (.call "section 8.4.2.3, 2" []),
    .step (.call "section 8.4.2.3, 3" []),
    .step (.call "section 8.4.2.3, 4" []),
    .step (.call "section 8.4.2.3, 5" []),
    .step (.call "section 8.4.2.3, 6" []),
    .step (.call "section 8.4.2.3, 7" []),
    .step (.call "section 8.4.2.3, 9" []),
    .step (.call "section 8.4.2.3, 10" []),
    .step (.call "section 8.4.2.3, 11" []),
    .step (.call "section 8.4.2.3, 14" [])]

/-- H264 8.4.2.3.1, from its words. -/
def process_8_4_2_3_1 : Function where
  name := "process_8_4_2_3_1"
  «section» := "8.4.2.3.1"
  parameters := []
  body := [
    .step (.call "section 8.4.2.3.1, 4" []),
    .step (.call "section 8.4.2.3.1, 5" []),
    .step (.call "section 8.4.2.3.1, 6" []),
    .branch (.between .and (.between .eq (.at (.name "predFlagL") (.num 0)) (.num 1)) (.between .eq (.at (.name "predFlagL") (.num 1)) (.num 0)))
      (.block [
        .assign (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y")) .is (.at (.at (.at (.at (.name "predPartL") (.num 0)) (.name "C")) (.name "x")) (.name "y"))])
      (.branch (.between .and (.between .eq (.at (.name "predFlagL") (.num 0)) (.num 0)) (.between .eq (.at (.name "predFlagL") (.num 1)) (.num 1)))
        (.block [
          .assign (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y")) .is (.at (.at (.at (.at (.name "predPartL") (.num 1)) (.name "C")) (.name "x")) (.name "y"))])
        (.block [
          .assign (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.at (.at (.name "predPartL") (.num 0)) (.name "C")) (.name "x")) (.name "y")) (.at (.at (.at (.at (.name "predPartL") (.num 1)) (.name "C")) (.name "x")) (.name "y"))) (.num 1))) (.num 1))]))]

/-- H264 8.4.2.3.2, from its words. -/
def process_8_4_2_3_2 : Function where
  name := "process_8_4_2_3_2"
  «section» := "8.4.2.3.2"
  parameters := []
  body := [
    .step (.call "section 8.4.2.3.2, 4" []),
    .step (.call "section 8.4.2.3.2, 5" []),
    .step (.call "section 8.4.2.3.2, 6" []),
    .step (.call "section 8.4.2.3.2, 8" []),
    .branch (.between .ge (.at (.name "logWD") (.name "C")) (.num 1))
      (.assign (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y")) .is (.call "Clip1" [.between .plus (.paren (.between .right (.paren (.between .plus (.between .times (.at (.at (.at (.at (.name "predPartL") (.num 0)) (.name "C")) (.name "x")) (.name "y")) (.at (.at (.name "w_C") (.num 0)) (.name "C"))) (.paren (.between .left (.num 1) (.paren (.between .minus (.name "logWDC") (.num 1))))))) (.at (.name "logWD") (.name "C")))) (.at (.at (.name "o_C") (.num 0)) (.name "C"))]))
      (.assign (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y")) .is (.call "Clip1" [.between .plus (.between .times (.at (.at (.at (.at (.name "predPartL") (.num 0)) (.name "C")) (.name "x")) (.name "y")) (.at (.at (.name "w_C") (.num 0)) (.name "C"))) (.at (.at (.name "o_C") (.num 0)) (.name "C"))])),
    .step (.call "section 8.4.2.3.2, 10" []),
    .branch (.between .ge (.at (.name "logWD") (.name "C")) (.num 1))
      (.assign (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y")) .is (.call "Clip1" [.between .plus (.paren (.between .right (.paren (.between .plus (.between .times (.at (.at (.at (.at (.name "predPartL") (.num 1)) (.name "C")) (.name "x")) (.name "y")) (.at (.at (.name "w_C") (.num 1)) (.name "C"))) (.paren (.between .left (.num 1) (.paren (.between .minus (.name "logWDC") (.num 1))))))) (.at (.name "logWD") (.name "C")))) (.at (.at (.name "o_C") (.num 1)) (.name "C"))]))
      (.assign (.at (.at (.at (.name "predPart") (.name "C")) (.name "x")) (.name "y")) .is (.call "Clip1" [.between .plus (.between .times (.at (.at (.at (.at (.name "predPartL") (.num 1)) (.name "C")) (.name "x")) (.name "y")) (.at (.at (.name "w_C") (.num 1)) (.name "C"))) (.at (.at (.name "o_C") (.num 1)) (.name "C"))])),
    .step (.call "section 8.4.2.3.2, 12" [])]

/-- H264 8.4.3, from its words. -/
def process_8_4_3 : Function where
  name := "process_8_4_3"
  «section» := "8.4.3"
  parameters := []
  body := [
    .step (.call "section 8.4.3, 2" []),
    .step (.call "section 8.4.3, 3" []),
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
    .step (.call "section 8.4.3, 10" []),
    .step (.call "section 8.4.3, 59" [])]

end Codecs.H264
