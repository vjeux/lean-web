-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 8.3 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 8.3.3.3, from its words. -/
def sum_above : Function where
  name := "sum_above"
  «section» := "8.3.3.3"
  parameters := ["p", "first", "count"]
  body := [
    .assign (.name "sum") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.name "first")) (.between .lt (.name "i") (.between .plus (.name "first") (.name "count"))) (.step (.after (.name "i") true))
      (.assign (.name "sum") .plus (.at (.at (.name "p") (.name "i")) (.before .minus (.num 1)))),
    .give (some (.name "sum"))]

/-- H264 8.3.3.3, from its words. -/
def sum_left : Function where
  name := "sum_left"
  «section» := "8.3.3.3"
  parameters := ["p", "first", "count"]
  body := [
    .assign (.name "sum") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.name "first")) (.between .lt (.name "i") (.between .plus (.name "first") (.name "count"))) (.step (.after (.name "i") true))
      (.assign (.name "sum") .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.name "i"))),
    .give (some (.name "sum"))]

/-- H264 8.3.3.3, from its words. -/
def fill_block : Function where
  name := "fill_block"
  «section» := "8.3.3.3"
  parameters := ["own", "xFrom", "yFrom", "size", "value"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "size")) (.step (.after (.name "x") true))
      (.forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "size")) (.step (.after (.name "y") true))
        (.assign (.at (.at (.name "own") (.between .plus (.name "xFrom") (.name "x"))) (.between .plus (.name "yFrom") (.name "y"))) .is (.name "value")))]

/-- H264 8.3, from its words. -/
def process_8_3 : Function where
  name := "process_8_3"
  «section» := "8.3"
  parameters := []
  body := [
    .assign (.name "MvCnt") .is (.num 0),
    .branch (.between .eq (.name "mb_type") (.name "I_PCM"))
      (.block [
        .invoke "process_8_3_5" [] []])
      (.block [
        .branch (.between .eq (.call "MbModeOf" [.name "CurrMbAddr"]) (.name "Intra_4x4"))
          (.block [
            .invoke "process_8_3_1" [] []])
          (.branch (.between .eq (.call "MbModeOf" [.name "CurrMbAddr"]) (.name "Intra_8x8"))
            (.block [
              .invoke "process_8_3_2" [] []])
            (.block [
              .invoke "process_8_3_3" [.at (.name "Sprime") (.num 0)] []])),
        .branch (.between .ne (.name "ChromaArrayType") (.num 0))
          (.block [
            .invoke "process_8_3_4" [.name "Sprime"] []]) .skip])]

/-- H264 8.3.1, from its words. -/
def process_8_3_1 : Function where
  name := "process_8_3_1"
  «section» := "8.3.1"
  parameters := []
  body := [
    .forLoop (.assign (.name "luma4x4BlkIdx") .is (.num 0)) (.between .lt (.name "luma4x4BlkIdx") (.num 16)) (.step (.after (.name "luma4x4BlkIdx") true))
      (.block [
        .step (.call "process_8_3_1_1" [.name "luma4x4BlkIdx"]),
        .assign (.at (.name "ModesOf4x4") (.name "CurrMbAddr")) .is (.name "Intra4x4PredMode")]),
    .forLoop (.assign (.name "luma4x4BlkIdx") .is (.num 0)) (.between .le (.name "luma4x4BlkIdx") (.num 15)) (.step (.after (.name "luma4x4BlkIdx") true))
      (.block [
        .invoke "process_8_3_1_2" [.name "luma4x4BlkIdx", .at (.name "Sprime") (.name "Component")] [],
        .invoke "process_6_4_3" [.name "luma4x4BlkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }],
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
          (.block [
            .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
              (.block [
                .assign (.at (.at (.at (.name "pred_C") (.name "Component")) (.between .plus (.name "xO") (.name "x"))) (.between .plus (.name "yO") (.name "y"))) .is (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y"))])]),
        .invoke "process_8_5" [.name "luma4x4BlkIdx"] []])]

/-- H264 8.3.1.1, from its words. -/
def process_8_3_1_1 : Function where
  name := "process_8_3_1_1"
  «section» := "8.3.1.1"
  parameters := ["luma4x4BlkIdx"]
  body := [
    .invoke "process_6_4_11_4" [.name "luma4x4BlkIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "luma4x4BlkIdxN", to := .name "luma4x4BlkIdxN", merged := false }],
    .branch (.between .or (.between .or (.between .or (.before .not (.there (.at (.name "mbAddrN") (.num 0)))) (.before .not (.there (.at (.name "mbAddrN") (.num 1))))) (.paren (.between .and (.between .eq (.call "MbIsInter" [.at (.name "mbAddrN") (.num 0)]) (.num 1)) (.between .eq (.name "constrained_intra_pred_flag") (.num 1))))) (.paren (.between .and (.between .eq (.call "MbIsInter" [.at (.name "mbAddrN") (.num 1)]) (.num 1)) (.between .eq (.name "constrained_intra_pred_flag") (.num 1)))))
      (.block [
        .assign (.name "dcPredModePredictedFlag") .is (.num 1)])
      (.block [
        .assign (.name "dcPredModePredictedFlag") .is (.num 0)]),
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .branch (.between .or (.paren (.between .eq (.name "dcPredModePredictedFlag") (.num 1))) (.paren (.between .eq (.call "MbModeIsNxN" [.at (.name "mbAddrN") (.name "N")]) (.num 0))))
          (.block [
            .assign (.at (.name "intraMxMPredModeN") (.name "N")) .is (.num 2)])
          (.block [
            .branch (.between .eq (.call "MbModeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "Intra_4x4"))
              (.block [
                .assign (.at (.name "intraMxMPredModeN") (.name "N")) .is (.at (.at (.name "ModesOf4x4") (.at (.name "mbAddrN") (.name "N"))) (.at (.name "luma4x4BlkIdxN") (.name "N")))])
              (.block [
                .assign (.at (.name "intraMxMPredModeN") (.name "N")) .is (.at (.at (.name "ModesOf8x8") (.at (.name "mbAddrN") (.name "N"))) (.between .right (.at (.name "luma4x4BlkIdxN") (.name "N")) (.num 2)))])])]),
    .assign (.name "predIntra4x4PredMode") .is (.call "Min" [.at (.name "intraMxMPredModeN") (.num 0), .at (.name "intraMxMPredModeN") (.num 1)]),
    .branch (.at (.name "prev_intra4x4_pred_mode_flag") (.name "luma4x4BlkIdx"))
      (.assign (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) .is (.name "predIntra4x4PredMode"))
      (.branch (.between .lt (.at (.name "rem_intra4x4_pred_mode") (.name "luma4x4BlkIdx")) (.name "predIntra4x4PredMode"))
        (.assign (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) .is (.at (.name "rem_intra4x4_pred_mode") (.name "luma4x4BlkIdx")))
        (.assign (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) .is (.between .plus (.at (.name "rem_intra4x4_pred_mode") (.name "luma4x4BlkIdx")) (.num 1))))]

/-- H264 8.3.1.2, from its words. -/
def process_8_3_1_2 : Function where
  name := "process_8_3_1_2"
  «section» := "8.3.1.2"
  parameters := ["luma4x4BlkIdx", "cS_L"]
  body := [
    .assign (.name "N") .is (.num 0),
    .invoke "process_6_4_3" [.name "luma4x4BlkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }],
    .assign (.name "x") .is (.before .minus (.num 1)),
    .forLoop (.assign (.name "y") .is (.before .minus (.num 1))) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
      (.block [
        .assign (.name "xN") .is (.between .plus (.name "xO") (.name "x")),
        .assign (.name "yN") .is (.between .plus (.name "yO") (.name "y")),
        .invoke "process_6_4_12" [.num 0, .name "xN", .name "yN"] [{ name := some "mbAddrAt", to := .at (.name "mbAddrN") (.name "N"), merged := false }, { name := some "xW", to := .name "xW", merged := false }, { name := some "yW", to := .name "yW", merged := false }],
        .branch (.between .or (.between .or (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.paren (.between .and (.between .eq (.call "MbIsInter" [.at (.name "mbAddrN") (.name "N")]) (.num 1)) (.between .eq (.name "constrained_intra_pred_flag") (.num 1))))) (.paren (.between .and (.between .and (.between .eq (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "SiMacroblock")) (.between .eq (.name "constrained_intra_pred_flag") (.num 1))) (.between .ne (.call "MbTypeOf" [.name "CurrMbAddr"]) (.name "SiMacroblock"))))) (.paren (.between .and (.between .gt (.name "x") (.num 3)) (.paren (.between .or (.between .eq (.name "luma4x4BlkIdx") (.num 3)) (.between .eq (.name "luma4x4BlkIdx") (.num 11)))))))
          (.block [
            .forget (.at (.at (.name "p") (.name "x")) (.name "y"))])
          (.block [
            .invoke "process_6_4_1" [.at (.name "mbAddrN") (.name "N")] [{ name := some "x", to := .name "xM", merged := false }, { name := some "y", to := .name "yM", merged := false }],
            .branch (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))
              (.block [
                .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.name "cS_L") (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.between .times (.num 2) (.name "yW"))))])
              (.block [
                .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.name "cS_L") (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.name "yW")))])])]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
      (.block [
        .assign (.name "y") .is (.before .minus (.num 1)),
        .assign (.name "xN") .is (.between .plus (.name "xO") (.name "x")),
        .assign (.name "yN") .is (.between .plus (.name "yO") (.name "y")),
        .invoke "process_6_4_12" [.num 0, .name "xN", .name "yN"] [{ name := some "mbAddrAt", to := .at (.name "mbAddrN") (.name "N"), merged := false }, { name := some "xW", to := .name "xW", merged := false }, { name := some "yW", to := .name "yW", merged := false }],
        .branch (.between .or (.between .or (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.paren (.between .and (.between .eq (.call "MbIsInter" [.at (.name "mbAddrN") (.name "N")]) (.num 1)) (.between .eq (.name "constrained_intra_pred_flag") (.num 1))))) (.paren (.between .and (.between .and (.between .eq (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "SiMacroblock")) (.between .eq (.name "constrained_intra_pred_flag") (.num 1))) (.between .ne (.call "MbTypeOf" [.name "CurrMbAddr"]) (.name "SiMacroblock"))))) (.paren (.between .and (.between .gt (.name "x") (.num 3)) (.paren (.between .or (.between .eq (.name "luma4x4BlkIdx") (.num 3)) (.between .eq (.name "luma4x4BlkIdx") (.num 11)))))))
          (.block [
            .forget (.at (.at (.name "p") (.name "x")) (.name "y"))])
          (.block [
            .invoke "process_6_4_1" [.at (.name "mbAddrN") (.name "N")] [{ name := some "x", to := .name "xM", merged := false }, { name := some "y", to := .name "yM", merged := false }],
            .branch (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))
              (.block [
                .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.name "cS_L") (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.between .times (.num 2) (.name "yW"))))])
              (.block [
                .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.name "cS_L") (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.name "yW")))])])]),
    .branch (.between .and (.paren (.between .and (.between .and (.between .and (.before .not (.there (.at (.at (.name "p") (.num 4)) (.before .minus (.num 1))))) (.before .not (.there (.at (.at (.name "p") (.num 5)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 6)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 7)) (.before .minus (.num 1))))))) (.there (.at (.at (.name "p") (.num 3)) (.before .minus (.num 1)))))
      (.block [
        .forLoop (.assign (.name "x") .is (.num 4)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
          (.block [
            .assign (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))) .is (.at (.at (.name "p") (.num 3)) (.before .minus (.num 1)))])]) .skip,
    .branch (.between .eq (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) (.num 0))
      (.invoke "process_8_3_1_2_1" [.name "p"] [])
      (.branch (.between .eq (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) (.num 1))
        (.invoke "process_8_3_1_2_2" [.name "p"] [])
        (.branch (.between .eq (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) (.num 2))
          (.invoke "process_8_3_1_2_3" [.name "p"] [])
          (.branch (.between .eq (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) (.num 3))
            (.invoke "process_8_3_1_2_4" [.name "p"] [])
            (.branch (.between .eq (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) (.num 4))
              (.invoke "process_8_3_1_2_5" [.name "p"] [])
              (.branch (.between .eq (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) (.num 5))
                (.invoke "process_8_3_1_2_6" [.name "p"] [])
                (.branch (.between .eq (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) (.num 6))
                  (.invoke "process_8_3_1_2_7" [.name "p"] [])
                  (.branch (.between .eq (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) (.num 7))
                    (.invoke "process_8_3_1_2_8" [.name "p"] [])
                    (.branch (.between .eq (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) (.num 8))
                      (.invoke "process_8_3_1_2_9" [.name "p"] []) .skip))))))))]

/-- H264 8.3.1.2.1, from its words. -/
def process_8_3_1_2_1 : Function where
  name := "process_8_3_1_2_1"
  «section» := "8.3.1.2.1"
  parameters := ["p"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
      (.forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
        (.block [
          .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1)))]))]

/-- H264 8.3.1.2.2, from its words. -/
def process_8_3_1_2_2 : Function where
  name := "process_8_3_1_2_2"
  «section» := "8.3.1.2.2"
  parameters := ["p"]
  body := [
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y")))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
      (.forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
        (.block [
          .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y"))]))]

/-- H264 8.3.1.2.3, from its words. -/
def process_8_3_1_2_3 : Function where
  name := "process_8_3_1_2_3"
  «section» := "8.3.1.2.3"
  parameters := ["p"]
  body := [
    .branch (.paren (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1)))) (.there (.at (.at (.name "p") (.num 1)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 2)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 3)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 1)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 2)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 3)))))
      (.block [
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
          (.block [
            .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
              (.block [
                .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.between .plus (.between .plus (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1))) (.at (.at (.name "p") (.num 1)) (.before .minus (.num 1)))) (.at (.at (.name "p") (.num 2)) (.before .minus (.num 1)))) (.at (.at (.name "p") (.num 3)) (.before .minus (.num 1)))) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0))) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 1))) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 2))) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 3))) (.num 4))) (.num 3))])])])
      (.branch (.between .and (.paren (.between .or (.between .or (.between .or (.before .not (.there (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1))))) (.before .not (.there (.at (.at (.name "p") (.num 1)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 2)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 3)) (.before .minus (.num 1))))))) (.paren (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 1)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 2)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 3))))))
        (.block [
          .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
            (.block [
              .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
                (.block [
                  .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0)) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 1))) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 2))) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 3))) (.num 2))) (.num 2))])])])
        (.branch (.between .and (.paren (.between .or (.between .or (.between .or (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0)))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 1))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 2))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 3)))))) (.paren (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1)))) (.there (.at (.at (.name "p") (.num 1)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 2)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 3)) (.before .minus (.num 1)))))))
          (.block [
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
              (.block [
                .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
                  (.block [
                    .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1))) (.at (.at (.name "p") (.num 1)) (.before .minus (.num 1)))) (.at (.at (.name "p") (.num 2)) (.before .minus (.num 1)))) (.at (.at (.name "p") (.num 3)) (.before .minus (.num 1)))) (.num 2))) (.num 2))])])])
          (.block [
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
              (.block [
                .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
                  (.block [
                    .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.paren (.between .left (.num 1) (.paren (.between .minus (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.name "BitDepth_Y") (.name "BitDepth_C"))) (.num 1)))))])])])))]

/-- H264 8.3.1.2.4, from its words. -/
def process_8_3_1_2_4 : Function where
  name := "process_8_3_1_2_4"
  «section» := "8.3.1.2.4"
  parameters := ["p"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
      (.block [
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
          (.block [
            .branch (.between .and (.between .eq (.name "x") (.num 3)) (.between .eq (.name "y") (.num 3)))
              (.block [
                .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.name "p") (.num 6)) (.before .minus (.num 1))) (.between .times (.num 3) (.at (.at (.name "p") (.num 7)) (.before .minus (.num 1))))) (.num 2))) (.num 2))])
              (.block [
                .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.between .plus (.name "x") (.name "y"))) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "p") (.between .plus (.between .plus (.name "x") (.name "y")) (.num 1))) (.before .minus (.num 1))))) (.at (.at (.name "p") (.between .plus (.between .plus (.name "x") (.name "y")) (.num 2))) (.before .minus (.num 1)))) (.num 2))) (.num 2))])])])]

/-- H264 8.3.1.2.5, from its words. -/
def process_8_3_1_2_5 : Function where
  name := "process_8_3_1_2_5"
  «section» := "8.3.1.2.5"
  parameters := ["p"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "y") .is (.before .minus (.num 1))) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y")))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
      (.block [
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
          (.block [
            .branch (.between .gt (.name "x") (.name "y"))
              (.block [
                .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.between .minus (.between .minus (.name "x") (.name "y")) (.num 2))) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "p") (.between .minus (.between .minus (.name "x") (.name "y")) (.num 1))) (.before .minus (.num 1))))) (.at (.at (.name "p") (.between .minus (.name "x") (.name "y"))) (.before .minus (.num 1)))) (.num 2))) (.num 2))])
              (.branch (.between .lt (.name "x") (.name "y"))
                (.block [
                  .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.between .minus (.between .minus (.name "y") (.name "x")) (.num 2))) (.between .times (.num 2) (.at (.at (.name "p") (.before .minus (.num 1))) (.between .minus (.between .minus (.name "y") (.name "x")) (.num 1))))) (.at (.at (.name "p") (.before .minus (.num 1))) (.between .minus (.name "y") (.name "x")))) (.num 2))) (.num 2))])
                (.block [
                  .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "p") (.before .minus (.num 1))) (.before .minus (.num 1))))) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0))) (.num 2))) (.num 2))]))])])]

/-- H264 8.3.1.2.6, from its words. -/
def process_8_3_1_2_6 : Function where
  name := "process_8_3_1_2_6"
  «section» := "8.3.1.2.6"
  parameters := ["p"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "y") .is (.before .minus (.num 1))) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y")))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
      (.block [
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
          (.block [
            .assign (.name "zVR") .is (.between .minus (.between .times (.num 2) (.name "x")) (.name "y")),
            .branch (.paren (.between .or (.between .or (.between .or (.between .eq (.name "zVR") (.num 0)) (.between .eq (.name "zVR") (.num 2))) (.between .eq (.name "zVR") (.num 4))) (.between .eq (.name "zVR") (.num 6))))
              (.block [
                .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.name "p") (.between .minus (.between .minus (.name "x") (.paren (.between .right (.name "y") (.num 1)))) (.num 1))) (.before .minus (.num 1))) (.at (.at (.name "p") (.between .minus (.name "x") (.paren (.between .right (.name "y") (.num 1))))) (.before .minus (.num 1)))) (.num 1))) (.num 1))])
              (.branch (.paren (.between .or (.between .or (.between .eq (.name "zVR") (.num 1)) (.between .eq (.name "zVR") (.num 3))) (.between .eq (.name "zVR") (.num 5))))
                (.block [
                  .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.between .minus (.between .minus (.name "x") (.paren (.between .right (.name "y") (.num 1)))) (.num 2))) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "p") (.between .minus (.between .minus (.name "x") (.paren (.between .right (.name "y") (.num 1)))) (.num 1))) (.before .minus (.num 1))))) (.at (.at (.name "p") (.between .minus (.name "x") (.paren (.between .right (.name "y") (.num 1))))) (.before .minus (.num 1)))) (.num 2))) (.num 2))])
                (.branch (.between .eq (.name "zVR") (.before .minus (.num 1)))
                  (.block [
                    .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0)) (.between .times (.num 2) (.at (.at (.name "p") (.before .minus (.num 1))) (.before .minus (.num 1))))) (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1)))) (.num 2))) (.num 2))])
                  (.block [
                    .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.between .minus (.name "y") (.num 1))) (.between .times (.num 2) (.at (.at (.name "p") (.before .minus (.num 1))) (.between .minus (.name "y") (.num 2))))) (.at (.at (.name "p") (.before .minus (.num 1))) (.between .minus (.name "y") (.num 3)))) (.num 2))) (.num 2))])))])])]

/-- H264 8.3.1.2.7, from its words. -/
def process_8_3_1_2_7 : Function where
  name := "process_8_3_1_2_7"
  «section» := "8.3.1.2.7"
  parameters := ["p"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "y") .is (.before .minus (.num 1))) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y")))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
      (.block [
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
          (.block [
            .assign (.name "zHD") .is (.between .minus (.between .times (.num 2) (.name "y")) (.name "x")),
            .branch (.paren (.between .or (.between .or (.between .or (.between .eq (.name "zHD") (.num 0)) (.between .eq (.name "zHD") (.num 2))) (.between .eq (.name "zHD") (.num 4))) (.between .eq (.name "zHD") (.num 6))))
              (.block [
                .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.between .minus (.between .minus (.name "y") (.paren (.between .right (.name "x") (.num 1)))) (.num 1))) (.at (.at (.name "p") (.before .minus (.num 1))) (.between .minus (.name "y") (.paren (.between .right (.name "x") (.num 1)))))) (.num 1))) (.num 1))])
              (.branch (.paren (.between .or (.between .or (.between .eq (.name "zHD") (.num 1)) (.between .eq (.name "zHD") (.num 3))) (.between .eq (.name "zHD") (.num 5))))
                (.block [
                  .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.between .minus (.between .minus (.name "y") (.paren (.between .right (.name "x") (.num 1)))) (.num 2))) (.between .times (.num 2) (.at (.at (.name "p") (.before .minus (.num 1))) (.between .minus (.between .minus (.name "y") (.paren (.between .right (.name "x") (.num 1)))) (.num 1))))) (.at (.at (.name "p") (.before .minus (.num 1))) (.between .minus (.name "y") (.paren (.between .right (.name "x") (.num 1)))))) (.num 2))) (.num 2))])
                (.branch (.between .eq (.name "zHD") (.before .minus (.num 1)))
                  (.block [
                    .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0)) (.between .times (.num 2) (.at (.at (.name "p") (.before .minus (.num 1))) (.before .minus (.num 1))))) (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1)))) (.num 2))) (.num 2))])
                  (.block [
                    .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.between .minus (.name "x") (.num 1))) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "p") (.between .minus (.name "x") (.num 2))) (.before .minus (.num 1))))) (.at (.at (.name "p") (.between .minus (.name "x") (.num 3))) (.before .minus (.num 1)))) (.num 2))) (.num 2))])))])])]

/-- H264 8.3.1.2.8, from its words. -/
def process_8_3_1_2_8 : Function where
  name := "process_8_3_1_2_8"
  «section» := "8.3.1.2.8"
  parameters := ["p"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
      (.block [
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
          (.block [
            .branch (.paren (.between .or (.between .eq (.name "y") (.num 0)) (.between .eq (.name "y") (.num 2))))
              (.block [
                .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.name "p") (.between .plus (.name "x") (.paren (.between .right (.name "y") (.num 1))))) (.before .minus (.num 1))) (.at (.at (.name "p") (.between .plus (.between .plus (.name "x") (.paren (.between .right (.name "y") (.num 1)))) (.num 1))) (.before .minus (.num 1)))) (.num 1))) (.num 1))])
              (.block [
                .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.between .plus (.name "x") (.paren (.between .right (.name "y") (.num 1))))) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "p") (.between .plus (.between .plus (.name "x") (.paren (.between .right (.name "y") (.num 1)))) (.num 1))) (.before .minus (.num 1))))) (.at (.at (.name "p") (.between .plus (.between .plus (.name "x") (.paren (.between .right (.name "y") (.num 1)))) (.num 2))) (.before .minus (.num 1)))) (.num 2))) (.num 2))])])])]

/-- H264 8.3.1.2.9, from its words. -/
def process_8_3_1_2_9 : Function where
  name := "process_8_3_1_2_9"
  «section» := "8.3.1.2.9"
  parameters := ["p"]
  body := [
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y")))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
      (.block [
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
          (.block [
            .assign (.name "zHU") .is (.between .plus (.name "x") (.between .times (.num 2) (.name "y"))),
            .branch (.paren (.between .or (.between .or (.between .eq (.name "zHU") (.num 0)) (.between .eq (.name "zHU") (.num 2))) (.between .eq (.name "zHU") (.num 4))))
              (.block [
                .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.name "y") (.paren (.between .right (.name "x") (.num 1))))) (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.between .plus (.name "y") (.paren (.between .right (.name "x") (.num 1)))) (.num 1)))) (.num 1))) (.num 1))])
              (.branch (.paren (.between .or (.between .eq (.name "zHU") (.num 1)) (.between .eq (.name "zHU") (.num 3))))
                (.block [
                  .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.name "y") (.paren (.between .right (.name "x") (.num 1))))) (.between .times (.num 2) (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.between .plus (.name "y") (.paren (.between .right (.name "x") (.num 1)))) (.num 1))))) (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.between .plus (.name "y") (.paren (.between .right (.name "x") (.num 1)))) (.num 2)))) (.num 2))) (.num 2))])
                (.branch (.between .eq (.name "zHU") (.num 5))
                  (.block [
                    .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.num 2)) (.between .times (.num 3) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 3)))) (.num 2))) (.num 2))])
                  (.block [
                    .assign (.at (.at (.name "pred4x4_L") (.name "x")) (.name "y")) .is (.at (.at (.name "p") (.before .minus (.num 1))) (.num 3))])))])])]

/-- H264 8.3.2, from its words. -/
def process_8_3_2 : Function where
  name := "process_8_3_2"
  «section» := "8.3.2"
  parameters := []
  body := [
    .forLoop (.assign (.name "luma8x8BlkIdx") .is (.num 0)) (.between .lt (.name "luma8x8BlkIdx") (.num 4)) (.step (.after (.name "luma8x8BlkIdx") true))
      (.block [
        .step (.call "process_8_3_2_1" [.name "luma8x8BlkIdx"]),
        .assign (.at (.name "ModesOf8x8") (.name "CurrMbAddr")) .is (.name "Intra8x8PredMode")]),
    .forLoop (.assign (.name "luma8x8BlkIdx") .is (.num 0)) (.between .le (.name "luma8x8BlkIdx") (.num 3)) (.step (.after (.name "luma8x8BlkIdx") true))
      (.block [
        .invoke "process_8_3_2_2" [.name "luma8x8BlkIdx", .at (.name "Sprime") (.name "Component")] [],
        .invoke "process_6_4_5" [.name "luma8x8BlkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }],
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
          (.block [
            .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
              (.block [
                .assign (.at (.at (.at (.name "pred_C") (.name "Component")) (.between .plus (.name "xO") (.name "x"))) (.between .plus (.name "yO") (.name "y"))) .is (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y"))])]),
        .invoke "process_8_5" [.name "luma8x8BlkIdx"] []])]

/-- H264 8.3.2.1, from its words. -/
def process_8_3_2_1 : Function where
  name := "process_8_3_2_1"
  «section» := "8.3.2.1"
  parameters := ["luma8x8BlkIdx"]
  body := [
    .invoke "process_6_4_11_2" [.name "luma8x8BlkIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "luma8x8BlkIdxN", to := .name "luma8x8BlkIdxN", merged := false }],
    .branch (.between .or (.between .or (.between .or (.before .not (.there (.at (.name "mbAddrN") (.num 0)))) (.before .not (.there (.at (.name "mbAddrN") (.num 1))))) (.paren (.between .and (.between .eq (.call "MbIsInter" [.at (.name "mbAddrN") (.num 0)]) (.num 1)) (.between .eq (.name "constrained_intra_pred_flag") (.num 1))))) (.paren (.between .and (.between .eq (.call "MbIsInter" [.at (.name "mbAddrN") (.num 1)]) (.num 1)) (.between .eq (.name "constrained_intra_pred_flag") (.num 1)))))
      (.block [
        .assign (.name "dcPredModePredictedFlag") .is (.num 1)])
      (.block [
        .assign (.name "dcPredModePredictedFlag") .is (.num 0)]),
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .branch (.between .or (.paren (.between .eq (.name "dcPredModePredictedFlag") (.num 1))) (.paren (.between .eq (.call "MbModeIsNxN" [.at (.name "mbAddrN") (.name "N")]) (.num 0))))
          (.block [
            .assign (.at (.name "intraMxMPredModeN") (.name "N")) .is (.num 2)])
          (.block [
            .branch (.between .eq (.call "MbModeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "Intra_8x8"))
              (.block [
                .assign (.at (.name "intraMxMPredModeN") (.name "N")) .is (.at (.at (.name "ModesOf8x8") (.at (.name "mbAddrN") (.name "N"))) (.at (.name "luma8x8BlkIdxN") (.name "N")))])
              (.block [
                .branch (.between .eq (.name "N") (.name "A"))
                  (.block [
                    .branch (.between .and (.between .and (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 0))) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 1))) (.between .eq (.name "luma8x8BlkIdx") (.num 2)))
                      (.block [
                        .assign (.name "n") .is (.num 3)])
                      (.block [
                        .assign (.name "n") .is (.num 1)])])
                  (.block [
                    .assign (.name "n") .is (.num 2)]),
                .assign (.at (.name "intraMxMPredModeN") (.name "N")) .is (.at (.at (.name "ModesOf4x4") (.at (.name "mbAddrN") (.name "N"))) (.between .plus (.between .times (.at (.name "luma8x8BlkIdxN") (.name "N")) (.num 4)) (.name "n")))])])]),
    .assign (.name "predIntra8x8PredMode") .is (.call "Min" [.at (.name "intraMxMPredModeN") (.num 0), .at (.name "intraMxMPredModeN") (.num 1)]),
    .branch (.at (.name "prev_intra8x8_pred_mode_flag") (.name "luma8x8BlkIdx"))
      (.assign (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) .is (.name "predIntra8x8PredMode"))
      (.branch (.between .lt (.at (.name "rem_intra8x8_pred_mode") (.name "luma8x8BlkIdx")) (.name "predIntra8x8PredMode"))
        (.assign (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) .is (.at (.name "rem_intra8x8_pred_mode") (.name "luma8x8BlkIdx")))
        (.assign (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) .is (.between .plus (.at (.name "rem_intra8x8_pred_mode") (.name "luma8x8BlkIdx")) (.num 1))))]

/-- H264 8.3.2.2, from its words. -/
def process_8_3_2_2 : Function where
  name := "process_8_3_2_2"
  «section» := "8.3.2.2"
  parameters := ["luma8x8BlkIdx", "cS_L"]
  body := [
    .assign (.name "N") .is (.num 0),
    .invoke "process_6_4_5" [.name "luma8x8BlkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }],
    .assign (.name "x") .is (.before .minus (.num 1)),
    .forLoop (.assign (.name "y") .is (.before .minus (.num 1))) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
      (.block [
        .assign (.name "xN") .is (.between .plus (.name "xO") (.name "x")),
        .assign (.name "yN") .is (.between .plus (.name "yO") (.name "y")),
        .invoke "process_6_4_12" [.num 0, .name "xN", .name "yN"] [{ name := some "mbAddrAt", to := .at (.name "mbAddrN") (.name "N"), merged := false }, { name := some "xW", to := .name "xW", merged := false }, { name := some "yW", to := .name "yW", merged := false }],
        .branch (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.paren (.between .and (.between .eq (.call "MbIsInter" [.at (.name "mbAddrN") (.name "N")]) (.num 1)) (.between .eq (.name "constrained_intra_pred_flag") (.num 1)))))
          (.block [
            .forget (.at (.at (.name "p") (.name "x")) (.name "y"))])
          (.block [
            .invoke "process_6_4_1" [.at (.name "mbAddrN") (.name "N")] [{ name := some "x", to := .name "xM", merged := false }, { name := some "y", to := .name "yM", merged := false }],
            .branch (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))
              (.block [
                .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.name "cS_L") (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.between .times (.num 2) (.name "yW"))))])
              (.block [
                .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.name "cS_L") (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.name "yW")))])])]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 15)) (.step (.after (.name "x") true))
      (.block [
        .assign (.name "y") .is (.before .minus (.num 1)),
        .assign (.name "xN") .is (.between .plus (.name "xO") (.name "x")),
        .assign (.name "yN") .is (.between .plus (.name "yO") (.name "y")),
        .invoke "process_6_4_12" [.num 0, .name "xN", .name "yN"] [{ name := some "mbAddrAt", to := .at (.name "mbAddrN") (.name "N"), merged := false }, { name := some "xW", to := .name "xW", merged := false }, { name := some "yW", to := .name "yW", merged := false }],
        .branch (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.paren (.between .and (.between .eq (.call "MbIsInter" [.at (.name "mbAddrN") (.name "N")]) (.num 1)) (.between .eq (.name "constrained_intra_pred_flag") (.num 1)))))
          (.block [
            .forget (.at (.at (.name "p") (.name "x")) (.name "y"))])
          (.block [
            .invoke "process_6_4_1" [.at (.name "mbAddrN") (.name "N")] [{ name := some "x", to := .name "xM", merged := false }, { name := some "y", to := .name "yM", merged := false }],
            .branch (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))
              (.block [
                .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.name "cS_L") (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.between .times (.num 2) (.name "yW"))))])
              (.block [
                .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.name "cS_L") (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.name "yW")))])])]),
    .branch (.between .and (.paren (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.before .not (.there (.at (.at (.name "p") (.num 8)) (.before .minus (.num 1))))) (.before .not (.there (.at (.at (.name "p") (.num 9)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 10)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 11)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 12)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 13)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 14)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 15)) (.before .minus (.num 1))))))) (.there (.at (.at (.name "p") (.num 7)) (.before .minus (.num 1)))))
      (.block [
        .forLoop (.assign (.name "x") .is (.num 8)) (.between .le (.name "x") (.num 15)) (.step (.after (.name "x") true))
          (.block [
            .assign (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))) .is (.at (.at (.name "p") (.num 7)) (.before .minus (.num 1)))])]) .skip,
    .invoke "process_8_3_2_2_1" [.name "p"] [{ name := some "pprime", to := .name "pprime", merged := false }],
    .branch (.between .eq (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) (.num 0))
      (.invoke "process_8_3_2_2_2" [.name "p", .name "pprime"] [])
      (.branch (.between .eq (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) (.num 1))
        (.invoke "process_8_3_2_2_3" [.name "p", .name "pprime"] [])
        (.branch (.between .eq (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) (.num 2))
          (.invoke "process_8_3_2_2_4" [.name "p", .name "pprime"] [])
          (.branch (.between .eq (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) (.num 3))
            (.invoke "process_8_3_2_2_5" [.name "p", .name "pprime"] [])
            (.branch (.between .eq (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) (.num 4))
              (.invoke "process_8_3_2_2_6" [.name "p", .name "pprime"] [])
              (.branch (.between .eq (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) (.num 5))
                (.invoke "process_8_3_2_2_7" [.name "p", .name "pprime"] [])
                (.branch (.between .eq (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) (.num 6))
                  (.invoke "process_8_3_2_2_8" [.name "p", .name "pprime"] [])
                  (.branch (.between .eq (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) (.num 7))
                    (.invoke "process_8_3_2_2_9" [.name "p", .name "pprime"] [])
                    (.branch (.between .eq (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) (.num 8))
                      (.invoke "process_8_3_2_2_10" [.name "p", .name "pprime"] []) .skip))))))))]

/-- H264 8.3.2.2.1, from its words. -/
def process_8_3_2_2_1 : Function where
  name := "process_8_3_2_2_1"
  «section» := "8.3.2.2.1"
  parameters := ["p"]
  body := [
    .branch (.paren (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1)))) (.there (.at (.at (.name "p") (.num 1)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 2)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 3)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 4)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 5)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 6)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 7)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 8)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 9)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 10)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 11)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 12)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 13)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 14)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 15)) (.before .minus (.num 1))))))
      (.block [
        .branch (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.before .minus (.num 1))))
          (.block [
            .assign (.at (.at (.name "pprime") (.num 0)) (.before .minus (.num 1))) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1))))) (.at (.at (.name "p") (.num 1)) (.before .minus (.num 1)))) (.num 2))) (.num 2))])
          (.block [
            .assign (.at (.at (.name "pprime") (.num 0)) (.before .minus (.num 1))) .is (.between .right (.paren (.between .plus (.between .plus (.between .times (.num 3) (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1)))) (.at (.at (.name "p") (.num 1)) (.before .minus (.num 1)))) (.num 2))) (.num 2))]),
        .forLoop (.assign (.name "x") .is (.num 1)) (.between .le (.name "x") (.num 14)) (.step (.after (.name "x") true))
          (.block [
            .assign (.at (.at (.name "pprime") (.name "x")) (.before .minus (.num 1))) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.between .minus (.name "x") (.num 1))) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))) (.at (.at (.name "p") (.between .plus (.name "x") (.num 1))) (.before .minus (.num 1)))) (.num 2))) (.num 2))]),
        .assign (.at (.at (.name "pprime") (.num 15)) (.before .minus (.num 1))) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.name "p") (.num 14)) (.before .minus (.num 1))) (.between .times (.num 3) (.at (.at (.name "p") (.num 15)) (.before .minus (.num 1))))) (.num 2))) (.num 2))]) .skip,
    .branch (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.before .minus (.num 1))))
      (.block [
        .branch (.between .or (.paren (.before .not (.there (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1)))))) (.paren (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0))))))
          (.block [
            .branch (.there (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1))))
              (.block [
                .assign (.at (.at (.name "pprime") (.before .minus (.num 1))) (.before .minus (.num 1))) .is (.between .right (.paren (.between .plus (.between .plus (.between .times (.num 3) (.at (.at (.name "p") (.before .minus (.num 1))) (.before .minus (.num 1)))) (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1)))) (.num 2))) (.num 2))])
              (.branch (.between .and (.before .not (.there (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0))))
                (.block [
                  .assign (.at (.at (.name "pprime") (.before .minus (.num 1))) (.before .minus (.num 1))) .is (.between .right (.paren (.between .plus (.between .plus (.between .times (.num 3) (.at (.at (.name "p") (.before .minus (.num 1))) (.before .minus (.num 1)))) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0))) (.num 2))) (.num 2))])
                (.block [
                  .assign (.at (.at (.name "pprime") (.before .minus (.num 1))) (.before .minus (.num 1))) .is (.at (.at (.name "p") (.before .minus (.num 1))) (.before .minus (.num 1)))]))])
          (.block [
            .assign (.at (.at (.name "pprime") (.before .minus (.num 1))) (.before .minus (.num 1))) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "p") (.before .minus (.num 1))) (.before .minus (.num 1))))) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0))) (.num 2))) (.num 2))])]) .skip,
    .branch (.paren (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 1)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 2)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 3)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 4)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 5)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 6)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 7)))))
      (.block [
        .branch (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.before .minus (.num 1))))
          (.block [
            .assign (.at (.at (.name "pprime") (.before .minus (.num 1))) (.num 0)) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0)))) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 1))) (.num 2))) (.num 2))])
          (.block [
            .assign (.at (.at (.name "pprime") (.before .minus (.num 1))) (.num 0)) .is (.between .right (.paren (.between .plus (.between .plus (.between .times (.num 3) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0))) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 1))) (.num 2))) (.num 2))]),
        .forLoop (.assign (.name "y") .is (.num 1)) (.between .le (.name "y") (.num 6)) (.step (.after (.name "y") true))
          (.block [
            .assign (.at (.at (.name "pprime") (.before .minus (.num 1))) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.between .minus (.name "y") (.num 1))) (.between .times (.num 2) (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y")))) (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.name "y") (.num 1)))) (.num 2))) (.num 2))]),
        .assign (.at (.at (.name "pprime") (.before .minus (.num 1))) (.num 7)) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.num 6)) (.between .times (.num 3) (.at (.at (.name "p") (.before .minus (.num 1))) (.num 7)))) (.num 2))) (.num 2))]) .skip]

/-- H264 8.3.2.2.2, from its words. -/
def process_8_3_2_2_2 : Function where
  name := "process_8_3_2_2_2"
  «section» := "8.3.2.2.2"
  parameters := ["p", "pprime"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
      (.forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
        (.block [
          .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.at (.at (.name "pprime") (.name "x")) (.before .minus (.num 1)))]))]

/-- H264 8.3.2.2.3, from its words. -/
def process_8_3_2_2_3 : Function where
  name := "process_8_3_2_2_3"
  «section» := "8.3.2.2.3"
  parameters := ["p", "pprime"]
  body := [
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y")))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
      (.forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
        (.block [
          .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.at (.at (.name "pprime") (.before .minus (.num 1))) (.name "y"))]))]

/-- H264 8.3.2.2.4, from its words. -/
def process_8_3_2_2_4 : Function where
  name := "process_8_3_2_2_4"
  «section» := "8.3.2.2.4"
  parameters := ["p", "pprime"]
  body := [
    .branch (.paren (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1)))) (.there (.at (.at (.name "p") (.num 1)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 2)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 3)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 4)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 5)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 6)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 7)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 1)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 2)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 3)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 4)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 5)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 6)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 7)))))
      (.block [
        .step (.call "fill_block" [.name "pred8x8_L", .num 0, .num 0, .num 8, .between .right (.paren (.between .plus (.between .plus (.call "sum_above" [.name "pprime", .num 0, .num 8]) (.call "sum_left" [.name "pprime", .num 0, .num 8])) (.num 8))) (.num 4)])])
      (.branch (.between .and (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.before .not (.there (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1))))) (.before .not (.there (.at (.at (.name "p") (.num 1)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 2)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 3)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 4)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 5)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 6)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 7)) (.before .minus (.num 1))))))) (.paren (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 1)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 2)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 3)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 4)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 5)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 6)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 7))))))
        (.block [
          .step (.call "fill_block" [.name "pred8x8_L", .num 0, .num 0, .num 8, .between .right (.paren (.between .plus (.call "sum_left" [.name "pprime", .num 0, .num 8]) (.num 4))) (.num 3)])])
        (.branch (.between .and (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0)))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 1))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 2))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 3))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 4))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 5))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 6))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 7)))))) (.paren (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1)))) (.there (.at (.at (.name "p") (.num 1)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 2)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 3)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 4)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 5)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 6)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 7)) (.before .minus (.num 1)))))))
          (.block [
            .step (.call "fill_block" [.name "pred8x8_L", .num 0, .num 0, .num 8, .between .right (.paren (.between .plus (.call "sum_above" [.name "pprime", .num 0, .num 8]) (.num 4))) (.num 3)])])
          (.block [
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
              (.block [
                .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
                  (.block [
                    .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.paren (.between .left (.num 1) (.paren (.between .minus (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.name "BitDepth_Y") (.name "BitDepth_C"))) (.num 1)))))])])])))]

/-- H264 8.3.2.2.5, from its words. -/
def process_8_3_2_2_5 : Function where
  name := "process_8_3_2_2_5"
  «section» := "8.3.2.2.5"
  parameters := ["p", "pprime"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 15)) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
      (.block [
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
          (.block [
            .branch (.between .and (.between .eq (.name "x") (.num 7)) (.between .eq (.name "y") (.num 7)))
              (.block [
                .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.name "pprime") (.num 14)) (.before .minus (.num 1))) (.between .times (.num 3) (.at (.at (.name "pprime") (.num 15)) (.before .minus (.num 1))))) (.num 2))) (.num 2))])
              (.block [
                .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "pprime") (.between .plus (.name "x") (.name "y"))) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "pprime") (.between .plus (.between .plus (.name "x") (.name "y")) (.num 1))) (.before .minus (.num 1))))) (.at (.at (.name "pprime") (.between .plus (.between .plus (.name "x") (.name "y")) (.num 2))) (.before .minus (.num 1)))) (.num 2))) (.num 2))])])])]

/-- H264 8.3.2.2.6, from its words. -/
def process_8_3_2_2_6 : Function where
  name := "process_8_3_2_2_6"
  «section» := "8.3.2.2.6"
  parameters := ["p", "pprime"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "y") .is (.before .minus (.num 1))) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y")))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
      (.block [
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
          (.block [
            .branch (.between .gt (.name "x") (.name "y"))
              (.block [
                .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "pprime") (.between .minus (.between .minus (.name "x") (.name "y")) (.num 2))) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "pprime") (.between .minus (.between .minus (.name "x") (.name "y")) (.num 1))) (.before .minus (.num 1))))) (.at (.at (.name "pprime") (.between .minus (.name "x") (.name "y"))) (.before .minus (.num 1)))) (.num 2))) (.num 2))])
              (.branch (.between .lt (.name "x") (.name "y"))
                (.block [
                  .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .minus (.between .minus (.name "y") (.name "x")) (.num 2))) (.between .times (.num 2) (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .minus (.between .minus (.name "y") (.name "x")) (.num 1))))) (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .minus (.name "y") (.name "x")))) (.num 2))) (.num 2))])
                (.block [
                  .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "pprime") (.num 0)) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "pprime") (.before .minus (.num 1))) (.before .minus (.num 1))))) (.at (.at (.name "pprime") (.before .minus (.num 1))) (.num 0))) (.num 2))) (.num 2))]))])])]

/-- H264 8.3.2.2.7, from its words. -/
def process_8_3_2_2_7 : Function where
  name := "process_8_3_2_2_7"
  «section» := "8.3.2.2.7"
  parameters := ["p", "pprime"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "y") .is (.before .minus (.num 1))) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y")))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
      (.block [
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
          (.block [
            .assign (.name "zVR") .is (.between .minus (.between .times (.num 2) (.name "x")) (.name "y")),
            .branch (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "zVR") (.num 0)) (.between .eq (.name "zVR") (.num 2))) (.between .eq (.name "zVR") (.num 4))) (.between .eq (.name "zVR") (.num 6))) (.between .eq (.name "zVR") (.num 8))) (.between .eq (.name "zVR") (.num 10))) (.between .eq (.name "zVR") (.num 12))) (.between .eq (.name "zVR") (.num 14))))
              (.block [
                .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.name "pprime") (.between .minus (.between .minus (.name "x") (.paren (.between .right (.name "y") (.num 1)))) (.num 1))) (.before .minus (.num 1))) (.at (.at (.name "pprime") (.between .minus (.name "x") (.paren (.between .right (.name "y") (.num 1))))) (.before .minus (.num 1)))) (.num 1))) (.num 1))])
              (.branch (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "zVR") (.num 1)) (.between .eq (.name "zVR") (.num 3))) (.between .eq (.name "zVR") (.num 5))) (.between .eq (.name "zVR") (.num 7))) (.between .eq (.name "zVR") (.num 9))) (.between .eq (.name "zVR") (.num 11))) (.between .eq (.name "zVR") (.num 13))))
                (.block [
                  .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "pprime") (.between .minus (.between .minus (.name "x") (.paren (.between .right (.name "y") (.num 1)))) (.num 2))) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "pprime") (.between .minus (.between .minus (.name "x") (.paren (.between .right (.name "y") (.num 1)))) (.num 1))) (.before .minus (.num 1))))) (.at (.at (.name "pprime") (.between .minus (.name "x") (.paren (.between .right (.name "y") (.num 1))))) (.before .minus (.num 1)))) (.num 2))) (.num 2))])
                (.branch (.between .eq (.name "zVR") (.before .minus (.num 1)))
                  (.block [
                    .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "pprime") (.before .minus (.num 1))) (.num 0)) (.between .times (.num 2) (.at (.at (.name "pprime") (.before .minus (.num 1))) (.before .minus (.num 1))))) (.at (.at (.name "pprime") (.num 0)) (.before .minus (.num 1)))) (.num 2))) (.num 2))])
                  (.block [
                    .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .minus (.between .minus (.name "y") (.between .times (.num 2) (.name "x"))) (.num 1))) (.between .times (.num 2) (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .minus (.between .minus (.name "y") (.between .times (.num 2) (.name "x"))) (.num 2))))) (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .minus (.between .minus (.name "y") (.between .times (.num 2) (.name "x"))) (.num 3)))) (.num 2))) (.num 2))])))])])]

/-- H264 8.3.2.2.8, from its words. -/
def process_8_3_2_2_8 : Function where
  name := "process_8_3_2_2_8"
  «section» := "8.3.2.2.8"
  parameters := ["p", "pprime"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "y") .is (.before .minus (.num 1))) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y")))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
      (.block [
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
          (.block [
            .assign (.name "zHD") .is (.between .minus (.between .times (.num 2) (.name "y")) (.name "x")),
            .branch (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "zHD") (.num 0)) (.between .eq (.name "zHD") (.num 2))) (.between .eq (.name "zHD") (.num 4))) (.between .eq (.name "zHD") (.num 6))) (.between .eq (.name "zHD") (.num 8))) (.between .eq (.name "zHD") (.num 10))) (.between .eq (.name "zHD") (.num 12))) (.between .eq (.name "zHD") (.num 14))))
              (.block [
                .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .minus (.between .minus (.name "y") (.paren (.between .right (.name "x") (.num 1)))) (.num 1))) (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .minus (.name "y") (.paren (.between .right (.name "x") (.num 1)))))) (.num 1))) (.num 1))])
              (.branch (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "zHD") (.num 1)) (.between .eq (.name "zHD") (.num 3))) (.between .eq (.name "zHD") (.num 5))) (.between .eq (.name "zHD") (.num 7))) (.between .eq (.name "zHD") (.num 9))) (.between .eq (.name "zHD") (.num 11))) (.between .eq (.name "zHD") (.num 13))))
                (.block [
                  .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .minus (.between .minus (.name "y") (.paren (.between .right (.name "x") (.num 1)))) (.num 2))) (.between .times (.num 2) (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .minus (.between .minus (.name "y") (.paren (.between .right (.name "x") (.num 1)))) (.num 1))))) (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .minus (.name "y") (.paren (.between .right (.name "x") (.num 1)))))) (.num 2))) (.num 2))])
                (.branch (.between .eq (.name "zHD") (.before .minus (.num 1)))
                  (.block [
                    .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "pprime") (.before .minus (.num 1))) (.num 0)) (.between .times (.num 2) (.at (.at (.name "pprime") (.before .minus (.num 1))) (.before .minus (.num 1))))) (.at (.at (.name "pprime") (.num 0)) (.before .minus (.num 1)))) (.num 2))) (.num 2))])
                  (.block [
                    .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "pprime") (.between .minus (.between .minus (.name "x") (.between .times (.num 2) (.name "y"))) (.num 1))) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "pprime") (.between .minus (.between .minus (.name "x") (.between .times (.num 2) (.name "y"))) (.num 2))) (.before .minus (.num 1))))) (.at (.at (.name "pprime") (.between .minus (.between .minus (.name "x") (.between .times (.num 2) (.name "y"))) (.num 3))) (.before .minus (.num 1)))) (.num 2))) (.num 2))])))])])]

/-- H264 8.3.2.2.9, from its words. -/
def process_8_3_2_2_9 : Function where
  name := "process_8_3_2_2_9"
  «section» := "8.3.2.2.9"
  parameters := ["p", "pprime"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 15)) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
      (.block [
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
          (.block [
            .branch (.paren (.between .or (.between .or (.between .or (.between .eq (.name "y") (.num 0)) (.between .eq (.name "y") (.num 2))) (.between .eq (.name "y") (.num 4))) (.between .eq (.name "y") (.num 6))))
              (.block [
                .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.name "pprime") (.between .plus (.name "x") (.paren (.between .right (.name "y") (.num 1))))) (.before .minus (.num 1))) (.at (.at (.name "pprime") (.between .plus (.between .plus (.name "x") (.paren (.between .right (.name "y") (.num 1)))) (.num 1))) (.before .minus (.num 1)))) (.num 1))) (.num 1))])
              (.block [
                .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "pprime") (.between .plus (.name "x") (.paren (.between .right (.name "y") (.num 1))))) (.before .minus (.num 1))) (.between .times (.num 2) (.at (.at (.name "pprime") (.between .plus (.between .plus (.name "x") (.paren (.between .right (.name "y") (.num 1)))) (.num 1))) (.before .minus (.num 1))))) (.at (.at (.name "pprime") (.between .plus (.between .plus (.name "x") (.paren (.between .right (.name "y") (.num 1)))) (.num 2))) (.before .minus (.num 1)))) (.num 2))) (.num 2))])])])]

/-- H264 8.3.2.2.10, from its words. -/
def process_8_3_2_2_10 : Function where
  name := "process_8_3_2_2_10"
  «section» := "8.3.2.2.10"
  parameters := ["p", "pprime"]
  body := [
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y")))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 7)) (.step (.after (.name "x") true))
      (.block [
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 7)) (.step (.after (.name "y") true))
          (.block [
            .assign (.name "zHU") .is (.between .plus (.name "x") (.between .times (.num 2) (.name "y"))),
            .branch (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "zHU") (.num 0)) (.between .eq (.name "zHU") (.num 2))) (.between .eq (.name "zHU") (.num 4))) (.between .eq (.name "zHU") (.num 6))) (.between .eq (.name "zHU") (.num 8))) (.between .eq (.name "zHU") (.num 10))) (.between .eq (.name "zHU") (.num 12))))
              (.block [
                .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .plus (.name "y") (.paren (.between .right (.name "x") (.num 1))))) (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .plus (.between .plus (.name "y") (.paren (.between .right (.name "x") (.num 1)))) (.num 1)))) (.num 1))) (.num 1))])
              (.branch (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "zHU") (.num 1)) (.between .eq (.name "zHU") (.num 3))) (.between .eq (.name "zHU") (.num 5))) (.between .eq (.name "zHU") (.num 7))) (.between .eq (.name "zHU") (.num 9))) (.between .eq (.name "zHU") (.num 11))))
                (.block [
                  .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .plus (.name "y") (.paren (.between .right (.name "x") (.num 1))))) (.between .times (.num 2) (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .plus (.between .plus (.name "y") (.paren (.between .right (.name "x") (.num 1)))) (.num 1))))) (.at (.at (.name "pprime") (.before .minus (.num 1))) (.between .plus (.between .plus (.name "y") (.paren (.between .right (.name "x") (.num 1)))) (.num 2)))) (.num 2))) (.num 2))])
                (.branch (.between .eq (.name "zHU") (.num 13))
                  (.block [
                    .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.between .right (.paren (.between .plus (.between .plus (.at (.at (.name "pprime") (.before .minus (.num 1))) (.num 6)) (.between .times (.num 3) (.at (.at (.name "pprime") (.before .minus (.num 1))) (.num 7)))) (.num 2))) (.num 2))])
                  (.block [
                    .assign (.at (.at (.name "pred8x8_L") (.name "x")) (.name "y")) .is (.at (.at (.name "pprime") (.before .minus (.num 1))) (.num 7))])))])])]

/-- H264 8.3.3, from its words. -/
def process_8_3_3 : Function where
  name := "process_8_3_3"
  «section» := "8.3.3"
  parameters := ["cS_L"]
  body := [
    .assign (.name "N") .is (.num 0),
    .assign (.name "x") .is (.before .minus (.num 1)),
    .forLoop (.assign (.name "y") .is (.before .minus (.num 1))) (.between .le (.name "y") (.num 15)) (.step (.after (.name "y") true))
      (.block [
        .invoke "process_6_4_12" [.num 0, .name "x", .name "y"] [{ name := some "mbAddrAt", to := .at (.name "mbAddrN") (.name "N"), merged := false }, { name := some "xW", to := .name "xW", merged := false }, { name := some "yW", to := .name "yW", merged := false }],
        .branch (.between .or (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.paren (.between .and (.between .eq (.call "MbIsInter" [.at (.name "mbAddrN") (.name "N")]) (.num 1)) (.between .eq (.name "constrained_intra_pred_flag") (.num 1))))) (.paren (.between .and (.between .eq (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "SiMacroblock")) (.between .eq (.name "constrained_intra_pred_flag") (.num 1)))))
          (.block [
            .forget (.at (.at (.name "p") (.name "x")) (.name "y"))])
          (.block [
            .invoke "process_6_4_1" [.at (.name "mbAddrN") (.name "N")] [{ name := some "x", to := .name "xM", merged := false }, { name := some "y", to := .name "yM", merged := false }],
            .branch (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))
              (.block [
                .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.name "cS_L") (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.between .times (.num 2) (.name "yW"))))])
              (.block [
                .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.name "cS_L") (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.name "yW")))])])]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 15)) (.step (.after (.name "x") true))
      (.block [
        .assign (.name "y") .is (.before .minus (.num 1)),
        .invoke "process_6_4_12" [.num 0, .name "x", .name "y"] [{ name := some "mbAddrAt", to := .at (.name "mbAddrN") (.name "N"), merged := false }, { name := some "xW", to := .name "xW", merged := false }, { name := some "yW", to := .name "yW", merged := false }],
        .branch (.between .or (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.paren (.between .and (.between .eq (.call "MbIsInter" [.at (.name "mbAddrN") (.name "N")]) (.num 1)) (.between .eq (.name "constrained_intra_pred_flag") (.num 1))))) (.paren (.between .and (.between .eq (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "SiMacroblock")) (.between .eq (.name "constrained_intra_pred_flag") (.num 1)))))
          (.block [
            .forget (.at (.at (.name "p") (.name "x")) (.name "y"))])
          (.block [
            .invoke "process_6_4_1" [.at (.name "mbAddrN") (.name "N")] [{ name := some "x", to := .name "xM", merged := false }, { name := some "y", to := .name "yM", merged := false }],
            .branch (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))
              (.block [
                .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.name "cS_L") (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.between .times (.num 2) (.name "yW"))))])
              (.block [
                .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.name "cS_L") (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.name "yW")))])])]),
    .branch (.between .eq (.name "Intra16x16PredMode") (.num 0))
      (.invoke "process_8_3_3_1" [.name "p"] [])
      (.branch (.between .eq (.name "Intra16x16PredMode") (.num 1))
        (.invoke "process_8_3_3_2" [.name "p"] [])
        (.branch (.between .eq (.name "Intra16x16PredMode") (.num 2))
          (.invoke "process_8_3_3_3" [.name "p"] [])
          (.branch (.between .eq (.name "Intra16x16PredMode") (.num 3))
            (.invoke "process_8_3_3_4" [.name "p"] []) .skip)))]

/-- H264 8.3.3.1, from its words. -/
def process_8_3_3_1 : Function where
  name := "process_8_3_3_1"
  «section» := "8.3.3.1"
  parameters := ["p"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 15)) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 15)) (.step (.after (.name "x") true))
      (.forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 15)) (.step (.after (.name "y") true))
        (.block [
          .assign (.at (.at (.at (.name "pred_C") (.name "Component")) (.name "x")) (.name "y")) .is (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1)))]))]

/-- H264 8.3.3.2, from its words. -/
def process_8_3_3_2 : Function where
  name := "process_8_3_3_2"
  «section» := "8.3.3.2"
  parameters := ["p"]
  body := [
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 15)) (.step (.after (.name "y") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y")))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 15)) (.step (.after (.name "x") true))
      (.forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 15)) (.step (.after (.name "y") true))
        (.block [
          .assign (.at (.at (.at (.name "pred_C") (.name "Component")) (.name "x")) (.name "y")) .is (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y"))]))]

/-- H264 8.3.3.3, from its words. -/
def process_8_3_3_3 : Function where
  name := "process_8_3_3_3"
  «section» := "8.3.3.3"
  parameters := ["p"]
  body := [
    .branch (.paren (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1)))) (.there (.at (.at (.name "p") (.num 1)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 2)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 3)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 4)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 5)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 6)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 7)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 8)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 9)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 10)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 11)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 12)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 13)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 14)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 15)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 1)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 2)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 3)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 4)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 5)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 6)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 7)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 8)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 9)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 10)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 11)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 12)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 13)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 14)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 15)))))
      (.block [
        .step (.call "fill_block" [.at (.name "pred_C") (.name "Component"), .num 0, .num 0, .num 16, .between .right (.paren (.between .plus (.between .plus (.call "sum_above" [.name "p", .num 0, .num 16]) (.call "sum_left" [.name "p", .num 0, .num 16])) (.num 16))) (.num 5)])])
      (.branch (.between .and (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.before .not (.there (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1))))) (.before .not (.there (.at (.at (.name "p") (.num 1)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 2)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 3)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 4)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 5)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 6)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 7)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 8)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 9)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 10)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 11)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 12)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 13)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 14)) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.num 15)) (.before .minus (.num 1))))))) (.paren (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 1)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 2)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 3)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 4)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 5)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 6)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 7)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 8)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 9)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 10)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 11)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 12)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 13)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 14)))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 15))))))
        (.block [
          .step (.call "fill_block" [.at (.name "pred_C") (.name "Component"), .num 0, .num 0, .num 16, .between .right (.paren (.between .plus (.call "sum_left" [.name "p", .num 0, .num 16]) (.num 8))) (.num 4)])])
        (.branch (.between .and (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 0)))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 1))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 2))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 3))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 4))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 5))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 6))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 7))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 8))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 9))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 10))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 11))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 12))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 13))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 14))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.num 15)))))) (.paren (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.num 0)) (.before .minus (.num 1)))) (.there (.at (.at (.name "p") (.num 1)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 2)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 3)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 4)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 5)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 6)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 7)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 8)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 9)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 10)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 11)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 12)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 13)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 14)) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.num 15)) (.before .minus (.num 1)))))))
          (.block [
            .step (.call "fill_block" [.at (.name "pred_C") (.name "Component"), .num 0, .num 0, .num 16, .between .right (.paren (.between .plus (.call "sum_above" [.name "p", .num 0, .num 16]) (.num 8))) (.num 4)])])
          (.block [
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 15)) (.step (.after (.name "x") true))
              (.forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 15)) (.step (.after (.name "y") true))
                (.block [
                  .assign (.at (.at (.at (.name "pred_C") (.name "Component")) (.name "x")) (.name "y")) .is (.paren (.between .left (.num 1) (.paren (.between .minus (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.name "BitDepth_Y") (.name "BitDepth_C"))) (.num 1)))))]))])))]

/-- H264 8.3.3.4, from its words. -/
def process_8_3_3_4 : Function where
  name := "process_8_3_3_4"
  «section» := "8.3.3.4"
  parameters := ["p"]
  body := [
    .forLoop (.assign (.name "x") .is (.before .minus (.num 1))) (.between .le (.name "x") (.num 15)) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 15)) (.step (.after (.name "y") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y")))]),
    .assign (.name "a") .is (.between .times (.num 16) (.paren (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.num 15)) (.at (.at (.name "p") (.num 15)) (.before .minus (.num 1)))))),
    .block [
      .block [
        .assign (.name "H") .is (.num 0),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
          (.assign (.name "H") .plus (.between .times (.paren (.between .plus (.name "i") (.num 1))) (.paren (.between .minus (.at (.at (.name "p") (.between .plus (.num 8) (.name "i"))) (.before .minus (.num 1))) (.at (.at (.name "p") (.between .minus (.num 6) (.name "i"))) (.before .minus (.num 1)))))))]],
    .assign (.name "b") .is (.between .right (.paren (.between .plus (.between .times (.num 5) (.name "H")) (.num 32))) (.num 6)),
    .block [
      .block [
        .assign (.name "V") .is (.num 0),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
          (.assign (.name "V") .plus (.between .times (.paren (.between .plus (.name "i") (.num 1))) (.paren (.between .minus (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 8) (.name "i"))) (.at (.at (.name "p") (.before .minus (.num 1))) (.between .minus (.num 6) (.name "i")))))))]],
    .assign (.name "c") .is (.between .right (.paren (.between .plus (.between .times (.num 5) (.name "V")) (.num 32))) (.num 6)),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 15)) (.step (.after (.name "x") true))
      (.forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 15)) (.step (.after (.name "y") true))
        (.block [
          .assign (.at (.at (.at (.name "pred_C") (.name "Component")) (.name "x")) (.name "y")) .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .right (.paren (.between .plus (.between .plus (.between .plus (.name "a") (.between .times (.name "b") (.paren (.between .minus (.name "x") (.num 7))))) (.between .times (.name "c") (.paren (.between .minus (.name "y") (.num 7))))) (.num 16))) (.num 5)]) (.call "Clip1_C" [.between .right (.paren (.between .plus (.between .plus (.between .plus (.name "a") (.between .times (.name "b") (.paren (.between .minus (.name "x") (.num 7))))) (.between .times (.name "c") (.paren (.between .minus (.name "y") (.num 7))))) (.num 16))) (.num 5)])))]))]

/-- H264 8.3.4, from its words. -/
def process_8_3_4 : Function where
  name := "process_8_3_4"
  «section» := "8.3.4"
  parameters := ["cS_C"]
  body := [
    .assign (.name "N") .is (.num 0),
    .branch (.between .eq (.name "ChromaArrayType") (.num 3))
      (.block [
        .step (.call "process_8_3_4_5" []),
        .give none]) .skip,
    .forLoop (.assign (.name "C") .is (.num 1)) (.between .le (.name "C") (.num 2)) (.step (.after (.name "C") true))
      (.block [
        .assign (.name "x") .is (.before .minus (.num 1)),
        .forLoop (.assign (.name "y") .is (.before .minus (.num 1))) (.between .le (.name "y") (.between .minus (.name "MbHeightC") (.num 1))) (.step (.after (.name "y") true))
          (.block [
            .invoke "process_6_4_12" [.num 1, .name "x", .name "y"] [{ name := some "mbAddrAt", to := .at (.name "mbAddrN") (.name "N"), merged := false }, { name := some "xW", to := .name "xW", merged := false }, { name := some "yW", to := .name "yW", merged := false }],
            .branch (.between .or (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.paren (.between .and (.between .eq (.call "MbIsInter" [.at (.name "mbAddrN") (.name "N")]) (.num 1)) (.between .eq (.name "constrained_intra_pred_flag") (.num 1))))) (.paren (.between .and (.between .and (.between .eq (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "SiMacroblock")) (.between .eq (.name "constrained_intra_pred_flag") (.num 1))) (.between .ne (.call "MbTypeOf" [.name "CurrMbAddr"]) (.name "SiMacroblock")))))
              (.block [
                .forget (.at (.at (.name "p") (.name "x")) (.name "y"))])
              (.block [
                .invoke "process_6_4_1" [.at (.name "mbAddrN") (.name "N")] [{ name := some "x", to := .name "xL", merged := false }, { name := some "y", to := .name "yL", merged := false }],
                .assign (.name "xM") .is (.between .times (.paren (.between .right (.name "xL") (.num 4))) (.name "MbWidthC")),
                .assign (.name "yM") .is (.between .plus (.paren (.between .times (.paren (.between .right (.name "yL") (.num 4))) (.name "MbHeightC"))) (.paren (.between .mod (.name "yL") (.num 2)))),
                .branch (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))
                  (.block [
                    .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.at (.name "cS_C") (.name "C")) (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.between .times (.num 2) (.name "yW"))))])
                  (.block [
                    .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.at (.name "cS_C") (.name "C")) (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.name "yW")))])])]),
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.name "MbWidthC") (.num 1))) (.step (.after (.name "x") true))
          (.block [
            .assign (.name "y") .is (.before .minus (.num 1)),
            .invoke "process_6_4_12" [.num 1, .name "x", .name "y"] [{ name := some "mbAddrAt", to := .at (.name "mbAddrN") (.name "N"), merged := false }, { name := some "xW", to := .name "xW", merged := false }, { name := some "yW", to := .name "yW", merged := false }],
            .branch (.between .or (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.paren (.between .and (.between .eq (.call "MbIsInter" [.at (.name "mbAddrN") (.name "N")]) (.num 1)) (.between .eq (.name "constrained_intra_pred_flag") (.num 1))))) (.paren (.between .and (.between .and (.between .eq (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "SiMacroblock")) (.between .eq (.name "constrained_intra_pred_flag") (.num 1))) (.between .ne (.call "MbTypeOf" [.name "CurrMbAddr"]) (.name "SiMacroblock")))))
              (.block [
                .forget (.at (.at (.name "p") (.name "x")) (.name "y"))])
              (.block [
                .invoke "process_6_4_1" [.at (.name "mbAddrN") (.name "N")] [{ name := some "x", to := .name "xL", merged := false }, { name := some "y", to := .name "yL", merged := false }],
                .assign (.name "xM") .is (.between .times (.paren (.between .right (.name "xL") (.num 4))) (.name "MbWidthC")),
                .assign (.name "yM") .is (.between .plus (.paren (.between .times (.paren (.between .right (.name "yL") (.num 4))) (.name "MbHeightC"))) (.paren (.between .mod (.name "yL") (.num 2)))),
                .branch (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))
                  (.block [
                    .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.at (.name "cS_C") (.name "C")) (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.between .times (.num 2) (.name "yW"))))])
                  (.block [
                    .assign (.at (.at (.name "p") (.name "x")) (.name "y")) .is (.at (.at (.at (.name "cS_C") (.name "C")) (.between .plus (.name "xM") (.name "xW"))) (.between .plus (.name "yM") (.name "yW")))])])]),
        .branch (.between .eq (.name "intra_chroma_pred_mode") (.num 0))
          (.invoke "process_8_3_4_1" [.name "C", .name "p"] [])
          (.branch (.between .eq (.name "intra_chroma_pred_mode") (.num 1))
            (.invoke "process_8_3_4_2" [.name "C", .name "p"] [])
            (.branch (.between .eq (.name "intra_chroma_pred_mode") (.num 2))
              (.invoke "process_8_3_4_3" [.name "C", .name "p"] [])
              (.branch (.between .eq (.name "intra_chroma_pred_mode") (.num 3))
                (.invoke "process_8_3_4_4" [.name "C", .name "p"] []) .skip)))])]

/-- H264 8.3.4.1, from its words. -/
def process_8_3_4_1 : Function where
  name := "process_8_3_4_1"
  «section» := "8.3.4.1"
  parameters := ["C", "p"]
  body := [
    .forLoop (.assign (.name "chroma4x4BlkIdx") .is (.num 0)) (.between .le (.name "chroma4x4BlkIdx") (.between .minus (.paren (.between .left (.num 1) (.paren (.between .plus (.name "ChromaArrayType") (.num 1))))) (.num 1))) (.step (.after (.name "chroma4x4BlkIdx") true))
      (.block [
        .invoke "process_6_4_7" [.name "chroma4x4BlkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }],
        .branch (.between .or (.paren (.between .and (.between .eq (.name "xO") (.num 0)) (.between .eq (.name "yO") (.num 0)))) (.paren (.between .and (.between .gt (.name "xO") (.num 0)) (.between .gt (.name "yO") (.num 0)))))
          (.block [
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
              (.block [
                .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
                  (.block [
                    .branch (.paren (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.between .plus (.num 0) (.name "xO"))) (.before .minus (.num 1)))) (.there (.at (.at (.name "p") (.between .plus (.num 1) (.name "xO"))) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.between .plus (.num 2) (.name "xO"))) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.between .plus (.num 3) (.name "xO"))) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 0) (.name "yO"))))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 1) (.name "yO"))))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 2) (.name "yO"))))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 3) (.name "yO"))))))
                      (.block [
                        .step (.call "fill_block" [.at (.name "pred_C") (.name "C"), .name "xO", .name "yO", .num 4, .between .right (.paren (.between .plus (.between .plus (.call "sum_above" [.name "p", .name "xO", .num 4]) (.call "sum_left" [.name "p", .name "yO", .num 4])) (.num 4))) (.num 3)])])
                      (.branch (.between .and (.paren (.between .or (.between .or (.between .or (.before .not (.there (.at (.at (.name "p") (.between .plus (.num 0) (.name "xO"))) (.before .minus (.num 1))))) (.before .not (.there (.at (.at (.name "p") (.between .plus (.num 1) (.name "xO"))) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.between .plus (.num 2) (.name "xO"))) (.before .minus (.num 1)))))) (.before .not (.there (.at (.at (.name "p") (.between .plus (.num 3) (.name "xO"))) (.before .minus (.num 1))))))) (.paren (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 0) (.name "yO")))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 1) (.name "yO"))))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 2) (.name "yO"))))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 3) (.name "yO")))))))
                        (.block [
                          .step (.call "fill_block" [.at (.name "pred_C") (.name "C"), .name "xO", .name "yO", .num 4, .between .right (.paren (.between .plus (.call "sum_left" [.name "p", .name "yO", .num 4]) (.num 2))) (.num 2)])])
                        (.branch (.between .and (.paren (.between .or (.between .or (.between .or (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 0) (.name "yO"))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 1) (.name "yO")))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 2) (.name "yO")))))) (.before .not (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 3) (.name "yO"))))))) (.paren (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.between .plus (.num 0) (.name "xO"))) (.before .minus (.num 1)))) (.there (.at (.at (.name "p") (.between .plus (.num 1) (.name "xO"))) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.between .plus (.num 2) (.name "xO"))) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.between .plus (.num 3) (.name "xO"))) (.before .minus (.num 1)))))))
                          (.block [
                            .step (.call "fill_block" [.at (.name "pred_C") (.name "C"), .name "xO", .name "yO", .num 4, .between .right (.paren (.between .plus (.call "sum_above" [.name "p", .name "xO", .num 4]) (.num 2))) (.num 2)])])
                          (.block [
                            .block [
                              .assign (.at (.at (.at (.name "pred_C") (.name "C")) (.between .plus (.name "x") (.name "xO"))) (.between .plus (.name "y") (.name "yO"))) .is (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth_C") (.num 1)))))]])))])])])
          (.branch (.between .and (.between .gt (.name "xO") (.num 0)) (.between .eq (.name "yO") (.num 0)))
            (.block [
              .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
                (.block [
                  .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
                    (.block [
                      .branch (.paren (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.between .plus (.num 0) (.name "xO"))) (.before .minus (.num 1)))) (.there (.at (.at (.name "p") (.between .plus (.num 1) (.name "xO"))) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.between .plus (.num 2) (.name "xO"))) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.between .plus (.num 3) (.name "xO"))) (.before .minus (.num 1))))))
                        (.block [
                          .step (.call "fill_block" [.at (.name "pred_C") (.name "C"), .name "xO", .name "yO", .num 4, .between .right (.paren (.between .plus (.call "sum_above" [.name "p", .name "xO", .num 4]) (.num 2))) (.num 2)])])
                        (.branch (.paren (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 0) (.name "yO")))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 1) (.name "yO"))))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 2) (.name "yO"))))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 3) (.name "yO"))))))
                          (.block [
                            .step (.call "fill_block" [.at (.name "pred_C") (.name "C"), .name "xO", .name "yO", .num 4, .between .right (.paren (.between .plus (.call "sum_left" [.name "p", .name "yO", .num 4]) (.num 2))) (.num 2)])])
                          (.block [
                            .block [
                              .assign (.at (.at (.at (.name "pred_C") (.name "C")) (.between .plus (.name "x") (.name "xO"))) (.between .plus (.name "y") (.name "yO"))) .is (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth_C") (.num 1)))))]]))])])])
            (.block [
              .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.num 3)) (.step (.after (.name "x") true))
                (.block [
                  .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.num 3)) (.step (.after (.name "y") true))
                    (.block [
                      .branch (.paren (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 0) (.name "yO")))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 1) (.name "yO"))))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 2) (.name "yO"))))) (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.num 3) (.name "yO"))))))
                        (.block [
                          .step (.call "fill_block" [.at (.name "pred_C") (.name "C"), .name "xO", .name "yO", .num 4, .between .right (.paren (.between .plus (.call "sum_left" [.name "p", .name "yO", .num 4]) (.num 2))) (.num 2)])])
                        (.branch (.paren (.between .and (.between .and (.between .and (.there (.at (.at (.name "p") (.between .plus (.num 0) (.name "xO"))) (.before .minus (.num 1)))) (.there (.at (.at (.name "p") (.between .plus (.num 1) (.name "xO"))) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.between .plus (.num 2) (.name "xO"))) (.before .minus (.num 1))))) (.there (.at (.at (.name "p") (.between .plus (.num 3) (.name "xO"))) (.before .minus (.num 1))))))
                          (.block [
                            .step (.call "fill_block" [.at (.name "pred_C") (.name "C"), .name "xO", .name "yO", .num 4, .between .right (.paren (.between .plus (.call "sum_above" [.name "p", .name "xO", .num 4]) (.num 2))) (.num 2)])])
                          (.block [
                            .block [
                              .assign (.at (.at (.at (.name "pred_C") (.name "C")) (.between .plus (.name "x") (.name "xO"))) (.between .plus (.name "y") (.name "yO"))) .is (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth_C") (.num 1)))))]]))])])]))])]

/-- H264 8.3.4.2, from its words. -/
def process_8_3_4_2 : Function where
  name := "process_8_3_4_2"
  «section» := "8.3.4.2"
  parameters := ["C", "p"]
  body := [
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.name "MbHeightC") (.num 1))) (.step (.after (.name "y") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y")))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.name "MbWidthC") (.num 1))) (.step (.after (.name "x") true))
      (.forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.name "MbHeightC") (.num 1))) (.step (.after (.name "y") true))
        (.block [
          .assign (.at (.at (.at (.name "pred_C") (.name "C")) (.name "x")) (.name "y")) .is (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y"))]))]

/-- H264 8.3.4.3, from its words. -/
def process_8_3_4_3 : Function where
  name := "process_8_3_4_3"
  «section» := "8.3.4.3"
  parameters := ["C", "p"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.name "MbWidthC") (.num 1))) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.name "MbWidthC") (.num 1))) (.step (.after (.name "x") true))
      (.forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.name "MbHeightC") (.num 1))) (.step (.after (.name "y") true))
        (.block [
          .assign (.at (.at (.at (.name "pred_C") (.name "C")) (.name "x")) (.name "y")) .is (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1)))]))]

/-- H264 8.3.4.4, from its words. -/
def process_8_3_4_4 : Function where
  name := "process_8_3_4_4"
  «section» := "8.3.4.4"
  parameters := ["C", "p"]
  body := [
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.name "MbWidthC") (.num 1))) (.step (.after (.name "x") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.name "x")) (.before .minus (.num 1))))]),
    .forLoop (.assign (.name "y") .is (.before .minus (.num 1))) (.between .le (.name "y") (.between .minus (.name "MbHeightC") (.num 1))) (.step (.after (.name "y") true))
      (.block [
        .require (.there (.at (.at (.name "p") (.before .minus (.num 1))) (.name "y")))]),
    .assign (.name "xCF") .is (.paren (.choice (.paren (.between .eq (.name "ChromaArrayType") (.num 3))) (.num 4) (.num 0))),
    .assign (.name "yCF") .is (.paren (.choice (.paren (.between .ne (.name "ChromaArrayType") (.num 1))) (.num 4) (.num 0))),
    .assign (.name "a") .is (.between .times (.num 16) (.paren (.between .plus (.at (.at (.name "p") (.before .minus (.num 1))) (.between .minus (.name "MbHeightC") (.num 1))) (.at (.at (.name "p") (.between .minus (.name "MbWidthC") (.num 1))) (.before .minus (.num 1)))))),
    .block [
      .block [
        .assign (.name "H") .is (.num 0),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .plus (.num 3) (.name "xCF"))) (.step (.after (.name "i") true))
          (.assign (.name "H") .plus (.between .times (.paren (.between .plus (.name "i") (.num 1))) (.paren (.between .minus (.at (.at (.name "p") (.between .plus (.between .plus (.num 4) (.name "xCF")) (.name "i"))) (.before .minus (.num 1))) (.at (.at (.name "p") (.between .minus (.between .plus (.num 2) (.name "xCF")) (.name "i"))) (.before .minus (.num 1)))))))]],
    .assign (.name "b") .is (.between .right (.paren (.between .plus (.between .times (.paren (.between .minus (.num 34) (.between .times (.num 29) (.paren (.between .eq (.name "ChromaArrayType") (.num 3)))))) (.name "H")) (.num 32))) (.num 6)),
    .block [
      .block [
        .assign (.name "V") .is (.num 0),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .plus (.num 3) (.name "yCF"))) (.step (.after (.name "i") true))
          (.assign (.name "V") .plus (.between .times (.paren (.between .plus (.name "i") (.num 1))) (.paren (.between .minus (.at (.at (.name "p") (.before .minus (.num 1))) (.between .plus (.between .plus (.num 4) (.name "yCF")) (.name "i"))) (.at (.at (.name "p") (.before .minus (.num 1))) (.between .minus (.between .plus (.num 2) (.name "yCF")) (.name "i")))))))]],
    .assign (.name "c") .is (.between .right (.paren (.between .plus (.between .times (.paren (.between .minus (.num 34) (.between .times (.num 29) (.paren (.between .ne (.name "ChromaArrayType") (.num 1)))))) (.name "V")) (.num 32))) (.num 6)),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.name "MbWidthC") (.num 1))) (.step (.after (.name "x") true))
      (.forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.name "MbHeightC") (.num 1))) (.step (.after (.name "y") true))
        (.block [
          .assign (.at (.at (.at (.name "pred_C") (.name "C")) (.name "x")) (.name "y")) .is (.call "Clip1_C" [.between .right (.paren (.between .plus (.between .plus (.between .plus (.name "a") (.between .times (.name "b") (.paren (.between .minus (.between .minus (.name "x") (.num 3)) (.name "xCF"))))) (.between .times (.name "c") (.paren (.between .minus (.between .minus (.name "y") (.num 3)) (.name "yCF"))))) (.num 16))) (.num 5)])]))]

/-- H264 8.3.4.5, from its words. -/
def process_8_3_4_5 : Function where
  name := "process_8_3_4_5"
  «section» := "8.3.4.5"
  parameters := []
  body := [
    .forLoop (.assign (.name "iCbCr") .is (.num 0)) (.between .le (.name "iCbCr") (.num 1)) (.step (.after (.name "iCbCr") true))
      (.block [
        .block [
          .block [
            .assign (.name "Component") .is (.between .plus (.num 1) (.name "iCbCr")),
            .step (.call "process_8_5_8" []),
            .step (.call "process_8_5_9" [])]],
        .branch (.between .eq (.call "MbModeOf" [.name "CurrMbAddr"]) (.name "Intra_4x4"))
          (.block [
            .step (.call "process_8_3_1" [])])
          (.branch (.between .eq (.call "MbModeOf" [.name "CurrMbAddr"]) (.name "Intra_8x8"))
            (.block [
              .step (.call "process_8_3_2" [])]) .skip),
        .branch (.between .eq (.call "MbModeOf" [.name "CurrMbAddr"]) (.name "Intra_16x16"))
          (.step (.call "process_8_3_3" [.at (.name "Sprime") (.name "Component")])) .skip])]

/-- H264 8.3.5, from its words. -/
def process_8_3_5 : Function where
  name := "process_8_3_5"
  «section» := "8.3.5"
  parameters := []
  body := [
    .branch (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 1)))
      (.block [
        .assign (.name "dy") .is (.num 2)])
      (.block [
        .assign (.name "dy") .is (.num 1)]),
    .invoke "process_6_4_1" [.name "CurrMbAddr"] [{ name := some "x", to := .name "xP", merged := false }, { name := some "y", to := .name "yP", merged := false }],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 256)) (.step (.after (.name "i") true))
      (.assign (.at (.at (.at (.name "Sprime") (.num 0)) (.between .plus (.name "xP") (.paren (.between .mod (.name "i") (.num 16))))) (.between .plus (.name "yP") (.between .times (.name "dy") (.paren (.between .over (.name "i") (.num 16)))))) .is (.at (.name "pcm_sample_luma") (.name "i"))),
    .branch (.between .ne (.name "ChromaArrayType") (.num 0))
      (.block [
        .block [
          .block [
            .step (.call "put_raw" [.at (.name "Sprime") (.num 1), .between .over (.name "xP") (.name "SubWidthC"), .between .over (.paren (.between .minus (.between .plus (.name "yP") (.name "SubHeightC")) (.num 1))) (.name "SubHeightC"), .name "dy", .num 0]),
            .step (.call "put_raw" [.at (.name "Sprime") (.num 2), .between .over (.name "xP") (.name "SubWidthC"), .between .over (.paren (.between .minus (.between .plus (.name "yP") (.name "SubHeightC")) (.num 1))) (.name "SubHeightC"), .name "dy", .between .times (.name "MbWidthC") (.name "MbHeightC")])]]]) .skip]

end Codecs.H264
