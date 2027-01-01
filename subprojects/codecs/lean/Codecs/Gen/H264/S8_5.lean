-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 8.5 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 8.5.9. -/
def LevelScale4x4 : Function where
  name := "LevelScale4x4"
  «section» := "8.5.9"
  parameters := ["m", "i", "j"]
  body := [
    .give (some (.between .times (.call "weightScale4x4" [.name "i", .name "j"]) (.call "normAdjust4x4" [.name "m", .name "i", .name "j"])))]

/-- H264 8.5.9. -/
def LevelScale8x8 : Function where
  name := "LevelScale8x8"
  «section» := "8.5.9"
  parameters := ["m", "i", "j"]
  body := [
    .give (some (.between .times (.call "weightScale8x8" [.name "i", .name "j"]) (.call "normAdjust8x8" [.name "m", .name "i", .name "j"])))]

/-- H264 8.5, from its words. -/
def no_levels : Function where
  name := "no_levels"
  «section» := "8.5"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 16)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 16)) (.step (.after (.name "j") true))
          (.forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.num 3)) (.step (.after (.name "k") true))
            (.assign (.at (.at (.at (.name "Level4x4_C") (.name "k")) (.name "i")) (.name "j")) .is (.num 0))),
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 15)) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.at (.name "ChromaACLevel") (.num 0)) (.name "i")) (.name "j")) .is (.num 0),
            .assign (.at (.at (.at (.name "ChromaACLevel") (.num 1)) (.name "i")) (.name "j")) .is (.num 0)])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 4)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 64)) (.step (.after (.name "j") true))
        (.forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.num 3)) (.step (.after (.name "k") true))
          (.assign (.at (.at (.at (.name "Level8x8_C") (.name "k")) (.name "i")) (.name "j")) .is (.num 0)))),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 8)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "ChromaDCLevel") (.num 0)) (.name "i")) .is (.num 0),
        .assign (.at (.at (.name "ChromaDCLevel") (.num 1)) (.name "i")) .is (.num 0)])]

/-- H264 8.5.12.1, from its words. -/
def HasOwnDc : Function where
  name := "HasOwnDc"
  «section» := "8.5.12.1"
  parameters := []
  body := [
    .give (some (.between .or (.between .eq (.call "MbModeOf" [.name "CurrMbAddr"]) (.name "Intra_16x16")) (.between .and (.between .gt (.name "Component") (.num 0)) (.between .ne (.name "ChromaArrayType") (.num 3)))))]

/-- H264 8.5.8, from its words. -/
def QpOfChroma : Function where
  name := "QpOfChroma"
  «section» := "8.5.8"
  parameters := ["value"]
  body := [
    .assign (.name "QP_Y") .is (.name "value"),
    .step (.call "process_8_5_8" []),
    .give (some (.name "QP_C"))]

/-- H264 8.5.9, from its words. -/
def weightScale4x4 : Function where
  name := "weightScale4x4"
  «section» := "8.5.9"
  parameters := ["i", "j"]
  body := [
    .give (some (.at (.at (.name "WeightScale4x4") (.name "i")) (.name "j")))]

/-- H264 8.5.9, from its words. -/
def weightScale8x8 : Function where
  name := "weightScale8x8"
  «section» := "8.5.9"
  parameters := ["i", "j"]
  body := [
    .give (some (.at (.at (.name "WeightScale8x8") (.name "i")) (.name "j")))]

/-- H264 8.5.9, from its words. -/
def normAdjust4x4 : Function where
  name := "normAdjust4x4"
  «section» := "8.5.9"
  parameters := ["m", "i", "j"]
  body := [
    .give (some (.at (.name "Norms4x4") (.between .plus (.between .times (.num 3) (.name "m")) (.paren (.choice (.between .and (.between .eq (.between .mod (.name "i") (.num 2)) (.num 0)) (.between .eq (.between .mod (.name "j") (.num 2)) (.num 0))) (.num 0) (.choice (.between .and (.between .eq (.between .mod (.name "i") (.num 2)) (.num 1)) (.between .eq (.between .mod (.name "j") (.num 2)) (.num 1))) (.num 1) (.num 2)))))))]

/-- H264 8.5.9, from its words. -/
def normAdjust8x8 : Function where
  name := "normAdjust8x8"
  «section» := "8.5.9"
  parameters := ["m", "i", "j"]
  body := [
    .give (some (.at (.name "Norms8x8") (.between .plus (.between .times (.num 6) (.name "m")) (.paren (.choice (.between .and (.between .eq (.between .mod (.name "i") (.num 4)) (.num 0)) (.between .eq (.between .mod (.name "j") (.num 4)) (.num 0))) (.num 0) (.choice (.between .and (.between .eq (.between .mod (.name "i") (.num 2)) (.num 1)) (.between .eq (.between .mod (.name "j") (.num 2)) (.num 1))) (.num 1) (.choice (.between .and (.between .eq (.between .mod (.name "i") (.num 4)) (.num 2)) (.between .eq (.between .mod (.name "j") (.num 4)) (.num 2))) (.num 2) (.choice (.between .or (.between .and (.between .eq (.between .mod (.name "i") (.num 4)) (.num 0)) (.between .eq (.between .mod (.name "j") (.num 2)) (.num 1))) (.between .and (.between .eq (.between .mod (.name "i") (.num 2)) (.num 1)) (.between .eq (.between .mod (.name "j") (.num 4)) (.num 0)))) (.num 3) (.choice (.between .or (.between .and (.between .eq (.between .mod (.name "i") (.num 4)) (.num 0)) (.between .eq (.between .mod (.name "j") (.num 4)) (.num 2))) (.between .and (.between .eq (.between .mod (.name "i") (.num 4)) (.num 2)) (.between .eq (.between .mod (.name "j") (.num 4)) (.num 0)))) (.num 4) (.num 5))))))))))]

/-- H264 8.5, from its words. -/
def process_8_5 : Function where
  name := "process_8_5"
  «section» := "8.5"
  parameters := ["blkIdx"]
  body := [
    .branch (.call "IsPrimary" [])
      (.step (.call "process_8_6_1_1" [.name "blkIdx"]))
      (.branch (.call "IsSwitching" [])
        (.step (.call "process_8_6_2_1" [.name "blkIdx"]))
        (.branch (.name "transform_size_8x8_flag")
          (.step (.call "process_8_5_3" [.name "blkIdx"]))
          (.step (.call "process_8_5_1" [.name "blkIdx"]))))]

/-- H264 8.5.1, from its words. -/
def process_8_5_1 : Function where
  name := "process_8_5_1"
  «section» := "8.5.1"
  parameters := ["luma4x4BlkIdx"]
  body := [
    .invoke "process_8_5_6" [.at (.at (.name "Level4x4_C") (.name "Component")) (.name "luma4x4BlkIdx"), .num 0] [{ name := some "c", to := .name "c", merged := false }],
    .invoke "process_8_5_12" [.name "c"] [{ name := some "r", to := .name "r", merged := false }],
    .branch (.between .and (.between .and (.between .eq (.name "TransformBypassModeFlag") (.num 1)) (.between .eq (.call "MbModeOf" [.name "CurrMbAddr"]) (.name "Intra_4x4"))) (.paren (.between .or (.between .eq (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) (.num 0)) (.between .eq (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) (.num 1)))))
      (.block [
        .invoke "process_8_5_15" [.num 4, .num 4, .at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx"), .name "r"] [{ name := some "r", to := .name "r", merged := false }]]) .skip,
    .invoke "process_6_4_3" [.name "luma4x4BlkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "u") (.name "i")) (.name "j")) .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .plus (.at (.at (.at (.name "pred_C") (.name "Component")) (.between .plus (.name "xO") (.name "j"))) (.between .plus (.name "yO") (.name "i"))) (.at (.at (.name "r") (.name "i")) (.name "j"))]) (.call "Clip1_C" [.between .plus (.at (.at (.at (.name "pred_C") (.name "Component")) (.between .plus (.name "xO") (.name "j"))) (.between .plus (.name "yO") (.name "i"))) (.at (.at (.name "r") (.name "i")) (.name "j"))])))])]),
    .invoke "process_8_5_14" [.name "u", .num 4, .name "luma4x4BlkIdx"] []]

/-- H264 8.5.2, from its words. -/
def process_8_5_2 : Function where
  name := "process_8_5_2"
  «section» := "8.5.2"
  parameters := []
  body := [
    .invoke "process_8_5_6" [.at (.name "Intra16x16DCLevel_C") (.name "Component"), .num 0] [{ name := some "c", to := .name "c", merged := false }],
    .invoke "process_8_5_10" [.paren (.choice (.between .eq (.name "Component") (.num 0)) (.name "BitDepth_Y") (.name "BitDepth_C")), .paren (.choice (.between .eq (.name "Component") (.num 0)) (.name "QPprime_Y") (.name "QPprime_C")), .name "c"] [{ name := some "dcY", to := .name "dcY", merged := false }],
    .forLoop (.assign (.name "luma4x4BlkIdx") .is (.num 0)) (.between .le (.name "luma4x4BlkIdx") (.num 15)) (.step (.after (.name "luma4x4BlkIdx") true))
      (.block [
        .assign (.at (.name "lumaList") (.num 0)) .is (.at (.at (.name "dcY") (.between .plus (.between .times (.num 2) (.paren (.between .over (.name "luma4x4BlkIdx") (.num 8)))) (.between .over (.between .mod (.name "luma4x4BlkIdx") (.num 4)) (.num 2)))) (.between .plus (.between .times (.num 2) (.paren (.between .mod (.between .over (.name "luma4x4BlkIdx") (.num 4)) (.num 2)))) (.between .mod (.name "luma4x4BlkIdx") (.num 2)))),
        .forLoop (.assign (.name "k") .is (.num 1)) (.between .le (.name "k") (.num 15)) (.step (.after (.name "k") true))
          (.block [
            .assign (.at (.name "lumaList") (.name "k")) .is (.at (.at (.at (.name "Intra16x16ACLevel_C") (.name "Component")) (.name "luma4x4BlkIdx")) (.between .minus (.name "k") (.num 1)))]),
        .invoke "process_8_5_6" [.name "lumaList", .num 0] [{ name := some "c", to := .name "c", merged := false }],
        .invoke "process_8_5_12" [.name "c"] [{ name := some "r", to := .name "r", merged := false }],
        .invoke "process_6_4_3" [.name "luma4x4BlkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }],
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
              (.block [
                .assign (.at (.at (.name "rMb") (.between .plus (.name "xO") (.name "j"))) (.between .plus (.name "yO") (.name "i"))) .is (.at (.at (.name "r") (.name "i")) (.name "j"))])])]),
    .branch (.between .and (.name "TransformBypassModeFlag") (.between .lt (.name "Intra16x16PredMode") (.num 2)))
      (.step (.call "process_8_5_15" [.num 16, .num 16, .between .minus (.num 1) (.name "Intra16x16PredMode"), .name "rMb"])) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 15)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 15)) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "u") (.name "i")) (.name "j")) .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .plus (.at (.at (.at (.name "pred_C") (.name "Component")) (.name "j")) (.name "i")) (.at (.at (.name "rMb") (.name "j")) (.name "i"))]) (.call "Clip1_C" [.between .plus (.at (.at (.at (.name "pred_C") (.name "Component")) (.name "j")) (.name "i")) (.at (.at (.name "rMb") (.name "j")) (.name "i"))])))])]),
    .invoke "process_8_5_14" [.name "u", .num 16, .num 0] []]

/-- H264 8.5.3, from its words. -/
def process_8_5_3 : Function where
  name := "process_8_5_3"
  «section» := "8.5.3"
  parameters := ["luma8x8BlkIdx"]
  body := [
    .invoke "process_8_5_7" [.at (.at (.name "Level8x8_C") (.name "Component")) (.name "luma8x8BlkIdx"), .num 0] [{ name := some "c", to := .name "c", merged := false }],
    .invoke "process_8_5_13" [.name "c"] [{ name := some "r", to := .name "r", merged := false }],
    .branch (.between .and (.between .and (.between .eq (.name "TransformBypassModeFlag") (.num 1)) (.between .eq (.call "MbModeOf" [.name "CurrMbAddr"]) (.name "Intra_8x8"))) (.paren (.between .or (.between .eq (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) (.num 0)) (.between .eq (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) (.num 1)))))
      (.block [
        .invoke "process_8_5_15" [.num 8, .num 8, .at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx"), .name "r"] [{ name := some "r", to := .name "r", merged := false }]]) .skip,
    .invoke "process_6_4_5" [.name "luma8x8BlkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "u") (.name "i")) (.name "j")) .is (.paren (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.between .plus (.at (.at (.at (.name "pred_C") (.name "Component")) (.between .plus (.name "xO") (.name "j"))) (.between .plus (.name "yO") (.name "i"))) (.at (.at (.name "r") (.name "i")) (.name "j"))]) (.call "Clip1_C" [.between .plus (.at (.at (.at (.name "pred_C") (.name "Component")) (.between .plus (.name "xO") (.name "j"))) (.between .plus (.name "yO") (.name "i"))) (.at (.at (.name "r") (.name "i")) (.name "j"))])))])]),
    .invoke "process_8_5_14" [.name "u", .num 8, .name "luma8x8BlkIdx"] []]

/-- H264 8.5.4, from its words. -/
def process_8_5_4 : Function where
  name := "process_8_5_4"
  «section» := "8.5.4"
  parameters := []
  body := [
    .branch (.between .eq (.name "ChromaArrayType") (.num 3))
      (.block [
        .step (.call "process_8_5_5" []),
        .give none]) .skip,
    .forLoop (.assign (.name "iCbCr") .is (.num 0)) (.between .le (.name "iCbCr") (.num 1)) (.step (.after (.name "iCbCr") true))
      (.block [
        .block [
          .block [
            .assign (.name "numChroma4x4Blks") .is (.between .times (.paren (.between .over (.name "MbWidthC") (.num 4))) (.paren (.between .over (.name "MbHeightC") (.num 4)))),
            .assign (.name "Component") .is (.between .plus (.num 1) (.name "iCbCr")),
            .assign (.name "C") .is (.between .plus (.num 1) (.name "iCbCr")),
            .step (.call "process_8_5_8" []),
            .step (.call "process_8_5_9" []),
            .block [
              .branch (.between .eq (.name "ChromaArrayType") (.num 1))
                (.block [
                  .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 4)) (.step (.after (.name "i") true))
                    (.assign (.at (.at (.name "c") (.between .over (.name "i") (.num 2))) (.between .mod (.name "i") (.num 2))) .is (.at (.at (.name "ChromaDCLevel") (.name "iCbCr")) (.name "i")))])
                (.block [
                  .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 8)) (.step (.after (.name "i") true))
                    (.assign (.at (.at (.name "c") (.between .over (.name "i") (.num 2))) (.between .mod (.name "i") (.num 2))) .is (.at (.at (.name "ChromaDCLevel") (.name "iCbCr")) (.at (.name "RasterOfDc") (.name "i"))))]),
              .invoke "process_8_5_11" [.name "c"] [{ name := some "dcC", to := .name "dcC", merged := false }],
              .forLoop (.assign (.name "chroma4x4BlkIdx") .is (.num 0)) (.between .le (.name "chroma4x4BlkIdx") (.between .minus (.name "numChroma4x4Blks") (.num 1))) (.step (.after (.name "chroma4x4BlkIdx") true))
                (.block [
                  .assign (.at (.name "chromaList") (.num 0)) .is (.at (.at (.name "dcC") (.between .over (.name "chroma4x4BlkIdx") (.num 2))) (.between .mod (.name "chroma4x4BlkIdx") (.num 2))),
                  .forLoop (.assign (.name "k") .is (.num 1)) (.between .le (.name "k") (.num 15)) (.step (.after (.name "k") true))
                    (.block [
                      .assign (.at (.name "chromaList") (.name "k")) .is (.at (.at (.at (.name "ChromaACLevel") (.name "iCbCr")) (.name "chroma4x4BlkIdx")) (.between .minus (.name "k") (.num 1)))]),
                  .invoke "process_8_5_6" [.name "chromaList", .num 0] [{ name := some "c", to := .name "c", merged := false }],
                  .invoke "process_8_5_12" [.name "c"] [{ name := some "r", to := .name "r", merged := false }],
                  .invoke "process_6_4_7" [.name "chroma4x4BlkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }],
                  .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
                    (.block [
                      .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
                        (.block [
                          .assign (.at (.at (.name "rMb") (.between .plus (.name "xO") (.name "j"))) (.between .plus (.name "yO") (.name "i"))) .is (.at (.at (.name "r") (.name "i")) (.name "j"))])])]),
              .branch (.between .and (.between .and (.name "TransformBypassModeFlag") (.before .not (.call "MbIsInter" [.name "CurrMbAddr"]))) (.paren (.between .or (.between .eq (.name "intra_chroma_pred_mode") (.num 1)) (.between .eq (.name "intra_chroma_pred_mode") (.num 2)))))
                (.step (.call "process_8_5_15" [.name "MbHeightC", .name "MbWidthC", .between .minus (.name "intra_chroma_pred_mode") (.num 1), .name "rMb"])) .skip,
              .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "MbHeightC") (.num 1))) (.step (.after (.name "i") true))
                (.block [
                  .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "MbWidthC") (.num 1))) (.step (.after (.name "j") true))
                    (.block [
                      .assign (.at (.at (.name "u") (.name "i")) (.name "j")) .is (.call "Clip1_C" [.between .plus (.at (.at (.at (.name "pred_C") (.name "C")) (.name "j")) (.name "i")) (.at (.at (.name "rMb") (.name "j")) (.name "i"))])])]),
              .invoke "process_8_5_14" [.name "u", .num 16, .num 0] []]]]])]

/-- H264 8.5.5, from its words. -/
def process_8_5_5 : Function where
  name := "process_8_5_5"
  «section» := "8.5.5"
  parameters := []
  body := [
    .forLoop (.assign (.name "iCbCr") .is (.num 0)) (.between .le (.name "iCbCr") (.num 1)) (.step (.after (.name "iCbCr") true))
      (.block [
        .branch (.between .or (.between .eq (.call "MbModeOf" [.name "CurrMbAddr"]) (.name "Intra_16x16")) (.call "MbIsInter" [.name "CurrMbAddr"]))
          (.block [
            .assign (.name "Component") .is (.between .plus (.num 1) (.name "iCbCr")),
            .step (.call "process_8_5_8" []),
            .step (.call "process_8_5_9" []),
            .branch (.call "MbIsInter" [.name "CurrMbAddr"])
              (.step (.call "put_blocks" []))
              (.step (.call "process_8_5_2" []))]) .skip])]

/-- H264 8.5.6, from its words. -/
def process_8_5_6 : Function where
  name := "process_8_5_6"
  «section» := "8.5.6"
  parameters := ["list", "isScaling"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 4)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 4)) (.step (.after (.name "j") true))
        (.assign (.at (.at (.name "c") (.name "i")) (.name "j")) .is (.at (.name "list") (.choice (.between .and (.before .not (.name "isScaling")) (.at (.name "MbIsField") (.name "CurrMbAddr"))) (.at (.name "FieldScan4x4") (.between .plus (.between .times (.num 4) (.name "i")) (.name "j"))) (.at (.name "ZigZag4x4") (.between .plus (.between .times (.num 4) (.name "i")) (.name "j")))))))]

/-- H264 8.5.7, from its words. -/
def process_8_5_7 : Function where
  name := "process_8_5_7"
  «section» := "8.5.7"
  parameters := ["list", "isScaling"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 8)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 8)) (.step (.after (.name "j") true))
        (.assign (.at (.at (.name "c") (.name "i")) (.name "j")) .is (.at (.name "list") (.choice (.between .and (.before .not (.name "isScaling")) (.at (.name "MbIsField") (.name "CurrMbAddr"))) (.at (.name "FieldScan8x8") (.between .plus (.between .times (.num 8) (.name "i")) (.name "j"))) (.at (.name "ZigZag8x8") (.between .plus (.between .times (.num 8) (.name "i")) (.name "j")))))))]

/-- H264 8.5.8, from its words. -/
def process_8_5_8 : Function where
  name := "process_8_5_8"
  «section» := "8.5.8"
  parameters := []
  body := [
    .branch (.between .eq (.name "Component") (.num 1))
      (.block [
        .assign (.name "qP_Offset") .is (.name "chroma_qp_index_offset")])
      (.block [
        .assign (.name "qP_Offset") .is (.name "second_chroma_qp_index_offset")]),
    .assign (.name "qP_I") .is (.call "Clip3" [.before .minus (.name "QpBdOffset_C"), .num 51, .between .plus (.name "QP_Y") (.name "qP_Offset")]),
    .block [
      .block [
        .assign (.name "QP_C") .is (.choice (.between .lt (.name "qP_I") (.num 30)) (.name "qP_I") (.at (.name "QpOfIndex") (.between .minus (.name "qP_I") (.num 30)))),
        .block [
          .assign (.name "QPprime_C") .is (.between .plus (.name "QP_C") (.name "QpBdOffset_C"))]]],
    .branch (.between .ge (.between .mod (.name "slice_type") (.num 5)) (.num 3))
      (.block [
        .assign (.name "qS_I") .is (.call "Clip3" [.before .minus (.name "QpBdOffset_C"), .num 51, .between .plus (.name "QS_Y") (.name "qP_Offset")]),
        .assign (.name "QS_C") .is (.choice (.between .lt (.name "qS_I") (.num 30)) (.name "qS_I") (.at (.name "QpOfIndex") (.between .minus (.name "qS_I") (.num 30))))]) .skip]

/-- H264 8.5.9, from its words. -/
def process_8_5_9 : Function where
  name := "process_8_5_9"
  «section» := "8.5.9"
  parameters := []
  body := [
    .branch (.between .eq (.call "MbIsInter" [.name "CurrMbAddr"]) (.num 1))
      (.block [
        .assign (.name "mbIsInterFlag") .is (.num 1)])
      (.block [
        .assign (.name "mbIsInterFlag") .is (.num 0)]),
    .branch (.between .eq (.name "separate_colour_plane_flag") (.num 1))
      (.block [
        .assign (.name "iYCbCr") .is (.name "colour_plane_id")])
      (.block [
        .branch (.between .eq (.name "Component") (.num 0))
          (.block [
            .assign (.name "iYCbCr") .is (.num 0)])
          (.branch (.between .and (.between .gt (.name "Component") (.num 0)) (.between .eq (.name "Component") (.num 1)))
            (.block [
              .assign (.name "iYCbCr") .is (.num 1)])
            (.block [
              .assign (.name "iYCbCr") .is (.num 2)]))]),
    .invoke "process_8_5_6" [.at (.name "ScalingList4x4") (.between .plus (.name "iYCbCr") (.paren (.choice (.paren (.between .eq (.name "mbIsInterFlag") (.num 1))) (.num 3) (.num 0)))), .num 1] [{ name := some "c", to := .name "WeightScale4x4", merged := false }],
    .invoke "process_8_5_7" [.at (.name "ScalingList8x8") (.between .plus (.between .times (.num 2) (.name "iYCbCr")) (.name "mbIsInterFlag")), .num 1] [{ name := some "c", to := .name "WeightScale8x8", merged := false }]]

/-- H264 8.5.10, from its words. -/
def process_8_5_10 : Function where
  name := "process_8_5_10"
  «section» := "8.5.10"
  parameters := ["bitDepth", "qP", "c"]
  body := [
    .branch (.between .eq (.name "TransformBypassModeFlag") (.num 1))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "dcY") (.name "i")) (.name "j")) .is (.at (.at (.name "c") (.name "i")) (.name "j"))]))]) .skip,
    .branch (.between .eq (.name "TransformBypassModeFlag") (.num 0))
      (.block [
        .block [
          .block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 4)) (.step (.after (.name "i") true))
              (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 4)) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.name "e") (.name "i")) (.name "j")) .is (.num 0),
                  .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.num 4)) (.step (.after (.name "k") true))
                    (.assign (.at (.at (.name "e") (.name "i")) (.name "j")) .plus (.between .times (.at (.name "Signs4x4") (.between .plus (.between .times (.num 4) (.name "i")) (.name "k"))) (.at (.at (.name "c") (.name "k")) (.name "j"))))])),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 4)) (.step (.after (.name "i") true))
              (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 4)) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.name "f") (.name "i")) (.name "j")) .is (.num 0),
                  .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.num 4)) (.step (.after (.name "k") true))
                    (.assign (.at (.at (.name "f") (.name "i")) (.name "j")) .plus (.between .times (.at (.at (.name "e") (.name "i")) (.name "k")) (.at (.name "Signs4x4") (.between .plus (.between .times (.num 4) (.name "k")) (.name "j")))))]))]],
        .branch (.between .ge (.name "qP") (.num 36))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
              (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.name "dcY") (.name "i")) (.name "j")) .is (.between .left (.paren (.between .times (.at (.at (.name "f") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "qP") (.num 6), .num 0, .num 0]))) (.paren (.between .minus (.between .over (.name "qP") (.num 6)) (.num 6))))]))])
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
              (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.name "dcY") (.name "i")) (.name "j")) .is (.between .right (.paren (.between .plus (.between .times (.at (.at (.name "f") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "qP") (.num 6), .num 0, .num 0])) (.paren (.between .left (.num 1) (.paren (.between .minus (.num 5) (.between .over (.name "qP") (.num 6)))))))) (.paren (.between .minus (.num 6) (.between .over (.name "qP") (.num 6)))))]))])]) .skip]

/-- H264 8.5.11, from its words. -/
def process_8_5_11 : Function where
  name := "process_8_5_11"
  «section» := "8.5.11"
  parameters := ["c"]
  body := [
    .assign (.name "bitDepth") .is (.name "BitDepth_C"),
    .assign (.name "qP") .is (.name "QPprime_C"),
    .branch (.between .eq (.name "TransformBypassModeFlag") (.num 1))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.paren (.between .over (.name "MbHeightC") (.num 4))) (.num 1))) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.paren (.between .over (.name "MbWidthC") (.num 4))) (.num 1))) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "dcC") (.name "i")) (.name "j")) .is (.at (.at (.name "c") (.name "i")) (.name "j"))]))])
      (.block [
        .invoke "process_8_5_11_1" [.name "bitDepth", .name "c"] [{ name := some "f", to := .name "f", merged := false }],
        .invoke "process_8_5_11_2" [.name "bitDepth", .name "qP", .name "f"] [{ name := some "dcC", to := .name "dcC", merged := false }]])]

/-- H264 8.5.11.1, from its words. -/
def process_8_5_11_1 : Function where
  name := "process_8_5_11_1"
  «section» := "8.5.11.1"
  parameters := ["bitDepth", "c"]
  body := [
    .branch (.between .eq (.name "ChromaArrayType") (.num 1))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.at (.name "f") (.num 0)) (.name "i")) .is (.between .plus (.between .plus (.at (.at (.name "c") (.num 0)) (.num 0)) (.at (.at (.name "c") (.num 1)) (.num 0))) (.between .times (.paren (.between .minus (.num 1) (.between .times (.num 2) (.name "i")))) (.paren (.between .plus (.at (.at (.name "c") (.num 0)) (.num 1)) (.at (.at (.name "c") (.num 1)) (.num 1)))))),
            .assign (.at (.at (.name "f") (.num 1)) (.name "i")) .is (.between .plus (.between .minus (.at (.at (.name "c") (.num 0)) (.num 0)) (.at (.at (.name "c") (.num 1)) (.num 0))) (.between .times (.paren (.between .minus (.num 1) (.between .times (.num 2) (.name "i")))) (.paren (.between .minus (.at (.at (.name "c") (.num 0)) (.num 1)) (.at (.at (.name "c") (.num 1)) (.num 1))))))])])
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 4)) (.step (.after (.name "i") true))
          (.block [
            .assign (.name "left") .is (.num 0),
            .assign (.name "right") .is (.num 0),
            .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.num 4)) (.step (.after (.name "k") true))
              (.block [
                .assign (.name "left") .plus (.between .times (.at (.name "Signs4x4") (.between .plus (.between .times (.num 4) (.name "i")) (.name "k"))) (.at (.at (.name "c") (.name "k")) (.num 0))),
                .assign (.name "right") .plus (.between .times (.at (.name "Signs4x4") (.between .plus (.between .times (.num 4) (.name "i")) (.name "k"))) (.at (.at (.name "c") (.name "k")) (.num 1)))]),
            .assign (.at (.at (.name "f") (.name "i")) (.num 0)) .is (.between .plus (.name "left") (.name "right")),
            .assign (.at (.at (.name "f") (.name "i")) (.num 1)) .is (.between .minus (.name "left") (.name "right"))])])]

/-- H264 8.5.11.2, from its words. -/
def process_8_5_11_2 : Function where
  name := "process_8_5_11_2"
  «section» := "8.5.11.2"
  parameters := ["bitDepth", "qP", "f"]
  body := [
    .branch (.between .eq (.name "ChromaArrayType") (.num 1))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "dcC") (.name "i")) (.name "j")) .is (.between .right (.paren (.between .left (.paren (.between .times (.at (.at (.name "f") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "qP") (.num 6), .num 0, .num 0]))) (.paren (.between .over (.name "qP") (.num 6))))) (.num 5))]))])
      (.block [
        .assign (.name "qP_DC") .is (.between .plus (.name "qP") (.num 3)),
        .branch (.between .ge (.name "qP_DC") (.num 36))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
              (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.name "dcC") (.name "i")) (.name "j")) .is (.paren (.between .left (.paren (.between .times (.at (.at (.name "f") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "qP_DC") (.num 6), .num 0, .num 0]))) (.between .minus (.paren (.between .over (.name "qP_DC") (.num 6))) (.num 6))))]))])
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
              (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.name "dcC") (.name "i")) (.name "j")) .is (.between .right (.paren (.between .plus (.between .times (.at (.at (.name "f") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "qP_DC") (.num 6), .num 0, .num 0])) (.paren (.between .left (.num 1) (.paren (.between .minus (.num 5) (.between .over (.name "qP_DC") (.num 6)))))))) (.paren (.between .minus (.num 6) (.between .over (.name "qP_DC") (.num 6)))))]))])])]

/-- H264 8.5.12, from its words. -/
def process_8_5_12 : Function where
  name := "process_8_5_12"
  «section» := "8.5.12"
  parameters := ["c"]
  body := [
    .branch (.between .eq (.name "Component") (.num 0))
      (.block [
        .assign (.name "bitDepth") .is (.name "BitDepth_Y")])
      (.block [
        .assign (.name "bitDepth") .is (.name "BitDepth_C")]),
    .branch (.between .or (.paren (.between .eq (.name "mb_type") (.name "SiMacroblock"))) (.paren (.between .eq (.call "IsInterInSp" [.name "CurrMbAddr"]) (.num 1))))
      (.block [
        .assign (.name "sMbFlag") .is (.num 1)])
      (.block [
        .assign (.name "sMbFlag") .is (.num 0)]),
    .branch (.between .and (.between .eq (.name "Component") (.num 0)) (.between .eq (.name "sMbFlag") (.num 0)))
      (.block [
        .assign (.name "qP") .is (.name "QPprime_Y")])
      (.branch (.between .and (.between .eq (.name "Component") (.num 0)) (.between .eq (.name "sMbFlag") (.num 1)))
        (.block [
          .assign (.name "qP") .is (.name "QS_Y")])
        (.branch (.between .and (.between .gt (.name "Component") (.num 0)) (.between .eq (.name "sMbFlag") (.num 0)))
          (.block [
            .assign (.name "qP") .is (.name "QPprime_C")])
          (.block [
            .assign (.name "qP") .is (.name "QS_C")]))),
    .branch (.between .eq (.name "TransformBypassModeFlag") (.num 1))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "r") (.name "i")) (.name "j")) .is (.at (.at (.name "c") (.name "i")) (.name "j"))]))])
      (.block [
        .invoke "process_8_5_12_1" [.name "bitDepth", .name "qP", .name "c"] [{ name := some "d", to := .name "d", merged := false }],
        .invoke "process_8_5_12_2" [.name "bitDepth", .name "d"] [{ name := some "r", to := .name "r", merged := false }]])]

/-- H264 8.5.12.1, from its words. -/
def process_8_5_12_1 : Function where
  name := "process_8_5_12_1"
  «section» := "8.5.12.1"
  parameters := ["bitDepth", "qP", "c"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
          (.block [
            .branch (.between .and (.between .and (.between .eq (.name "i") (.num 0)) (.between .eq (.name "j") (.num 0))) (.between .eq (.call "HasOwnDc" []) (.num 1)))
              (.block [
                .assign (.at (.at (.name "d") (.num 0)) (.num 0)) .is (.at (.at (.name "c") (.num 0)) (.num 0))])
              (.block [
                .branch (.between .ge (.name "qP") (.num 24))
                  (.block [
                    .block [
                      .assign (.at (.at (.name "d") (.name "i")) (.name "j")) .is (.between .left (.paren (.between .times (.at (.at (.name "c") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "qP") (.num 6), .name "i", .name "j"]))) (.paren (.between .minus (.between .over (.name "qP") (.num 6)) (.num 4))))]])
                  (.block [
                    .block [
                      .assign (.at (.at (.name "d") (.name "i")) (.name "j")) .is (.between .right (.paren (.between .plus (.between .times (.at (.at (.name "c") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "qP") (.num 6), .name "i", .name "j"])) (.paren (.between .left (.num 1) (.paren (.between .minus (.num 3) (.between .over (.name "qP") (.num 6)))))))) (.paren (.between .minus (.num 4) (.between .over (.name "qP") (.num 6)))))]])])])])]

/-- H264 8.5.12.2, from its words. -/
def process_8_5_12_2 : Function where
  name := "process_8_5_12_2"
  «section» := "8.5.12.2"
  parameters := ["bitDepth", "d"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 0)) .is (.between .plus (.at (.at (.name "d") (.name "i")) (.num 0)) (.at (.at (.name "d") (.name "i")) (.num 2)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 1)) .is (.between .minus (.at (.at (.name "d") (.name "i")) (.num 0)) (.at (.at (.name "d") (.name "i")) (.num 2)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 2)) .is (.between .minus (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 1)) (.num 1))) (.at (.at (.name "d") (.name "i")) (.num 3)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 3)) .is (.between .plus (.at (.at (.name "d") (.name "i")) (.num 1)) (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 3)) (.num 1))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 0)) .is (.between .plus (.at (.at (.name "e") (.name "i")) (.num 0)) (.at (.at (.name "e") (.name "i")) (.num 3)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 1)) .is (.between .plus (.at (.at (.name "e") (.name "i")) (.num 1)) (.at (.at (.name "e") (.name "i")) (.num 2)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 2)) .is (.between .minus (.at (.at (.name "e") (.name "i")) (.num 1)) (.at (.at (.name "e") (.name "i")) (.num 2)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 3)) .is (.between .minus (.at (.at (.name "e") (.name "i")) (.num 0)) (.at (.at (.name "e") (.name "i")) (.num 3)))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "g") (.num 0)) (.name "j")) .is (.between .plus (.at (.at (.name "f") (.num 0)) (.name "j")) (.at (.at (.name "f") (.num 2)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "g") (.num 1)) (.name "j")) .is (.between .minus (.at (.at (.name "f") (.num 0)) (.name "j")) (.at (.at (.name "f") (.num 2)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "g") (.num 2)) (.name "j")) .is (.between .minus (.paren (.between .right (.at (.at (.name "f") (.num 1)) (.name "j")) (.num 1))) (.at (.at (.name "f") (.num 3)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "g") (.num 3)) (.name "j")) .is (.between .plus (.at (.at (.name "f") (.num 1)) (.name "j")) (.paren (.between .right (.at (.at (.name "f") (.num 3)) (.name "j")) (.num 1))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 0)) (.name "j")) .is (.between .plus (.at (.at (.name "g") (.num 0)) (.name "j")) (.at (.at (.name "g") (.num 3)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 1)) (.name "j")) .is (.between .plus (.at (.at (.name "g") (.num 1)) (.name "j")) (.at (.at (.name "g") (.num 2)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 2)) (.name "j")) .is (.between .minus (.at (.at (.name "g") (.num 1)) (.name "j")) (.at (.at (.name "g") (.num 2)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 3)) (.name "j")) .is (.between .minus (.at (.at (.name "g") (.num 0)) (.name "j")) (.at (.at (.name "g") (.num 3)) (.name "j")))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "r") (.name "i")) (.name "j")) .is (.between .right (.paren (.between .plus (.at (.at (.name "h") (.name "i")) (.name "j")) (.paren (.between .left (.num 1) (.paren (.num 5)))))) (.num 6))]))]

/-- H264 8.5.13, from its words. -/
def process_8_5_13 : Function where
  name := "process_8_5_13"
  «section» := "8.5.13"
  parameters := ["c"]
  body := [
    .branch (.between .eq (.name "Component") (.num 0))
      (.block [
        .assign (.name "bitDepth") .is (.name "BitDepth_Y"),
        .assign (.name "qP") .is (.name "QPprime_Y")])
      (.block [
        .assign (.name "bitDepth") .is (.name "BitDepth_C"),
        .assign (.name "qP") .is (.name "QPprime_C")]),
    .branch (.between .eq (.name "TransformBypassModeFlag") (.num 1))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "r") (.name "i")) (.name "j")) .is (.at (.at (.name "c") (.name "i")) (.name "j"))]))])
      (.block [
        .invoke "process_8_5_13_1" [.name "bitDepth", .name "qP", .name "c"] [{ name := some "d", to := .name "d", merged := false }],
        .invoke "process_8_5_13_2" [.name "bitDepth", .name "d"] [{ name := some "r", to := .name "r", merged := false }]])]

/-- H264 8.5.13.1, from its words. -/
def process_8_5_13_1 : Function where
  name := "process_8_5_13_1"
  «section» := "8.5.13.1"
  parameters := ["bitDepth", "qP", "c"]
  body := [
    .branch (.between .ge (.name "qP") (.num 36))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "d") (.name "i")) (.name "j")) .is (.between .left (.paren (.between .times (.at (.at (.name "c") (.name "i")) (.name "j")) (.call "LevelScale8x8" [.between .mod (.name "qP") (.num 6), .name "i", .name "j"]))) (.paren (.between .minus (.between .over (.name "qP") (.num 6)) (.num 6))))]))])
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "d") (.name "i")) (.name "j")) .is (.between .right (.paren (.between .plus (.between .times (.at (.at (.name "c") (.name "i")) (.name "j")) (.call "LevelScale8x8" [.between .mod (.name "qP") (.num 6), .name "i", .name "j"])) (.paren (.between .left (.num 1) (.paren (.between .minus (.num 5) (.between .over (.name "qP") (.num 6)))))))) (.paren (.between .minus (.num 6) (.between .over (.name "qP") (.num 6)))))]))])]

/-- H264 8.5.13.2, from its words. -/
def process_8_5_13_2 : Function where
  name := "process_8_5_13_2"
  «section» := "8.5.13.2"
  parameters := ["bitDepth", "d"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 0)) .is (.between .plus (.at (.at (.name "d") (.name "i")) (.num 0)) (.at (.at (.name "d") (.name "i")) (.num 4)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 1)) .is (.between .minus (.between .minus (.between .plus (.before .minus (.at (.at (.name "d") (.name "i")) (.num 3))) (.at (.at (.name "d") (.name "i")) (.num 5))) (.at (.at (.name "d") (.name "i")) (.num 7))) (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 7)) (.num 1))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 2)) .is (.between .minus (.at (.at (.name "d") (.name "i")) (.num 0)) (.at (.at (.name "d") (.name "i")) (.num 4)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 3)) .is (.between .minus (.between .minus (.between .plus (.at (.at (.name "d") (.name "i")) (.num 1)) (.at (.at (.name "d") (.name "i")) (.num 7))) (.at (.at (.name "d") (.name "i")) (.num 3))) (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 3)) (.num 1))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 4)) .is (.between .minus (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 2)) (.num 1))) (.at (.at (.name "d") (.name "i")) (.num 6)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 5)) .is (.between .plus (.between .plus (.between .plus (.before .minus (.at (.at (.name "d") (.name "i")) (.num 1))) (.at (.at (.name "d") (.name "i")) (.num 7))) (.at (.at (.name "d") (.name "i")) (.num 5))) (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 5)) (.num 1))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 6)) .is (.between .plus (.at (.at (.name "d") (.name "i")) (.num 2)) (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 6)) (.num 1))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 7)) .is (.between .plus (.between .plus (.between .plus (.at (.at (.name "d") (.name "i")) (.num 3)) (.at (.at (.name "d") (.name "i")) (.num 5))) (.at (.at (.name "d") (.name "i")) (.num 1))) (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 1)) (.num 1))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 0)) .is (.between .plus (.at (.at (.name "e") (.name "i")) (.num 0)) (.at (.at (.name "e") (.name "i")) (.num 6)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 1)) .is (.between .plus (.at (.at (.name "e") (.name "i")) (.num 1)) (.paren (.between .right (.at (.at (.name "e") (.name "i")) (.num 7)) (.num 2))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 2)) .is (.between .plus (.at (.at (.name "e") (.name "i")) (.num 2)) (.at (.at (.name "e") (.name "i")) (.num 4)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 3)) .is (.between .plus (.at (.at (.name "e") (.name "i")) (.num 3)) (.paren (.between .right (.at (.at (.name "e") (.name "i")) (.num 5)) (.num 2))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 4)) .is (.between .minus (.at (.at (.name "e") (.name "i")) (.num 2)) (.at (.at (.name "e") (.name "i")) (.num 4)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 5)) .is (.between .minus (.paren (.between .right (.at (.at (.name "e") (.name "i")) (.num 3)) (.num 2))) (.at (.at (.name "e") (.name "i")) (.num 5)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 6)) .is (.between .minus (.at (.at (.name "e") (.name "i")) (.num 0)) (.at (.at (.name "e") (.name "i")) (.num 6)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 7)) .is (.between .minus (.at (.at (.name "e") (.name "i")) (.num 7)) (.paren (.between .right (.at (.at (.name "e") (.name "i")) (.num 1)) (.num 2))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 0)) .is (.between .plus (.at (.at (.name "f") (.name "i")) (.num 0)) (.at (.at (.name "f") (.name "i")) (.num 7)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 1)) .is (.between .plus (.at (.at (.name "f") (.name "i")) (.num 2)) (.at (.at (.name "f") (.name "i")) (.num 5)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 2)) .is (.between .plus (.at (.at (.name "f") (.name "i")) (.num 4)) (.at (.at (.name "f") (.name "i")) (.num 3)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 3)) .is (.between .plus (.at (.at (.name "f") (.name "i")) (.num 6)) (.at (.at (.name "f") (.name "i")) (.num 1)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 4)) .is (.between .minus (.at (.at (.name "f") (.name "i")) (.num 6)) (.at (.at (.name "f") (.name "i")) (.num 1)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 5)) .is (.between .minus (.at (.at (.name "f") (.name "i")) (.num 4)) (.at (.at (.name "f") (.name "i")) (.num 3)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 6)) .is (.between .minus (.at (.at (.name "f") (.name "i")) (.num 2)) (.at (.at (.name "f") (.name "i")) (.num 5)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 7)) .is (.between .minus (.at (.at (.name "f") (.name "i")) (.num 0)) (.at (.at (.name "f") (.name "i")) (.num 7)))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 0)) (.name "j")) .is (.between .plus (.at (.at (.name "g") (.num 0)) (.name "j")) (.at (.at (.name "g") (.num 4)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 1)) (.name "j")) .is (.between .minus (.between .minus (.between .plus (.before .minus (.at (.at (.name "g") (.num 3)) (.name "j"))) (.at (.at (.name "g") (.num 5)) (.name "j"))) (.at (.at (.name "g") (.num 7)) (.name "j"))) (.paren (.between .right (.at (.at (.name "g") (.num 7)) (.name "j")) (.num 1))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 2)) (.name "j")) .is (.between .minus (.at (.at (.name "g") (.num 0)) (.name "j")) (.at (.at (.name "g") (.num 4)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 3)) (.name "j")) .is (.between .minus (.between .minus (.between .plus (.at (.at (.name "g") (.num 1)) (.name "j")) (.at (.at (.name "g") (.num 7)) (.name "j"))) (.at (.at (.name "g") (.num 3)) (.name "j"))) (.paren (.between .right (.at (.at (.name "g") (.num 3)) (.name "j")) (.num 1))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 4)) (.name "j")) .is (.between .minus (.paren (.between .right (.at (.at (.name "g") (.num 2)) (.name "j")) (.num 1))) (.at (.at (.name "g") (.num 6)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 5)) (.name "j")) .is (.between .plus (.between .plus (.between .plus (.before .minus (.at (.at (.name "g") (.num 1)) (.name "j"))) (.at (.at (.name "g") (.num 7)) (.name "j"))) (.at (.at (.name "g") (.num 5)) (.name "j"))) (.paren (.between .right (.at (.at (.name "g") (.num 5)) (.name "j")) (.num 1))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 6)) (.name "j")) .is (.between .plus (.at (.at (.name "g") (.num 2)) (.name "j")) (.paren (.between .right (.at (.at (.name "g") (.num 6)) (.name "j")) (.num 1))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 7)) (.name "j")) .is (.between .plus (.between .plus (.between .plus (.at (.at (.name "g") (.num 3)) (.name "j")) (.at (.at (.name "g") (.num 5)) (.name "j"))) (.at (.at (.name "g") (.num 1)) (.name "j"))) (.paren (.between .right (.at (.at (.name "g") (.num 1)) (.name "j")) (.num 1))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 0)) (.name "j")) .is (.between .plus (.at (.at (.name "h") (.num 0)) (.name "j")) (.at (.at (.name "h") (.num 6)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 1)) (.name "j")) .is (.between .plus (.at (.at (.name "h") (.num 1)) (.name "j")) (.paren (.between .right (.at (.at (.name "h") (.num 7)) (.name "j")) (.num 2))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 2)) (.name "j")) .is (.between .plus (.at (.at (.name "h") (.num 2)) (.name "j")) (.at (.at (.name "h") (.num 4)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 3)) (.name "j")) .is (.between .plus (.at (.at (.name "h") (.num 3)) (.name "j")) (.paren (.between .right (.at (.at (.name "h") (.num 5)) (.name "j")) (.num 2))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 4)) (.name "j")) .is (.between .minus (.at (.at (.name "h") (.num 2)) (.name "j")) (.at (.at (.name "h") (.num 4)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 5)) (.name "j")) .is (.between .minus (.paren (.between .right (.at (.at (.name "h") (.num 3)) (.name "j")) (.num 2))) (.at (.at (.name "h") (.num 5)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 6)) (.name "j")) .is (.between .minus (.at (.at (.name "h") (.num 0)) (.name "j")) (.at (.at (.name "h") (.num 6)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 7)) (.name "j")) .is (.between .minus (.at (.at (.name "h") (.num 7)) (.name "j")) (.paren (.between .right (.at (.at (.name "h") (.num 1)) (.name "j")) (.num 2))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 0)) (.name "j")) .is (.between .plus (.at (.at (.name "k") (.num 0)) (.name "j")) (.at (.at (.name "k") (.num 7)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 1)) (.name "j")) .is (.between .plus (.at (.at (.name "k") (.num 2)) (.name "j")) (.at (.at (.name "k") (.num 5)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 2)) (.name "j")) .is (.between .plus (.at (.at (.name "k") (.num 4)) (.name "j")) (.at (.at (.name "k") (.num 3)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 3)) (.name "j")) .is (.between .plus (.at (.at (.name "k") (.num 6)) (.name "j")) (.at (.at (.name "k") (.num 1)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 4)) (.name "j")) .is (.between .minus (.at (.at (.name "k") (.num 6)) (.name "j")) (.at (.at (.name "k") (.num 1)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 5)) (.name "j")) .is (.between .minus (.at (.at (.name "k") (.num 4)) (.name "j")) (.at (.at (.name "k") (.num 3)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 6)) (.name "j")) .is (.between .minus (.at (.at (.name "k") (.num 2)) (.name "j")) (.at (.at (.name "k") (.num 5)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 7)) (.name "j")) .is (.between .minus (.at (.at (.name "k") (.num 0)) (.name "j")) (.at (.at (.name "k") (.num 7)) (.name "j")))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "r") (.name "i")) (.name "j")) .is (.between .right (.paren (.between .plus (.at (.at (.name "m") (.name "i")) (.name "j")) (.paren (.between .left (.num 1) (.paren (.num 5)))))) (.num 6))]))]

/-- H264 8.5.14, from its words. -/
def process_8_5_14 : Function where
  name := "process_8_5_14"
  «section» := "8.5.14"
  parameters := ["u", "blkSize", "blkIdx"]
  body := [
    .invoke "process_6_4_1" [.name "CurrMbAddr"] [{ name := some "x", to := .name "xP", merged := false }, { name := some "y", to := .name "yP", merged := false }],
    .branch (.between .eq (.name "Component") (.num 0))
      (.block [
        .branch (.between .eq (.name "blkSize") (.num 16))
          (.block [
            .assign (.name "xO") .is (.num 0),
            .assign (.name "yO") .is (.num 0),
            .assign (.name "nE") .is (.num 16)])
          (.branch (.between .eq (.name "blkSize") (.num 4))
            (.block [
              .invoke "process_6_4_3" [.name "blkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }],
              .assign (.name "nE") .is (.num 4)])
            (.block [
              .invoke "process_6_4_5" [.name "blkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }],
              .assign (.name "nE") .is (.num 8)])),
        .branch (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 1)))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "nE") (.num 1))) (.step (.after (.name "i") true))
              (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "nE") (.num 1))) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.at (.name "Sprime") (.num 0)) (.between .plus (.between .plus (.name "xP") (.name "xO")) (.name "j"))) (.between .plus (.name "yP") (.between .times (.num 2) (.paren (.between .plus (.name "yO") (.name "i")))))) .is (.at (.at (.name "u") (.name "i")) (.name "j"))]))])
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "nE") (.num 1))) (.step (.after (.name "i") true))
              (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "nE") (.num 1))) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.at (.name "Sprime") (.num 0)) (.between .plus (.between .plus (.name "xP") (.name "xO")) (.name "j"))) (.between .plus (.between .plus (.name "yP") (.name "yO")) (.name "i"))) .is (.at (.at (.name "u") (.name "i")) (.name "j"))]))])]) .skip,
    .branch (.between .gt (.name "Component") (.num 0))
      (.block [
        .assign (.name "C") .is (.name "Component"),
        .branch (.between .eq (.name "blkSize") (.num 16))
          (.block [
            .assign (.name "nW") .is (.name "MbWidthC"),
            .assign (.name "nH") .is (.name "MbHeightC"),
            .assign (.name "xO") .is (.num 0),
            .assign (.name "yO") .is (.num 0)])
          (.branch (.between .eq (.name "blkSize") (.num 4))
            (.block [
              .assign (.name "nW") .is (.num 4),
              .assign (.name "nH") .is (.num 4),
              .branch (.paren (.between .or (.between .eq (.name "ChromaArrayType") (.num 1)) (.between .eq (.name "ChromaArrayType") (.num 2))))
                (.block [
                  .invoke "process_6_4_7" [.name "blkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }]])
                (.block [
                  .invoke "process_6_4_3" [.name "blkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }]])])
            (.block [
              .assign (.name "nW") .is (.num 8),
              .assign (.name "nH") .is (.num 8),
              .invoke "process_6_4_5" [.name "blkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }]])),
        .branch (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 1)))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "nH") (.num 1))) (.step (.after (.name "i") true))
              (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "nW") (.num 1))) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.at (.name "Sprime") (.name "C")) (.between .plus (.between .plus (.paren (.between .over (.name "xP") (.name "SubWidthC"))) (.name "xO")) (.name "j"))) (.between .plus (.paren (.between .over (.paren (.between .minus (.between .plus (.name "yP") (.name "SubHeightC")) (.num 1))) (.name "SubHeightC"))) (.between .times (.num 2) (.paren (.between .plus (.name "yO") (.name "i")))))) .is (.at (.at (.name "u") (.name "i")) (.name "j"))]))])
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "nH") (.num 1))) (.step (.after (.name "i") true))
              (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "nW") (.num 1))) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.at (.name "Sprime") (.name "C")) (.between .plus (.between .plus (.paren (.between .over (.name "xP") (.name "SubWidthC"))) (.name "xO")) (.name "j"))) (.between .plus (.between .plus (.paren (.between .over (.name "yP") (.name "SubHeightC"))) (.name "yO")) (.name "i"))) .is (.at (.at (.name "u") (.name "i")) (.name "j"))]))])]) .skip]

/-- H264 8.5.15, from its words. -/
def process_8_5_15 : Function where
  name := "process_8_5_15"
  «section» := "8.5.15"
  parameters := ["nW", "nH", "horPredFlag", "r"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "nH") (.num 1))) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "nW") (.num 1))) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "f") (.name "i")) (.name "j")) .is (.at (.at (.name "r") (.name "i")) (.name "j"))])),
    .branch (.between .eq (.name "horPredFlag") (.num 0))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "nW")) (.step (.after (.name "j") true))
          (.forLoop (.assign (.name "i") .is (.num 1)) (.between .lt (.name "i") (.name "nH")) (.step (.after (.name "i") true))
            (.assign (.at (.at (.name "r") (.name "i")) (.name "j")) .is (.between .plus (.at (.at (.name "r") (.between .minus (.name "i") (.num 1))) (.name "j")) (.at (.at (.name "f") (.name "i")) (.name "j")))))])
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "nH")) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 1)) (.between .lt (.name "j") (.name "nW")) (.step (.after (.name "j") true))
            (.assign (.at (.at (.name "r") (.name "i")) (.name "j")) .is (.between .plus (.at (.at (.name "r") (.name "i")) (.between .minus (.name "j") (.num 1))) (.at (.at (.name "f") (.name "i")) (.name "j")))))])]

/-- H264 8.5.6, from the rows of its tables. -/
def ZigZag4x4 : Table where
  name := "ZigZag4x4"
  «section» := "8.5.6"
  sizes := [.num 16]
  values := .numbers [16] 4 (0) [
    0xfea9db83c7426510]

/-- H264 8.5.6, from the rows of its tables. -/
def FieldScan4x4 : Table where
  name := "FieldScan4x4"
  «section» := "8.5.6"
  sizes := [.num 16]
  values := .numbers [16] 4 (0) [
    0xfb74ea63d951c820]

/-- H264 8.5.7, from the rows of its tables. -/
def ZigZag8x8 : Table where
  name := "ZigZag8x8"
  «section» := "8.5.7"
  sizes := [.num 64]
  values := .numbers [64] 6 (0) [
    0xffeeb9c70923f7be32be5895f37cee9a1594db4b678174cad6ca1f6122c9ae979944c203a9d69034710271b3ce185040]

/-- H264 8.5.7, from the rows of its tables. -/
def FieldScan8x8 : Table where
  name := "FieldScan8x8"
  «section» := "8.5.7"
  sizes := [.num 64]
  values := .numbers [64] 6 (0) [
    0xff9cab8db4ccfb8c6a89a48bf77c2985944af36be8818346ef3b24714245eae9df5d01c2d6d95d54e101d267963c80c0]

/-- H264 8.5.4, from the rows of its tables. -/
def RasterOfDc : Table where
  name := "RasterOfDc"
  «section» := "8.5.4"
  sizes := [.num 8]
  values := .numbers [8] 3 (0) [
    0xf33a50]

/-- H264 8.5.8, from the rows of its tables. -/
def QpOfIndex : Table where
  name := "QpOfIndex"
  «section» := "8.5.8"
  sizes := [.num 22]
  values := .numbers [22] 4 (29) [
    0xaaaa999888776655433210]

/-- H264 8.5.9, from the rows of its tables. -/
def Norms4x4 : Table where
  name := "Norms4x4"
  «section» := "8.5.9"
  sizes := [.num 18]
  values := .numbers [18] 5 (10) [
    0x1b3429e64348650c8808cc0]

/-- H264 8.5.9, from the rows of its tables. -/
def Norms8x8 : Table where
  name := "Norms8x8"
  «section» := "8.5.9"
  sizes := [.num 36]
  values := .numbers [36] 6 (18) [
    0x65c42839251632128e3d121b1ca34f19814820a0d104418704e002]

/-- H264 8.5.10, from the rows of its tables. -/
def Signs4x4 : Table where
  name := "Signs4x4"
  «section» := "8.5.10"
  sizes := [.num 16]
  values := .numbers [16] 2 (-1) [
    0x22820aaa]

end Codecs.H264
