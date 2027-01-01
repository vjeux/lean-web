-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 8.6 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 8.6, from its words. -/
def IsInterInSp : Function where
  name := "IsInterInSp"
  «section» := "8.6"
  parameters := ["address"]
  body := [
    .give (some (.between .and (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 3)) (.call "MbIsInter" [.name "address"])))]

/-- H264 8.6.1, from its words. -/
def IsPrimary : Function where
  name := "IsPrimary"
  «section» := "8.6.1"
  parameters := []
  body := [
    .give (some (.between .and (.call "IsInterInSp" [.name "CurrMbAddr"]) (.before .not (.name "sp_for_switch_flag"))))]

/-- H264 8.6.1.1, from its words. -/
def predicted_block : Function where
  name := "predicted_block"
  «section» := "8.6.1.1"
  parameters := ["own", "plane", "x", "y"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 4)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 4)) (.step (.after (.name "j") true))
        (.assign (.at (.at (.name "own") (.name "i")) (.name "j")) .is (.at (.at (.at (.name "pred_C") (.name "plane")) (.between .plus (.name "x") (.name "j"))) (.between .plus (.name "y") (.name "i")))))]

/-- H264 8.6.1.1, from its words. -/
def transform_block : Function where
  name := "transform_block"
  «section» := "8.6.1.1"
  parameters := ["own", "to"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 4)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 4)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "half") (.name "i")) (.name "j")) .is (.num 0),
          .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.num 4)) (.step (.after (.name "k") true))
            (.assign (.at (.at (.name "half") (.name "i")) (.name "j")) .plus (.between .times (.at (.name "ForwardSigns") (.between .plus (.between .times (.num 4) (.name "i")) (.name "k"))) (.at (.at (.name "own") (.name "k")) (.name "j"))))])),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 4)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 4)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "to") (.name "i")) (.name "j")) .is (.num 0),
          .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.num 4)) (.step (.after (.name "k") true))
            (.assign (.at (.at (.name "to") (.name "i")) (.name "j")) .plus (.between .times (.at (.at (.name "half") (.name "i")) (.name "k")) (.at (.name "ForwardSigns") (.between .plus (.between .times (.num 4) (.name "j")) (.name "k")))))]))]

/-- H264 8.6.1.1, from its words. -/
def A_ij : Function where
  name := "A_ij"
  «section» := "8.6.1.1"
  parameters := ["i", "j"]
  body := [
    .give (some (.choice (.between .and (.between .eq (.between .mod (.name "i") (.num 2)) (.num 0)) (.between .eq (.between .mod (.name "j") (.num 2)) (.num 0))) (.num 16) (.choice (.between .and (.between .eq (.between .mod (.name "i") (.num 2)) (.num 1)) (.between .eq (.between .mod (.name "j") (.num 2)) (.num 1))) (.num 25) (.num 20))))]

/-- H264 8.6.1.1, from its words. -/
def LevelScale2 : Function where
  name := "LevelScale2"
  «section» := "8.6.1.1"
  parameters := ["m", "i", "j"]
  body := [
    .give (some (.at (.name "w") (.between .plus (.between .times (.num 3) (.name "m")) (.paren (.choice (.between .and (.between .eq (.between .mod (.name "i") (.num 2)) (.num 0)) (.between .eq (.between .mod (.name "j") (.num 2)) (.num 0))) (.num 0) (.choice (.between .and (.between .eq (.between .mod (.name "i") (.num 2)) (.num 1)) (.between .eq (.between .mod (.name "j") (.num 2)) (.num 1))) (.num 1) (.num 2)))))))]

/-- H264 8.6.1.2, from its words. -/
def begin_chroma : Function where
  name := "begin_chroma"
  «section» := "8.6.1.2"
  parameters := ["number"]
  body := [
    .assign (.name "Component") .is (.between .plus (.num 1) (.name "number")),
    .step (.call "process_8_5_8" []),
    .step (.call "process_8_5_9" [])]

/-- H264 8.6.1.2, from its words. -/
def transform_twice : Function where
  name := "transform_twice"
  «section» := "8.6.1.2"
  parameters := ["a", "b", "c", "d", "to"]
  body := [
    .assign (.at (.at (.name "to") (.num 0)) (.num 0)) .is (.between .plus (.between .plus (.name "a") (.name "b")) (.paren (.between .plus (.name "c") (.name "d")))),
    .assign (.at (.at (.name "to") (.num 0)) (.num 1)) .is (.between .plus (.between .minus (.name "a") (.name "b")) (.paren (.between .minus (.name "c") (.name "d")))),
    .assign (.at (.at (.name "to") (.num 1)) (.num 0)) .is (.between .minus (.between .plus (.name "a") (.name "b")) (.paren (.between .plus (.name "c") (.name "d")))),
    .assign (.at (.at (.name "to") (.num 1)) (.num 1)) .is (.between .minus (.between .minus (.name "a") (.name "b")) (.paren (.between .minus (.name "c") (.name "d"))))]

/-- H264 8.6.2, from its words. -/
def IsSwitching : Function where
  name := "IsSwitching"
  «section» := "8.6.2"
  parameters := []
  body := [
    .give (some (.between .or (.between .eq (.name "mb_type") (.name "SiMacroblock")) (.between .and (.call "IsInterInSp" [.name "CurrMbAddr"]) (.name "sp_for_switch_flag"))))]

/-- H264 8.6, from its words. -/
def process_8_6 : Function where
  name := "process_8_6"
  «section» := "8.6"
  parameters := []
  body := [
    .step (.call "section 8.6, 10" []),
    .step (.call "section 8.6, 11" [])]

/-- H264 8.6.1, from its words. -/
def process_8_6_1 : Function where
  name := "process_8_6_1"
  «section» := "8.6.1"
  parameters := []
  body := []

/-- H264 8.6.1.1, from its words. -/
def process_8_6_1_1 : Function where
  name := "process_8_6_1_1"
  «section» := "8.6.1.1"
  parameters := ["luma4x4BlkIdx"]
  body := [
    .invoke "process_6_4_3" [.name "luma4x4BlkIdx"] [{ name := some "x", to := .name "x", merged := false }, { name := some "y", to := .name "y", merged := false }],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "p") (.name "i")) (.name "j")) .is (.at (.at (.at (.name "pred_C") (.num 0)) (.between .plus (.name "x") (.name "j"))) (.between .plus (.name "y") (.name "i")))])),
    .step (.call "transform_block" [.name "p", .name "c_p"]),
    .invoke "process_8_5_6" [.at (.at (.name "Level4x4_C") (.num 0)) (.name "luma4x4BlkIdx"), .num 0] [{ name := some "c", to := .name "c_r", merged := false }],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "c_s") (.name "i")) (.name "j")) .is (.between .plus (.at (.at (.name "c_p") (.name "i")) (.name "j")) (.paren (.between .right (.paren (.between .left (.paren (.between .times (.between .times (.at (.at (.name "c_r") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "QP_Y") (.num 6), .name "i", .name "j"])) (.call "A_ij" [.name "i", .name "j"]))) (.paren (.between .over (.name "QP_Y") (.num 6))))) (.num 10))))])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "c") (.name "i")) (.name "j")) .is (.between .times (.call "Sign" [.at (.at (.name "c_s") (.name "i")) (.name "j")]) (.paren (.between .right (.paren (.between .plus (.between .times (.call "Abs" [.at (.at (.name "c_s") (.name "i")) (.name "j")]) (.call "LevelScale2" [.between .mod (.name "QS_Y") (.num 6), .name "i", .name "j"])) (.paren (.between .left (.num 1) (.paren (.between .plus (.num 14) (.between .over (.name "QS_Y") (.num 6)))))))) (.paren (.between .plus (.num 15) (.between .over (.name "QS_Y") (.num 6)))))))])]),
    .invoke "process_8_5_12" [.name "c"] [{ name := some "r", to := .name "r", merged := false }],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "u") (.name "i")) (.name "j")) .is (.call "Clip1_Y" [.at (.at (.name "r") (.name "i")) (.name "j")])])),
    .invoke "process_8_5_14" [.name "u", .num 4, .name "luma4x4BlkIdx"] []]

/-- H264 8.6.1.2, from its words. -/
def process_8_6_1_2 : Function where
  name := "process_8_6_1_2"
  «section» := "8.6.1.2"
  parameters := []
  body := [
    .forLoop (.assign (.name "iCbCr") .is (.num 0)) (.between .le (.name "iCbCr") (.num 1)) (.step (.after (.name "iCbCr") true))
      (.block [
        .block [
          .block [
            .step (.call "begin_chroma" [.name "iCbCr"]),
            .assign (.name "C") .is (.between .plus (.num 1) (.name "iCbCr")),
            .forLoop (.assign (.name "chroma4x4BlkIdx") .is (.num 0)) (.between .lt (.name "chroma4x4BlkIdx") (.num 4)) (.step (.after (.name "chroma4x4BlkIdx") true))
              (.block [
                .invoke "process_6_4_7" [.name "chroma4x4BlkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }],
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
                  (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
                    (.block [
                      .assign (.at (.at (.name "p") (.name "i")) (.name "j")) .is (.at (.at (.at (.name "pred_C") (.name "C")) (.between .plus (.name "xO") (.name "j"))) (.between .plus (.name "yO") (.name "i")))])),
                .step (.call "transform_block" [.name "p", .at (.name "c_p") (.name "chroma4x4BlkIdx")]),
                .assign (.at (.name "chromaList") (.num 0)) .is (.num 0),
                .forLoop (.assign (.name "k") .is (.num 1)) (.between .le (.name "k") (.num 15)) (.step (.after (.name "k") true))
                  (.block [
                    .assign (.at (.name "chromaList") (.name "k")) .is (.at (.at (.at (.name "ChromaACLevel") (.name "iCbCr")) (.name "chroma4x4BlkIdx")) (.between .minus (.name "k") (.num 1)))]),
                .invoke "process_8_5_6" [.name "chromaList", .num 0] [{ name := some "c", to := .name "c_r", merged := false }],
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
                  (.block [
                    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
                      (.block [
                        .branch (.between .or (.between .gt (.name "i") (.num 0)) (.between .gt (.name "j") (.num 0)))
                          (.block [
                            .assign (.at (.at (.name "c_s") (.name "i")) (.name "j")) .is (.between .plus (.at (.at (.at (.name "c_p") (.name "chroma4x4BlkIdx")) (.name "i")) (.name "j")) (.paren (.between .right (.paren (.between .left (.paren (.between .times (.between .times (.at (.at (.name "c_r") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "QP_C") (.num 6), .name "i", .name "j"])) (.call "A_ij" [.name "i", .name "j"]))) (.paren (.between .over (.name "QP_C") (.num 6))))) (.num 10))))]) .skip])]),
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
                  (.block [
                    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
                      (.block [
                        .branch (.between .or (.between .gt (.name "i") (.num 0)) (.between .gt (.name "j") (.num 0)))
                          (.block [
                            .assign (.at (.at (.at (.name "c") (.name "chroma4x4BlkIdx")) (.name "i")) (.name "j")) .is (.between .times (.call "Sign" [.at (.at (.name "c_s") (.name "i")) (.name "j")]) (.paren (.between .right (.paren (.between .plus (.between .times (.call "Abs" [.at (.at (.name "c_s") (.name "i")) (.name "j")]) (.call "LevelScale2" [.between .mod (.name "QS_C") (.num 6), .name "i", .name "j"])) (.paren (.between .left (.num 1) (.paren (.between .plus (.num 14) (.between .over (.name "QS_C") (.num 6)))))))) (.paren (.between .plus (.num 15) (.between .over (.name "QS_C") (.num 6)))))))]) .skip])])]),
            .block [
              .step (.call "transform_twice" [.at (.at (.at (.name "c_p") (.num 0)) (.num 0)) (.num 0), .at (.at (.at (.name "c_p") (.num 1)) (.num 0)) (.num 0), .at (.at (.at (.name "c_p") (.num 2)) (.num 0)) (.num 0), .at (.at (.at (.name "c_p") (.num 3)) (.num 0)) (.num 0), .name "dc_p"]),
              .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
                (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
                  (.block [
                    .assign (.at (.at (.name "dc_s") (.name "i")) (.name "j")) .is (.between .plus (.at (.at (.name "dc_p") (.name "i")) (.name "j")) (.paren (.between .right (.paren (.between .left (.paren (.between .times (.between .times (.at (.at (.name "ChromaDCLevel") (.name "iCbCr")) (.between .plus (.between .times (.name "i") (.num 2)) (.name "j"))) (.call "LevelScale4x4" [.between .mod (.name "QP_C") (.num 6), .num 0, .num 0])) (.call "A_ij" [.num 0, .num 0]))) (.paren (.between .over (.name "QP_C") (.num 6))))) (.num 9))))])),
              .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
                (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
                  (.block [
                    .assign (.at (.at (.name "dc_r") (.name "i")) (.name "j")) .is (.between .times (.call "Sign" [.at (.at (.name "dc_s") (.name "i")) (.name "j")]) (.paren (.between .right (.paren (.between .plus (.between .times (.call "Abs" [.at (.at (.name "dc_s") (.name "i")) (.name "j")]) (.call "LevelScale2" [.between .mod (.name "QS_C") (.num 6), .num 0, .num 0])) (.paren (.between .left (.num 1) (.paren (.between .plus (.num 15) (.between .over (.name "QS_C") (.num 6)))))))) (.paren (.between .plus (.num 16) (.between .over (.name "QS_C") (.num 6)))))))])),
              .step (.call "transform_twice" [.at (.at (.name "dc_r") (.num 0)) (.num 0), .at (.at (.name "dc_r") (.num 0)) (.num 1), .at (.at (.name "dc_r") (.num 1)) (.num 0), .at (.at (.name "dc_r") (.num 1)) (.num 1), .name "f"]),
              .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
                (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
                  (.block [
                    .assign (.at (.at (.at (.name "c") (.between .plus (.between .times (.name "i") (.num 2)) (.name "j"))) (.num 0)) (.num 0)) .is (.between .right (.paren (.between .left (.paren (.between .times (.at (.at (.name "f") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "QS_C") (.num 6), .num 0, .num 0]))) (.paren (.between .over (.name "QS_C") (.num 6))))) (.num 5))]))],
            .forLoop (.assign (.name "chroma4x4BlkIdx") .is (.num 0)) (.between .lt (.name "chroma4x4BlkIdx") (.num 4)) (.step (.after (.name "chroma4x4BlkIdx") true))
              (.block [
                .invoke "process_8_5_12" [.at (.name "c") (.name "chroma4x4BlkIdx")] [{ name := some "r", to := .name "r", merged := false }],
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
                  (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
                    (.block [
                      .assign (.at (.at (.name "u") (.name "i")) (.name "j")) .is (.call "Clip1_C" [.at (.at (.name "r") (.name "i")) (.name "j")])])),
                .invoke "process_8_5_14" [.name "u", .num 4, .name "chroma4x4BlkIdx"] []])]]])]

/-- H264 8.6.2, from its words. -/
def process_8_6_2 : Function where
  name := "process_8_6_2"
  «section» := "8.6.2"
  parameters := []
  body := []

/-- H264 8.6.2.1, from its words. -/
def process_8_6_2_1 : Function where
  name := "process_8_6_2_1"
  «section» := "8.6.2.1"
  parameters := ["luma4x4BlkIdx"]
  body := [
    .invoke "process_6_4_3" [.name "luma4x4BlkIdx"] [{ name := some "x", to := .name "x", merged := false }, { name := some "y", to := .name "y", merged := false }],
    .step (.call "predicted_block" [.name "p", .num 0, .name "x", .name "y"]),
    .step (.call "transform_block" [.name "p", .name "c_p"]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "c_s") (.name "i")) (.name "j")) .is (.between .times (.call "Sign" [.at (.at (.name "c_p") (.name "i")) (.name "j")]) (.paren (.between .right (.paren (.between .plus (.between .times (.call "Abs" [.at (.at (.name "c_p") (.name "i")) (.name "j")]) (.call "LevelScale2" [.between .mod (.name "QS_Y") (.num 6), .name "i", .name "j"])) (.paren (.between .left (.num 1) (.paren (.between .plus (.num 14) (.between .over (.name "QS_Y") (.num 6)))))))) (.paren (.between .plus (.num 15) (.between .over (.name "QS_Y") (.num 6)))))))])),
    .invoke "process_8_5_6" [.at (.at (.name "Level4x4_C") (.num 0)) (.name "luma4x4BlkIdx"), .num 0] [{ name := some "c", to := .name "c_r", merged := false }],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "c") (.name "i")) (.name "j")) .is (.between .plus (.at (.at (.name "c_r") (.name "i")) (.name "j")) (.at (.at (.name "c_s") (.name "i")) (.name "j")))])),
    .invoke "process_8_5_12" [.name "c"] [{ name := some "r", to := .name "r", merged := false }],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "u") (.name "i")) (.name "j")) .is (.call "Clip1_Y" [.at (.at (.name "r") (.name "i")) (.name "j")])])),
    .invoke "process_8_5_14" [.name "u", .num 4, .name "luma4x4BlkIdx"] []]

/-- H264 8.6.2.2, from its words. -/
def process_8_6_2_2 : Function where
  name := "process_8_6_2_2"
  «section» := "8.6.2.2"
  parameters := []
  body := [
    .forLoop (.assign (.name "iCbCr") .is (.num 0)) (.between .le (.name "iCbCr") (.num 1)) (.step (.after (.name "iCbCr") true))
      (.block [
        .block [
          .block [
            .step (.call "begin_chroma" [.name "iCbCr"]),
            .assign (.name "C") .is (.between .plus (.num 1) (.name "iCbCr")),
            .forLoop (.assign (.name "chroma4x4BlkIdx") .is (.num 0)) (.between .lt (.name "chroma4x4BlkIdx") (.num 4)) (.step (.after (.name "chroma4x4BlkIdx") true))
              (.block [
                .invoke "process_6_4_7" [.name "chroma4x4BlkIdx"] [{ name := some "x", to := .name "xO", merged := false }, { name := some "y", to := .name "yO", merged := false }],
                .step (.call "predicted_block" [.name "p", .name "C", .name "xO", .name "yO"]),
                .step (.call "transform_block" [.name "p", .at (.name "c_p") (.name "chroma4x4BlkIdx")]),
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
                  (.block [
                    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
                      (.block [
                        .branch (.between .or (.between .gt (.name "i") (.num 0)) (.between .gt (.name "j") (.num 0)))
                          (.block [
                            .assign (.at (.at (.name "c_s") (.name "i")) (.name "j")) .is (.between .times (.call "Sign" [.at (.at (.at (.name "c_p") (.name "chroma4x4BlkIdx")) (.name "i")) (.name "j")]) (.paren (.between .right (.paren (.between .plus (.between .times (.call "Abs" [.at (.at (.at (.name "c_p") (.name "chroma4x4BlkIdx")) (.name "i")) (.name "j")]) (.call "LevelScale2" [.between .mod (.name "QS_C") (.num 6), .name "i", .name "j"])) (.paren (.between .left (.num 1) (.paren (.between .plus (.num 14) (.between .over (.name "QS_C") (.num 6)))))))) (.paren (.between .plus (.num 15) (.between .over (.name "QS_C") (.num 6)))))))]) .skip])]),
                .assign (.at (.name "chromaList") (.num 0)) .is (.num 0),
                .forLoop (.assign (.name "k") .is (.num 1)) (.between .le (.name "k") (.num 15)) (.step (.after (.name "k") true))
                  (.block [
                    .assign (.at (.name "chromaList") (.name "k")) .is (.at (.at (.at (.name "ChromaACLevel") (.name "iCbCr")) (.name "chroma4x4BlkIdx")) (.between .minus (.name "k") (.num 1)))]),
                .invoke "process_8_5_6" [.name "chromaList", .num 0] [{ name := some "c", to := .at (.name "c_r") (.name "chroma4x4BlkIdx"), merged := false }],
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
                  (.block [
                    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
                      (.block [
                        .branch (.between .or (.between .gt (.name "i") (.num 0)) (.between .gt (.name "j") (.num 0)))
                          (.block [
                            .assign (.at (.at (.at (.name "c") (.name "chroma4x4BlkIdx")) (.name "i")) (.name "j")) .is (.between .plus (.at (.at (.at (.name "c_r") (.name "chroma4x4BlkIdx")) (.name "i")) (.name "j")) (.at (.at (.name "c_s") (.name "i")) (.name "j")))]) .skip])])]),
            .block [
              .step (.call "transform_twice" [.at (.at (.at (.name "c_p") (.num 0)) (.num 0)) (.num 0), .at (.at (.at (.name "c_p") (.num 1)) (.num 0)) (.num 0), .at (.at (.at (.name "c_p") (.num 2)) (.num 0)) (.num 0), .at (.at (.at (.name "c_p") (.num 3)) (.num 0)) (.num 0), .name "dc_p"]),
              .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
                (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
                  (.block [
                    .assign (.at (.at (.name "dc_s") (.name "i")) (.name "j")) .is (.between .times (.call "Sign" [.at (.at (.name "dc_p") (.name "i")) (.name "j")]) (.paren (.between .right (.paren (.between .plus (.between .times (.call "Abs" [.at (.at (.name "dc_p") (.name "i")) (.name "j")]) (.call "LevelScale2" [.between .mod (.name "QS_C") (.num 6), .num 0, .num 0])) (.paren (.between .left (.num 1) (.paren (.between .plus (.num 15) (.between .over (.name "QS_C") (.num 6)))))))) (.paren (.between .plus (.num 16) (.between .over (.name "QS_C") (.num 6)))))))])),
              .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
                (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
                  (.block [
                    .assign (.at (.at (.name "dc_r") (.name "i")) (.name "j")) .is (.between .plus (.at (.at (.name "dc_s") (.name "i")) (.name "j")) (.at (.at (.name "ChromaDCLevel") (.name "iCbCr")) (.between .plus (.between .times (.name "i") (.num 2)) (.name "j"))))])),
              .step (.call "transform_twice" [.at (.at (.name "dc_r") (.num 0)) (.num 0), .at (.at (.name "dc_r") (.num 0)) (.num 1), .at (.at (.name "dc_r") (.num 1)) (.num 0), .at (.at (.name "dc_r") (.num 1)) (.num 1), .name "f"]),
              .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
                (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
                  (.block [
                    .assign (.at (.at (.at (.name "c") (.between .plus (.between .times (.name "i") (.num 2)) (.name "j"))) (.num 0)) (.num 0)) .is (.between .right (.paren (.between .left (.paren (.between .times (.at (.at (.name "f") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "QS_C") (.num 6), .num 0, .num 0]))) (.paren (.between .over (.name "QS_C") (.num 6))))) (.num 5))]))],
            .forLoop (.assign (.name "chroma4x4BlkIdx") .is (.num 0)) (.between .lt (.name "chroma4x4BlkIdx") (.num 4)) (.step (.after (.name "chroma4x4BlkIdx") true))
              (.block [
                .invoke "process_8_5_12" [.at (.name "c") (.name "chroma4x4BlkIdx")] [{ name := some "r", to := .name "r", merged := false }],
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
                  (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
                    (.block [
                      .assign (.at (.at (.name "u") (.name "i")) (.name "j")) .is (.call "Clip1_C" [.at (.at (.name "r") (.name "i")) (.name "j")])])),
                .invoke "process_8_5_14" [.name "u", .num 4, .name "chroma4x4BlkIdx"] []])]]])]

/-- H264 8.6.1.1, from the rows of its tables. -/
def ForwardSigns : Table where
  name := "ForwardSigns"
  «section» := "8.6.1.1"
  sizes := [.num 16]
  values := .numbers [16] 3 (-2) [
    0x30364b05c6db]

/-- H264 8.6.1.1, from the rows of its tables. -/
def w : Table where
  name := "w"
  «section» := "8.6.1.1"
  sizes := [.num 18]
  values := .numbers [18] 14 (2893) [
    0x1a08000449492e07394b32dd02f26514e4d1455c1547d46e78cfd43524ba7e6]

end Codecs.H264
