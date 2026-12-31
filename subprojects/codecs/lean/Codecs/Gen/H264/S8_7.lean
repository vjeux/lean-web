-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 8.7 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 8.7, from its words. -/
def process_8_7 : Function where
  name := "process_8_7"
  «section» := "8.7"
  parameters := []
  body := [
    .step (.call "section 8.7, 1" []),
    .step (.call "section 8.7, 3" []),
    .step (.call "section 8.7, 7" []),
    .step (.call "section 8.7, 11" []),
    .step (.call "section 8.7, 12" []),
    .step (.call "section 8.7, 14" []),
    .step (.call "section 8.7, 15" []),
    .step (.call "section 8.7, 16" []),
    .step (.call "section 8.7, 19" []),
    .step (.call "section 8.7, 21" []),
    .step (.call "section 8.7, 95" []),
    .step (.call "section 8.7, 96" [])]

/-- H264 8.7.1, from its words. -/
def process_8_7_1 : Function where
  name := "process_8_7_1"
  «section» := "8.7.1"
  parameters := []
  body := [
    .branch (.between .eq (.name "chromaEdgeFlag") (.num 0))
      (.block [
        .assign (.name "nE") .is (.num 16)])
      (.block [
        .assign (.name "nE") .is (.choice (.paren (.between .eq (.name "verticalEdgeFlag") (.num 1))) (.name "MbHeightC") (.name "MbWidthC"))]),
    .step (.call "section 8.7.1, 8" []),
    .step (.call "section 8.7.1, 9" []),
    .step (.call "section 8.7.1, 10" []),
    .assign (.name "dy") .is (.paren (.between .plus (.num 1) (.name "fieldModeInFrameFilteringFlag"))),
    .invoke "process_6_4_1" [.name "mbAddr"] [{ name := some "x", to := .name "xI", merged := false }, { name := some "y", to := .name "yI", merged := false }],
    .branch (.between .eq (.name "chromaEdgeFlag") (.num 0))
      (.block [
        .assign (.name "xP") .is (.name "xI"),
        .assign (.name "yP") .is (.name "yI")])
      (.block [
        .assign (.name "xP") .is (.between .over (.name "xI") (.name "SubWidthC")),
        .assign (.name "yP") .is (.between .over (.paren (.between .minus (.between .plus (.name "yI") (.name "SubHeightC")) (.num 1))) (.name "SubHeightC"))]),
    .step (.call "section 8.7.1, table 16" []),
    .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.paren (.between .minus (.name "nE") (.num 1)))) (.step (.after (.name "k") true))
      (.block [
        .step (.call "section 8.7.1, 18" []),
        .step (.call "section 8.7.1, 26" []),
        .step (.call "section 8.7.1, 28" [])])]

/-- H264 8.7.2, from its words. -/
def process_8_7_2 : Function where
  name := "process_8_7_2"
  «section» := "8.7.2"
  parameters := []
  body := [
    .step (.call "section 8.7.2, 4" []),
    .step (.call "section 8.7.2, 5" []),
    .step (.call "section 8.7.2, 6" []),
    .step (.call "section 8.7.2, 7" []),
    .invoke "process_8_7_2_2" [] [{ name := some "filterSamplesFlag", to := .name "filterSamplesFlag", merged := false }, { name := some "filterSamplesFlag", to := .name "indexA", merged := false }, { name := some "filterSamplesFlag", to := .name "alpha", merged := false }, { name := some "filterSamplesFlag", to := .name "beta", merged := false }],
    .assign (.name "chromaStyleFilteringFlag") .is (.between .and (.name "chromaEdgeFlag") (.paren (.between .ne (.name "ChromaArrayType") (.num 3)))),
    .branch (.between .eq (.name "filterSamplesFlag") (.num 1))
      (.block [
        .step (.call "section 8.7.2, 20" []),
        .step (.call "section 8.7.2, 21" [])])
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 2)) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.name "pprime") (.name "i")) .is (.at (.name "p") (.name "i"))]),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 2)) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.name "qprime") (.name "i")) .is (.at (.name "q") (.name "i"))])])]

/-- H264 8.7.2.1, from its words. -/
def process_8_7_2_1 : Function where
  name := "process_8_7_2_1"
  «section» := "8.7.2.1"
  parameters := []
  body := [
    .step (.call "section 8.7.2.1, 4" []),
    .step (.call "section 8.7.2.1, 5" []),
    .step (.call "section 8.7.2.1, 7" []),
    .step (.call "section 8.7.2.1, 12" []),
    .step (.call "section 8.7.2.1, 17" []),
    .step (.call "section 8.7.2.1, 22" []),
    .step (.call "section 8.7.2.1, 33" [])]

/-- H264 8.7.2.2, from its words. -/
def process_8_7_2_2 : Function where
  name := "process_8_7_2_2"
  «section» := "8.7.2.2"
  parameters := []
  body := [
    .step (.call "section 8.7.2.2, 2" []),
    .step (.call "section 8.7.2.2, 3" []),
    .step (.call "section 8.7.2.2, 4" []),
    .step (.call "section 8.7.2.2, 6" []),
    .step (.call "section 8.7.2.2, 11" []),
    .step (.call "section 8.7.2.2, 15" []),
    .assign (.name "filterSamplesFlag") .is (.paren (.between .and (.between .and (.between .and (.between .ne (.name "bS") (.num 0)) (.between .lt (.call "Abs" [.between .minus (.at (.name "p") (.num 0)) (.at (.name "q") (.num 0))]) (.name "alpha"))) (.between .lt (.call "Abs" [.between .minus (.at (.name "p") (.num 1)) (.at (.name "p") (.num 0))]) (.name "beta"))) (.between .lt (.call "Abs" [.between .minus (.at (.name "q") (.num 1)) (.at (.name "q") (.num 0))]) (.name "beta")))),
    .step (.call "section 8.7.2.2, table 25" []),
    .step (.call "section 8.7.2.2, table 27" [])]

/-- H264 8.7.2.3, from its words. -/
def process_8_7_2_3 : Function where
  name := "process_8_7_2_3"
  «section» := "8.7.2.3"
  parameters := []
  body := [
    .step (.call "section 8.7.2.3, 3" []),
    .step (.call "section 8.7.2.3, table 11" []),
    .assign (.name "a_p") .is (.call "Abs" [.between .minus (.at (.name "p") (.num 2)) (.at (.name "p") (.num 0))]),
    .assign (.name "a_q") .is (.call "Abs" [.between .minus (.at (.name "q") (.num 2)) (.at (.name "q") (.num 0))]),
    .branch (.between .eq (.name "chromaStyleFilteringFlag") (.num 0))
      (.block [
        .assign (.name "t_C") .is (.between .plus (.between .plus (.name "t_C0") (.paren (.choice (.paren (.between .lt (.name "a_p") (.name "beta"))) (.num 1) (.num 0)))) (.paren (.choice (.paren (.between .lt (.name "a_q") (.name "beta"))) (.num 1) (.num 0))))])
      (.block [
        .assign (.name "t_C") .is (.between .plus (.name "t_C0") (.num 1))]),
    .step (.call "section 8.7.2.3, 19" []),
    .assign (.name "delta") .is (.call "Clip3" [.before .minus (.name "t_C"), .name "t_C", .paren (.between .right (.paren (.between .plus (.between .plus (.paren (.between .left (.paren (.between .minus (.at (.name "q") (.num 0)) (.at (.name "p") (.num 0)))) (.num 2))) (.paren (.between .minus (.at (.name "p") (.num 1)) (.at (.name "q") (.num 1))))) (.num 4))) (.num 3))]),
    .assign (.at (.name "pprime") (.num 0)) .is (.call "Clip1" [.between .plus (.at (.name "p") (.num 0)) (.name "delta")]),
    .assign (.at (.name "qprime") (.num 0)) .is (.call "Clip1" [.between .minus (.at (.name "q") (.num 0)) (.name "delta")]),
    .branch (.between .and (.between .eq (.name "chromaStyleFilteringFlag") (.num 0)) (.between .lt (.name "a_p") (.name "beta")))
      (.block [
        .assign (.at (.name "pprime") (.num 1)) .is (.between .plus (.at (.name "p") (.num 1)) (.call "Clip3" [.before .minus (.name "t_C0"), .name "t_C0", .between .right (.paren (.between .minus (.between .plus (.at (.name "p") (.num 2)) (.paren (.between .right (.paren (.between .plus (.between .plus (.at (.name "p") (.num 0)) (.at (.name "q") (.num 0))) (.num 1))) (.num 1)))) (.paren (.between .left (.at (.name "p") (.num 1)) (.num 1))))) (.num 1)]))])
      (.block [
        .assign (.at (.name "pprime") (.num 1)) .is (.at (.name "p") (.num 1))]),
    .branch (.between .and (.between .eq (.name "chromaStyleFilteringFlag") (.num 0)) (.between .lt (.name "a_q") (.name "beta")))
      (.block [
        .assign (.at (.name "qprime") (.num 1)) .is (.between .plus (.at (.name "q") (.num 1)) (.call "Clip3" [.before .minus (.name "t_C0"), .name "t_C0", .between .right (.paren (.between .minus (.between .plus (.at (.name "q") (.num 2)) (.paren (.between .right (.paren (.between .plus (.between .plus (.at (.name "p") (.num 0)) (.at (.name "q") (.num 0))) (.num 1))) (.num 1)))) (.paren (.between .left (.at (.name "q") (.num 1)) (.num 1))))) (.num 1)]))])
      (.block [
        .assign (.at (.name "qprime") (.num 1)) .is (.at (.name "q") (.num 1))]),
    .assign (.at (.name "pprime") (.num 2)) .is (.at (.name "p") (.num 2)),
    .assign (.at (.name "qprime") (.num 2)) .is (.at (.name "q") (.num 2))]

/-- H264 8.7.2.4, from its words. -/
def process_8_7_2_4 : Function where
  name := "process_8_7_2_4"
  «section» := "8.7.2.4"
  parameters := ["i"]
  body := [
    .step (.call "section 8.7.2.4, 3" []),
    .step (.call "section 8.7.2.4, 4" []),
    .step (.call "section 8.7.2.4, 15" [])]

end Codecs.H264
