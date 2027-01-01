-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 9.3 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 9.3.3.1.1.9. -/
def ctxIdxInc : Function where
  name := "ctxIdxInc"
  «section» := "9.3.3.1.1.9"
  parameters := ["ctxBlockCat"]
  body := [
    .give (some (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.between .times (.num 2) (.at (.name "condTermFlagN") (.num 1)))))]

/-- H264 9.3, from its words. -/
def process_9_3 : Function where
  name := "process_9_3"
  «section» := "9.3"
  parameters := []
  body := [
    .step (.call "section 9.3, 1" []),
    .step (.call "section 9.3, 4" []),
    .step (.call "section 9.3, 6" []),
    .step (.call "section 9.3, 8" []),
    .step (.call "section 9.3, 9" []),
    .step (.call "section 9.3, 10" []),
    .step (.call "section 9.3, 12" [])]

/-- H264 9.3.1, from its words. -/
def process_9_3_1 : Function where
  name := "process_9_3_1"
  «section» := "9.3.1"
  parameters := []
  body := [
    .step (.call "section 9.3.1, 2" []),
    .invoke "process_9_3_1_2" [] [{ name := some "both", to := .name "both", merged := false }]]

/-- H264 9.3.1.1, from its words. -/
def process_9_3_1_1 : Function where
  name := "process_9_3_1_1"
  «section» := "9.3.1.1"
  parameters := []
  body := [
    .step (.call "section 9.3.1.1, 3" []),
    .assign (.name "preCtxState") .is (.call "Clip3" [.num 1, .num 126, .between .plus (.paren (.between .right (.paren (.between .times (.name "m") (.call "Clip3" [.num 0, .num 51, .name "SliceQP_Y"]))) (.num 4))) (.name "n")]),
    .branch (.between .le (.name "preCtxState") (.num 63))
      (.block [
        .assign (.name "pStateIdx") .is (.between .minus (.num 63) (.name "preCtxState")),
        .assign (.name "valMPS") .is (.num 0)])
      (.block [
        .assign (.name "pStateIdx") .is (.between .minus (.name "preCtxState") (.num 64)),
        .assign (.name "valMPS") .is (.num 1)]),
    .step (.call "section 9.3.1.1, 8" []),
    .step (.call "section 9.3.1.1, table 12" []),
    .step (.call "section 9.3.1.1, table 17" []),
    .step (.call "section 9.3.1.1, table 18" []),
    .step (.call "section 9.3.1.1, table 19" []),
    .step (.call "section 9.3.1.1, table 20" []),
    .step (.call "section 9.3.1.1, table 21" []),
    .step (.call "section 9.3.1.1, table 22" []),
    .step (.call "section 9.3.1.1, table 23" []),
    .step (.call "section 9.3.1.1, table 24" []),
    .step (.call "section 9.3.1.1, table 25" []),
    .step (.call "section 9.3.1.1, table 26" []),
    .step (.call "section 9.3.1.1, table 27" []),
    .step (.call "section 9.3.1.1, table 28" []),
    .step (.call "section 9.3.1.1, table 29" []),
    .step (.call "section 9.3.1.1, table 30" []),
    .step (.call "section 9.3.1.1, table 31" []),
    .step (.call "section 9.3.1.1, table 32" []),
    .step (.call "section 9.3.1.1, table 33" []),
    .step (.call "section 9.3.1.1, table 34" []),
    .step (.call "section 9.3.1.1, table 35" []),
    .step (.call "section 9.3.1.1, table 36" []),
    .step (.call "section 9.3.1.1, table 37" []),
    .step (.call "section 9.3.1.1, table 38" [])]

/-- H264 9.3.1.2, from its words. -/
def process_9_3_1_2 : Function where
  name := "process_9_3_1_2"
  «section» := "9.3.1.2"
  parameters := []
  body := [
    .step (.call "section 9.3.1.2, 3" []),
    .step (.call "section 9.3.1.2, 5" [])]

/-- H264 9.3.2, from its words. -/
def process_9_3_2 : Function where
  name := "process_9_3_2"
  «section» := "9.3.2"
  parameters := []
  body := [
    .step (.call "section 9.3.2, 6" []),
    .step (.call "section 9.3.2, 10" []),
    .step (.call "section 9.3.2, 13" []),
    .step (.call "section 9.3.2, 15" []),
    .step (.call "section 9.3.2, 16" []),
    .step (.call "section 9.3.2, 18" []),
    .step (.call "section 9.3.2, table 22" [])]

/-- H264 9.3.2.1, from its words. -/
def process_9_3_2_1 : Function where
  name := "process_9_3_2_1"
  «section» := "9.3.2.1"
  parameters := []
  body := [
    .step (.call "section 9.3.2.1, 3" []),
    .step (.call "section 9.3.2.1, table 7" [])]

/-- H264 9.3.2.2, from its words. -/
def process_9_3_2_2 : Function where
  name := "process_9_3_2_2"
  «section» := "9.3.2.2"
  parameters := []
  body := [
    .step (.call "section 9.3.2.2, 3" [])]

/-- H264 9.3.2.3, from its words. -/
def process_9_3_2_3 : Function where
  name := "process_9_3_2_3"
  «section» := "9.3.2.3"
  parameters := []
  body := [
    .step (.call "section 9.3.2.3, 3" []),
    .step (.call "section 9.3.2.3, 10" []),
    .step (.call "section 9.3.2.3, 13" []),
    .step (.call "section 9.3.2.3, 16" [])]

/-- H264 9.3.2.4, from its words. -/
def process_9_3_2_4 : Function where
  name := "process_9_3_2_4"
  «section» := "9.3.2.4"
  parameters := []
  body := [
    .step (.call "section 9.3.2.4, 3" [])]

/-- H264 9.3.2.5, from its words. -/
def process_9_3_2_5 : Function where
  name := "process_9_3_2_5"
  «section» := "9.3.2.5"
  parameters := []
  body := [
    .step (.call "section 9.3.2.5, 4" []),
    .step (.call "section 9.3.2.5, 5" []),
    .step (.call "section 9.3.2.5, table 9" []),
    .step (.call "section 9.3.2.5, 11" []),
    .step (.call "section 9.3.2.5, 12" []),
    .step (.call "section 9.3.2.5, 13" []),
    .step (.call "section 9.3.2.5, table 14" []),
    .step (.call "section 9.3.2.5, table 16" [])]

/-- H264 9.3.2.6, from its words. -/
def process_9_3_2_6 : Function where
  name := "process_9_3_2_6"
  «section» := "9.3.2.6"
  parameters := []
  body := [
    .step (.call "section 9.3.2.6, 3" [])]

/-- H264 9.3.2.7, from its words. -/
def process_9_3_2_7 : Function where
  name := "process_9_3_2_7"
  «section» := "9.3.2.7"
  parameters := []
  body := [
    .step (.call "section 9.3.2.7, 3" [])]

/-- H264 9.3.3, from its words. -/
def process_9_3_3 : Function where
  name := "process_9_3_3"
  «section» := "9.3.3"
  parameters := []
  body := [
    .step (.call "section 9.3.3, 5" []),
    .step (.call "section 9.3.3, 6" []),
    .step (.call "section 9.3.3, 7" []),
    .step (.call "section 9.3.3, 8" []),
    .step (.call "section 9.3.3, 12" []),
    .step (.call "section 9.3.3, 13" [])]

/-- H264 9.3.3.1, from its words. -/
def process_9_3_3_1 : Function where
  name := "process_9_3_3_1"
  «section» := "9.3.3.1"
  parameters := []
  body := [
    .step (.call "section 9.3.3.1, 4" []),
    .step (.call "section 9.3.3.1, 11" []),
    .step (.call "section 9.3.3.1, 13" []),
    .step (.call "section 9.3.3.1, table 15" []),
    .step (.call "section 9.3.3.1, table 18" [])]

/-- H264 9.3.3.1.1, from its words. -/
def process_9_3_3_1_1 : Function where
  name := "process_9_3_3_1_1"
  «section» := "9.3.3.1.1"
  parameters := []
  body := []

/-- H264 9.3.3.1.1.1, from its words. -/
def process_9_3_3_1_1_1 : Function where
  name := "process_9_3_3_1_1_1"
  «section» := "9.3.3.1.1.1"
  parameters := []
  body := [
    .step (.call "section 9.3.3.1.1.1, 2" []),
    .invoke "process_6_4_11_1" [] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }],
    .step (.call "section 9.3.3.1.1.1, 5" []),
    .step (.call "section 9.3.3.1.1.1, 6" []),
    .assign (.name "ctxIdxInc") .is (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.at (.name "condTermFlagN") (.num 1)))]

/-- H264 9.3.3.1.1.2, from its words. -/
def process_9_3_3_1_1_2 : Function where
  name := "process_9_3_3_1_1_2"
  «section» := "9.3.3.1.1.2"
  parameters := []
  body := [
    .assign (.name "N") .is (.num 0),
    .invoke "process_6_4_10" [] [],
    .step (.call "section 9.3.3.1.1.2, 3" []),
    .branch (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 0)))
      (.block [
        .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 0)])
      (.block [
        .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 1)]),
    .assign (.name "ctxIdxInc") .is (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.at (.name "condTermFlagN") (.num 1)))]

/-- H264 9.3.3.1.1.3, from its words. -/
def process_9_3_3_1_1_3 : Function where
  name := "process_9_3_3_1_1_3"
  «section» := "9.3.3.1.1.3"
  parameters := []
  body := [
    .invoke "process_6_4_11_1" [] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }],
    .step (.call "section 9.3.3.1.1.3, 5" []),
    .step (.call "section 9.3.3.1.1.3, 10" []),
    .assign (.name "ctxIdxInc") .is (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.at (.name "condTermFlagN") (.num 1)))]

/-- H264 9.3.3.1.1.4, from its words. -/
def process_9_3_3_1_1_4 : Function where
  name := "process_9_3_3_1_1_4"
  «section» := "9.3.3.1.1.4"
  parameters := []
  body := [
    .branch (.between .eq (.name "ctxIdxOffset") (.num 73))
      (.block [
        .invoke "process_6_4_11_2" [.name "binIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "luma8x8BlkIdxN", to := .name "luma8x8BlkIdxN", merged := false }],
        .step (.call "section 9.3.3.1.1.4, 9" []),
        .step (.call "section 9.3.3.1.1.4, 14" []),
        .assign (.name "ctxIdxInc") .is (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.between .times (.num 2) (.at (.name "condTermFlagN") (.num 1))))])
      (.block [
        .invoke "process_6_4_11_1" [] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }],
        .step (.call "section 9.3.3.1.1.4, 23" []),
        .step (.call "section 9.3.3.1.1.4, 24" []),
        .step (.call "section 9.3.3.1.1.4, 28" []),
        .assign (.name "ctxIdxInc") .is (.between .plus (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.between .times (.num 2) (.at (.name "condTermFlagN") (.num 1)))) (.paren (.choice (.paren (.between .eq (.name "binIdx") (.num 1))) (.num 4) (.num 0))))])]

/-- H264 9.3.3.1.1.5, from its words. -/
def process_9_3_3_1_1_5 : Function where
  name := "process_9_3_3_1_1_5"
  «section» := "9.3.3.1.1.5"
  parameters := []
  body := [
    .step (.call "section 9.3.3.1.1.5, 2" []),
    .step (.call "section 9.3.3.1.1.5, 5" []),
    .step (.call "section 9.3.3.1.1.5, 10" [])]

/-- H264 9.3.3.1.1.6, from its words. -/
def process_9_3_3_1_1_6 : Function where
  name := "process_9_3_3_1_1_6"
  «section» := "9.3.3.1.1.6"
  parameters := []
  body := [
    .step (.call "section 9.3.3.1.1.6, 4" []),
    .step (.call "section 9.3.3.1.1.6, 5" []),
    .invoke "process_6_4_11_7" [.name "mbPartIdx", .at (.name "sub_mb_type") (.name "mbPartIdx"), .num 0] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "mbPartIdxN", to := .name "mbPartIdxN", merged := false }],
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .branch (.between .and (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 0))) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))
          (.block [
            .assign (.at (.name "refIdxZeroFlagN") (.name "N")) .is (.paren (.choice (.paren (.between .gt (.at (.at (.name "ref_idx_l") (.name "X")) (.at (.name "mbPartIdxN") (.name "N"))) (.num 1))) (.num 0) (.num 1)))])
          (.block [
            .assign (.at (.name "refIdxZeroFlagN") (.name "N")) .is (.paren (.choice (.paren (.between .gt (.at (.at (.name "ref_idx_l") (.name "X")) (.at (.name "mbPartIdxN") (.name "N"))) (.num 0))) (.num 0) (.num 1)))])]),
    .step (.call "section 9.3.3.1.1.6, 13" []),
    .step (.call "section 9.3.3.1.1.6, 14" []),
    .step (.call "section 9.3.3.1.1.6, 17" []),
    .step (.call "section 9.3.3.1.1.6, 21" []),
    .step (.call "section 9.3.3.1.1.6, 27" []),
    .assign (.name "ctxIdxInc") .is (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.between .times (.num 2) (.at (.name "condTermFlagN") (.num 1))))]

/-- H264 9.3.3.1.1.7, from its words. -/
def process_9_3_3_1_1_7 : Function where
  name := "process_9_3_3_1_1_7"
  «section» := "9.3.3.1.1.7"
  parameters := []
  body := [
    .step (.call "section 9.3.3.1.1.7, 4" []),
    .step (.call "section 9.3.3.1.1.7, 5" []),
    .invoke "process_6_4_11_7" [.name "mbPartIdx", .at (.name "sub_mb_type") (.name "mbPartIdx"), .name "subMbPartIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "mbPartIdxN", to := .name "mbPartIdxN", merged := false }, { name := some "subMbPartIdxN", to := .name "subMbPartIdxN", merged := false }],
    .branch (.between .eq (.name "ctxIdxOffset") (.num 40))
      (.block [
        .assign (.name "compIdx") .is (.num 0)])
      (.block [
        .assign (.name "compIdx") .is (.num 1)]),
    .step (.call "section 9.3.3.1.1.7, 11" []),
    .step (.call "section 9.3.3.1.1.7, 12" []),
    .step (.call "section 9.3.3.1.1.7, 15" []),
    .step (.call "section 9.3.3.1.1.7, 19" []),
    .step (.call "section 9.3.3.1.1.7, 24" []),
    .branch (.between .or (.paren (.between .gt (.at (.name "absMvdCompN") (.num 0)) (.num 32))) (.paren (.between .gt (.at (.name "absMvdCompN") (.num 0)) (.num 32))))
      (.block [
        .assign (.name "ctxIdxInc") .is (.num 2)])
      (.branch (.between .gt (.between .plus (.at (.name "absMvdCompN") (.num 0)) (.at (.name "absMvdCompN") (.num 1))) (.num 32))
        (.block [
          .assign (.name "ctxIdxInc") .is (.num 2)])
        (.branch (.between .gt (.between .plus (.at (.name "absMvdCompN") (.num 0)) (.at (.name "absMvdCompN") (.num 1))) (.num 2))
          (.block [
            .assign (.name "ctxIdxInc") .is (.num 1)])
          (.block [
            .assign (.name "ctxIdxInc") .is (.num 0)])))]

/-- H264 9.3.3.1.1.8, from its words. -/
def process_9_3_3_1_1_8 : Function where
  name := "process_9_3_3_1_1_8"
  «section» := "9.3.3.1.1.8"
  parameters := []
  body := [
    .invoke "process_6_4_11_1" [] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }],
    .step (.call "section 9.3.3.1.1.8, 4" []),
    .step (.call "section 9.3.3.1.1.8, 9" []),
    .assign (.name "ctxIdxInc") .is (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.at (.name "condTermFlagN") (.num 1)))]

/-- H264 9.3.3.1.1.9, from its words. -/
def process_9_3_3_1_1_9 : Function where
  name := "process_9_3_3_1_1_9"
  «section» := "9.3.3.1.1.9"
  parameters := []
  body := [
    .assign (.name "N") .is (.num 0),
    .give (some (.call "ctxIdxInc" [.name "ctxBlockCat"])),
    .branch (.paren (.between .or (.between .or (.between .eq (.name "ctxBlockCat") (.num 0)) (.between .eq (.name "ctxBlockCat") (.num 6))) (.between .eq (.name "ctxBlockCat") (.num 10))))
      (.block [
        .step (.call "section 9.3.3.1.1.9, 14" []),
        .step (.call "section 9.3.3.1.1.9, 18" []),
        .step (.call "section 9.3.3.1.1.9, 22" [])])
      (.branch (.paren (.between .or (.between .eq (.name "ctxBlockCat") (.num 1)) (.between .eq (.name "ctxBlockCat") (.num 2))))
        (.block [
          .invoke "process_6_4_11_4" [.name "luma4x4BlkIdx"] [{ name := some "mbAddrN", to := .at (.name "mbAddrN") (.name "N"), merged := false }, { name := some "luma4x4BlkIdxN", to := .at (.name "luma4x4BlkIdxN") (.name "N"), merged := false }],
          .step (.call "section 9.3.3.1.1.9, 28" []),
          .step (.call "section 9.3.3.1.1.9, 29" []),
          .step (.call "section 9.3.3.1.1.9, 30" [])])
        (.branch (.between .eq (.name "ctxBlockCat") (.num 3))
          (.block [
            .step (.call "section 9.3.3.1.1.9, 32" []),
            .step (.call "section 9.3.3.1.1.9, 36" []),
            .step (.call "section 9.3.3.1.1.9, 37" [])])
          (.branch (.between .eq (.name "ctxBlockCat") (.num 4))
            (.block [
              .invoke "process_6_4_11_5" [.name "chroma4x4BlkIdx"] [{ name := some "mbAddrN", to := .at (.name "mbAddrN") (.name "N"), merged := false }, { name := some "chroma4x4BlkIdxN", to := .at (.name "chroma4x4BlkIdxN") (.name "N"), merged := false }],
              .step (.call "section 9.3.3.1.1.9, 43" []),
              .step (.call "section 9.3.3.1.1.9, 44" [])])
            (.branch (.between .eq (.name "ctxBlockCat") (.num 5))
              (.block [
                .invoke "process_6_4_11_2" [.name "luma8x8BlkIdx"] [{ name := some "mbAddrN", to := .at (.name "mbAddrN") (.name "N"), merged := false }, { name := some "luma8x8BlkIdxN", to := .at (.name "luma8x8BlkIdxN") (.name "N"), merged := false }],
                .step (.call "section 9.3.3.1.1.9, 50" []),
                .step (.call "section 9.3.3.1.1.9, 51" [])]) .skip)))),
    .step (.call "section 9.3.3.1.1.9, 52" []),
    .step (.call "section 9.3.3.1.1.9, 60" []),
    .step (.call "section 9.3.3.1.1.9, 67" []),
    .step (.call "section 9.3.3.1.1.9, 75" []),
    .step (.call "section 9.3.3.1.1.9, 83" []),
    .step (.call "section 9.3.3.1.1.9, 87" []),
    .step (.call "section 9.3.3.1.1.9, 90" [])]

/-- H264 9.3.3.1.1.10, from its words. -/
def process_9_3_3_1_1_10 : Function where
  name := "process_9_3_3_1_1_10"
  «section» := "9.3.3.1.1.10"
  parameters := []
  body := [
    .invoke "process_6_4_11_1" [] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }],
    .step (.call "section 9.3.3.1.1.10, 4" []),
    .step (.call "section 9.3.3.1.1.10, 7" []),
    .assign (.name "ctxIdxInc") .is (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.at (.name "condTermFlagN") (.num 1)))]

/-- H264 9.3.3.1.2, from its words. -/
def process_9_3_3_1_2 : Function where
  name := "process_9_3_3_1_2"
  «section» := "9.3.3.1.2"
  parameters := []
  body := [
    .step (.call "section 9.3.3.1.2, 4" []),
    .step (.call "section 9.3.3.1.2, table 5" [])]

/-- H264 9.3.3.1.3, from its words. -/
def process_9_3_3_1_3 : Function where
  name := "process_9_3_3_1_3"
  «section» := "9.3.3.1.3"
  parameters := []
  body := [
    .step (.call "section 9.3.3.1.3, 3" []),
    .step (.call "section 9.3.3.1.3, table 5" []),
    .step (.call "section 9.3.3.1.3, 6" []),
    .step (.call "section 9.3.3.1.3, 7" []),
    .assign (.name "ctxIdxInc") .is (.name "levelListIdx"),
    .step (.call "section 9.3.3.1.3, 9" []),
    .step (.call "section 9.3.3.1.3, 10" []),
    .assign (.name "ctxIdxInc") .is (.call "Min" [.between .over (.name "levelListIdx") (.name "NumC8x8"), .num 2]),
    .step (.call "section 9.3.3.1.3, 12" []),
    .step (.call "section 9.3.3.1.3, 13" []),
    .step (.call "section 9.3.3.1.3, table 14" []),
    .step (.call "section 9.3.3.1.3, 15" [])]

/-- H264 9.3.3.2, from its words. -/
def process_9_3_3_2 : Function where
  name := "process_9_3_3_2"
  «section» := "9.3.3.2"
  parameters := ["derived"]
  body := [
    .branch (.between .eq (.name "bypassFlag") (.num 1))
      (.block [
        .invoke "process_9_3_3_2_3" [.name "bits"] [{ name := some "binVal", to := .name "binVal", merged := false }]])
      (.branch (.between .and (.between .eq (.name "bypassFlag") (.num 0)) (.between .eq (.name "ctxIdx") (.num 276)))
        (.block [
          .invoke "process_9_3_3_2_4" [.name "bits"] [{ name := some "updated", to := .name "updated", merged := false }, { name := some "codIRange", to := .name "codIRange", merged := false }, { name := some "codIOffset", to := .name "codIOffset", merged := false }, { name := some "decoded", to := .name "decoded", merged := false }, { name := some "value", to := .name "value", merged := false }, { name := some "binVal", to := .name "binVal", merged := false }]]) .skip),
    .step (.call "section 9.3.3.2, 7" [])]

/-- H264 9.3.3.2.1, from its words. -/
def process_9_3_3_2_1 : Function where
  name := "process_9_3_3_2_1"
  «section» := "9.3.3.2.1"
  parameters := []
  body := [
    .assign (.name "qCodIRangeIdx") .is (.between .bitAnd (.paren (.between .right (.name "codIRange") (.num 6))) (.num 3)),
    .assign (.name "codIRangeLPS") .is (.at (.at (.name "rangeTabLPS") (.name "pStateIdx")) (.name "qCodIRangeIdx")),
    .assign (.name "codIRange") .is (.between .minus (.name "codIRange") (.name "codIRangeLPS")),
    .step (.call "section 9.3.3.2.1, 12" []),
    .step (.call "section 9.3.3.2.1, 13" []),
    .step (.call "section 9.3.3.2.1, 14" [])]

/-- H264 9.3.3.2.1.1, from its words. -/
def process_9_3_3_2_1_1 : Function where
  name := "process_9_3_3_2_1_1"
  «section» := "9.3.3.2.1.1"
  parameters := ["values"]
  body := [
    .branch (.between .eq (.name "binVal") (.name "valMPS"))
      (.assign (.name "pStateIdx") .is (.call "transIdxMPS" [.name "pStateIdx"]))
      (.block [
        .branch (.between .eq (.name "pStateIdx") (.num 0))
          (.assign (.name "valMPS") .is (.between .minus (.num 1) (.name "valMPS"))) .skip,
        .assign (.name "pStateIdx") .is (.call "transIdxLPS" [.name "pStateIdx"])]),
    .step (.call "section 9.3.3.2.1.1, table 6" []),
    .step (.call "section 9.3.3.2.1.1, table 7" [])]

/-- H264 9.3.3.2.2, from its words. -/
def process_9_3_3_2_2 : Function where
  name := "process_9_3_3_2_2"
  «section» := "9.3.3.2.2"
  parameters := ["bits"]
  body := [
    .step (.call "section 9.3.3.2.2, 5" []),
    .step (.call "section 9.3.3.2.2, 6" []),
    .step (.call "section 9.3.3.2.2, 8" [])]

/-- H264 9.3.3.2.3, from its words. -/
def process_9_3_3_2_3 : Function where
  name := "process_9_3_3_2_3"
  «section» := "9.3.3.2.3"
  parameters := ["bits"]
  body := [
    .step (.call "section 9.3.3.2.3, 5" []),
    .step (.call "section 9.3.3.2.3, 9" [])]

/-- H264 9.3.3.2.4, from its words. -/
def process_9_3_3_2_4 : Function where
  name := "process_9_3_3_2_4"
  «section» := "9.3.3.2.4"
  parameters := ["bits"]
  body := [
    .step (.call "section 9.3.3.2.4, 5" [])]

end Codecs.H264
