-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 6.4 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 6.4.2, from its words. -/
def HasSubTypes : Function where
  name := "HasSubTypes"
  «section» := "6.4.2"
  parameters := ["type"]
  body := [
    .give (some (.between .or (.between .or (.between .eq (.name "type") (.name "P_8x8")) (.between .eq (.name "type") (.name "P_8x8ref0"))) (.between .eq (.name "type") (.name "B_8x8"))))]

/-- H264 6.4.2, from its words. -/
def MbPartWidth : Function where
  name := "MbPartWidth"
  «section» := "6.4.2"
  parameters := ["type"]
  body := [
    .give (some (.choice (.between .eq (.name "type") (.name "P_Skip")) (.num 16) (.choice (.between .eq (.name "type") (.name "B_Skip")) (.num 8) (.choice (.between .lt (.name "type") (.num 200)) (.at (.name "WidthOfP") (.between .minus (.name "type") (.num 100))) (.at (.name "WidthOfB") (.between .minus (.name "type") (.num 200)))))))]

/-- H264 6.4.2, from its words. -/
def MbPartHeight : Function where
  name := "MbPartHeight"
  «section» := "6.4.2"
  parameters := ["type"]
  body := [
    .give (some (.choice (.between .eq (.name "type") (.name "P_Skip")) (.num 16) (.choice (.between .eq (.name "type") (.name "B_Skip")) (.num 8) (.choice (.between .lt (.name "type") (.num 200)) (.at (.name "HeightOfP") (.between .minus (.name "type") (.num 100))) (.at (.name "HeightOfB") (.between .minus (.name "type") (.num 200)))))))]

/-- H264 6.4.2, from its words. -/
def SubMbPartWidth : Function where
  name := "SubMbPartWidth"
  «section» := "6.4.2"
  parameters := ["type"]
  body := [
    .give (some (.choice (.between .ge (.name "type") (.num 500)) (.at (.name "SubWidthOfP") (.between .minus (.name "type") (.num 500))) (.at (.name "SubWidthOfB") (.between .minus (.name "type") (.num 400)))))]

/-- H264 6.4.2, from its words. -/
def SubMbPartHeight : Function where
  name := "SubMbPartHeight"
  «section» := "6.4.2"
  parameters := ["type"]
  body := [
    .give (some (.choice (.between .ge (.name "type") (.num 500)) (.at (.name "SubHeightOfP") (.between .minus (.name "type") (.num 500))) (.at (.name "SubHeightOfB") (.between .minus (.name "type") (.num 400)))))]

/-- H264 6.4.8, from its words. -/
def IsOfOther : Function where
  name := "IsOfOther"
  «section» := "6.4.8"
  parameters := ["address"]
  body := [
    .branch (.there (.at (.name "SliceOf") (.name "address")))
      (.give (some (.between .ne (.at (.name "SliceOf") (.name "address")) (.name "SliceNumber")))) .skip,
    .give (some (.num 1))]

/-- H264 6.4.8, from its words. -/
def is_nxn : Function where
  name := "is_nxn"
  «section» := "6.4.8"
  parameters := ["type"]
  body := [
    .give (some (.between .or (.between .eq (.name "type") (.num 0)) (.between .eq (.name "type") (.num 300))))]

/-- H264 6.4, from its words. -/
def process_6_4 : Function where
  name := "process_6_4"
  «section» := "6.4"
  parameters := []
  body := []

/-- H264 6.4.1, from its words. -/
def process_6_4_1 : Function where
  name := "process_6_4_1"
  «section» := "6.4.1"
  parameters := ["mbAddr"]
  body := [
    .branch (.between .eq (.name "MbaffFrameFlag") (.num 0))
      (.block [
        .assign (.name "x") .is (.call "InverseRasterScan" [.name "mbAddr", .num 16, .num 16, .name "PicWidthInSamples_L", .num 0]),
        .assign (.name "y") .is (.call "InverseRasterScan" [.name "mbAddr", .num 16, .num 16, .name "PicWidthInSamples_L", .num 1])])
      (.block [
        .assign (.name "xO") .is (.call "InverseRasterScan" [.between .over (.name "mbAddr") (.num 2), .num 16, .num 32, .name "PicWidthInSamples_L", .num 0]),
        .assign (.name "yO") .is (.call "InverseRasterScan" [.between .over (.name "mbAddr") (.num 2), .num 16, .num 32, .name "PicWidthInSamples_L", .num 1]),
        .branch (.between .eq (.at (.name "MbIsField") (.name "mbAddr")) (.num 0))
          (.block [
            .assign (.name "x") .is (.name "xO"),
            .assign (.name "y") .is (.between .plus (.name "yO") (.between .times (.paren (.between .mod (.name "mbAddr") (.num 2))) (.num 16)))])
          (.block [
            .assign (.name "x") .is (.name "xO"),
            .assign (.name "y") .is (.between .plus (.name "yO") (.paren (.between .mod (.name "mbAddr") (.num 2))))])])]

/-- H264 6.4.2, from its words. -/
def process_6_4_2 : Function where
  name := "process_6_4_2"
  «section» := "6.4.2"
  parameters := []
  body := []

/-- H264 6.4.2.1, from its words. -/
def process_6_4_2_1 : Function where
  name := "process_6_4_2_1"
  «section» := "6.4.2.1"
  parameters := ["mbPartIdx"]
  body := [
    .assign (.name "x") .is (.call "InverseRasterScan" [.name "mbPartIdx", .call "MbPartWidth" [.name "mb_type"], .call "MbPartHeight" [.name "mb_type"], .num 16, .num 0]),
    .assign (.name "y") .is (.call "InverseRasterScan" [.name "mbPartIdx", .call "MbPartWidth" [.name "mb_type"], .call "MbPartHeight" [.name "mb_type"], .num 16, .num 1])]

/-- H264 6.4.2.2, from its words. -/
def process_6_4_2_2 : Function where
  name := "process_6_4_2_2"
  «section» := "6.4.2.2"
  parameters := ["mbPartIdx", "subMbPartIdx"]
  body := [
    .branch (.paren (.between .or (.between .or (.between .eq (.name "mb_type") (.name "P_8x8")) (.between .eq (.name "mb_type") (.name "P_8x8ref0"))) (.between .eq (.name "mb_type") (.name "B_8x8"))))
      (.block [
        .assign (.name "x") .is (.call "InverseRasterScan" [.name "subMbPartIdx", .call "SubMbPartWidth" [.at (.name "sub_mb_type") (.name "mbPartIdx")], .call "SubMbPartHeight" [.at (.name "sub_mb_type") (.name "mbPartIdx")], .num 8, .num 0]),
        .assign (.name "y") .is (.call "InverseRasterScan" [.name "subMbPartIdx", .call "SubMbPartWidth" [.at (.name "sub_mb_type") (.name "mbPartIdx")], .call "SubMbPartHeight" [.at (.name "sub_mb_type") (.name "mbPartIdx")], .num 8, .num 1])])
      (.block [
        .assign (.name "x") .is (.call "InverseRasterScan" [.name "subMbPartIdx", .num 4, .num 4, .num 8, .num 0]),
        .assign (.name "y") .is (.call "InverseRasterScan" [.name "subMbPartIdx", .num 4, .num 4, .num 8, .num 1])])]

/-- H264 6.4.3, from its words. -/
def process_6_4_3 : Function where
  name := "process_6_4_3"
  «section» := "6.4.3"
  parameters := ["luma4x4BlkIdx"]
  body := [
    .assign (.name "x") .is (.between .plus (.call "InverseRasterScan" [.between .over (.name "luma4x4BlkIdx") (.num 4), .num 8, .num 8, .num 16, .num 0]) (.call "InverseRasterScan" [.between .mod (.name "luma4x4BlkIdx") (.num 4), .num 4, .num 4, .num 8, .num 0])),
    .assign (.name "y") .is (.between .plus (.call "InverseRasterScan" [.between .over (.name "luma4x4BlkIdx") (.num 4), .num 8, .num 8, .num 16, .num 1]) (.call "InverseRasterScan" [.between .mod (.name "luma4x4BlkIdx") (.num 4), .num 4, .num 4, .num 8, .num 1]))]

/-- H264 6.4.4, from its words. -/
def process_6_4_4 : Function where
  name := "process_6_4_4"
  «section» := "6.4.4"
  parameters := []
  body := [
    .step (.call "section 6.4.4, 2" [])]

/-- H264 6.4.5, from its words. -/
def process_6_4_5 : Function where
  name := "process_6_4_5"
  «section» := "6.4.5"
  parameters := ["luma8x8BlkIdx"]
  body := [
    .assign (.name "x") .is (.call "InverseRasterScan" [.name "luma8x8BlkIdx", .num 8, .num 8, .num 16, .num 0]),
    .assign (.name "y") .is (.call "InverseRasterScan" [.name "luma8x8BlkIdx", .num 8, .num 8, .num 16, .num 1])]

/-- H264 6.4.6, from its words. -/
def process_6_4_6 : Function where
  name := "process_6_4_6"
  «section» := "6.4.6"
  parameters := []
  body := [
    .step (.call "section 6.4.6, 2" [])]

/-- H264 6.4.7, from its words. -/
def process_6_4_7 : Function where
  name := "process_6_4_7"
  «section» := "6.4.7"
  parameters := ["chroma4x4BlkIdx"]
  body := [
    .assign (.name "x") .is (.call "InverseRasterScan" [.name "chroma4x4BlkIdx", .num 4, .num 4, .num 8, .num 0]),
    .assign (.name "y") .is (.call "InverseRasterScan" [.name "chroma4x4BlkIdx", .num 4, .num 4, .num 8, .num 1])]

/-- H264 6.4.8, from its words. -/
def process_6_4_8 : Function where
  name := "process_6_4_8"
  «section» := "6.4.8"
  parameters := ["mbAddr"]
  body := [
    .branch (.between .or (.between .or (.between .lt (.name "mbAddr") (.num 0)) (.between .gt (.name "mbAddr") (.name "CurrMbAddr"))) (.between .eq (.call "IsOfOther" [.name "mbAddr"]) (.num 1)))
      (.block [
        .forget (.name "mbAddr")]) .skip]

/-- H264 6.4.9, from its words. -/
def process_6_4_9 : Function where
  name := "process_6_4_9"
  «section» := "6.4.9"
  parameters := []
  body := [
    .assign (.at (.name "mbAddrN") (.num 0)) .is (.between .minus (.name "CurrMbAddr") (.num 1)),
    .invoke "process_6_4_8" [.at (.name "mbAddrN") (.num 0)] [{ name := some "mbAddr", to := .at (.name "mbAddrN") (.num 0), merged := false }],
    .branch (.between .eq (.between .mod (.name "CurrMbAddr") (.name "PicWidthInMbs")) (.num 0))
      (.block [
        .forget (.at (.name "mbAddrN") (.num 0))]) .skip,
    .assign (.at (.name "mbAddrN") (.num 1)) .is (.between .minus (.name "CurrMbAddr") (.name "PicWidthInMbs")),
    .invoke "process_6_4_8" [.at (.name "mbAddrN") (.num 1)] [{ name := some "mbAddr", to := .at (.name "mbAddrN") (.num 1), merged := false }],
    .assign (.at (.name "mbAddrN") (.num 2)) .is (.between .plus (.between .minus (.name "CurrMbAddr") (.name "PicWidthInMbs")) (.num 1)),
    .invoke "process_6_4_8" [.at (.name "mbAddrN") (.num 2)] [{ name := some "mbAddr", to := .at (.name "mbAddrN") (.num 2), merged := false }],
    .branch (.between .eq (.between .mod (.paren (.between .plus (.name "CurrMbAddr") (.num 1))) (.name "PicWidthInMbs")) (.num 0))
      (.block [
        .forget (.at (.name "mbAddrN") (.num 2))]) .skip,
    .assign (.at (.name "mbAddrN") (.num 3)) .is (.between .minus (.between .minus (.name "CurrMbAddr") (.name "PicWidthInMbs")) (.num 1)),
    .invoke "process_6_4_8" [.at (.name "mbAddrN") (.num 3)] [{ name := some "mbAddr", to := .at (.name "mbAddrN") (.num 3), merged := false }],
    .branch (.between .eq (.between .mod (.name "CurrMbAddr") (.name "PicWidthInMbs")) (.num 0))
      (.block [
        .forget (.at (.name "mbAddrN") (.num 3))]) .skip]

/-- H264 6.4.10, from its words. -/
def process_6_4_10 : Function where
  name := "process_6_4_10"
  «section» := "6.4.10"
  parameters := []
  body := [
    .assign (.at (.name "mbAddrN") (.num 0)) .is (.between .times (.num 2) (.paren (.between .minus (.between .over (.name "CurrMbAddr") (.num 2)) (.num 1)))),
    .invoke "process_6_4_8" [.at (.name "mbAddrN") (.num 0)] [{ name := some "mbAddr", to := .at (.name "mbAddrN") (.num 0), merged := false }],
    .branch (.between .eq (.between .mod (.paren (.between .over (.name "CurrMbAddr") (.num 2))) (.name "PicWidthInMbs")) (.num 0))
      (.block [
        .forget (.at (.name "mbAddrN") (.num 0))]) .skip,
    .assign (.at (.name "mbAddrN") (.num 1)) .is (.between .times (.num 2) (.paren (.between .minus (.between .over (.name "CurrMbAddr") (.num 2)) (.name "PicWidthInMbs")))),
    .invoke "process_6_4_8" [.at (.name "mbAddrN") (.num 1)] [{ name := some "mbAddr", to := .at (.name "mbAddrN") (.num 1), merged := false }],
    .assign (.at (.name "mbAddrN") (.num 2)) .is (.between .times (.num 2) (.paren (.between .plus (.between .minus (.between .over (.name "CurrMbAddr") (.num 2)) (.name "PicWidthInMbs")) (.num 1)))),
    .invoke "process_6_4_8" [.at (.name "mbAddrN") (.num 2)] [{ name := some "mbAddr", to := .at (.name "mbAddrN") (.num 2), merged := false }],
    .branch (.between .eq (.between .mod (.paren (.between .plus (.between .over (.name "CurrMbAddr") (.num 2)) (.num 1))) (.name "PicWidthInMbs")) (.num 0))
      (.block [
        .forget (.at (.name "mbAddrN") (.num 2))]) .skip,
    .assign (.at (.name "mbAddrN") (.num 3)) .is (.between .times (.num 2) (.paren (.between .minus (.between .minus (.between .over (.name "CurrMbAddr") (.num 2)) (.name "PicWidthInMbs")) (.num 1)))),
    .invoke "process_6_4_8" [.at (.name "mbAddrN") (.num 3)] [{ name := some "mbAddr", to := .at (.name "mbAddrN") (.num 3), merged := false }],
    .branch (.between .eq (.between .mod (.paren (.between .over (.name "CurrMbAddr") (.num 2))) (.name "PicWidthInMbs")) (.num 0))
      (.block [
        .forget (.at (.name "mbAddrN") (.num 3))]) .skip]

/-- H264 6.4.11, from its words. -/
def process_6_4_11 : Function where
  name := "process_6_4_11"
  «section» := "6.4.11"
  parameters := []
  body := []

/-- H264 6.4.11.1, from its words. -/
def process_6_4_11_1 : Function where
  name := "process_6_4_11_1"
  «section» := "6.4.11.1"
  parameters := []
  body := [
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .assign (.name "xD") .is (.at (.name "XD") (.name "N")),
        .assign (.name "yD") .is (.at (.name "YD") (.name "N")),
        .invoke "process_6_4_12" [.num 0, .name "xD", .name "yD"] [{ name := some "mbAddrAt", to := .at (.name "mbAddrN") (.name "N"), merged := false }]])]

/-- H264 6.4.11.2, from its words. -/
def process_6_4_11_2 : Function where
  name := "process_6_4_11_2"
  «section» := "6.4.11.2"
  parameters := ["luma8x8BlkIdx"]
  body := [
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .assign (.name "xD") .is (.at (.name "XD") (.name "N")),
        .assign (.name "yD") .is (.at (.name "YD") (.name "N")),
        .assign (.name "xN") .is (.between .plus (.between .times (.paren (.between .mod (.name "luma8x8BlkIdx") (.num 2))) (.num 8)) (.name "xD")),
        .assign (.name "yN") .is (.between .plus (.between .times (.paren (.between .over (.name "luma8x8BlkIdx") (.num 2))) (.num 8)) (.name "yD")),
        .invoke "process_6_4_12" [.num 0, .name "xN", .name "yN"] [{ name := some "mbAddrAt", to := .at (.name "mbAddrN") (.name "N"), merged := false }, { name := some "xW", to := .name "xW", merged := false }, { name := some "yW", to := .name "yW", merged := false }],
        .branch (.before .not (.there (.at (.name "mbAddrN") (.name "N"))))
          (.block [
            .forget (.at (.name "luma8x8BlkIdxN") (.name "N"))])
          (.block [
            .invoke "process_6_4_13_3" [.name "xW", .name "yW"] [{ name := some "luma8x8BlkIdx", to := .at (.name "luma8x8BlkIdxN") (.name "N"), merged := false }]])])]

/-- H264 6.4.11.3, from its words. -/
def process_6_4_11_3 : Function where
  name := "process_6_4_11_3"
  «section» := "6.4.11.3"
  parameters := ["luma8x8BlkIdx"]
  body := [
    .invoke "process_6_4_11_2" [.name "luma8x8BlkIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "luma8x8BlkIdxN", to := .name "luma8x8BlkIdxN", merged := false }]]

/-- H264 6.4.11.4, from its words. -/
def process_6_4_11_4 : Function where
  name := "process_6_4_11_4"
  «section» := "6.4.11.4"
  parameters := ["luma4x4BlkIdx"]
  body := [
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .assign (.name "xD") .is (.at (.name "XD") (.name "N")),
        .assign (.name "yD") .is (.at (.name "YD") (.name "N")),
        .invoke "process_6_4_3" [.name "luma4x4BlkIdx"] [{ name := some "x", to := .name "x", merged := false }, { name := some "y", to := .name "y", merged := false }],
        .assign (.name "xN") .is (.between .plus (.name "x") (.name "xD")),
        .assign (.name "yN") .is (.between .plus (.name "y") (.name "yD")),
        .invoke "process_6_4_12" [.num 0, .name "xN", .name "yN"] [{ name := some "mbAddrAt", to := .at (.name "mbAddrN") (.name "N"), merged := false }, { name := some "xW", to := .name "xW", merged := false }, { name := some "yW", to := .name "yW", merged := false }],
        .branch (.before .not (.there (.at (.name "mbAddrN") (.name "N"))))
          (.block [
            .forget (.at (.name "luma4x4BlkIdxN") (.name "N"))])
          (.block [
            .invoke "process_6_4_13_1" [.name "xW", .name "yW"] [{ name := some "luma4x4BlkIdx", to := .at (.name "luma4x4BlkIdxN") (.name "N"), merged := false }]])])]

/-- H264 6.4.11.5, from its words. -/
def process_6_4_11_5 : Function where
  name := "process_6_4_11_5"
  «section» := "6.4.11.5"
  parameters := ["chroma4x4BlkIdx"]
  body := [
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .assign (.name "xD") .is (.at (.name "XD") (.name "N")),
        .assign (.name "yD") .is (.at (.name "YD") (.name "N")),
        .invoke "process_6_4_7" [.name "chroma4x4BlkIdx"] [{ name := some "x", to := .name "x", merged := false }, { name := some "y", to := .name "y", merged := false }],
        .assign (.name "xN") .is (.between .plus (.name "x") (.name "xD")),
        .assign (.name "yN") .is (.between .plus (.name "y") (.name "yD")),
        .invoke "process_6_4_12" [.num 1, .name "xN", .name "yN"] [{ name := some "mbAddrAt", to := .at (.name "mbAddrN") (.name "N"), merged := false }, { name := some "xW", to := .name "xW", merged := false }, { name := some "yW", to := .name "yW", merged := false }],
        .branch (.before .not (.there (.at (.name "mbAddrN") (.name "N"))))
          (.block [
            .forget (.at (.name "chroma4x4BlkIdxN") (.name "N"))])
          (.block [
            .invoke "process_6_4_13_2" [.name "xW", .name "yW"] [{ name := some "chroma4x4BlkIdx", to := .at (.name "chroma4x4BlkIdxN") (.name "N"), merged := false }]])])]

/-- H264 6.4.11.6, from its words. -/
def process_6_4_11_6 : Function where
  name := "process_6_4_11_6"
  «section» := "6.4.11.6"
  parameters := ["luma4x4BlkIdx"]
  body := [
    .invoke "process_6_4_11_4" [.name "luma4x4BlkIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "luma4x4BlkIdxN", to := .name "luma4x4BlkIdxN", merged := false }]]

/-- H264 6.4.11.7, from its words. -/
def process_6_4_11_7 : Function where
  name := "process_6_4_11_7"
  «section» := "6.4.11.7"
  parameters := ["mbPartIdx", "currSubMbType", "subMbPartIdx"]
  body := [
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 3)) (.step (.after (.name "N") true))
      (.block [
        .invoke "process_6_4_2_1" [.name "mbPartIdx"] [{ name := some "x", to := .name "x", merged := false }, { name := some "y", to := .name "y", merged := false }],
        .branch (.paren (.between .or (.between .or (.between .eq (.name "mb_type") (.name "P_8x8")) (.between .eq (.name "mb_type") (.name "P_8x8ref0"))) (.between .eq (.name "mb_type") (.name "B_8x8"))))
          (.block [
            .invoke "process_6_4_2_2" [.name "mbPartIdx", .name "subMbPartIdx"] [{ name := some "x", to := .name "xS", merged := false }, { name := some "y", to := .name "yS", merged := false }]])
          (.block [
            .assign (.name "xS") .is (.num 0),
            .assign (.name "yS") .is (.num 0)]),
        .branch (.paren (.between .or (.between .or (.between .eq (.name "mb_type") (.name "P_Skip")) (.between .eq (.name "mb_type") (.name "B_Skip"))) (.between .eq (.name "mb_type") (.name "B_Direct_16x16"))))
          (.block [
            .assign (.name "predPartWidth") .is (.num 16)])
          (.branch (.between .eq (.name "mb_type") (.name "B_8x8"))
            (.block [
              .branch (.between .eq (.name "currSubMbType") (.name "B_Direct_8x8"))
                (.block [
                  .assign (.name "predPartWidth") .is (.num 16)])
                (.block [
                  .assign (.name "predPartWidth") .is (.call "SubMbPartWidth" [.at (.name "sub_mb_type") (.name "mbPartIdx")])])])
            (.branch (.paren (.between .or (.between .eq (.name "mb_type") (.name "P_8x8")) (.between .eq (.name "mb_type") (.name "P_8x8ref0"))))
              (.block [
                .assign (.name "predPartWidth") .is (.call "SubMbPartWidth" [.at (.name "sub_mb_type") (.name "mbPartIdx")])])
              (.block [
                .assign (.name "predPartWidth") .is (.call "MbPartWidth" [.name "mb_type"])]))),
        .block [
          .block [
            .assign (.name "xD") .is (.choice (.between .eq (.name "N") (.num 2)) (.name "predPartWidth") (.at (.name "XD") (.name "N"))),
            .assign (.name "yD") .is (.at (.name "YD") (.name "N"))]],
        .assign (.name "xN") .is (.between .plus (.between .plus (.name "x") (.name "xS")) (.name "xD")),
        .assign (.name "yN") .is (.between .plus (.between .plus (.name "y") (.name "yS")) (.name "yD")),
        .invoke "process_6_4_12" [.num 0, .name "xN", .name "yN"] [{ name := some "mbAddrAt", to := .at (.name "mbAddrN") (.name "N"), merged := false }, { name := some "xW", to := .name "xW", merged := false }, { name := some "yW", to := .name "yW", merged := false }],
        .branch (.there (.at (.name "mbAddrN") (.name "N")))
          (.block [
            .invoke "process_6_4_13_4" [.name "xW", .name "yW", .at (.name "TypeOf") (.at (.name "mbAddrN") (.name "N")), .at (.name "SubTypesOf") (.at (.name "mbAddrN") (.name "N"))] [{ name := some "mbPartIdx", to := .at (.name "mbPartIdxN") (.name "N"), merged := false }, { name := some "subMbPartIdx", to := .at (.name "subMbPartIdxN") (.name "N"), merged := false }],
            .branch (.between .and (.paren (.between .eq (.at (.name "mbAddrN") (.name "N")) (.name "CurrMbAddr"))) (.paren (.paren (.between .or (.between .gt (.at (.name "mbPartIdxN") (.name "N")) (.name "mbPartIdx")) (.paren (.between .and (.between .eq (.at (.name "mbPartIdxN") (.name "N")) (.name "mbPartIdx")) (.between .gt (.at (.name "subMbPartIdxN") (.name "N")) (.name "subMbPartIdx"))))))))
              (.block [
                .forget (.at (.name "mbAddrN") (.name "N"))]) .skip]) .skip])]

/-- H264 6.4.12, from its words. -/
def process_6_4_12 : Function where
  name := "process_6_4_12"
  «section» := "6.4.12"
  parameters := ["isChroma", "xN", "yN"]
  body := [
    .branch (.between .eq (.name "isChroma") (.num 0))
      (.block [
        .assign (.name "maxW") .is (.num 16),
        .assign (.name "maxH") .is (.num 16)])
      (.block [
        .assign (.name "maxW") .is (.name "MbWidthC"),
        .assign (.name "maxH") .is (.name "MbHeightC")]),
    .branch (.between .eq (.name "MbaffFrameFlag") (.num 0))
      (.block [
        .invoke "process_6_4_12_1" [.name "xN", .name "yN", .name "maxW", .name "maxH"] [{ name := some "mbAddrAt", to := .name "mbAddrAt", merged := false }, { name := some "xW", to := .name "xW", merged := false }, { name := some "yW", to := .name "yW", merged := false }]])
      (.block [
        .invoke "process_6_4_12_2" [.name "xN", .name "yN", .name "maxW", .name "maxH"] [{ name := some "mbAddrAt", to := .name "mbAddrAt", merged := false }, { name := some "xW", to := .name "xW", merged := false }, { name := some "yW", to := .name "yW", merged := false }]])]

/-- H264 6.4.12.1, from its words. -/
def process_6_4_12_1 : Function where
  name := "process_6_4_12_1"
  «section» := "6.4.12.1"
  parameters := ["xN", "yN", "maxW", "maxH"]
  body := [
    .invoke "process_6_4_9" [] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }],
    .block [
      .block [
        .forget (.name "mbAddrAt"),
        .branch (.between .lt (.name "yN") (.num 0))
          (.block [
            .branch (.between .lt (.name "xN") (.num 0))
              (.copy (.name "mbAddrAt") (.at (.name "mbAddrN") (.num 3)))
              (.branch (.between .lt (.name "xN") (.name "maxW"))
                (.copy (.name "mbAddrAt") (.at (.name "mbAddrN") (.num 1)))
                (.copy (.name "mbAddrAt") (.at (.name "mbAddrN") (.num 2))))])
          (.branch (.between .lt (.name "yN") (.name "maxH"))
            (.block [
              .branch (.between .lt (.name "xN") (.num 0))
                (.copy (.name "mbAddrAt") (.at (.name "mbAddrN") (.num 0)))
                (.branch (.between .lt (.name "xN") (.name "maxW"))
                  (.assign (.name "mbAddrAt") .is (.name "CurrMbAddr")) .skip)]) .skip)]],
    .assign (.name "xW") .is (.between .mod (.paren (.between .plus (.name "xN") (.name "maxW"))) (.name "maxW")),
    .assign (.name "yW") .is (.between .mod (.paren (.between .plus (.name "yN") (.name "maxH"))) (.name "maxH"))]

/-- H264 6.4.12.2, from its words. -/
def process_6_4_12_2 : Function where
  name := "process_6_4_12_2"
  «section» := "6.4.12.2"
  parameters := ["xN", "yN", "maxW", "maxH"]
  body := [
    .invoke "process_6_4_10" [] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }],
    .branch (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 0))
      (.block [
        .assign (.name "currMbFrameFlag") .is (.num 1)])
      (.block [
        .assign (.name "currMbFrameFlag") .is (.num 0)]),
    .branch (.between .eq (.between .mod (.name "CurrMbAddr") (.num 2)) (.num 0))
      (.block [
        .assign (.name "mbIsTopMbFlag") .is (.num 1)])
      (.block [
        .assign (.name "mbIsTopMbFlag") .is (.num 0)]),
    .block [
      .block [
        .assign (.name "yM") .is (.num 0),
        .forget (.name "mbAddrX"),
        .branch (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 1)))
          (.block [
            .copy (.name "mbAddrX") (.at (.name "mbAddrN") (.num 3))])
          (.branch (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 0)))
            (.block [
              .copy (.name "mbAddrX") (.at (.name "mbAddrN") (.num 0))])
            (.branch (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 1)))
              (.block [
                .copy (.name "mbAddrX") (.at (.name "mbAddrN") (.num 3))])
              (.branch (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 0)))
                (.block [
                  .copy (.name "mbAddrX") (.at (.name "mbAddrN") (.num 3))])
                (.branch (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 1)))
                  (.block [
                    .copy (.name "mbAddrX") (.at (.name "mbAddrN") (.num 0))])
                  (.branch (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 0)))
                    (.block [
                      .copy (.name "mbAddrX") (.at (.name "mbAddrN") (.num 0))])
                    (.branch (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 1)))
                      (.block [
                        .copy (.name "mbAddrX") (.at (.name "mbAddrN") (.num 0))])
                      (.branch (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 0)))
                        (.block [
                          .copy (.name "mbAddrX") (.at (.name "mbAddrN") (.num 0))])
                        (.branch (.between .and (.between .and (.between .and (.between .and (.between .ge (.name "xN") (.num 0)) (.between .le (.name "xN") (.between .minus (.name "maxW") (.num 1)))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 1)))
                          (.block [
                            .copy (.name "mbAddrX") (.at (.name "mbAddrN") (.num 1))])
                          (.branch (.between .and (.between .and (.between .and (.between .and (.between .ge (.name "xN") (.num 0)) (.between .le (.name "xN") (.between .minus (.name "maxW") (.num 1)))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 0)))
                            (.block [
                              .assign (.name "mbAddrX") .is (.name "CurrMbAddr")])
                            (.branch (.between .and (.between .and (.between .and (.between .and (.between .ge (.name "xN") (.num 0)) (.between .le (.name "xN") (.between .minus (.name "maxW") (.num 1)))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 1)))
                              (.block [
                                .copy (.name "mbAddrX") (.at (.name "mbAddrN") (.num 1))])
                              (.branch (.between .and (.between .and (.between .and (.between .and (.between .ge (.name "xN") (.num 0)) (.between .le (.name "xN") (.between .minus (.name "maxW") (.num 1)))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 0)))
                                (.block [
                                  .copy (.name "mbAddrX") (.at (.name "mbAddrN") (.num 1))])
                                (.branch (.between .and (.between .and (.between .and (.between .ge (.name "xN") (.num 0)) (.between .le (.name "xN") (.between .minus (.name "maxW") (.num 1)))) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1))))
                                  (.block [
                                    .assign (.name "mbAddrX") .is (.name "CurrMbAddr")])
                                  (.branch (.between .and (.between .and (.between .and (.between .gt (.name "xN") (.between .minus (.name "maxW") (.num 1))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 1)))
                                    (.block [
                                      .copy (.name "mbAddrX") (.at (.name "mbAddrN") (.num 2))])
                                    (.branch (.between .and (.between .and (.between .and (.between .gt (.name "xN") (.between .minus (.name "maxW") (.num 1))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 0)))
                                      (.block [
                                        .forget (.name "mbAddrX")])
                                      (.branch (.between .and (.between .and (.between .and (.between .gt (.name "xN") (.between .minus (.name "maxW") (.num 1))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 1)))
                                        (.block [
                                          .copy (.name "mbAddrX") (.at (.name "mbAddrN") (.num 2))])
                                        (.branch (.between .and (.between .and (.between .and (.between .gt (.name "xN") (.between .minus (.name "maxW") (.num 1))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 0)))
                                          (.block [
                                            .copy (.name "mbAddrX") (.at (.name "mbAddrN") (.num 2))])
                                          (.branch (.between .and (.between .and (.between .gt (.name "xN") (.between .minus (.name "maxW") (.num 1))) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1))))
                                            (.block [
                                              .forget (.name "mbAddrX")])
                                            (.branch (.between .and (.between .gt (.name "xN") (.between .minus (.name "maxW") (.num 1))) (.between .gt (.name "yN") (.between .minus (.name "maxH") (.num 1))))
                                              (.block [
                                                .forget (.name "mbAddrX")]) .skip))))))))))))))))))]],
    .branch (.before .not (.there (.name "mbAddrX")))
      (.block [
        .forget (.name "mbAddrAt")])
      (.block [
        .branch (.between .eq (.at (.name "MbIsField") (.name "mbAddrX")) (.num 0))
          (.block [
            .assign (.name "mbAddrXFrameFlag") .is (.num 1)])
          (.block [
            .assign (.name "mbAddrXFrameFlag") .is (.num 0)])]),
    .branch (.there (.name "mbAddrX"))
      (.block [
        .branch (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 1)))
          (.block [
            .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 3)) (.num 1)),
            .assign (.name "yM") .is (.name "yN")])
          (.branch (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 0))) (.between .eq (.name "mbAddrXFrameFlag") (.num 1)))
            (.block [
              .copy (.name "mbAddrAt") (.at (.name "mbAddrN") (.num 0)),
              .assign (.name "yM") .is (.name "yN")])
            (.branch (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 0))) (.between .eq (.name "mbAddrXFrameFlag") (.num 0)))
              (.block [
                .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 0)) (.num 1)),
                .assign (.name "yM") .is (.between .right (.paren (.between .plus (.name "yN") (.name "maxH"))) (.num 1))])
              (.branch (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 1))) (.between .eq (.name "mbAddrXFrameFlag") (.num 1)))
                (.block [
                  .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 3)) (.num 1)),
                  .assign (.name "yM") .is (.between .times (.num 2) (.name "yN"))])
                (.branch (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 1))) (.between .eq (.name "mbAddrXFrameFlag") (.num 0)))
                  (.block [
                    .copy (.name "mbAddrAt") (.at (.name "mbAddrN") (.num 3)),
                    .assign (.name "yM") .is (.name "yN")])
                  (.branch (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 0)))
                    (.block [
                      .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 3)) (.num 1)),
                      .assign (.name "yM") .is (.name "yN")])
                    (.branch (.between .and (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 1))) (.between .eq (.name "mbAddrXFrameFlag") (.num 1)))
                      (.block [
                        .copy (.name "mbAddrAt") (.at (.name "mbAddrN") (.num 0)),
                        .assign (.name "yM") .is (.name "yN")])
                      (.branch (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 1))) (.between .eq (.name "mbAddrXFrameFlag") (.num 0))) (.paren (.between .eq (.between .mod (.name "yN") (.num 2)) (.num 0))))
                        (.block [
                          .copy (.name "mbAddrAt") (.at (.name "mbAddrN") (.num 0)),
                          .assign (.name "yM") .is (.between .right (.name "yN") (.num 1))])
                        (.branch (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 1))) (.between .eq (.name "mbAddrXFrameFlag") (.num 0))) (.paren (.between .ne (.between .mod (.name "yN") (.num 2)) (.num 0))))
                          (.block [
                            .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 0)) (.num 1)),
                            .assign (.name "yM") .is (.between .right (.name "yN") (.num 1))])
                          (.branch (.between .and (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 0))) (.between .eq (.name "mbAddrXFrameFlag") (.num 1)))
                            (.block [
                              .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 0)) (.num 1)),
                              .assign (.name "yM") .is (.name "yN")])
                            (.branch (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 0))) (.between .eq (.name "mbAddrXFrameFlag") (.num 0))) (.paren (.between .eq (.between .mod (.name "yN") (.num 2)) (.num 0))))
                              (.block [
                                .copy (.name "mbAddrAt") (.at (.name "mbAddrN") (.num 0)),
                                .assign (.name "yM") .is (.between .right (.paren (.between .plus (.name "yN") (.name "maxH"))) (.num 1))])
                              (.branch (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 0))) (.between .eq (.name "mbAddrXFrameFlag") (.num 0))) (.paren (.between .ne (.between .mod (.name "yN") (.num 2)) (.num 0))))
                                (.block [
                                  .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 0)) (.num 1)),
                                  .assign (.name "yM") .is (.between .right (.paren (.between .plus (.name "yN") (.name "maxH"))) (.num 1))])
                                (.branch (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 1))) (.between .eq (.name "mbAddrXFrameFlag") (.num 1))) (.paren (.between .lt (.name "yN") (.paren (.between .over (.name "maxH") (.num 2))))))
                                  (.block [
                                    .copy (.name "mbAddrAt") (.at (.name "mbAddrN") (.num 0)),
                                    .assign (.name "yM") .is (.between .left (.name "yN") (.num 1))])
                                  (.branch (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 1))) (.between .eq (.name "mbAddrXFrameFlag") (.num 1))) (.paren (.between .ge (.name "yN") (.paren (.between .over (.name "maxH") (.num 2))))))
                                    (.block [
                                      .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 0)) (.num 1)),
                                      .assign (.name "yM") .is (.between .minus (.paren (.between .left (.name "yN") (.num 1))) (.name "maxH"))])
                                    (.branch (.between .and (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 1))) (.between .eq (.name "mbAddrXFrameFlag") (.num 0)))
                                      (.block [
                                        .copy (.name "mbAddrAt") (.at (.name "mbAddrN") (.num 0)),
                                        .assign (.name "yM") .is (.name "yN")])
                                      (.branch (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 0))) (.between .eq (.name "mbAddrXFrameFlag") (.num 1))) (.paren (.between .lt (.name "yN") (.paren (.between .over (.name "maxH") (.num 2))))))
                                        (.block [
                                          .copy (.name "mbAddrAt") (.at (.name "mbAddrN") (.num 0)),
                                          .assign (.name "yM") .is (.between .plus (.paren (.between .left (.name "yN") (.num 1))) (.num 1))])
                                        (.branch (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 0))) (.between .eq (.name "mbAddrXFrameFlag") (.num 1))) (.paren (.between .ge (.name "yN") (.paren (.between .over (.name "maxH") (.num 2))))))
                                          (.block [
                                            .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 0)) (.num 1)),
                                            .assign (.name "yM") .is (.between .minus (.between .plus (.paren (.between .left (.name "yN") (.num 1))) (.num 1)) (.name "maxH"))])
                                          (.branch (.between .and (.between .and (.between .and (.between .and (.between .and (.between .lt (.name "xN") (.num 0)) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1)))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 0))) (.between .eq (.name "mbAddrXFrameFlag") (.num 0)))
                                            (.block [
                                              .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 0)) (.num 1)),
                                              .assign (.name "yM") .is (.name "yN")])
                                            (.branch (.between .and (.between .and (.between .and (.between .and (.between .ge (.name "xN") (.num 0)) (.between .le (.name "xN") (.between .minus (.name "maxW") (.num 1)))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 1)))
                                              (.block [
                                                .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 1)) (.num 1)),
                                                .assign (.name "yM") .is (.name "yN")])
                                              (.branch (.between .and (.between .and (.between .and (.between .and (.between .ge (.name "xN") (.num 0)) (.between .le (.name "xN") (.between .minus (.name "maxW") (.num 1)))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 0)))
                                                (.block [
                                                  .assign (.name "mbAddrAt") .is (.between .minus (.name "CurrMbAddr") (.num 1)),
                                                  .assign (.name "yM") .is (.name "yN")])
                                                (.branch (.between .and (.between .and (.between .and (.between .and (.between .and (.between .ge (.name "xN") (.num 0)) (.between .le (.name "xN") (.between .minus (.name "maxW") (.num 1)))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 1))) (.between .eq (.name "mbAddrXFrameFlag") (.num 1)))
                                                  (.block [
                                                    .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 1)) (.num 1)),
                                                    .assign (.name "yM") .is (.between .times (.num 2) (.name "yN"))])
                                                  (.branch (.between .and (.between .and (.between .and (.between .and (.between .and (.between .ge (.name "xN") (.num 0)) (.between .le (.name "xN") (.between .minus (.name "maxW") (.num 1)))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 1))) (.between .eq (.name "mbAddrXFrameFlag") (.num 0)))
                                                    (.block [
                                                      .copy (.name "mbAddrAt") (.at (.name "mbAddrN") (.num 1)),
                                                      .assign (.name "yM") .is (.name "yN")])
                                                    (.branch (.between .and (.between .and (.between .and (.between .and (.between .ge (.name "xN") (.num 0)) (.between .le (.name "xN") (.between .minus (.name "maxW") (.num 1)))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 0)))
                                                      (.block [
                                                        .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 1)) (.num 1)),
                                                        .assign (.name "yM") .is (.name "yN")])
                                                      (.branch (.between .and (.between .and (.between .and (.between .ge (.name "xN") (.num 0)) (.between .le (.name "xN") (.between .minus (.name "maxW") (.num 1)))) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1))))
                                                        (.block [
                                                          .assign (.name "mbAddrAt") .is (.name "CurrMbAddr"),
                                                          .assign (.name "yM") .is (.name "yN")])
                                                        (.branch (.between .and (.between .and (.between .and (.between .gt (.name "xN") (.between .minus (.name "maxW") (.num 1))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 1)))
                                                          (.block [
                                                            .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 2)) (.num 1)),
                                                            .assign (.name "yM") .is (.name "yN")])
                                                          (.branch (.between .and (.between .and (.between .and (.between .gt (.name "xN") (.between .minus (.name "maxW") (.num 1))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 1))) (.between .eq (.name "mbIsTopMbFlag") (.num 0)))
                                                            (.block [
                                                              .forget (.name "mbAddrAt")])
                                                            (.branch (.between .and (.between .and (.between .and (.between .and (.between .gt (.name "xN") (.between .minus (.name "maxW") (.num 1))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 1))) (.between .eq (.name "mbAddrXFrameFlag") (.num 1)))
                                                              (.block [
                                                                .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 2)) (.num 1)),
                                                                .assign (.name "yM") .is (.between .times (.num 2) (.name "yN"))])
                                                              (.branch (.between .and (.between .and (.between .and (.between .and (.between .gt (.name "xN") (.between .minus (.name "maxW") (.num 1))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 1))) (.between .eq (.name "mbAddrXFrameFlag") (.num 0)))
                                                                (.block [
                                                                  .copy (.name "mbAddrAt") (.at (.name "mbAddrN") (.num 2)),
                                                                  .assign (.name "yM") .is (.name "yN")])
                                                                (.branch (.between .and (.between .and (.between .and (.between .gt (.name "xN") (.between .minus (.name "maxW") (.num 1))) (.between .lt (.name "yN") (.num 0))) (.between .eq (.name "currMbFrameFlag") (.num 0))) (.between .eq (.name "mbIsTopMbFlag") (.num 0)))
                                                                  (.block [
                                                                    .assign (.name "mbAddrAt") .is (.between .plus (.at (.name "mbAddrN") (.num 2)) (.num 1)),
                                                                    .assign (.name "yM") .is (.name "yN")])
                                                                  (.branch (.between .and (.between .and (.between .gt (.name "xN") (.between .minus (.name "maxW") (.num 1))) (.between .ge (.name "yN") (.num 0))) (.between .le (.name "yN") (.between .minus (.name "maxH") (.num 1))))
                                                                    (.block [
                                                                      .forget (.name "mbAddrAt")])
                                                                    (.branch (.between .and (.between .gt (.name "xN") (.between .minus (.name "maxW") (.num 1))) (.between .gt (.name "yN") (.between .minus (.name "maxH") (.num 1))))
                                                                      (.block [
                                                                        .forget (.name "mbAddrAt")]) .skip))))))))))))))))))))))))))))))]) .skip,
    .assign (.name "xW") .is (.between .mod (.paren (.between .plus (.name "xN") (.name "maxW"))) (.name "maxW")),
    .assign (.name "yW") .is (.between .mod (.paren (.between .plus (.name "yM") (.name "maxH"))) (.name "maxH"))]

/-- H264 6.4.13, from its words. -/
def process_6_4_13 : Function where
  name := "process_6_4_13"
  «section» := "6.4.13"
  parameters := []
  body := []

/-- H264 6.4.13.1, from its words. -/
def process_6_4_13_1 : Function where
  name := "process_6_4_13_1"
  «section» := "6.4.13.1"
  parameters := ["xP", "yP"]
  body := [
    .assign (.name "luma4x4BlkIdx") .is (.between .plus (.between .plus (.between .plus (.between .times (.num 8) (.paren (.between .over (.name "yP") (.num 8)))) (.between .times (.num 4) (.paren (.between .over (.name "xP") (.num 8))))) (.between .times (.num 2) (.paren (.between .over (.paren (.between .mod (.name "yP") (.num 8))) (.num 4))))) (.paren (.between .over (.paren (.between .mod (.name "xP") (.num 8))) (.num 4))))]

/-- H264 6.4.13.2, from its words. -/
def process_6_4_13_2 : Function where
  name := "process_6_4_13_2"
  «section» := "6.4.13.2"
  parameters := ["xP", "yP"]
  body := [
    .assign (.name "chroma4x4BlkIdx") .is (.between .plus (.between .times (.num 2) (.paren (.between .over (.name "yP") (.num 4)))) (.paren (.between .over (.name "xP") (.num 4))))]

/-- H264 6.4.13.3, from its words. -/
def process_6_4_13_3 : Function where
  name := "process_6_4_13_3"
  «section» := "6.4.13.3"
  parameters := ["xP", "yP"]
  body := [
    .assign (.name "luma8x8BlkIdx") .is (.between .plus (.between .times (.num 2) (.paren (.between .over (.name "yP") (.num 8)))) (.paren (.between .over (.name "xP") (.num 8))))]

/-- H264 6.4.13.4, from its words. -/
def process_6_4_13_4 : Function where
  name := "process_6_4_13_4"
  «section» := "6.4.13.4"
  parameters := ["xP", "yP", "mbType", "subMbType"]
  body := [
    .branch (.between .or (.between .lt (.name "mbType") (.num 100)) (.between .eq (.name "mbType") (.num 300)))
      (.block [
        .assign (.name "mbPartIdx") .is (.num 0)])
      (.block [
        .assign (.name "mbPartIdx") .is (.between .plus (.between .times (.paren (.between .over (.num 16) (.call "MbPartWidth" [.name "mbType"]))) (.paren (.between .over (.name "yP") (.call "MbPartHeight" [.name "mbType"])))) (.paren (.between .over (.name "xP") (.call "MbPartWidth" [.name "mbType"]))))]),
    .branch (.paren (.between .and (.between .and (.between .and (.between .and (.between .ne (.name "mbType") (.name "P_8x8")) (.between .ne (.name "mbType") (.name "P_8x8ref0"))) (.between .ne (.name "mbType") (.name "B_8x8"))) (.between .ne (.name "mbType") (.name "B_Skip"))) (.between .ne (.name "mbType") (.name "B_Direct_16x16"))))
      (.block [
        .assign (.name "subMbPartIdx") .is (.num 0)])
      (.branch (.paren (.between .or (.between .eq (.name "mbType") (.name "B_Skip")) (.between .eq (.name "mbType") (.name "B_Direct_16x16"))))
        (.block [
          .assign (.name "subMbPartIdx") .is (.between .plus (.between .times (.num 2) (.paren (.between .over (.paren (.between .mod (.name "yP") (.num 8))) (.num 4)))) (.paren (.between .over (.paren (.between .mod (.name "xP") (.num 8))) (.num 4))))])
        (.block [
          .assign (.name "subMbPartIdx") .is (.between .plus (.between .times (.paren (.between .over (.num 8) (.call "SubMbPartWidth" [.at (.name "subMbType") (.name "mbPartIdx")]))) (.paren (.between .over (.paren (.between .mod (.name "yP") (.num 8))) (.call "SubMbPartHeight" [.at (.name "subMbType") (.name "mbPartIdx")])))) (.paren (.between .over (.paren (.between .mod (.name "xP") (.num 8))) (.call "SubMbPartWidth" [.at (.name "subMbType") (.name "mbPartIdx")]))))]))]

/-- H264 6.4.11, from the rows of its tables. -/
def XD : Table where
  name := "XD"
  «section» := "6.4.11"
  sizes := [.num 4]
  values := .numbers [4] 1 (-1) [
    0x6]

/-- H264 6.4.11, from the rows of its tables. -/
def YD : Table where
  name := "YD"
  «section» := "6.4.11"
  sizes := [.num 4]
  values := .numbers [4] 1 (-1) [
    0x1]

end Codecs.H264
