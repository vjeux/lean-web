-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 8.7 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 8.7, from its words. -/
def begin_filtering : Function where
  name := "begin_filtering"
  «section» := "8.7"
  parameters := []
  body := [
    .assign (.name "SliceNumber") .is (.at (.name "SliceOf") (.name "CurrMbAddr")),
    .assign (.name "disable_deblocking_filter_idc") .is (.at (.name "DisableOf") (.name "SliceNumber")),
    .assign (.name "transform_size_8x8_flag") .is (.at (.name "Has8x8Of") (.name "CurrMbAddr")),
    .assign (.name "mb_field_decoding_flag") .is (.at (.name "MbIsField") (.name "CurrMbAddr"))]

/-- H264 8.7.1, from its words. -/
def begin_edge : Function where
  name := "begin_edge"
  «section» := "8.7.1"
  parameters := ["isVertical", "x", "y", "step"]
  body := [
    .assign (.name "EdgeIsVertical") .is (.name "isVertical"),
    .assign (.name "EdgeX") .is (.name "x"),
    .assign (.name "EdgeY") .is (.name "y"),
    .assign (.name "EdgeStep") .is (.name "step"),
    .forLoop (.assign (.name "side") .is (.num 0)) (.between .lt (.name "side") (.num 2)) (.step (.after (.name "side") true))
      (.step (.call "find_side" [.name "side"]))]

/-- H264 8.7.1, from its words. -/
def LineOfSide : Function where
  name := "LineOfSide"
  «section» := "8.7.1"
  parameters := ["side"]
  body := [
    .give (some (.choice (.between .and (.between .eq (.name "side") (.num 0)) (.before .not (.name "EdgeIsVertical"))) (.between .minus (.name "EdgeY") (.name "EdgeStep")) (.name "EdgeY")))]

/-- H264 8.7.1, from its words. -/
def find_side : Function where
  name := "find_side"
  «section» := "8.7.1"
  parameters := ["side"]
  body := [
    .assign (.name "x") .is (.choice (.between .and (.between .eq (.name "side") (.num 0)) (.name "EdgeIsVertical")) (.between .minus (.name "EdgeX") (.num 1)) (.name "EdgeX")),
    .assign (.name "y") .is (.call "LineOfSide" [.name "side"]),
    .assign (.at (.name "XInSide") (.name "side")) .is (.between .mod (.name "x") (.num 16)),
    .branch (.name "MbaffFrameFlag")
      (.block [
        .assign (.name "pair") .is (.between .plus (.between .times (.between .over (.name "y") (.num 32)) (.name "PicWidthInMbs")) (.between .over (.name "x") (.num 16))),
        .assign (.name "isField") .is (.at (.name "MbIsField") (.between .times (.num 2) (.name "pair"))),
        .assign (.at (.name "MbSide") (.name "side")) .is (.between .plus (.between .times (.num 2) (.name "pair")) (.paren (.choice (.name "isField") (.between .mod (.name "y") (.num 2)) (.between .over (.between .mod (.name "y") (.num 32)) (.num 16))))),
        .assign (.at (.name "YInSide") (.name "side")) .is (.choice (.name "isField") (.between .over (.between .mod (.name "y") (.num 32)) (.num 2)) (.between .mod (.name "y") (.num 16)))])
      (.block [
        .assign (.at (.name "MbSide") (.name "side")) .is (.between .plus (.between .times (.between .over (.name "y") (.num 16)) (.name "PicWidthInMbs")) (.between .over (.name "x") (.num 16))),
        .assign (.at (.name "YInSide") (.name "side")) .is (.between .mod (.name "y") (.num 16))])]

/-- H264 8.7.1, from its words. -/
def MbOfSide : Function where
  name := "MbOfSide"
  «section» := "8.7.1"
  parameters := ["side"]
  body := [
    .give (some (.at (.name "MbSide") (.name "side")))]

/-- H264 8.7.1, from its words. -/
def LineOfLuma : Function where
  name := "LineOfLuma"
  «section» := "8.7.1"
  parameters := ["y"]
  body := [
    .branch (.between .and (.name "MbaffFrameFlag") (.between .eq (.name "SubHeightC") (.num 2)))
      (.give (some (.between .plus (.between .times (.num 4) (.paren (.between .over (.name "y") (.num 2)))) (.between .mod (.name "y") (.num 2))))) .skip,
    .give (some (.between .times (.name "SubHeightC") (.name "y")))]

/-- H264 8.7.2.1, from its words. -/
def BothAreFrames : Function where
  name := "BothAreFrames"
  «section» := "8.7.2.1"
  parameters := []
  body := [
    .give (some (.between .and (.before .not (.at (.name "MbIsField") (.call "MbOfSide" [.num 0]))) (.before .not (.at (.name "MbIsField") (.call "MbOfSide" [.num 1])))))]

/-- H264 8.7.2.1, from its words. -/
def EitherIsIntra : Function where
  name := "EitherIsIntra"
  «section» := "8.7.2.1"
  parameters := []
  body := [
    .give (some (.between .or (.before .not (.call "MbIsInter" [.call "MbOfSide" [.num 0]])) (.before .not (.call "MbIsInter" [.call "MbOfSide" [.num 1]]))))]

/-- H264 8.7.2.1, from its words. -/
def EitherSwitches : Function where
  name := "EitherSwitches"
  «section» := "8.7.2.1"
  parameters := []
  body := [
    .give (some (.between .or (.between .ge (.between .mod (.at (.name "SliceTypeOf") (.at (.name "SliceOf") (.call "MbOfSide" [.num 0]))) (.num 5)) (.num 3)) (.between .ge (.between .mod (.at (.name "SliceTypeOf") (.at (.name "SliceOf") (.call "MbOfSide" [.num 1]))) (.num 5)) (.num 3))))]

/-- H264 8.7.2.1, from its words. -/
def HasLevels : Function where
  name := "HasLevels"
  «section» := "8.7.2.1"
  parameters := ["side", "count"]
  body := [
    .assign (.name "x") .is (.at (.name "XInSide") (.name "side")),
    .assign (.name "y") .is (.at (.name "YInSide") (.name "side")),
    .assign (.name "first") .is (.between .times (.between .over (.paren (.between .plus (.between .plus (.between .plus (.between .times (.between .over (.name "y") (.num 8)) (.num 8)) (.between .times (.between .over (.name "x") (.num 8)) (.num 4))) (.between .times (.between .over (.between .mod (.name "y") (.num 8)) (.num 4)) (.num 2))) (.between .over (.between .mod (.name "x") (.num 8)) (.num 4)))) (.name "count")) (.name "count")),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "count")) (.step (.after (.name "i") true))
      (.branch (.between .gt (.at (.at (.at (.name "CountOf") (.num 0)) (.call "MbOfSide" [.name "side"])) (.between .plus (.name "first") (.name "i"))) (.num 0))
        (.give (some (.num 1))) .skip),
    .give (some (.num 0))]

/-- H264 8.7.2.1, from its words. -/
def BlockOfSide : Function where
  name := "BlockOfSide"
  «section» := "8.7.2.1"
  parameters := ["side"]
  body := [
    .give (some (.between .plus (.between .times (.between .over (.at (.name "YInSide") (.name "side")) (.num 4)) (.num 4)) (.between .over (.at (.name "XInSide") (.name "side")) (.num 4))))]

/-- H264 8.7.2.1, from its words. -/
def PictureOfSide : Function where
  name := "PictureOfSide"
  «section» := "8.7.2.1"
  parameters := ["side", "X"]
  body := [
    .give (some (.at (.at (.at (.name "PictureAt") (.call "MbOfSide" [.name "side"])) (.name "X")) (.call "BlockOfSide" [.name "side"])))]

/-- H264 8.7.2.1, from its words. -/
def CountOfSide : Function where
  name := "CountOfSide"
  «section» := "8.7.2.1"
  parameters := ["side"]
  body := [
    .give (some (.between .plus (.paren (.between .ge (.call "PictureOfSide" [.name "side", .num 0]) (.num 0))) (.paren (.between .ge (.call "PictureOfSide" [.name "side", .num 1]) (.num 0)))))]

/-- H264 8.7.2.1, from its words. -/
def IsFar : Function where
  name := "IsFar"
  «section» := "8.7.2.1"
  parameters := ["a", "b"]
  body := [
    .branch (.between .ge (.call "Abs" [.between .minus (.at (.at (.at (.at (.name "MotionAt") (.call "MbOfSide" [.num 0])) (.name "a")) (.call "BlockOfSide" [.num 0])) (.num 0)) (.at (.at (.at (.at (.name "MotionAt") (.call "MbOfSide" [.num 1])) (.name "b")) (.call "BlockOfSide" [.num 1])) (.num 0))]) (.num 4))
      (.give (some (.num 1))) .skip,
    .give (some (.between .ge (.call "Abs" [.between .minus (.at (.at (.at (.at (.name "MotionAt") (.call "MbOfSide" [.num 0])) (.name "a")) (.call "BlockOfSide" [.num 0])) (.num 1)) (.at (.at (.at (.at (.name "MotionAt") (.call "MbOfSide" [.num 1])) (.name "b")) (.call "BlockOfSide" [.num 1])) (.num 1))]) (.paren (.choice (.at (.name "MbIsField") (.call "MbOfSide" [.num 0])) (.num 2) (.num 4)))))]

/-- H264 8.7.2.1, from its words. -/
def HaveSamePictures : Function where
  name := "HaveSamePictures"
  «section» := "8.7.2.1"
  parameters := []
  body := [
    .branch (.between .and (.between .eq (.call "PictureOfSide" [.num 0, .num 0]) (.call "PictureOfSide" [.num 1, .num 0])) (.between .eq (.call "PictureOfSide" [.num 0, .num 1]) (.call "PictureOfSide" [.num 1, .num 1])))
      (.give (some (.num 1))) .skip,
    .give (some (.between .and (.between .eq (.call "PictureOfSide" [.num 0, .num 0]) (.call "PictureOfSide" [.num 1, .num 1])) (.between .eq (.call "PictureOfSide" [.num 0, .num 1]) (.call "PictureOfSide" [.num 1, .num 0]))))]

/-- H264 8.7.2.1, from its words. -/
def MotionDiffers : Function where
  name := "MotionDiffers"
  «section» := "8.7.2.1"
  parameters := ["how"]
  body := [
    .branch (.between .eq (.name "how") (.num 0))
      (.give (some (.before .not (.call "HaveSamePictures" [])))) .skip,
    .branch (.between .eq (.name "how") (.num 1))
      (.give (some (.between .and (.between .and (.between .eq (.call "CountOfSide" [.num 0]) (.num 1)) (.between .eq (.call "CountOfSide" [.num 1]) (.num 1))) (.call "IsFar" [.between .lt (.call "PictureOfSide" [.num 0, .num 0]) (.num 0), .between .lt (.call "PictureOfSide" [.num 1, .num 0]) (.num 0)])))) .skip,
    .branch (.between .eq (.name "how") (.num 2))
      (.block [
        .branch (.between .or (.between .ne (.call "CountOfSide" [.num 0]) (.num 2)) (.between .eq (.call "PictureOfSide" [.num 0, .num 0]) (.call "PictureOfSide" [.num 0, .num 1])))
          (.give (some (.num 0))) .skip,
        .branch (.between .eq (.call "PictureOfSide" [.num 0, .num 0]) (.call "PictureOfSide" [.num 1, .num 0]))
          (.give (some (.between .or (.call "IsFar" [.num 0, .num 0]) (.call "IsFar" [.num 1, .num 1])))) .skip,
        .give (some (.between .or (.call "IsFar" [.num 0, .num 1]) (.call "IsFar" [.num 1, .num 0])))]) .skip,
    .branch (.between .eq (.name "how") (.num 3))
      (.give (some (.between .and (.between .eq (.call "CountOfSide" [.num 0]) (.num 2)) (.between .eq (.call "PictureOfSide" [.num 0, .num 0]) (.call "PictureOfSide" [.num 0, .num 1]))))) .skip,
    .branch (.between .eq (.name "how") (.num 4))
      (.give (some (.between .or (.call "IsFar" [.num 0, .num 0]) (.call "IsFar" [.num 1, .num 1])))) .skip,
    .give (some (.between .or (.call "IsFar" [.num 0, .num 1]) (.call "IsFar" [.num 1, .num 0])))]

/-- H264 8.7.2.3, from its words. -/
def Clip1 : Function where
  name := "Clip1"
  «section» := "8.7.2.3"
  parameters := ["x"]
  body := [
    .give (some (.choice (.between .eq (.name "Component") (.num 0)) (.call "Clip1_Y" [.name "x"]) (.call "Clip1_C" [.name "x"])))]

/-- H264 8.7, from its words. -/
def process_8_7 : Function where
  name := "process_8_7"
  «section» := "8.7"
  parameters := []
  body := [
    .forLoop (.assign (.name "CurrMbAddr") .is (.num 0)) (.between .lt (.name "CurrMbAddr") (.name "PicSizeInMbs")) (.step (.after (.name "CurrMbAddr") true))
      (.block [
        .step (.call "begin_filtering" []),
        .block [
          .invoke "process_6_4_11_1" [] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }],
          .branch (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.name "mb_field_decoding_flag") (.num 1)))
            (.block [
              .assign (.name "fieldMbInFrameFlag") .is (.num 1)])
            (.block [
              .assign (.name "fieldMbInFrameFlag") .is (.num 0)]),
          .branch (.between .eq (.name "disable_deblocking_filter_idc") (.num 1))
            (.block [
              .assign (.name "filterInternalEdgesFlag") .is (.num 0)])
            (.block [
              .assign (.name "filterInternalEdgesFlag") .is (.num 1)]),
          .branch (.between .or (.between .or (.between .or (.paren (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 0)) (.between .eq (.between .mod (.name "CurrMbAddr") (.name "PicWidthInMbs")) (.num 0)))) (.paren (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.between .mod (.paren (.between .right (.name "CurrMbAddr") (.num 1))) (.name "PicWidthInMbs")) (.num 0))))) (.between .eq (.name "disable_deblocking_filter_idc") (.num 1))) (.paren (.between .and (.between .eq (.name "disable_deblocking_filter_idc") (.num 2)) (.before .not (.there (.at (.name "mbAddrN") (.num 0)))))))
            (.block [
              .assign (.name "filterLeftMbEdgeFlag") .is (.num 0)])
            (.block [
              .assign (.name "filterLeftMbEdgeFlag") .is (.num 1)]),
          .branch (.between .or (.between .or (.between .or (.between .or (.paren (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 0)) (.between .lt (.name "CurrMbAddr") (.name "PicWidthInMbs")))) (.paren (.between .and (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .lt (.paren (.between .right (.name "CurrMbAddr") (.num 1))) (.name "PicWidthInMbs"))) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 1))))) (.paren (.between .and (.between .and (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .lt (.paren (.between .right (.name "CurrMbAddr") (.num 1))) (.name "PicWidthInMbs"))) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 0))) (.between .eq (.between .mod (.name "CurrMbAddr") (.num 2)) (.num 0))))) (.between .eq (.name "disable_deblocking_filter_idc") (.num 1))) (.paren (.between .and (.between .eq (.name "disable_deblocking_filter_idc") (.num 2)) (.before .not (.there (.at (.name "mbAddrN") (.num 1)))))))
            (.block [
              .assign (.name "filterTopMbEdgeFlag") .is (.num 0)])
            (.block [
              .assign (.name "filterTopMbEdgeFlag") .is (.num 1)]),
          .branch (.between .eq (.name "filterLeftMbEdgeFlag") (.num 1))
            (.block [
              .block [
                .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.num 15)) (.step (.after (.name "k") true))
                  (.block [
                    .assign (.at (.name "xE") (.name "k")) .is (.num 0),
                    .assign (.at (.name "yE") (.name "k")) .is (.name "k")]),
                .invoke "process_8_7_1" [.num 0, .name "iCbCr", .num 1, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []]]) .skip,
          .branch (.between .eq (.name "filterInternalEdgesFlag") (.num 1))
            (.block [
              .branch (.between .eq (.name "transform_size_8x8_flag") (.num 0))
                (.block [
                  .block [
                    .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.num 15)) (.step (.after (.name "k") true))
                      (.block [
                        .assign (.at (.name "xE") (.name "k")) .is (.num 4),
                        .assign (.at (.name "yE") (.name "k")) .is (.name "k")]),
                    .invoke "process_8_7_1" [.num 0, .name "iCbCr", .num 1, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []]]) .skip,
              .block [
                .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.num 15)) (.step (.after (.name "k") true))
                  (.block [
                    .assign (.at (.name "xE") (.name "k")) .is (.num 8),
                    .assign (.at (.name "yE") (.name "k")) .is (.name "k")]),
                .invoke "process_8_7_1" [.num 0, .name "iCbCr", .num 1, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []],
              .branch (.between .eq (.name "transform_size_8x8_flag") (.num 0))
                (.block [
                  .block [
                    .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.num 15)) (.step (.after (.name "k") true))
                      (.block [
                        .assign (.at (.name "xE") (.name "k")) .is (.num 12),
                        .assign (.at (.name "yE") (.name "k")) .is (.name "k")]),
                    .invoke "process_8_7_1" [.num 0, .name "iCbCr", .num 1, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []]]) .skip]) .skip,
          .branch (.between .eq (.name "filterTopMbEdgeFlag") (.num 1))
            (.block [
              .branch (.between .and (.between .and (.between .and (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.paren (.between .mod (.name "CurrMbAddr") (.num 2))) (.num 0))) (.between .ge (.name "CurrMbAddr") (.between .times (.num 2) (.name "PicWidthInMbs")))) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 0))) (.between .eq (.at (.name "MbIsField") (.paren (.between .plus (.between .minus (.name "CurrMbAddr") (.between .times (.num 2) (.name "PicWidthInMbs"))) (.num 1)))) (.num 1)))
                (.block [
                  .block [
                    .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.num 15)) (.step (.after (.name "k") true))
                      (.block [
                        .assign (.at (.name "xE") (.name "k")) .is (.name "k"),
                        .assign (.at (.name "yE") (.name "k")) .is (.num 0)]),
                    .invoke "process_8_7_1" [.num 0, .name "iCbCr", .num 0, .num 1, .name "xE", .name "yE"] []],
                  .block [
                    .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.num 15)) (.step (.after (.name "k") true))
                      (.block [
                        .assign (.at (.name "xE") (.name "k")) .is (.name "k"),
                        .assign (.at (.name "yE") (.name "k")) .is (.num 1)]),
                    .invoke "process_8_7_1" [.num 0, .name "iCbCr", .num 0, .num 1, .name "xE", .name "yE"] []]])
                (.block [
                  .block [
                    .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.num 15)) (.step (.after (.name "k") true))
                      (.block [
                        .assign (.at (.name "xE") (.name "k")) .is (.name "k"),
                        .assign (.at (.name "yE") (.name "k")) .is (.num 0)]),
                    .invoke "process_8_7_1" [.num 0, .name "iCbCr", .num 0, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []]])]) .skip,
          .branch (.between .eq (.name "filterInternalEdgesFlag") (.num 1))
            (.block [
              .branch (.between .eq (.name "transform_size_8x8_flag") (.num 0))
                (.block [
                  .block [
                    .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.num 15)) (.step (.after (.name "k") true))
                      (.block [
                        .assign (.at (.name "xE") (.name "k")) .is (.name "k"),
                        .assign (.at (.name "yE") (.name "k")) .is (.num 4)]),
                    .invoke "process_8_7_1" [.num 0, .name "iCbCr", .num 0, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []]]) .skip,
              .block [
                .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.num 15)) (.step (.after (.name "k") true))
                  (.block [
                    .assign (.at (.name "xE") (.name "k")) .is (.name "k"),
                    .assign (.at (.name "yE") (.name "k")) .is (.num 8)]),
                .invoke "process_8_7_1" [.num 0, .name "iCbCr", .num 0, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []],
              .branch (.between .eq (.name "transform_size_8x8_flag") (.num 0))
                (.block [
                  .block [
                    .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.num 15)) (.step (.after (.name "k") true))
                      (.block [
                        .assign (.at (.name "xE") (.name "k")) .is (.name "k"),
                        .assign (.at (.name "yE") (.name "k")) .is (.num 12)]),
                    .invoke "process_8_7_1" [.num 0, .name "iCbCr", .num 0, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []]]) .skip]) .skip,
          .branch (.between .ne (.name "ChromaArrayType") (.num 0))
            (.block [
              .forLoop (.assign (.name "iCbCr") .is (.num 0)) (.between .le (.name "iCbCr") (.num 1)) (.step (.after (.name "iCbCr") true))
                (.block [
                  .branch (.between .eq (.name "filterLeftMbEdgeFlag") (.num 1))
                    (.block [
                      .block [
                        .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.between .minus (.name "MbHeightC") (.num 1))) (.step (.after (.name "k") true))
                          (.block [
                            .assign (.at (.name "xE") (.name "k")) .is (.num 0),
                            .assign (.at (.name "yE") (.name "k")) .is (.name "k")]),
                        .invoke "process_8_7_1" [.num 1, .name "iCbCr", .num 1, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []]]) .skip,
                  .branch (.between .eq (.name "filterInternalEdgesFlag") (.num 1))
                    (.block [
                      .branch (.between .or (.paren (.between .ne (.name "ChromaArrayType") (.num 3))) (.paren (.between .eq (.name "transform_size_8x8_flag") (.num 0))))
                        (.block [
                          .block [
                            .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.between .minus (.name "MbHeightC") (.num 1))) (.step (.after (.name "k") true))
                              (.block [
                                .assign (.at (.name "xE") (.name "k")) .is (.num 4),
                                .assign (.at (.name "yE") (.name "k")) .is (.name "k")]),
                            .invoke "process_8_7_1" [.num 1, .name "iCbCr", .num 1, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []]]) .skip,
                      .branch (.between .eq (.name "ChromaArrayType") (.num 3))
                        (.block [
                          .block [
                            .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.between .minus (.name "MbHeightC") (.num 1))) (.step (.after (.name "k") true))
                              (.block [
                                .assign (.at (.name "xE") (.name "k")) .is (.num 8),
                                .assign (.at (.name "yE") (.name "k")) .is (.name "k")]),
                            .invoke "process_8_7_1" [.num 1, .name "iCbCr", .num 1, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []]]) .skip,
                      .branch (.between .and (.between .eq (.name "ChromaArrayType") (.num 3)) (.between .eq (.name "transform_size_8x8_flag") (.num 0)))
                        (.block [
                          .block [
                            .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.between .minus (.name "MbHeightC") (.num 1))) (.step (.after (.name "k") true))
                              (.block [
                                .assign (.at (.name "xE") (.name "k")) .is (.num 12),
                                .assign (.at (.name "yE") (.name "k")) .is (.name "k")]),
                            .invoke "process_8_7_1" [.num 1, .name "iCbCr", .num 1, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []]]) .skip]) .skip,
                  .branch (.between .eq (.name "filterTopMbEdgeFlag") (.num 1))
                    (.block [
                      .branch (.between .and (.between .and (.between .and (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.paren (.between .mod (.name "CurrMbAddr") (.num 2))) (.num 0))) (.between .ge (.name "CurrMbAddr") (.between .times (.num 2) (.name "PicWidthInMbs")))) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 0))) (.between .eq (.at (.name "MbIsField") (.paren (.between .plus (.between .minus (.name "CurrMbAddr") (.between .times (.num 2) (.name "PicWidthInMbs"))) (.num 1)))) (.num 1)))
                        (.block [
                          .block [
                            .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.between .minus (.name "MbWidthC") (.num 1))) (.step (.after (.name "k") true))
                              (.block [
                                .assign (.at (.name "xE") (.name "k")) .is (.name "k"),
                                .assign (.at (.name "yE") (.name "k")) .is (.num 0)]),
                            .invoke "process_8_7_1" [.num 1, .name "iCbCr", .num 0, .num 1, .name "xE", .name "yE"] []],
                          .block [
                            .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.between .minus (.name "MbWidthC") (.num 1))) (.step (.after (.name "k") true))
                              (.block [
                                .assign (.at (.name "xE") (.name "k")) .is (.name "k"),
                                .assign (.at (.name "yE") (.name "k")) .is (.num 1)]),
                            .invoke "process_8_7_1" [.num 1, .name "iCbCr", .num 0, .num 1, .name "xE", .name "yE"] []]])
                        (.block [
                          .block [
                            .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.between .minus (.name "MbWidthC") (.num 1))) (.step (.after (.name "k") true))
                              (.block [
                                .assign (.at (.name "xE") (.name "k")) .is (.name "k"),
                                .assign (.at (.name "yE") (.name "k")) .is (.num 0)]),
                            .invoke "process_8_7_1" [.num 1, .name "iCbCr", .num 0, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []]])]) .skip,
                  .branch (.between .eq (.name "filterInternalEdgesFlag") (.num 1))
                    (.block [
                      .branch (.between .or (.paren (.between .ne (.name "ChromaArrayType") (.num 3))) (.paren (.between .eq (.name "transform_size_8x8_flag") (.num 0))))
                        (.block [
                          .block [
                            .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.between .minus (.name "MbWidthC") (.num 1))) (.step (.after (.name "k") true))
                              (.block [
                                .assign (.at (.name "xE") (.name "k")) .is (.name "k"),
                                .assign (.at (.name "yE") (.name "k")) .is (.num 4)]),
                            .invoke "process_8_7_1" [.num 1, .name "iCbCr", .num 0, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []]]) .skip,
                      .branch (.between .ne (.name "ChromaArrayType") (.num 1))
                        (.block [
                          .block [
                            .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.between .minus (.name "MbWidthC") (.num 1))) (.step (.after (.name "k") true))
                              (.block [
                                .assign (.at (.name "xE") (.name "k")) .is (.name "k"),
                                .assign (.at (.name "yE") (.name "k")) .is (.num 8)]),
                            .invoke "process_8_7_1" [.num 1, .name "iCbCr", .num 0, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []]]) .skip,
                      .branch (.between .eq (.name "ChromaArrayType") (.num 2))
                        (.block [
                          .block [
                            .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.between .minus (.name "MbWidthC") (.num 1))) (.step (.after (.name "k") true))
                              (.block [
                                .assign (.at (.name "xE") (.name "k")) .is (.name "k"),
                                .assign (.at (.name "yE") (.name "k")) .is (.num 12)]),
                            .invoke "process_8_7_1" [.num 1, .name "iCbCr", .num 0, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []]]) .skip,
                      .branch (.between .and (.between .eq (.name "ChromaArrayType") (.num 3)) (.between .eq (.name "transform_size_8x8_flag") (.num 0)))
                        (.block [
                          .block [
                            .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.between .minus (.name "MbWidthC") (.num 1))) (.step (.after (.name "k") true))
                              (.block [
                                .assign (.at (.name "xE") (.name "k")) .is (.name "k"),
                                .assign (.at (.name "yE") (.name "k")) .is (.num 12)]),
                            .invoke "process_8_7_1" [.num 1, .name "iCbCr", .num 0, .name "fieldMbInFrameFlag", .name "xE", .name "yE"] []]]) .skip]) .skip])]) .skip]]),
    .branch (.between .eq (.name "separate_colour_plane_flag") (.num 0))
      (.block [
        .assign (.at (.name "S") (.num 0)) .is (.at (.name "Sprime") (.num 0)),
        .assign (.at (.name "S") (.num 1)) .is (.at (.name "Sprime") (.num 1)),
        .assign (.at (.name "S") (.num 2)) .is (.at (.name "Sprime") (.num 2))])
      (.block [
        .branch (.between .eq (.name "colour_plane_id") (.num 0))
          (.block [
            .assign (.at (.name "S") (.num 0)) .is (.at (.name "Sprime") (.num 0))])
          (.branch (.between .eq (.name "colour_plane_id") (.num 1))
            (.block [
              .assign (.at (.name "S") (.num 1)) .is (.at (.name "Sprime") (.num 0))])
            (.block [
              .assign (.at (.name "S") (.num 2)) .is (.at (.name "Sprime") (.num 0))]))])]

/-- H264 8.7.1, from its words. -/
def process_8_7_1 : Function where
  name := "process_8_7_1"
  «section» := "8.7.1"
  parameters := ["chromaEdgeFlag", "iCbCr", "verticalEdgeFlag", "fieldModeInFrameFilteringFlag", "xE", "yE"]
  body := [
    .branch (.between .eq (.name "chromaEdgeFlag") (.num 0))
      (.block [
        .assign (.name "nE") .is (.num 16)])
      (.block [
        .assign (.name "nE") .is (.choice (.paren (.between .eq (.name "verticalEdgeFlag") (.num 1))) (.name "MbHeightC") (.name "MbWidthC"))]),
    .branch (.between .eq (.name "chromaEdgeFlag") (.num 0))
      (.block [
        .assign (.name "Component") .is (.num 0)])
      (.branch (.between .and (.between .eq (.name "chromaEdgeFlag") (.num 1)) (.between .eq (.name "iCbCr") (.num 0)))
        (.block [
          .assign (.name "Component") .is (.num 1)])
        (.block [
          .assign (.name "Component") .is (.num 2)])),
    .assign (.name "dy") .is (.paren (.between .plus (.num 1) (.name "fieldModeInFrameFilteringFlag"))),
    .invoke "process_6_4_1" [.name "CurrMbAddr"] [{ name := some "x", to := .name "xI", merged := false }, { name := some "y", to := .name "yI", merged := false }],
    .branch (.between .eq (.name "chromaEdgeFlag") (.num 0))
      (.block [
        .assign (.name "xP") .is (.name "xI"),
        .assign (.name "yP") .is (.name "yI")])
      (.block [
        .assign (.name "xP") .is (.between .over (.name "xI") (.name "SubWidthC")),
        .assign (.name "yP") .is (.between .over (.paren (.between .minus (.between .plus (.name "yI") (.name "SubHeightC")) (.num 1))) (.name "SubHeightC"))]),
    .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "nE")) (.step (.after (.name "k") true))
      (.block [
        .assign (.name "line") .is (.choice (.name "verticalEdgeFlag") (.between .plus (.name "yP") (.between .times (.name "dy") (.at (.name "yE") (.name "k")))) (.between .minus (.between .plus (.name "yP") (.between .times (.name "dy") (.at (.name "yE") (.name "k")))) (.between .mod (.at (.name "yE") (.name "k")) (.num 2)))),
        .step (.call "begin_edge" [.name "verticalEdgeFlag", .between .times (.paren (.choice (.name "chromaEdgeFlag") (.name "SubWidthC") (.num 1))) (.paren (.between .plus (.name "xP") (.at (.name "xE") (.name "k")))), .choice (.name "chromaEdgeFlag") (.call "LineOfLuma" [.name "line"]) (.name "line"), .name "dy"]),
        .block [
          .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
            (.block [
              .branch (.between .eq (.name "verticalEdgeFlag") (.num 1))
                (.block [
                  .assign (.at (.name "q") (.name "i")) .is (.at (.at (.at (.name "Sprime") (.name "Component")) (.between .plus (.between .plus (.name "xP") (.at (.name "xE") (.name "k"))) (.name "i"))) (.between .plus (.name "yP") (.between .times (.name "dy") (.at (.name "yE") (.name "k"))))),
                  .assign (.at (.name "p") (.name "i")) .is (.at (.at (.at (.name "Sprime") (.name "Component")) (.between .minus (.between .minus (.between .plus (.name "xP") (.at (.name "xE") (.name "k"))) (.name "i")) (.num 1))) (.between .plus (.name "yP") (.between .times (.name "dy") (.at (.name "yE") (.name "k")))))])
                (.block [
                  .assign (.at (.name "q") (.name "i")) .is (.at (.at (.at (.name "Sprime") (.name "Component")) (.between .plus (.name "xP") (.at (.name "xE") (.name "k")))) (.between .minus (.between .plus (.name "yP") (.between .times (.name "dy") (.paren (.between .plus (.at (.name "yE") (.name "k")) (.name "i"))))) (.paren (.between .mod (.at (.name "yE") (.name "k")) (.num 2))))),
                  .assign (.at (.name "p") (.name "i")) .is (.at (.at (.at (.name "Sprime") (.name "Component")) (.between .plus (.name "xP") (.at (.name "xE") (.name "k")))) (.between .minus (.between .plus (.name "yP") (.between .times (.name "dy") (.paren (.between .minus (.between .minus (.at (.name "yE") (.name "k")) (.name "i")) (.num 1))))) (.paren (.between .mod (.at (.name "yE") (.name "k")) (.num 2)))))])]),
          .invoke "process_8_7_2" [.name "p", .name "q", .name "chromaEdgeFlag", .name "verticalEdgeFlag"] [{ name := some "pprime", to := .name "pprime", merged := false }, { name := some "qprime", to := .name "qprime", merged := false }],
          .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 2)) (.step (.after (.name "i") true))
            (.block [
              .branch (.between .eq (.name "verticalEdgeFlag") (.num 1))
                (.block [
                  .assign (.at (.at (.at (.name "Sprime") (.name "Component")) (.between .plus (.between .plus (.name "xP") (.at (.name "xE") (.name "k"))) (.name "i"))) (.between .plus (.name "yP") (.between .times (.name "dy") (.at (.name "yE") (.name "k"))))) .is (.at (.name "qprime") (.name "i")),
                  .assign (.at (.at (.at (.name "Sprime") (.name "Component")) (.between .minus (.between .minus (.between .plus (.name "xP") (.at (.name "xE") (.name "k"))) (.name "i")) (.num 1))) (.between .plus (.name "yP") (.between .times (.name "dy") (.at (.name "yE") (.name "k"))))) .is (.at (.name "pprime") (.name "i"))])
                (.block [
                  .assign (.at (.at (.at (.name "Sprime") (.name "Component")) (.between .plus (.name "xP") (.at (.name "xE") (.name "k")))) (.between .minus (.between .plus (.name "yP") (.between .times (.name "dy") (.paren (.between .plus (.at (.name "yE") (.name "k")) (.name "i"))))) (.paren (.between .mod (.at (.name "yE") (.name "k")) (.num 2))))) .is (.at (.name "qprime") (.name "i")),
                  .assign (.at (.at (.at (.name "Sprime") (.name "Component")) (.between .plus (.name "xP") (.at (.name "xE") (.name "k")))) (.between .minus (.between .plus (.name "yP") (.between .times (.name "dy") (.paren (.between .minus (.between .minus (.at (.name "yE") (.name "k")) (.name "i")) (.num 1))))) (.paren (.between .mod (.at (.name "yE") (.name "k")) (.num 2))))) .is (.at (.name "pprime") (.name "i"))])])]])]

/-- H264 8.7.2, from its words. -/
def process_8_7_2 : Function where
  name := "process_8_7_2"
  «section» := "8.7.2"
  parameters := ["p", "q", "chromaEdgeFlag", "verticalEdgeFlag"]
  body := [
    .branch (.between .eq (.name "chromaEdgeFlag") (.num 0))
      (.block [
        .invoke "process_8_7_2_1" [.name "p", .name "q", .name "verticalEdgeFlag"] [{ name := some "bS", to := .name "bS", merged := false }]])
      (.block [
        .invoke "process_8_7_2_1" [.name "p", .name "q", .name "verticalEdgeFlag"] [{ name := some "bS", to := .name "bS", merged := false }]]),
    .assign (.name "filterOffsetA") .is (.at (.name "OffsetAOf") (.at (.name "SliceOf") (.call "MbOfSide" [.num 1]))),
    .assign (.name "filterOffsetB") .is (.at (.name "OffsetBOf") (.at (.name "SliceOf") (.call "MbOfSide" [.num 1]))),
    .forLoop (.assign (.name "z") .is (.num 0)) (.between .le (.name "z") (.num 1)) (.step (.after (.name "z") true))
      (.block [
        .branch (.between .eq (.name "chromaEdgeFlag") (.num 0))
          (.block [
            .branch (.between .eq (.call "MbTypeOf" [.call "MbOfSide" [.name "z"]]) (.name "I_PCM"))
              (.block [
                .assign (.at (.name "qP_z") (.name "z")) .is (.num 0)])
              (.block [
                .assign (.at (.name "qP_z") (.name "z")) .is (.at (.name "QpOf") (.call "MbOfSide" [.name "z"]))])])
          (.block [
            .branch (.between .eq (.call "MbTypeOf" [.call "MbOfSide" [.name "z"]]) (.name "I_PCM"))
              (.block [
                .assign (.at (.name "qP_z") (.name "z")) .is (.call "QpOfChroma" [.num 0])])
              (.block [
                .assign (.at (.name "qP_z") (.name "z")) .is (.call "QpOfChroma" [.at (.name "QpOf") (.call "MbOfSide" [.name "z"])])])])]),
    .invoke "process_8_7_2_2" [.name "p", .name "q", .name "chromaEdgeFlag", .name "bS", .name "filterOffsetA", .name "filterOffsetB", .name "qP_z"] [{ name := some "filterSamplesFlag", to := .name "filterSamplesFlag", merged := false }, { name := some "indexA", to := .name "indexA", merged := false }, { name := some "alpha", to := .name "alpha", merged := false }, { name := some "beta", to := .name "beta", merged := false }],
    .assign (.name "chromaStyleFilteringFlag") .is (.between .and (.name "chromaEdgeFlag") (.paren (.between .ne (.name "ChromaArrayType") (.num 3)))),
    .branch (.between .eq (.name "filterSamplesFlag") (.num 1))
      (.block [
        .branch (.between .lt (.name "bS") (.num 4))
          (.block [
            .invoke "process_8_7_2_3" [.name "p", .name "q", .name "chromaEdgeFlag", .name "chromaStyleFilteringFlag", .name "bS", .name "beta", .name "indexA"] [{ name := some "pprime", to := .name "pprime", merged := false }, { name := some "qprime", to := .name "qprime", merged := false }]])
          (.block [
            .invoke "process_8_7_2_4" [.name "p", .name "q", .name "chromaEdgeFlag", .name "chromaStyleFilteringFlag", .name "alpha", .name "beta"] [{ name := some "pprime", to := .name "pprime", merged := false }, { name := some "qprime", to := .name "qprime", merged := false }]])])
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
  parameters := ["p", "q", "verticalEdgeFlag"]
  body := [
    .branch (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .ne (.at (.name "MbIsField") (.call "MbOfSide" [.num 0])) (.at (.name "MbIsField") (.call "MbOfSide" [.num 1]))))
      (.block [
        .assign (.name "mixedModeEdgeFlag") .is (.num 1)])
      (.block [
        .assign (.name "mixedModeEdgeFlag") .is (.num 0)]),
    .branch (.between .and (.between .ne (.call "MbOfSide" [.num 0]) (.call "MbOfSide" [.num 1])) (.paren (.between .or (.between .or (.between .or (.paren (.between .and (.between .eq (.call "BothAreFrames" []) (.num 1)) (.between .eq (.call "EitherIsIntra" []) (.num 1)))) (.paren (.between .and (.between .eq (.call "BothAreFrames" []) (.num 1)) (.between .eq (.call "EitherSwitches" []) (.num 1))))) (.paren (.between .and (.between .and (.paren (.paren (.between .or (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.name "field_pic_flag") (.num 1))))) (.between .eq (.name "verticalEdgeFlag") (.num 1))) (.between .eq (.call "EitherIsIntra" []) (.num 1))))) (.paren (.between .and (.between .and (.paren (.paren (.between .or (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.between .eq (.name "field_pic_flag") (.num 1))))) (.between .eq (.name "verticalEdgeFlag") (.num 1))) (.between .eq (.call "EitherSwitches" []) (.num 1)))))))
      (.block [
        .assign (.name "bS") .is (.num 4)])
      (.branch (.between .or (.between .or (.between .or (.paren (.between .and (.between .eq (.name "mixedModeEdgeFlag") (.num 0)) (.between .eq (.call "EitherIsIntra" []) (.num 1)))) (.paren (.between .and (.between .eq (.name "mixedModeEdgeFlag") (.num 0)) (.between .eq (.call "EitherSwitches" []) (.num 1))))) (.paren (.between .and (.between .and (.between .eq (.name "mixedModeEdgeFlag") (.num 1)) (.between .eq (.name "verticalEdgeFlag") (.num 0))) (.between .eq (.call "EitherIsIntra" []) (.num 1))))) (.paren (.between .and (.between .and (.between .eq (.name "mixedModeEdgeFlag") (.num 1)) (.between .eq (.name "verticalEdgeFlag") (.num 0))) (.between .eq (.call "EitherSwitches" []) (.num 1)))))
        (.block [
          .assign (.name "bS") .is (.num 3)])
        (.branch (.between .or (.between .or (.between .or (.paren (.between .and (.between .eq (.at (.name "Has8x8Of") (.call "MbOfSide" [.num 0])) (.num 1)) (.between .eq (.call "HasLevels" [.num 0, .num 4]) (.num 1)))) (.paren (.between .and (.between .eq (.at (.name "Has8x8Of") (.call "MbOfSide" [.num 0])) (.num 0)) (.between .eq (.call "HasLevels" [.num 0, .num 1]) (.num 1))))) (.paren (.between .and (.between .eq (.at (.name "Has8x8Of") (.call "MbOfSide" [.num 1])) (.num 1)) (.between .eq (.call "HasLevels" [.num 1, .num 4]) (.num 1))))) (.paren (.between .and (.between .eq (.at (.name "Has8x8Of") (.call "MbOfSide" [.num 1])) (.num 0)) (.between .eq (.call "HasLevels" [.num 1, .num 1]) (.num 1)))))
          (.block [
            .assign (.name "bS") .is (.num 2)])
          (.branch (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "mixedModeEdgeFlag") (.num 1)) (.between .eq (.call "MotionDiffers" [.num 0]) (.num 1))) (.between .eq (.call "MotionDiffers" [.num 1]) (.num 1))) (.between .eq (.call "MotionDiffers" [.num 2]) (.num 1))) (.paren (.between .and (.between .eq (.call "MotionDiffers" [.num 3]) (.num 1)) (.paren (.between .and (.between .eq (.call "MotionDiffers" [.num 4]) (.num 1)) (.between .eq (.call "MotionDiffers" [.num 5]) (.num 1)))))))
            (.block [
              .assign (.name "bS") .is (.num 1)])
            (.block [
              .assign (.name "bS") .is (.num 0)]))))]

/-- H264 8.7.2.2, from its words. -/
def process_8_7_2_2 : Function where
  name := "process_8_7_2_2"
  «section» := "8.7.2.2"
  parameters := ["p", "q", "chromaEdgeFlag", "bS", "filterOffsetA", "filterOffsetB", "qP_z"]
  body := [
    .assign (.name "qP_av") .is (.between .right (.paren (.between .plus (.between .plus (.at (.name "qP_z") (.num 0)) (.at (.name "qP_z") (.num 1))) (.num 1))) (.num 1)),
    .assign (.name "indexA") .is (.call "Clip3" [.num 0, .num 51, .between .plus (.name "qP_av") (.name "filterOffsetA")]),
    .assign (.name "indexB") .is (.call "Clip3" [.num 0, .num 51, .between .plus (.name "qP_av") (.name "filterOffsetB")]),
    .assign (.name "alphaprime") .is (.at (.name "AlphaOf") (.name "indexA")),
    .assign (.name "betaprime") .is (.at (.name "BetaOf") (.name "indexB")),
    .branch (.between .eq (.name "chromaEdgeFlag") (.num 0))
      (.block [
        .assign (.name "alpha") .is (.between .times (.name "alphaprime") (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth_Y") (.num 8)))))),
        .assign (.name "beta") .is (.between .times (.name "betaprime") (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth_Y") (.num 8))))))])
      (.block [
        .assign (.name "alpha") .is (.between .times (.name "alphaprime") (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth_C") (.num 8)))))),
        .assign (.name "beta") .is (.between .times (.name "betaprime") (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth_C") (.num 8))))))]),
    .assign (.name "filterSamplesFlag") .is (.paren (.between .and (.between .and (.between .and (.between .ne (.name "bS") (.num 0)) (.between .lt (.call "Abs" [.between .minus (.at (.name "p") (.num 0)) (.at (.name "q") (.num 0))]) (.name "alpha"))) (.between .lt (.call "Abs" [.between .minus (.at (.name "p") (.num 1)) (.at (.name "p") (.num 0))]) (.name "beta"))) (.between .lt (.call "Abs" [.between .minus (.at (.name "q") (.num 1)) (.at (.name "q") (.num 0))]) (.name "beta"))))]

/-- H264 8.7.2.3, from its words. -/
def process_8_7_2_3 : Function where
  name := "process_8_7_2_3"
  «section» := "8.7.2.3"
  parameters := ["p", "q", "chromaEdgeFlag", "chromaStyleFilteringFlag", "bS", "beta", "indexA"]
  body := [
    .assign (.name "tprime_C0") .is (.choice (.between .eq (.name "bS") (.num 1)) (.at (.name "ThresholdOf1") (.name "indexA")) (.choice (.between .eq (.name "bS") (.num 2)) (.at (.name "ThresholdOf2") (.name "indexA")) (.at (.name "ThresholdOf3") (.name "indexA")))),
    .branch (.between .eq (.name "chromaEdgeFlag") (.num 0))
      (.block [
        .assign (.name "t_C0") .is (.between .times (.name "tprime_C0") (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth_Y") (.num 8))))))])
      (.block [
        .assign (.name "t_C0") .is (.between .times (.name "tprime_C0") (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth_C") (.num 8))))))]),
    .assign (.name "a_p") .is (.call "Abs" [.between .minus (.at (.name "p") (.num 2)) (.at (.name "p") (.num 0))]),
    .assign (.name "a_q") .is (.call "Abs" [.between .minus (.at (.name "q") (.num 2)) (.at (.name "q") (.num 0))]),
    .branch (.between .eq (.name "chromaStyleFilteringFlag") (.num 0))
      (.block [
        .assign (.name "t_C") .is (.between .plus (.between .plus (.name "t_C0") (.paren (.choice (.paren (.between .lt (.name "a_p") (.name "beta"))) (.num 1) (.num 0)))) (.paren (.choice (.paren (.between .lt (.name "a_q") (.name "beta"))) (.num 1) (.num 0))))])
      (.block [
        .assign (.name "t_C") .is (.between .plus (.name "t_C0") (.num 1))]),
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
  parameters := ["p", "q", "chromaEdgeFlag", "chromaStyleFilteringFlag", "alpha", "beta"]
  body := [
    .block [
      .block [
        .assign (.name "a_p") .is (.call "Abs" [.between .minus (.at (.name "p") (.num 2)) (.at (.name "p") (.num 0))]),
        .assign (.name "a_q") .is (.call "Abs" [.between .minus (.at (.name "q") (.num 2)) (.at (.name "q") (.num 0))])]],
    .branch (.between .and (.between .eq (.name "chromaStyleFilteringFlag") (.num 0)) (.paren (.between .and (.between .lt (.name "a_p") (.name "beta")) (.between .lt (.call "Abs" [.between .minus (.at (.name "p") (.num 0)) (.at (.name "q") (.num 0))]) (.paren (.between .plus (.paren (.between .right (.name "alpha") (.num 2))) (.num 2)))))))
      (.block [
        .assign (.at (.name "pprime") (.num 0)) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.between .plus (.between .plus (.at (.name "p") (.num 2)) (.between .times (.num 2) (.at (.name "p") (.num 1)))) (.between .times (.num 2) (.at (.name "p") (.num 0)))) (.between .times (.num 2) (.at (.name "q") (.num 0)))) (.at (.name "q") (.num 1))) (.num 4))) (.num 3)),
        .assign (.at (.name "pprime") (.num 1)) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.between .plus (.at (.name "p") (.num 2)) (.at (.name "p") (.num 1))) (.at (.name "p") (.num 0))) (.at (.name "q") (.num 0))) (.num 2))) (.num 2)),
        .assign (.at (.name "pprime") (.num 2)) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.between .plus (.between .plus (.between .times (.num 2) (.at (.name "p") (.num 3))) (.between .times (.num 3) (.at (.name "p") (.num 2)))) (.at (.name "p") (.num 1))) (.at (.name "p") (.num 0))) (.at (.name "q") (.num 0))) (.num 4))) (.num 3))])
      (.block [
        .assign (.at (.name "pprime") (.num 0)) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.between .times (.num 2) (.at (.name "p") (.num 1))) (.at (.name "p") (.num 0))) (.at (.name "q") (.num 1))) (.num 2))) (.num 2)),
        .assign (.at (.name "pprime") (.num 1)) .is (.at (.name "p") (.num 1)),
        .assign (.at (.name "pprime") (.num 2)) .is (.at (.name "p") (.num 2))]),
    .branch (.between .and (.between .eq (.name "chromaStyleFilteringFlag") (.num 0)) (.paren (.between .and (.between .lt (.name "a_q") (.name "beta")) (.between .lt (.call "Abs" [.between .minus (.at (.name "p") (.num 0)) (.at (.name "q") (.num 0))]) (.paren (.between .plus (.paren (.between .right (.name "alpha") (.num 2))) (.num 2)))))))
      (.block [
        .assign (.at (.name "qprime") (.num 0)) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.between .plus (.between .plus (.at (.name "p") (.num 1)) (.between .times (.num 2) (.at (.name "p") (.num 0)))) (.between .times (.num 2) (.at (.name "q") (.num 0)))) (.between .times (.num 2) (.at (.name "q") (.num 1)))) (.at (.name "q") (.num 2))) (.num 4))) (.num 3)),
        .assign (.at (.name "qprime") (.num 1)) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.between .plus (.at (.name "p") (.num 0)) (.at (.name "q") (.num 0))) (.at (.name "q") (.num 1))) (.at (.name "q") (.num 2))) (.num 2))) (.num 2)),
        .assign (.at (.name "qprime") (.num 2)) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.between .plus (.between .plus (.between .times (.num 2) (.at (.name "q") (.num 3))) (.between .times (.num 3) (.at (.name "q") (.num 2)))) (.at (.name "q") (.num 1))) (.at (.name "q") (.num 0))) (.at (.name "p") (.num 0))) (.num 4))) (.num 3))])
      (.block [
        .assign (.at (.name "qprime") (.num 0)) .is (.between .right (.paren (.between .plus (.between .plus (.between .plus (.between .times (.num 2) (.at (.name "q") (.num 1))) (.at (.name "q") (.num 0))) (.at (.name "p") (.num 1))) (.num 2))) (.num 2)),
        .assign (.at (.name "qprime") (.num 1)) .is (.at (.name "q") (.num 1)),
        .assign (.at (.name "qprime") (.num 2)) .is (.at (.name "q") (.num 2))])]

/-- H264 8.7.2.2, from the rows of its tables. -/
def AlphaOf : Table where
  name := "AlphaOf"
  «section» := "8.7.2.2"
  sizes := [.num 52]
  values := .numbers [52] 8 (0) [
    0xffffe2cbb6a2907f71655a50473f38322d2824201c191614110f0d0c0a0908070605040400000000000000000000000000000000]

/-- H264 8.7.2.2, from the rows of its tables. -/
def BetaOf : Table where
  name := "BetaOf"
  «section» := "8.7.2.2"
  sizes := [.num 52]
  values := .numbers [52] 5 (0) [
    0x94a31841ef739ad6316b52929420e73188420c631884200000000000000000000]

/-- H264 8.7.2.3, from the rows of its tables. -/
def ThresholdOf1 : Table where
  name := "ThresholdOf1"
  «section» := "8.7.2.3"
  sizes := [.num 52]
  values := .numbers [52] 4 (0) [
    0xdba9876654443332222111111111100000000000000000000000]

/-- H264 8.7.2.3, from the rows of its tables. -/
def ThresholdOf2 : Table where
  name := "ThresholdOf2"
  «section» := "8.7.2.3"
  sizes := [.num 52]
  values := .numbers [52] 5 (0) [
    0x8bdac5a908398a521063188421042108421084200000000000000000000000000]

/-- H264 8.7.2.3, from the rows of its tables. -/
def ThresholdOf3 : Table where
  name := "ThresholdOf3"
  «section» := "8.7.2.3"
  sizes := [.num 52]
  values := .numbers [52] 5 (0) [
    0xcde92839ab52507318a4210631884210421084210842000000000000000000000]

end Codecs.H264
