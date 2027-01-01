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
def begin_for_contexts : Function where
  name := "begin_for_contexts"
  «section» := "9.3"
  parameters := []
  body := [
    .assign (.at (.name "LumaPatternOf") (.name "CurrMbAddr")) .is (.num 0),
    .assign (.at (.name "ChromaPatternOf") (.name "CurrMbAddr")) .is (.num 0),
    .assign (.at (.name "ChromaModeOf") (.name "CurrMbAddr")) .is (.num 0),
    .assign (.at (.name "DeltaOf") (.name "CurrMbAddr")) .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 4)) (.step (.after (.name "j") true))
        (.assign (.at (.at (.at (.name "IndexReadOf") (.name "CurrMbAddr")) (.name "i")) (.name "j")) .is (.num 0)))]

/-- H264 9.3, from its words. -/
def keep_patterns : Function where
  name := "keep_patterns"
  «section» := "9.3"
  parameters := []
  body := [
    .assign (.at (.name "LumaPatternOf") (.name "CurrMbAddr")) .is (.name "CodedBlockPatternLuma"),
    .assign (.at (.name "ChromaPatternOf") (.name "CurrMbAddr")) .is (.name "CodedBlockPatternChroma")]

/-- H264 9.3, from its words. -/
def LumaBitOf : Function where
  name := "LumaBitOf"
  «section» := "9.3"
  parameters := ["address", "block"]
  body := [
    .give (some (.between .bitAnd (.paren (.between .right (.at (.name "LumaPatternOf") (.name "address")) (.name "block"))) (.num 1)))]

/-- H264 9.3, from its words. -/
def HasLumaBeside : Function where
  name := "HasLumaBeside"
  «section» := "9.3"
  parameters := ["address", "block"]
  body := [
    .give (some (.between .and (.between .and (.between .ne (.name "address") (.name "CurrMbAddr")) (.before .not (.call "HasNoLevels" [.name "address"]))) (.between .ne (.call "LumaBitOf" [.name "address", .name "block"]) (.num 0))))]

/-- H264 9.3, from its words. -/
def HasNoBlocks : Function where
  name := "HasNoBlocks"
  «section» := "9.3"
  parameters := ["address"]
  body := [
    .give (some (.between .and (.between .and (.between .ne (.call "MbModeOf" [.name "address"]) (.name "Intra_16x16")) (.between .eq (.at (.name "LumaPatternOf") (.name "address")) (.num 0))) (.between .eq (.at (.name "ChromaPatternOf") (.name "address")) (.num 0))))]

/-- H264 9.3, from its words. -/
def IsDirect16x16 : Function where
  name := "IsDirect16x16"
  «section» := "9.3"
  parameters := ["address"]
  body := [
    .give (some (.between .or (.between .eq (.at (.name "TypeOf") (.name "address")) (.name "B_Direct_16x16")) (.between .eq (.at (.name "TypeOf") (.name "address")) (.name "B_Skip"))))]

/-- H264 9.3, from its words. -/
def sub_type_of : Function where
  name := "sub_type_of"
  «section» := "9.3"
  parameters := ["part"]
  body := [
    .give (some (.choice (.call "HasSubTypes" [.name "mb_type"]) (.at (.name "sub_mb_type") (.name "part")) (.name "na")))]

/-- H264 9.3, from its words. -/
def IsModeOf : Function where
  name := "IsModeOf"
  «section» := "9.3"
  parameters := ["mode", "X"]
  body := [
    .give (some (.between .or (.between .eq (.name "mode") (.between .plus (.name "Pred_L0") (.name "X"))) (.between .eq (.name "mode") (.name "BiPred"))))]

/-- H264 9.3, from its words. -/
def ae_mb_skip_flag : Function where
  name := "ae_mb_skip_flag"
  «section» := "9.3"
  parameters := []
  body := [
    .give (some (.call "read_fixed" [.choice (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1)) (.num 5) (.num 2), .num 1]))]

/-- H264 9.3, from its words. -/
def ae_mb_field_decoding_flag : Function where
  name := "ae_mb_field_decoding_flag"
  «section» := "9.3"
  parameters := []
  body := [
    .give (some (.call "read_fixed" [.num 15, .num 1]))]

/-- H264 9.3, from its words. -/
def ae_end_of_slice_flag : Function where
  name := "ae_end_of_slice_flag"
  «section» := "9.3"
  parameters := []
  body := [
    .assign (.name "flag") .is (.call "read_fixed" [.num 17, .num 1]),
    .branch (.name "flag")
      (.step (.call "advance" [.before .minus (.num 1)])) .skip,
    .give (some (.name "flag"))]

/-- H264 9.3, from its words. -/
def ae_transform_size_8x8_flag : Function where
  name := "ae_transform_size_8x8_flag"
  «section» := "9.3"
  parameters := []
  body := [
    .give (some (.call "read_fixed" [.num 18, .num 1]))]

/-- H264 9.3, from its words. -/
def ae_intra_chroma_pred_mode : Function where
  name := "ae_intra_chroma_pred_mode"
  «section» := "9.3"
  parameters := []
  body := [
    .assign (.at (.name "ChromaModeOf") (.name "CurrMbAddr")) .is (.call "read_unary" [.num 12, .num 3]),
    .give (some (.at (.name "ChromaModeOf") (.name "CurrMbAddr")))]

/-- H264 9.3, from its words. -/
def ae_prev_intra4x4_pred_mode_flag : Function where
  name := "ae_prev_intra4x4_pred_mode_flag"
  «section» := "9.3"
  parameters := ["block"]
  body := [
    .give (some (.call "read_fixed" [.num 13, .num 1]))]

/-- H264 9.3, from its words. -/
def ae_prev_intra8x8_pred_mode_flag : Function where
  name := "ae_prev_intra8x8_pred_mode_flag"
  «section» := "9.3"
  parameters := ["block"]
  body := [
    .give (some (.call "read_fixed" [.num 13, .num 1]))]

/-- H264 9.3, from its words. -/
def ae_rem_intra4x4_pred_mode : Function where
  name := "ae_rem_intra4x4_pred_mode"
  «section» := "9.3"
  parameters := ["block"]
  body := [
    .give (some (.call "read_fixed" [.num 14, .num 3]))]

/-- H264 9.3, from its words. -/
def ae_rem_intra8x8_pred_mode : Function where
  name := "ae_rem_intra8x8_pred_mode"
  «section» := "9.3"
  parameters := ["block"]
  body := [
    .give (some (.call "read_fixed" [.num 14, .num 3]))]

/-- H264 9.3, from its words. -/
def ae_ref_idx_l : Function where
  name := "ae_ref_idx_l"
  «section» := "9.3"
  parameters := ["X", "mbPartIdx"]
  body := [
    .step (.call "keep_sub_types" []),
    .assign (.name "PartRead") .is (.name "mbPartIdx"),
    .assign (.name "ListRead") .is (.name "X"),
    .assign (.at (.at (.at (.name "IndexReadOf") (.name "CurrMbAddr")) (.name "X")) (.name "mbPartIdx")) .is (.call "read_unary" [.num 10, .num 32]),
    .give (some (.at (.at (.at (.name "IndexReadOf") (.name "CurrMbAddr")) (.name "X")) (.name "mbPartIdx")))]

/-- H264 9.3, from its words. -/
def keep_sub_types : Function where
  name := "keep_sub_types"
  «section» := "9.3"
  parameters := []
  body := [
    .branch (.call "HasSubTypes" [.name "mb_type"])
      (.assign (.at (.name "SubTypesOf") (.name "CurrMbAddr")) .is (.name "sub_mb_type")) .skip]

/-- H264 9.3.1.1, from its words. -/
def begin_contexts : Function where
  name := "begin_contexts"
  «section» := "9.3.1.1"
  parameters := []
  body := [
    .assign (.name "way") .is (.choice (.between .or (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 2)) (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 4))) (.num 0) (.between .plus (.num 1) (.name "cabac_init_idc"))),
    .forLoop (.assign (.name "ctxIdx") .is (.num 0)) (.between .lt (.name "ctxIdx") (.num 1024)) (.step (.after (.name "ctxIdx") true))
      (.branch (.between .ne (.at (.name "FirstOfContext_m") (.between .plus (.between .times (.num 4) (.name "ctxIdx")) (.name "way"))) (.num 32767))
        (.block [
          .step (.call "process_9_3_1_1" [.at (.name "FirstOfContext_m") (.between .plus (.between .times (.num 4) (.name "ctxIdx")) (.name "way")), .at (.name "FirstOfContext_n") (.between .plus (.between .times (.num 4) (.name "ctxIdx")) (.name "way"))]),
          .assign (.at (.name "pStateIdxOf") (.name "ctxIdx")) .is (.name "pStateIdx"),
          .assign (.at (.name "valMPSOf") (.name "ctxIdx")) .is (.name "valMPS")]) .skip)]

/-- H264 9.3.2.1, from its words. -/
def read_unary : Function where
  name := "read_unary"
  «section» := "9.3.2.1"
  parameters := ["element", "most"]
  body := [
    .assign (.name "binIdx") .is (.num 0),
    .assign (.name "value") .is (.num 0),
    .whileLoop (.between .and (.between .lt (.name "value") (.name "most")) (.call "read_bin" [.name "element", .num 0]))
      (.step (.after (.name "value") true)),
    .give (some (.name "value"))]

/-- H264 9.3.2.3, from its words. -/
def read_rest : Function where
  name := "read_rest"
  «section» := "9.3.2.3"
  parameters := ["k"]
  body := [
    .assign (.name "value") .is (.num 0),
    .whileLoop (.call "read_bypass" [])
      (.block [
        .assign (.name "value") .is (.between .plus (.name "value") (.paren (.between .left (.num 1) (.name "k")))),
        .step (.after (.name "k") true),
        .require (.between .lt (.name "k") (.num 32))]),
    .whileLoop (.between .gt (.name "k") (.num 0))
      (.block [
        .step (.after (.name "k") false),
        .assign (.name "value") .is (.between .plus (.name "value") (.paren (.between .left (.call "read_bypass" []) (.name "k"))))]),
    .give (some (.name "value"))]

/-- H264 9.3.2.3, from its words. -/
def ae_mvd_l : Function where
  name := "ae_mvd_l"
  «section» := "9.3.2.3"
  parameters := ["X", "mbPartIdx", "subMbPartIdx", "compIdx"]
  body := [
    .assign (.name "at") .is (.between .plus (.between .plus (.between .times (.num 8) (.name "mbPartIdx")) (.between .times (.num 2) (.name "subMbPartIdx"))) (.name "compIdx")),
    .step (.call "keep_sub_types" []),
    .assign (.name "PartRead") .is (.name "mbPartIdx"),
    .assign (.name "SubPartRead") .is (.name "subMbPartIdx"),
    .assign (.name "ListRead") .is (.name "X"),
    .assign (.name "size") .is (.call "read_unary" [.between .plus (.num 8) (.name "compIdx"), .num 9]),
    .branch (.between .eq (.name "size") (.num 9))
      (.assign (.name "size") .is (.between .plus (.name "size") (.call "read_rest" [.num 3]))) .skip,
    .branch (.between .gt (.name "size") (.num 0))
      (.assign (.name "size") .is (.choice (.call "read_bypass" []) (.before .minus (.name "size")) (.name "size"))) .skip,
    .assign (.at (.at (.at (.name "MvdOf") (.name "CurrMbAddr")) (.name "X")) (.name "at")) .is (.name "size"),
    .give (some (.name "size"))]

/-- H264 9.3.2.4, from its words. -/
def read_fixed : Function where
  name := "read_fixed"
  «section» := "9.3.2.4"
  parameters := ["element", "count"]
  body := [
    .assign (.name "binIdx") .is (.num 0),
    .assign (.name "value") .is (.num 0),
    .forLoop (.assign (.name "n") .is (.num 0)) (.between .lt (.name "n") (.name "count")) (.step (.after (.name "n") true))
      (.assign (.name "value") .is (.between .plus (.name "value") (.paren (.between .left (.call "read_bin" [.name "element", .num 0]) (.name "n"))))),
    .give (some (.name "value"))]

/-- H264 9.3.2.5, from its words. -/
def ae_mb_type : Function where
  name := "ae_mb_type"
  «section» := "9.3.2.5"
  parameters := []
  body := [
    .branch (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 2))
      (.give (some (.call "read_bins" [.name "BinsOfI", .num 1, .num 0]))) .skip,
    .branch (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 4))
      (.give (some (.choice (.call "read_fixed" [.num 0, .num 1]) (.between .plus (.num 1) (.call "read_bins" [.name "BinsOfI", .num 0, .num 1])) (.num 0)))) .skip,
    .branch (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1))
      (.block [
        .assign (.name "type") .is (.call "read_bins" [.name "BinsOfB", .num 6, .num 0]),
        .give (some (.choice (.between .eq (.name "type") (.num 23)) (.between .plus (.name "type") (.call "read_bins" [.name "BinsOfI", .num 6, .num 1])) (.name "type")))]) .skip,
    .assign (.name "type") .is (.call "read_bins" [.name "BinsOfP", .num 3, .num 0]),
    .give (some (.choice (.between .eq (.name "type") (.num 5)) (.between .plus (.name "type") (.call "read_bins" [.name "BinsOfI", .num 3, .num 1])) (.name "type")))]

/-- H264 9.3.2.5, from its words. -/
def ae_sub_mb_type : Function where
  name := "ae_sub_mb_type"
  «section» := "9.3.2.5"
  parameters := ["mbPartIdx"]
  body := [
    .give (some (.choice (.between .eq (.between .mod (.name "slice_type") (.num 5)) (.num 1)) (.call "read_bins" [.name "BinsOfSubB", .num 7, .num 0]) (.call "read_bins" [.name "BinsOfSubP", .num 4, .num 0])))]

/-- H264 9.3.2.6, from its words. -/
def ae_coded_block_pattern : Function where
  name := "ae_coded_block_pattern"
  «section» := "9.3.2.6"
  parameters := []
  body := [
    .assign (.name "pattern") .is (.call "read_fixed" [.num 16, .num 4]),
    .branch (.between .or (.between .eq (.name "ChromaArrayType") (.num 1)) (.between .eq (.name "ChromaArrayType") (.num 2)))
      (.block [
        .assign (.name "binIdx") .is (.num 0),
        .branch (.call "read_bin" [.num 16, .num 1])
          (.assign (.name "pattern") .is (.between .plus (.name "pattern") (.paren (.choice (.call "read_bin" [.num 16, .num 1]) (.num 32) (.num 16))))) .skip]) .skip,
    .give (some (.name "pattern"))]

/-- H264 9.3.2.7, from its words. -/
def ae_mb_qp_delta : Function where
  name := "ae_mb_qp_delta"
  «section» := "9.3.2.7"
  parameters := []
  body := [
    .give (some (.call "signed_code" [.call "read_unary" [.num 11, .num 1000]]))]

/-- H264 9.3.3, from its words. -/
def read_bins : Function where
  name := "read_bins"
  «section» := "9.3.3"
  parameters := ["own", "element", "part"]
  body := [
    .assign (.name "binIdx") .is (.num 0),
    .assign (.name "at") .is (.num 0),
    .whileLoop (.between .ge (.name "at") (.num 0))
      (.block [
        .assign (.name "at") .is (.at (.name "own") (.between .plus (.between .times (.num 2) (.name "at")) (.call "read_bin" [.name "element", .name "part"]))),
        .require (.between .ne (.name "at") (.num 0))]),
    .give (some (.between .minus (.before .minus (.num 1)) (.name "at")))]

/-- H264 9.3.3, from its words. -/
def read_bin : Function where
  name := "read_bin"
  «section» := "9.3.3"
  parameters := ["element", "part"]
  body := [
    .assign (.name "ctxIdxOffset") .is (.at (.name "OffsetsOf") (.between .plus (.between .times (.num 2) (.name "element")) (.name "part"))),
    .step (.call "process_9_3_3_2" [.between .plus (.name "ctxIdxOffset") (.call "increment" [.call "Min" [.name "binIdx", .at (.name "LastBinsOf") (.between .plus (.between .times (.num 2) (.name "element")) (.name "part"))]]), .num 0]),
    .assign (.at (.name "Prior") (.name "binIdx")) .is (.name "binVal"),
    .step (.after (.name "binIdx") true),
    .give (some (.name "binVal"))]

/-- H264 9.3.3, from its words. -/
def read_bypass : Function where
  name := "read_bypass"
  «section» := "9.3.3"
  parameters := []
  body := [
    .step (.call "process_9_3_3_2" [.num 0, .num 1]),
    .give (some (.name "binVal"))]

/-- H264 9.3.3.1, from its words. -/
def ae_coded_block_flag : Function where
  name := "ae_coded_block_flag"
  «section» := "9.3.3.1"
  parameters := []
  body := [
    .step (.call "process_9_3_3_1_1_9" [.name "BlockIdx", .name "BlockIdx", .between .over (.name "BlockIdx") (.num 4), .name "BlockIdx", .between .over (.name "BlockIdx") (.num 4), .name "BlockIdx", .between .over (.name "BlockIdx") (.num 4)]),
    .step (.call "process_9_3_3_2" [.between .plus (.name "CodedFrom") (.name "ctxIdxInc"), .num 0]),
    .give (some (.name "binVal"))]

/-- H264 9.3.3.1, from its words. -/
def ae_significant_coeff_flag : Function where
  name := "ae_significant_coeff_flag"
  «section» := "9.3.3.1"
  parameters := ["i"]
  body := [
    .step (.call "process_9_3_3_1_3" [.num 1, .num 0, .name "i"]),
    .step (.call "process_9_3_3_2" [.between .plus (.name "MapFrom") (.name "ctxIdxInc"), .num 0]),
    .give (some (.name "binVal"))]

/-- H264 9.3.3.1, from its words. -/
def ae_last_significant_coeff_flag : Function where
  name := "ae_last_significant_coeff_flag"
  «section» := "9.3.3.1"
  parameters := ["i"]
  body := [
    .step (.call "process_9_3_3_1_3" [.num 1, .num 1, .name "i"]),
    .step (.call "process_9_3_3_2" [.between .plus (.name "LastFrom") (.name "ctxIdxInc"), .num 0]),
    .give (some (.name "binVal"))]

/-- H264 9.3.3.1, from its words. -/
def ae_coeff_abs_level_minus1 : Function where
  name := "ae_coeff_abs_level_minus1"
  «section» := "9.3.3.1"
  parameters := ["i"]
  body := [
    .assign (.name "binIdx") .is (.num 0),
    .step (.call "process_9_3_3_1_3" [.num 0, .num 0, .name "i"]),
    .step (.call "process_9_3_3_2" [.between .plus (.name "LevelsFrom") (.name "ctxIdxInc"), .num 0]),
    .assign (.name "size") .is (.name "binVal"),
    .branch (.name "size")
      (.block [
        .assign (.name "binIdx") .is (.num 1),
        .step (.call "process_9_3_3_1_3" [.num 0, .num 0, .name "i"]),
        .assign (.name "context") .is (.between .plus (.name "LevelsFrom") (.name "ctxIdxInc")),
        .whileLoop (.between .and (.between .lt (.name "size") (.num 14)) (.name "binVal"))
          (.block [
            .step (.call "process_9_3_3_2" [.name "context", .num 0]),
            .assign (.name "size") .is (.between .plus (.name "size") (.name "binVal"))]),
        .branch (.between .eq (.name "size") (.num 14))
          (.assign (.name "size") .is (.between .plus (.name "size") (.call "read_rest" [.num 0]))) .skip,
        .step (.after (.name "numDecodAbsLevelGt1") true)])
      (.step (.after (.name "numDecodAbsLevelEq1") true)),
    .give (some (.name "size"))]

/-- H264 9.3.3.1, from its words. -/
def ae_coeff_sign_flag : Function where
  name := "ae_coeff_sign_flag"
  «section» := "9.3.3.1"
  parameters := ["i"]
  body := [
    .give (some (.call "read_bypass" []))]

/-- H264 9.3.3.1, from its words. -/
def keep_coded : Function where
  name := "keep_coded"
  «section» := "9.3.3.1"
  parameters := []
  body := [
    .forLoop (.assign (.name "n") .is (.num 0)) (.between .lt (.name "n") (.paren (.choice (.between .eq (.name "BlockKind") (.num 5)) (.num 4) (.num 1)))) (.step (.after (.name "n") true))
      (.block [
        .assign (.at (.at (.at (.name "CodedOf") (.name "BlockPlane")) (.name "CurrMbAddr")) (.choice (.between .or (.between .eq (.name "BlockKind") (.num 0)) (.between .eq (.name "BlockKind") (.num 3))) (.num 16) (.between .plus (.name "BlockIdx") (.name "n")))) .is (.name "coded_block_flag"),
        .branch (.between .and (.between .ne (.name "BlockKind") (.num 0)) (.between .ne (.name "BlockKind") (.num 3)))
          (.assign (.at (.at (.at (.name "CountOf") (.name "BlockPlane")) (.name "CurrMbAddr")) (.between .plus (.name "BlockIdx") (.name "n"))) .is (.choice (.name "coded_block_flag") (.between .plus (.name "numDecodAbsLevelEq1") (.name "numDecodAbsLevelGt1")) (.num 0))) .skip])]

/-- H264 9.3.3.1, from its words. -/
def increment : Function where
  name := "increment"
  «section» := "9.3.3.1"
  parameters := ["bin"]
  body := [
    .assign (.name "added") .is (.at (.name "Increments") (.between .plus (.between .times (.num 7) (.name "ctxIdxOffset")) (.name "bin"))),
    .branch (.between .ge (.name "added") (.num 0))
      (.give (some (.name "added"))) .skip,
    .branch (.between .eq (.name "added") (.before .minus (.num 2)))
      (.give (some (.call "increment_by_prior" [.name "bin"]))) .skip,
    .branch (.between .eq (.name "added") (.before .minus (.num 11)))
      (.step (.call "process_9_3_3_1_1_1" []))
      (.branch (.between .eq (.name "added") (.before .minus (.num 12)))
        (.step (.call "process_9_3_3_1_1_2" []))
        (.branch (.between .eq (.name "added") (.before .minus (.num 13)))
          (.step (.call "process_9_3_3_1_1_3" []))
          (.branch (.between .eq (.name "added") (.before .minus (.num 14)))
            (.step (.call "process_9_3_3_1_1_4" []))
            (.branch (.between .eq (.name "added") (.before .minus (.num 15)))
              (.step (.call "process_9_3_3_1_1_5" []))
              (.branch (.between .eq (.name "added") (.before .minus (.num 16)))
                (.step (.call "process_9_3_3_1_1_6" [.name "PartRead", .call "sub_type_of" [.name "PartRead"], .num 0, .name "ListRead"]))
                (.branch (.between .eq (.name "added") (.before .minus (.num 17)))
                  (.step (.call "process_9_3_3_1_1_7" [.name "PartRead", .call "sub_type_of" [.name "PartRead"], .name "SubPartRead", .name "ListRead"]))
                  (.branch (.between .eq (.name "added") (.before .minus (.num 18)))
                    (.step (.call "process_9_3_3_1_1_8" []))
                    (.block [
                      .require (.between .eq (.name "added") (.before .minus (.num 110))),
                      .step (.call "process_9_3_3_1_1_10" [])])))))))),
    .give (some (.name "ctxIdxInc"))]

/-- H264 9.3.3.1.1.9, from its words. -/
def HasBlocksOf : Function where
  name := "HasBlocksOf"
  «section» := "9.3.3.1.1.9"
  parameters := ["address", "block"]
  body := [
    .give (some (.between .and (.between .and (.before .not (.call "HasNoLevels" [.name "address"])) (.between .ne (.call "MbTypeOf" [.name "address"]) (.name "I_PCM"))) (.between .ne (.call "LumaBitOf" [.name "address", .name "block"]) (.num 0))))]

/-- H264 9.3.3.1.1.9, from its words. -/
def HasChromaOf : Function where
  name := "HasChromaOf"
  «section» := "9.3.3.1.1.9"
  parameters := ["address", "least"]
  body := [
    .give (some (.between .and (.between .and (.before .not (.call "HasNoLevels" [.name "address"])) (.between .ne (.call "MbTypeOf" [.name "address"]) (.name "I_PCM"))) (.between .ge (.at (.name "ChromaPatternOf") (.name "address")) (.name "least"))))]

/-- H264 9.3.3.1.2, from its words. -/
def increment_by_prior : Function where
  name := "increment_by_prior"
  «section» := "9.3.3.1.2"
  parameters := ["bin"]
  body := [
    .assign (.name "row") .is (.num 0),
    .whileLoop (.between .or (.between .ne (.at (.name "ByPrior") (.name "row")) (.name "ctxIdxOffset")) (.between .ne (.at (.name "ByPrior") (.between .plus (.name "row") (.num 1))) (.name "bin")))
      (.assign (.name "row") .is (.between .plus (.name "row") (.num 6))),
    .give (some (.choice (.between .ne (.at (.name "Prior") (.at (.name "ByPrior") (.between .plus (.name "row") (.num 2)))) (.at (.name "ByPrior") (.between .plus (.name "row") (.num 3)))) (.at (.name "ByPrior") (.between .plus (.name "row") (.num 4))) (.at (.name "ByPrior") (.between .plus (.name "row") (.num 5)))))]

/-- H264 9.3.3.1.3, from its words. -/
def kind_of_category : Function where
  name := "kind_of_category"
  «section» := "9.3.3.1.3"
  parameters := []
  body := [
    .give (some (.choice (.between .lt (.name "ctxBlockCat") (.num 5)) (.num 0) (.choice (.between .eq (.name "ctxBlockCat") (.num 5)) (.num 1) (.choice (.between .lt (.name "ctxBlockCat") (.num 9)) (.num 2) (.choice (.between .eq (.name "ctxBlockCat") (.num 9)) (.num 3) (.choice (.between .lt (.name "ctxBlockCat") (.num 13)) (.num 4) (.num 5)))))))]

/-- H264 9.3.3.1.3, from its words. -/
def begin_levels : Function where
  name := "begin_levels"
  «section» := "9.3.3.1.3"
  parameters := []
  body := [
    .assign (.name "ctxBlockCat") .is (.choice (.between .or (.between .eq (.name "BlockKind") (.num 3)) (.between .eq (.name "BlockKind") (.num 4))) (.name "BlockKind") (.choice (.between .eq (.name "BlockKind") (.num 5)) (.between .plus (.num 5) (.between .times (.num 4) (.name "BlockPlane"))) (.choice (.between .eq (.name "BlockPlane") (.num 0)) (.name "BlockKind") (.between .plus (.between .plus (.num 2) (.between .times (.num 4) (.name "BlockPlane"))) (.name "BlockKind"))))),
    .assign (.name "kind") .is (.between .times (.num 2) (.call "kind_of_category" [])),
    .assign (.name "CodedFrom") .is (.between .plus (.at (.name "OffsetsOfCoded") (.name "kind")) (.at (.name "AddedToCoded") (.name "ctxBlockCat"))),
    .assign (.name "MapFrom") .is (.between .plus (.paren (.choice (.at (.name "MbIsField") (.name "CurrMbAddr")) (.at (.name "OffsetsOfMapInFields") (.name "kind")) (.at (.name "OffsetsOfMap") (.name "kind")))) (.at (.name "AddedToMap") (.name "ctxBlockCat"))),
    .assign (.name "LastFrom") .is (.between .plus (.paren (.choice (.at (.name "MbIsField") (.name "CurrMbAddr")) (.at (.name "OffsetsOfLastInFields") (.name "kind")) (.at (.name "OffsetsOfLast") (.name "kind")))) (.at (.name "AddedToLast") (.name "ctxBlockCat"))),
    .assign (.name "LevelsFrom") .is (.between .plus (.at (.name "OffsetsOfLevels") (.name "kind")) (.at (.name "AddedToLevels") (.name "ctxBlockCat"))),
    .assign (.name "numDecodAbsLevelEq1") .is (.num 0),
    .assign (.name "numDecodAbsLevelGt1") .is (.num 0)]

/-- H264 9.3.3.2.1, from its words. -/
def decide : Function where
  name := "decide"
  «section» := "9.3.3.2.1"
  parameters := ["ctxIdx"]
  body := [
    .assign (.name "pStateIdx") .is (.at (.name "pStateIdxOf") (.name "ctxIdx")),
    .assign (.name "valMPS") .is (.at (.name "valMPSOf") (.name "ctxIdx")),
    .step (.call "process_9_3_3_2_1" []),
    .assign (.at (.name "pStateIdxOf") (.name "ctxIdx")) .is (.name "pStateIdx"),
    .assign (.at (.name "valMPSOf") (.name "ctxIdx")) .is (.name "valMPS")]

/-- H264 9.3.3.2.1.1, from its words. -/
def transIdxMPS : Function where
  name := "transIdxMPS"
  «section» := "9.3.3.2.1.1"
  parameters := ["state"]
  body := [
    .give (some (.at (.name "NextOfMps") (.name "state")))]

/-- H264 9.3.3.2.1.1, from its words. -/
def transIdxLPS : Function where
  name := "transIdxLPS"
  «section» := "9.3.3.2.1.1"
  parameters := ["state"]
  body := [
    .give (some (.at (.name "NextOfLps") (.name "state")))]

/-- H264 9.3, from its words. -/
def process_9_3 : Function where
  name := "process_9_3"
  «section» := "9.3"
  parameters := []
  body := []

/-- H264 9.3.1, from its words. -/
def process_9_3_1 : Function where
  name := "process_9_3_1"
  «section» := "9.3.1"
  parameters := []
  body := []

/-- H264 9.3.1.1, from its words. -/
def process_9_3_1_1 : Function where
  name := "process_9_3_1_1"
  «section» := "9.3.1.1"
  parameters := ["m", "n"]
  body := [
    .assign (.name "preCtxState") .is (.call "Clip3" [.num 1, .num 126, .between .plus (.paren (.between .right (.paren (.between .times (.name "m") (.call "Clip3" [.num 0, .num 51, .name "SliceQP_Y"]))) (.num 4))) (.name "n")]),
    .branch (.between .le (.name "preCtxState") (.num 63))
      (.block [
        .assign (.name "pStateIdx") .is (.between .minus (.num 63) (.name "preCtxState")),
        .assign (.name "valMPS") .is (.num 0)])
      (.block [
        .assign (.name "pStateIdx") .is (.between .minus (.name "preCtxState") (.num 64)),
        .assign (.name "valMPS") .is (.num 1)])]

/-- H264 9.3.1.2, from its words. -/
def process_9_3_1_2 : Function where
  name := "process_9_3_1_2"
  «section» := "9.3.1.2"
  parameters := []
  body := [
    .block [
      .block [
        .assign (.name "codIRange") .is (.num 510),
        .assign (.name "codIOffset") .is (.call "read_bits" [.num 9])]]]

/-- H264 9.3.2, from its words. -/
def process_9_3_2 : Function where
  name := "process_9_3_2"
  «section» := "9.3.2"
  parameters := []
  body := []

/-- H264 9.3.2.1, from its words. -/
def process_9_3_2_1 : Function where
  name := "process_9_3_2_1"
  «section» := "9.3.2.1"
  parameters := []
  body := []

/-- H264 9.3.2.2, from its words. -/
def process_9_3_2_2 : Function where
  name := "process_9_3_2_2"
  «section» := "9.3.2.2"
  parameters := []
  body := []

/-- H264 9.3.2.3, from its words. -/
def process_9_3_2_3 : Function where
  name := "process_9_3_2_3"
  «section» := "9.3.2.3"
  parameters := []
  body := []

/-- H264 9.3.2.4, from its words. -/
def process_9_3_2_4 : Function where
  name := "process_9_3_2_4"
  «section» := "9.3.2.4"
  parameters := []
  body := []

/-- H264 9.3.2.5, from its words. -/
def process_9_3_2_5 : Function where
  name := "process_9_3_2_5"
  «section» := "9.3.2.5"
  parameters := []
  body := []

/-- H264 9.3.2.6, from its words. -/
def process_9_3_2_6 : Function where
  name := "process_9_3_2_6"
  «section» := "9.3.2.6"
  parameters := []
  body := []

/-- H264 9.3.2.7, from its words. -/
def process_9_3_2_7 : Function where
  name := "process_9_3_2_7"
  «section» := "9.3.2.7"
  parameters := []
  body := []

/-- H264 9.3.3, from its words. -/
def process_9_3_3 : Function where
  name := "process_9_3_3"
  «section» := "9.3.3"
  parameters := []
  body := []

/-- H264 9.3.3.1, from its words. -/
def process_9_3_3_1 : Function where
  name := "process_9_3_3_1"
  «section» := "9.3.3.1"
  parameters := []
  body := []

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
    .branch (.name "MbaffFrameFlag")
      (.assign (.at (.name "MbIsField") (.name "CurrMbAddr")) .is (.choice (.between .or (.between .eq (.between .mod (.name "CurrMbAddr") (.num 2)) (.num 0)) (.name "TopWaits")) (.call "infer_field" []) (.at (.name "MbIsField") (.between .minus (.name "CurrMbAddr") (.num 1))))) .skip,
    .invoke "process_6_4_11_1" [] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }],
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .branch (.between .or (.paren (.before .not (.there (.at (.name "mbAddrN") (.name "N"))))) (.paren (.between .eq (.call "HasNoLevels" [.at (.name "mbAddrN") (.name "N")]) (.num 1))))
          (.block [
            .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 0)])
          (.block [
            .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 1)])]),
    .assign (.name "ctxIdxInc") .is (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.at (.name "condTermFlagN") (.num 1)))]

/-- H264 9.3.3.1.1.2, from its words. -/
def process_9_3_3_1_1_2 : Function where
  name := "process_9_3_3_1_1_2"
  «section» := "9.3.3.1.1.2"
  parameters := []
  body := [
    .invoke "process_6_4_10" [] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }],
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .branch (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 0)))
          (.block [
            .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 0)])
          (.block [
            .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 1)])]),
    .assign (.name "ctxIdxInc") .is (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.at (.name "condTermFlagN") (.num 1)))]

/-- H264 9.3.3.1.1.3, from its words. -/
def process_9_3_3_1_1_3 : Function where
  name := "process_9_3_3_1_1_3"
  «section» := "9.3.3.1.1.3"
  parameters := []
  body := [
    .invoke "process_6_4_11_1" [] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }],
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .branch (.between .or (.between .or (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.paren (.between .and (.between .eq (.name "ctxIdxOffset") (.num 0)) (.between .eq (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "SiMacroblock"))))) (.paren (.between .and (.between .eq (.name "ctxIdxOffset") (.num 3)) (.between .eq (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "I_NxN"))))) (.paren (.between .and (.between .eq (.name "ctxIdxOffset") (.num 27)) (.paren (.between .or (.between .eq (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "B_Skip")) (.between .eq (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "B_Direct_16x16")))))))
          (.block [
            .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 0)])
          (.block [
            .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 1)])]),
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
        .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
          (.block [
            .branch (.between .or (.between .or (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.between .eq (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "I_PCM"))) (.between .eq (.call "HasLumaBeside" [.at (.name "mbAddrN") (.name "N"), .at (.name "luma8x8BlkIdxN") (.name "N")]) (.num 1))) (.paren (.between .and (.between .eq (.at (.name "mbAddrN") (.name "N")) (.name "CurrMbAddr")) (.between .ne (.at (.name "Prior") (.at (.name "luma8x8BlkIdxN") (.name "N"))) (.num 0)))))
              (.block [
                .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 0)])
              (.block [
                .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 1)])]),
        .assign (.name "ctxIdxInc") .is (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.between .times (.num 2) (.at (.name "condTermFlagN") (.num 1))))])
      (.block [
        .invoke "process_6_4_11_1" [] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }],
        .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
          (.block [
            .branch (.between .and (.there (.at (.name "mbAddrN") (.name "N"))) (.between .eq (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "I_PCM")))
              (.block [
                .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 1)])
              (.branch (.between .or (.between .or (.paren (.between .or (.paren (.before .not (.there (.at (.name "mbAddrN") (.name "N"))))) (.paren (.between .eq (.call "HasNoLevels" [.at (.name "mbAddrN") (.name "N")]) (.num 1))))) (.paren (.between .and (.between .eq (.name "binIdx") (.num 0)) (.between .eq (.at (.name "ChromaPatternOf") (.at (.name "mbAddrN") (.name "N"))) (.num 0))))) (.paren (.between .and (.between .eq (.name "binIdx") (.num 1)) (.between .ne (.at (.name "ChromaPatternOf") (.at (.name "mbAddrN") (.name "N"))) (.num 2)))))
                (.block [
                  .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 0)])
                (.block [
                  .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 1)]))]),
        .assign (.name "ctxIdxInc") .is (.between .plus (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.between .times (.num 2) (.at (.name "condTermFlagN") (.num 1)))) (.paren (.choice (.paren (.between .eq (.name "binIdx") (.num 1))) (.num 4) (.num 0))))])]

/-- H264 9.3.3.1.1.5, from its words. -/
def process_9_3_3_1_1_5 : Function where
  name := "process_9_3_3_1_1_5"
  «section» := "9.3.3.1.1.5"
  parameters := []
  body := [
    .branch (.between .or (.between .or (.between .or (.paren (.between .or (.paren (.before .not (.there (.name "prevMbAddr")))) (.paren (.between .eq (.call "HasNoLevels" [.name "prevMbAddr"]) (.num 1))))) (.between .eq (.call "MbTypeOf" [.name "prevMbAddr"]) (.name "I_PCM"))) (.between .eq (.call "HasNoBlocks" [.name "prevMbAddr"]) (.num 1))) (.between .eq (.at (.name "DeltaOf") (.name "prevMbAddr")) (.num 0)))
      (.block [
        .assign (.name "ctxIdxInc") .is (.num 0)])
      (.block [
        .assign (.name "ctxIdxInc") .is (.num 1)])]

/-- H264 9.3.3.1.1.6, from its words. -/
def process_9_3_3_1_1_6 : Function where
  name := "process_9_3_3_1_1_6"
  «section» := "9.3.3.1.1.6"
  parameters := ["mbPartIdx", "currSubMbType", "subMbPartIdx", "X"]
  body := [
    .invoke "process_6_4_11_7" [.name "mbPartIdx", .name "currSubMbType", .name "subMbPartIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "mbPartIdxN", to := .name "mbPartIdxN", merged := false }, { name := some "subMbPartIdxN", to := .name "subMbPartIdxN", merged := false }],
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .branch (.between .and (.between .and (.between .and (.between .eq (.name "MbaffFrameFlag") (.num 1)) (.there (.at (.name "mbAddrN") (.name "N")))) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 0))) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))
          (.block [
            .assign (.at (.name "refIdxZeroFlagN") (.name "N")) .is (.choice (.between .gt (.at (.at (.at (.name "IndexReadOf") (.at (.name "mbAddrN") (.name "N"))) (.name "X")) (.at (.name "mbPartIdxN") (.name "N"))) (.num 1)) (.num 0) (.num 1))])
          (.block [
            .block [
              .block [
                .assign (.at (.name "refIdxZeroFlagN") (.name "N")) .is (.num 1),
                .branch (.there (.at (.name "mbAddrN") (.name "N")))
                  (.assign (.at (.name "refIdxZeroFlagN") (.name "N")) .is (.choice (.between .gt (.at (.at (.at (.name "IndexReadOf") (.at (.name "mbAddrN") (.name "N"))) (.name "X")) (.at (.name "mbPartIdxN") (.name "N"))) (.num 0)) (.num 0) (.num 1))) .skip]]])]),
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .branch (.between .or (.paren (.before .not (.there (.at (.name "mbAddrN") (.name "N"))))) (.paren (.between .eq (.call "IsDirect16x16" [.at (.name "mbAddrN") (.name "N")]) (.num 1))))
          (.block [
            .assign (.at (.name "predModeEqualFlagN") (.name "N")) .is (.num 0)])
          (.branch (.between .eq (.call "HasSubTypes" [.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]]) (.num 1))
            (.block [
              .branch (.between .eq (.call "IsModeOf" [.call "SubMbPredMode" [.at (.at (.name "SubTypesOf") (.at (.name "mbAddrN") (.name "N"))) (.at (.name "mbPartIdxN") (.name "N"))], .name "X"]) (.num 0))
                (.block [
                  .assign (.at (.name "predModeEqualFlagN") (.name "N")) .is (.num 0)])
                (.block [
                  .assign (.at (.name "predModeEqualFlagN") (.name "N")) .is (.num 1)])])
            (.block [
              .branch (.between .eq (.call "IsModeOf" [.call "MbPartPredMode" [.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")], .at (.name "mbPartIdxN") (.name "N")], .name "X"]) (.num 0))
                (.block [
                  .assign (.at (.name "predModeEqualFlagN") (.name "N")) .is (.num 0)])
                (.block [
                  .assign (.at (.name "predModeEqualFlagN") (.name "N")) .is (.num 1)])]))]),
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .branch (.between .or (.between .or (.between .or (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.between .eq (.call "HasNoLevels" [.at (.name "mbAddrN") (.name "N")]) (.num 1))) (.between .eq (.call "MbIsInter" [.at (.name "mbAddrN") (.name "N")]) (.num 0))) (.between .eq (.at (.name "predModeEqualFlagN") (.name "N")) (.num 0))) (.between .eq (.at (.name "refIdxZeroFlagN") (.name "N")) (.num 1)))
          (.block [
            .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 0)])
          (.block [
            .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 1)])]),
    .assign (.name "ctxIdxInc") .is (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.between .times (.num 2) (.at (.name "condTermFlagN") (.num 1))))]

/-- H264 9.3.3.1.1.7, from its words. -/
def process_9_3_3_1_1_7 : Function where
  name := "process_9_3_3_1_1_7"
  «section» := "9.3.3.1.1.7"
  parameters := ["mbPartIdx", "currSubMbType", "subMbPartIdx", "X"]
  body := [
    .invoke "process_6_4_11_7" [.name "mbPartIdx", .name "currSubMbType", .name "subMbPartIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "mbPartIdxN", to := .name "mbPartIdxN", merged := false }, { name := some "subMbPartIdxN", to := .name "subMbPartIdxN", merged := false }],
    .branch (.between .eq (.name "ctxIdxOffset") (.num 40))
      (.block [
        .assign (.name "compIdx") .is (.num 0)])
      (.block [
        .assign (.name "compIdx") .is (.num 1)]),
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .branch (.between .or (.paren (.before .not (.there (.at (.name "mbAddrN") (.name "N"))))) (.paren (.between .eq (.call "IsDirect16x16" [.at (.name "mbAddrN") (.name "N")]) (.num 1))))
          (.block [
            .assign (.at (.name "predModeEqualFlagN") (.name "N")) .is (.num 0)])
          (.branch (.between .eq (.call "HasSubTypes" [.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]]) (.num 1))
            (.block [
              .branch (.between .eq (.call "IsModeOf" [.call "SubMbPredMode" [.at (.at (.name "SubTypesOf") (.at (.name "mbAddrN") (.name "N"))) (.at (.name "mbPartIdxN") (.name "N"))], .name "X"]) (.num 0))
                (.block [
                  .assign (.at (.name "predModeEqualFlagN") (.name "N")) .is (.num 0)])
                (.block [
                  .assign (.at (.name "predModeEqualFlagN") (.name "N")) .is (.num 1)])])
            (.block [
              .branch (.between .eq (.call "IsModeOf" [.call "MbPartPredMode" [.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")], .at (.name "mbPartIdxN") (.name "N")], .name "X"]) (.num 0))
                (.block [
                  .assign (.at (.name "predModeEqualFlagN") (.name "N")) .is (.num 0)])
                (.block [
                  .assign (.at (.name "predModeEqualFlagN") (.name "N")) .is (.num 1)])]))]),
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .branch (.between .or (.between .or (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.between .eq (.call "HasNoLevels" [.at (.name "mbAddrN") (.name "N")]) (.num 1))) (.between .eq (.call "MbIsInter" [.at (.name "mbAddrN") (.name "N")]) (.num 0))) (.between .eq (.at (.name "predModeEqualFlagN") (.name "N")) (.num 0)))
          (.block [
            .assign (.at (.name "absMvdCompN") (.name "N")) .is (.num 0)])
          (.block [
            .branch (.between .and (.between .and (.between .and (.between .eq (.name "compIdx") (.num 1)) (.between .eq (.name "MbaffFrameFlag") (.num 1))) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 0))) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))
              (.block [
                .assign (.at (.name "absMvdCompN") (.name "N")) .is (.between .times (.call "Abs" [.at (.at (.at (.name "MvdOf") (.at (.name "mbAddrN") (.name "N"))) (.name "X")) (.between .plus (.between .plus (.between .times (.num 8) (.at (.name "mbPartIdxN") (.name "N"))) (.between .times (.num 2) (.at (.name "subMbPartIdxN") (.name "N")))) (.name "compIdx"))]) (.num 2))])
              (.branch (.between .and (.between .and (.between .and (.between .eq (.name "compIdx") (.num 1)) (.between .eq (.name "MbaffFrameFlag") (.num 1))) (.between .eq (.at (.name "MbIsField") (.name "CurrMbAddr")) (.num 1))) (.between .eq (.at (.name "MbIsField") (.at (.name "mbAddrN") (.name "N"))) (.num 0)))
                (.block [
                  .assign (.at (.name "absMvdCompN") (.name "N")) .is (.between .over (.call "Abs" [.at (.at (.at (.name "MvdOf") (.at (.name "mbAddrN") (.name "N"))) (.name "X")) (.between .plus (.between .plus (.between .times (.num 8) (.at (.name "mbPartIdxN") (.name "N"))) (.between .times (.num 2) (.at (.name "subMbPartIdxN") (.name "N")))) (.name "compIdx"))]) (.num 2))])
                (.block [
                  .assign (.at (.name "absMvdCompN") (.name "N")) .is (.call "Abs" [.at (.at (.at (.name "MvdOf") (.at (.name "mbAddrN") (.name "N"))) (.name "X")) (.between .plus (.between .plus (.between .times (.num 8) (.at (.name "mbPartIdxN") (.name "N"))) (.between .times (.num 2) (.at (.name "subMbPartIdxN") (.name "N")))) (.name "compIdx"))])]))])]),
    .branch (.between .or (.paren (.between .gt (.at (.name "absMvdCompN") (.num 0)) (.num 32))) (.paren (.between .gt (.at (.name "absMvdCompN") (.num 1)) (.num 32))))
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
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .branch (.between .or (.between .or (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.between .eq (.call "MbIsInter" [.at (.name "mbAddrN") (.name "N")]) (.num 1))) (.between .eq (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "I_PCM"))) (.between .eq (.at (.name "ChromaModeOf") (.at (.name "mbAddrN") (.name "N"))) (.num 0)))
          (.block [
            .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 0)])
          (.block [
            .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 1)])]),
    .assign (.name "ctxIdxInc") .is (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.at (.name "condTermFlagN") (.num 1)))]

/-- H264 9.3.3.1.1.9, from its words. -/
def process_9_3_3_1_1_9 : Function where
  name := "process_9_3_3_1_1_9"
  «section» := "9.3.3.1.1.9"
  parameters := ["luma4x4BlkIdx", "chroma4x4BlkIdx", "luma8x8BlkIdx", "cb4x4BlkIdx", "cb8x8BlkIdx", "cr4x4BlkIdx", "cr8x8BlkIdx"]
  body := [
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .branch (.paren (.between .or (.between .or (.between .eq (.name "ctxBlockCat") (.num 0)) (.between .eq (.name "ctxBlockCat") (.num 6))) (.between .eq (.name "ctxBlockCat") (.num 10))))
          (.block [
            .invoke "process_6_4_11_1" [] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }],
            .branch (.between .and (.there (.at (.name "mbAddrN") (.name "N"))) (.between .eq (.call "MbModeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "Intra_16x16")))
              (.block [
                .branch (.between .eq (.name "ctxBlockCat") (.num 0))
                  (.block [
                    .assign (.at (.name "transBlockN") (.name "N")) .is (.num 16)])
                  (.branch (.between .eq (.name "ctxBlockCat") (.num 6))
                    (.block [
                      .assign (.at (.name "transBlockN") (.name "N")) .is (.num 16)])
                    (.block [
                      .assign (.at (.name "transBlockN") (.name "N")) .is (.num 16)]))])
              (.block [
                .forget (.at (.name "transBlockN") (.name "N"))])])
          (.branch (.paren (.between .or (.between .eq (.name "ctxBlockCat") (.num 1)) (.between .eq (.name "ctxBlockCat") (.num 2))))
            (.block [
              .invoke "process_6_4_11_4" [.name "luma4x4BlkIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "luma4x4BlkIdxN", to := .name "luma4x4BlkIdxN", merged := false }],
              .branch (.between .and (.there (.at (.name "mbAddrN") (.name "N"))) (.paren (.between .and (.call "HasBlocksOf" [.at (.name "mbAddrN") (.name "N"), .paren (.between .right (.at (.name "luma4x4BlkIdxN") (.name "N")) (.num 2))]) (.between .eq (.at (.name "Has8x8Of") (.at (.name "mbAddrN") (.name "N"))) (.num 0)))))
                (.block [
                  .assign (.at (.name "transBlockN") (.name "N")) .is (.at (.name "luma4x4BlkIdxN") (.name "N"))])
                (.branch (.between .and (.there (.at (.name "mbAddrN") (.name "N"))) (.paren (.between .and (.call "HasBlocksOf" [.at (.name "mbAddrN") (.name "N"), .paren (.between .right (.at (.name "luma4x4BlkIdxN") (.name "N")) (.num 2))]) (.between .eq (.at (.name "Has8x8Of") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))))
                  (.block [
                    .assign (.at (.name "transBlockN") (.name "N")) .is (.between .times (.paren (.between .right (.at (.name "luma4x4BlkIdxN") (.name "N")) (.num 2))) (.num 4))])
                  (.block [
                    .forget (.at (.name "transBlockN") (.name "N"))]))])
            (.branch (.between .eq (.name "ctxBlockCat") (.num 3))
              (.block [
                .invoke "process_6_4_11_1" [] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }],
                .branch (.between .and (.there (.at (.name "mbAddrN") (.name "N"))) (.between .eq (.call "HasChromaOf" [.at (.name "mbAddrN") (.name "N"), .num 1]) (.num 1)))
                  (.block [
                    .assign (.at (.name "transBlockN") (.name "N")) .is (.num 16)])
                  (.block [
                    .forget (.at (.name "transBlockN") (.name "N"))])])
              (.branch (.between .eq (.name "ctxBlockCat") (.num 4))
                (.block [
                  .invoke "process_6_4_11_5" [.name "chroma4x4BlkIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "chroma4x4BlkIdxN", to := .name "chroma4x4BlkIdxN", merged := false }],
                  .branch (.between .and (.there (.at (.name "mbAddrN") (.name "N"))) (.between .eq (.call "HasChromaOf" [.at (.name "mbAddrN") (.name "N"), .num 2]) (.num 1)))
                    (.block [
                      .assign (.at (.name "transBlockN") (.name "N")) .is (.at (.name "chroma4x4BlkIdxN") (.name "N"))])
                    (.block [
                      .forget (.at (.name "transBlockN") (.name "N"))])])
                (.branch (.between .eq (.name "ctxBlockCat") (.num 5))
                  (.block [
                    .invoke "process_6_4_11_2" [.name "luma8x8BlkIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "luma8x8BlkIdxN", to := .name "luma8x8BlkIdxN", merged := false }],
                    .branch (.between .and (.there (.at (.name "mbAddrN") (.name "N"))) (.paren (.between .and (.call "HasBlocksOf" [.at (.name "mbAddrN") (.name "N"), .at (.name "luma8x8BlkIdxN") (.name "N")]) (.between .eq (.at (.name "Has8x8Of") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))))
                      (.block [
                        .assign (.at (.name "transBlockN") (.name "N")) .is (.between .times (.at (.name "luma8x8BlkIdxN") (.name "N")) (.num 4))])
                      (.block [
                        .forget (.at (.name "transBlockN") (.name "N"))])])
                  (.branch (.paren (.between .or (.between .eq (.name "ctxBlockCat") (.num 7)) (.between .eq (.name "ctxBlockCat") (.num 8))))
                    (.block [
                      .invoke "process_6_4_11_6" [.name "cb4x4BlkIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "luma4x4BlkIdxN", to := .name "cb4x4BlkIdxN", merged := false }],
                      .branch (.between .and (.there (.at (.name "mbAddrN") (.name "N"))) (.paren (.between .and (.call "HasBlocksOf" [.at (.name "mbAddrN") (.name "N"), .paren (.between .right (.at (.name "cb4x4BlkIdxN") (.name "N")) (.num 2))]) (.between .eq (.at (.name "Has8x8Of") (.at (.name "mbAddrN") (.name "N"))) (.num 0)))))
                        (.block [
                          .assign (.at (.name "transBlockN") (.name "N")) .is (.at (.name "cb4x4BlkIdxN") (.name "N"))])
                        (.branch (.between .and (.there (.at (.name "mbAddrN") (.name "N"))) (.paren (.between .and (.call "HasBlocksOf" [.at (.name "mbAddrN") (.name "N"), .paren (.between .right (.at (.name "cb4x4BlkIdxN") (.name "N")) (.num 2))]) (.between .eq (.at (.name "Has8x8Of") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))))
                          (.block [
                            .assign (.at (.name "transBlockN") (.name "N")) .is (.between .times (.paren (.between .right (.at (.name "cb4x4BlkIdxN") (.name "N")) (.num 2))) (.num 4))])
                          (.block [
                            .forget (.at (.name "transBlockN") (.name "N"))]))])
                    (.branch (.between .eq (.name "ctxBlockCat") (.num 9))
                      (.block [
                        .invoke "process_6_4_11_3" [.name "cb8x8BlkIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "luma8x8BlkIdxN", to := .name "cb8x8BlkIdxN", merged := false }],
                        .branch (.between .and (.there (.at (.name "mbAddrN") (.name "N"))) (.paren (.between .and (.call "HasBlocksOf" [.at (.name "mbAddrN") (.name "N"), .at (.name "cb8x8BlkIdxN") (.name "N")]) (.between .eq (.at (.name "Has8x8Of") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))))
                          (.block [
                            .assign (.at (.name "transBlockN") (.name "N")) .is (.between .times (.at (.name "cb8x8BlkIdxN") (.name "N")) (.num 4))])
                          (.block [
                            .forget (.at (.name "transBlockN") (.name "N"))])])
                      (.branch (.paren (.between .or (.between .eq (.name "ctxBlockCat") (.num 11)) (.between .eq (.name "ctxBlockCat") (.num 12))))
                        (.block [
                          .invoke "process_6_4_11_6" [.name "cr4x4BlkIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "luma4x4BlkIdxN", to := .name "cr4x4BlkIdxN", merged := false }],
                          .branch (.between .and (.there (.at (.name "mbAddrN") (.name "N"))) (.paren (.between .and (.call "HasBlocksOf" [.at (.name "mbAddrN") (.name "N"), .paren (.between .right (.at (.name "cr4x4BlkIdxN") (.name "N")) (.num 2))]) (.between .eq (.at (.name "Has8x8Of") (.at (.name "mbAddrN") (.name "N"))) (.num 0)))))
                            (.block [
                              .assign (.at (.name "transBlockN") (.name "N")) .is (.at (.name "cr4x4BlkIdxN") (.name "N"))])
                            (.branch (.between .and (.there (.at (.name "mbAddrN") (.name "N"))) (.paren (.between .and (.call "HasBlocksOf" [.at (.name "mbAddrN") (.name "N"), .paren (.between .right (.at (.name "cr4x4BlkIdxN") (.name "N")) (.num 2))]) (.between .eq (.at (.name "Has8x8Of") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))))
                              (.block [
                                .assign (.at (.name "transBlockN") (.name "N")) .is (.between .times (.paren (.between .right (.at (.name "cr4x4BlkIdxN") (.name "N")) (.num 2))) (.num 4))])
                              (.block [
                                .forget (.at (.name "transBlockN") (.name "N"))]))])
                        (.block [
                          .invoke "process_6_4_11_3" [.name "cr8x8BlkIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "luma8x8BlkIdxN", to := .name "cr8x8BlkIdxN", merged := false }],
                          .branch (.between .and (.there (.at (.name "mbAddrN") (.name "N"))) (.paren (.between .and (.call "HasBlocksOf" [.at (.name "mbAddrN") (.name "N"), .at (.name "cr8x8BlkIdxN") (.name "N")]) (.between .eq (.at (.name "Has8x8Of") (.at (.name "mbAddrN") (.name "N"))) (.num 1)))))
                            (.block [
                              .assign (.at (.name "transBlockN") (.name "N")) .is (.between .times (.at (.name "cr8x8BlkIdxN") (.name "N")) (.num 4))])
                            (.block [
                              .forget (.at (.name "transBlockN") (.name "N"))])]))))))))]),
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .branch (.between .or (.between .or (.paren (.between .and (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.between .eq (.call "MbIsInter" [.name "CurrMbAddr"]) (.num 1)))) (.paren (.between .and (.between .and (.there (.at (.name "mbAddrN") (.name "N"))) (.before .not (.there (.at (.name "transBlockN") (.name "N"))))) (.between .ne (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "I_PCM"))))) (.paren (.between .and (.there (.at (.name "mbAddrN") (.name "N"))) (.between .eq (.call "IsKeptApart" [.at (.name "mbAddrN") (.name "N")]) (.num 1)))))
          (.block [
            .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 0)])
          (.branch (.between .or (.paren (.between .and (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.between .eq (.call "MbIsInter" [.name "CurrMbAddr"]) (.num 0)))) (.between .eq (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "I_PCM")))
            (.block [
              .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 1)])
            (.block [
              .assign (.at (.name "condTermFlagN") (.name "N")) .is (.at (.at (.at (.name "CodedOf") (.name "BlockPlane")) (.at (.name "mbAddrN") (.name "N"))) (.at (.name "transBlockN") (.name "N")))]))]),
    .assign (.name "ctxIdxInc") .is (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.between .times (.num 2) (.at (.name "condTermFlagN") (.num 1))))]

/-- H264 9.3.3.1.1.10, from its words. -/
def process_9_3_3_1_1_10 : Function where
  name := "process_9_3_3_1_1_10"
  «section» := "9.3.3.1.1.10"
  parameters := []
  body := [
    .invoke "process_6_4_11_1" [] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }],
    .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
      (.block [
        .branch (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.between .eq (.at (.name "Has8x8Of") (.at (.name "mbAddrN") (.name "N"))) (.num 0)))
          (.block [
            .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 0)])
          (.block [
            .assign (.at (.name "condTermFlagN") (.name "N")) .is (.num 1)])]),
    .assign (.name "ctxIdxInc") .is (.between .plus (.at (.name "condTermFlagN") (.num 0)) (.at (.name "condTermFlagN") (.num 1)))]

/-- H264 9.3.3.1.2, from its words. -/
def process_9_3_3_1_2 : Function where
  name := "process_9_3_3_1_2"
  «section» := "9.3.3.1.2"
  parameters := []
  body := []

/-- H264 9.3.3.1.3, from its words. -/
def process_9_3_3_1_3 : Function where
  name := "process_9_3_3_1_3"
  «section» := "9.3.3.1.3"
  parameters := ["IsOfMap", "IsLast", "levelListIdx"]
  body := [
    .branch (.between .and (.between .and (.between .eq (.name "IsOfMap") (.num 1)) (.between .ne (.name "ctxBlockCat") (.num 3))) (.paren (.between .or (.between .ne (.between .mod (.name "ctxBlockCat") (.num 4)) (.num 1)) (.between .eq (.name "ctxBlockCat") (.num 1)))))
      (.block [
        .assign (.name "ctxIdxInc") .is (.name "levelListIdx")]) .skip,
    .branch (.between .and (.between .eq (.name "IsOfMap") (.num 1)) (.between .eq (.name "ctxBlockCat") (.num 3)))
      (.block [
        .assign (.name "ctxIdxInc") .is (.call "Min" [.between .over (.name "levelListIdx") (.name "NumC8x8"), .num 2])]) .skip,
    .branch (.between .and (.between .and (.name "IsOfMap") (.between .eq (.between .mod (.name "ctxBlockCat") (.num 4)) (.num 1))) (.between .ne (.name "ctxBlockCat") (.num 1)))
      (.assign (.name "ctxIdxInc") .is (.choice (.name "IsLast") (.at (.name "AddedForLast") (.name "levelListIdx")) (.choice (.at (.name "MbIsField") (.name "CurrMbAddr")) (.at (.name "AddedInFields") (.name "levelListIdx")) (.at (.name "AddedInFrames") (.name "levelListIdx"))))) .skip,
    .branch (.between .eq (.name "IsOfMap") (.num 0))
      (.block [
        .branch (.between .eq (.name "binIdx") (.num 0))
          (.block [
            .assign (.name "ctxIdxInc") .is (.paren (.choice (.paren (.between .ne (.name "numDecodAbsLevelGt1") (.num 0))) (.num 0) (.call "Min" [.num 4, .between .plus (.num 1) (.name "numDecodAbsLevelEq1")])))])
          (.block [
            .assign (.name "ctxIdxInc") .is (.between .plus (.num 5) (.call "Min" [.between .minus (.num 4) (.paren (.choice (.paren (.between .eq (.name "ctxBlockCat") (.num 3))) (.num 1) (.num 0))), .name "numDecodAbsLevelGt1"]))])]) .skip]

/-- H264 9.3.3.2, from its words. -/
def process_9_3_3_2 : Function where
  name := "process_9_3_3_2"
  «section» := "9.3.3.2"
  parameters := ["ctxIdx", "bypassFlag"]
  body := [
    .branch (.between .eq (.name "bypassFlag") (.num 1))
      (.block [
        .invoke "process_9_3_3_2_3" [] []])
      (.branch (.between .and (.between .eq (.name "bypassFlag") (.num 0)) (.between .eq (.name "ctxIdx") (.num 276)))
        (.block [
          .invoke "process_9_3_3_2_4" [] []])
        (.block [
          .step (.call "decide" [.name "ctxIdx"])]))]

/-- H264 9.3.3.2.1, from its words. -/
def process_9_3_3_2_1 : Function where
  name := "process_9_3_3_2_1"
  «section» := "9.3.3.2.1"
  parameters := []
  body := [
    .assign (.name "qCodIRangeIdx") .is (.between .bitAnd (.paren (.between .right (.name "codIRange") (.num 6))) (.num 3)),
    .assign (.name "codIRangeLPS") .is (.at (.at (.name "rangeTabLPS") (.name "pStateIdx")) (.name "qCodIRangeIdx")),
    .assign (.name "codIRange") .is (.between .minus (.name "codIRange") (.name "codIRangeLPS")),
    .branch (.between .ge (.name "codIOffset") (.name "codIRange"))
      (.block [
        .assign (.name "binVal") .is (.between .minus (.num 1) (.name "valMPS")),
        .assign (.name "codIOffset") .is (.between .minus (.name "codIOffset") (.name "codIRange")),
        .assign (.name "codIRange") .is (.name "codIRangeLPS")])
      (.block [
        .assign (.name "binVal") .is (.name "valMPS")]),
    .invoke "process_9_3_3_2_1_1" [] [],
    .invoke "process_9_3_3_2_2" [] []]

/-- H264 9.3.3.2.1.1, from its words. -/
def process_9_3_3_2_1_1 : Function where
  name := "process_9_3_3_2_1_1"
  «section» := "9.3.3.2.1.1"
  parameters := []
  body := [
    .branch (.between .eq (.name "binVal") (.name "valMPS"))
      (.assign (.name "pStateIdx") .is (.call "transIdxMPS" [.name "pStateIdx"]))
      (.block [
        .branch (.between .eq (.name "pStateIdx") (.num 0))
          (.assign (.name "valMPS") .is (.between .minus (.num 1) (.name "valMPS"))) .skip,
        .assign (.name "pStateIdx") .is (.call "transIdxLPS" [.name "pStateIdx"])])]

/-- H264 9.3.3.2.2, from its words. -/
def process_9_3_3_2_2 : Function where
  name := "process_9_3_3_2_2"
  «section» := "9.3.3.2.2"
  parameters := []
  body := [
    .whileLoop (.between .lt (.name "codIRange") (.num 256))
      (.block [
        .assign (.name "codIRange") .is (.between .times (.num 2) (.name "codIRange")),
        .assign (.name "codIOffset") .is (.between .plus (.between .times (.num 2) (.name "codIOffset")) (.call "read_bit" []))])]

/-- H264 9.3.3.2.3, from its words. -/
def process_9_3_3_2_3 : Function where
  name := "process_9_3_3_2_3"
  «section» := "9.3.3.2.3"
  parameters := []
  body := [
    .block [
      .block [
        .assign (.name "codIOffset") .is (.between .plus (.between .times (.num 2) (.name "codIOffset")) (.call "read_bit" [])),
        .block [
          .branch (.between .ge (.name "codIOffset") (.name "codIRange"))
            (.block [
              .assign (.name "binVal") .is (.num 1),
              .assign (.name "codIOffset") .is (.between .minus (.name "codIOffset") (.name "codIRange"))])
            (.block [
              .assign (.name "binVal") .is (.num 0)])]]]]

/-- H264 9.3.3.2.4, from its words. -/
def process_9_3_3_2_4 : Function where
  name := "process_9_3_3_2_4"
  «section» := "9.3.3.2.4"
  parameters := []
  body := [
    .block [
      .block [
        .assign (.name "codIRange") .is (.between .minus (.name "codIRange") (.num 2)),
        .block [
          .branch (.between .ge (.name "codIOffset") (.name "codIRange"))
            (.assign (.name "binVal") .is (.num 1)) .skip,
          .branch (.between .lt (.name "codIOffset") (.name "codIRange"))
            (.block [
              .assign (.name "binVal") .is (.num 0),
              .step (.call "process_9_3_3_2_2" [])]) .skip]]]]

/-- H264 9.3.1.1, from the rows of its tables. -/
def FirstOfContext_m : Table where
  name := "FirstOfContext_m"
  «section» := "9.3.1.1"
  sizes := [.num 4096]
  values := .numbers [4096] 16 (-78) [
    0x4b0052004e804d0044004c004f804d005c005e0063804d006700700065804d006b00640065804d0055005500550055004d004d004d004d004800480048004800370037003700370032003200320032005100510051005100500050005000500062006200620062005100510051005100500050005000500062006200620062,
    0x38003f003a804d002e00210020804d005a00680057804d00730077005e804d008400870068804d006b0076006b804d006200610057804d006200680060804d005c0058005f804d003d004b004a804d00540057005a804d00530053004f804d003600410043804d004a00480041804d006800500053804d003300310029804d,
    0x4f004f004e804d0054004b0050804d0052004b0049804d006200500055804d006100500054804d003900440043804d003f00490048804d0043004c004b804d005200560057804d0048004e0048804d00400041003d804d004800540048804d00530053004f804d003600410043804d004a00480041804d004c004a004f804d,
    0x4e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004f004e004f804d004700490047804d0042004c0049804d004c004f004a804d004a004d0049804d0051004d0047804d004d0049004e804d004b0047004b804d0054004b0052804d0053004e0053804d004100480044804d0049004b004b804d,
    0x3d0037003e002f00420036003a00330035002b0032003900350034003700470040003d0035004e003d003c00320041002a00270033003d003a0050004b004e00450055004a004f0055005b004e004e0051005100510051005b005b005b005b0047004700470047004e004e004e004e00520052005200520045004500450045,
    0x4300450046004400430042004500460049004c004b004b0029002b004500410040003f004d003f0052004e004d004c0048004e004b00420053004a00410043005000470047003e00530049004900420059004e0047003d0029002a003100300041003c00410039003c0039003c0033004000360039003c002f003300380036,
    0x3e0037004b0042004600420053004a004a00460050004a004b00400047004900490045004d004b0042004100480043004a0041004c0047004100450046003800460047004a00470051004e004e00490048004b004d004a004a00560054003a004e005500540047004c005500540048004e00510053004d0030002f00370030,
    0x480048005b0053004b0047005b004e0048004d005a004f004a005000600059004700460059004e004e004a004f0058004d004900520055004a004a0059004f004d0020004c004c0050001c0050004e004c0008004e004f004a0000004a004c0052003d004f00530053003a004a0056004d00440054004700450036004f0047,
    0x5700530052004100310049004d00470035004000490044004100350041003e00390046004e00440039004b004e00420046004d004c00410049004e00530041003f00490050003f004f004e00570041004900220047005c004e006c0057005e0057006e005b006a0043004b004c00550045002c0047004f005600460044006d,
    0x390050004e004e004b004e004d004e004f004e00490041004e00570059005d003a00530052004b004b00570053004300510060005e0050004400570055004a005600550057004e0047004e004f003f0051004a00510046005b0060005b0060004c00430052004900490045005c004e0046004e0052004f005f00500048003b,
    0x5b007000500062005600740052005400510071004e005a0055006a00500058005400600050005b00560082004e005d0059006f004e005b0055005800510056004e00580050005d00520052005900660038004e0057005a00800057004e004e007a005a004d005e005f005d005c00570037004a0053003f005e006100640063,
    0x5a0085004b00580058006e005500600061007a004d006c0057009100560058005b0093005c005a005200820059005e005200750054005b0055008100540059005c00730055005d0059006b005400590056006f0054005a00540086005200550050004e0050004e005100b40051004f0052006e004e0052005b00750054005d,
    0x70006a007300770066006c00680076007200710068006f006d0073006d00740061006e006e007600750070006c006f00820071006c0073007000700070006f00690074006e006a00660074006a006c006a0072006a0068006f0070006c00640071006f0067006800560069004d004e0062004e0064005f004e006e005d005f,
    0x5c005e00570069004e00550057005c0066005e005900750069006900620071006d006000600078006c0062006500740067005f006600730063006300640074005d005f00600074005d0060006000710061005c005e0073006900560057006800610050005300690062004e004f006c0064006b005f0077006c0068006a0074,
    0x420049004e004b0040004b0051004900390039004500490031002c003d0045004300440046004d00410045004a004c00410045004a004f00400043004c004e004e0049004b004c004e004e004e004b00450047004e00490038003f004c0048003600370048004b003600440045005000680058004c005a005d0059004d0063,
    0x420049004b00450045004a004e004700440047004e00460040003e00480042004700450050004a00460044004f004800460044004d004400460044004b003f00440043004f00420029003200300044003f0035004300480037003500420044003e003d004700460039003f0048003e00440043004e004e00430047004e004c,
    0x3e005100500041004c005e005b004b0048005f005c004c004100580058004a004800550056004900410051004e0046004100460043003b004a004e004b00430045004c004b00410041004c004c0041004f0053004f004a004c005900550048003e004f0053004300380045004a003a004a0050004e0043003c00450044003d,
    0x2f00330037004a003200340039004b0036003d003c0049003400330039004c003500330038004c0037003d0040004e003b0035003c004d003300340039004e0035003a0044004600350037003e00480038003900410048804d804d804d804d0044004a004600400045004d0048004100410049004b00420044004d004e0044,
    0x47004e005d005800520057005a004f004d004f00530053004e005300570060004c004d0055006200420046004d004f004100450044005a0049004a004a005e005f004c0057005c004900480049005d001c0032003800470041003d004500580044004600490051003f00400042004e004400440044004d0029002d00340045,
    0x53004c0052004d005d004d005b0058005c0057005300480050004e0054004b0053004b0058004b0055004b005b00520049005000500041004e004b005400450050004800570047004e005000560046004f004c005500470044003e004d003e004e004800550043004f004700580042005d0055005f00570053004f0060005f,
    0x4c0061005b005900430051005500410048004e0055004d0055005b005f00520053005a005b005100480050004b0040005000580058004e004e005a005c004f005300590051004300590060005a004e0042004e005700490053005e0058004e005a005c00540050003c0045004c0040004c004d004c00470050004c0054004d,
    0x7900770074005f0082007f007c005c007c007b0077005c0082007d0078005d007c00780075005b007500750070005a007e0073006e005d0078006f006e005b0077006f0065005b0073006d00630060006900680060005a005f005c00570055005e006000590054005f0061005c005d006700600068005a004c005100580053,
    0x72007300690072004e0059002b0042005d005a003b0057006000650049004b0062006a0040004a006c006c004e004c00750076006200550070007200600058006a0077006c005c0071008200750061007b008400790064009f009b008f006d008c0090007e00670086008d00830063008b0093007b0066006e006e0063005f,
    0x610059005400680060005a0056006b00630067005c005b0069006b005e00650072006d0065006f006f007c00680074006d00740063006f0071007600680071006d00740064006f0070007f006f00760066007600660070006b0078006c00700070007c0070007a006e00740069007300730076006d006e00730075006a0072,
    0x630067005a006d00670059005900610064005c0064006b0063006300640070003e005a0061006c0051006000650075005c0067006a0070005d006000660071005e00690065006e0064006c006a007000640068006a0072006d006f0069007000660069006800700069006500650071006600640063006d00720068005f0064,
    0x45004e0038003600400040003e003700460046003b0036003e004d003a004000400045003f004e003d0045003e0040004900440042003f0043004a003b00340042003c00440040003c003d0046003f0044004700450043004500440049003c004600480047003a004b0049004a003d005f0063005c0067006100630059006d,
    0x4200450042004c0044004c0049004e0043004c0046004f0046004d0047004f0047004e0047004d004500490048004b0062007d00720061006d0090007b006f00730092007f007a006d008e007b007b006f00830077007a006f007f0075007f006d0078006f0076006c006e006800680057005f0057006500430050003a0043,
    0x46004a00460049003e004e004d00440040004900450044003d00490045004400490048004400400043004b004a004500420040003c0044003c0042003d003c0044004800470042004500470044003f0046004b00480041004b004b0049004000440047004600450048004a0046004e0045004a0049004f004600480048004e,
    0x53004a00410043005000470047003e00530049004900420059004e0047003d0062007d0078005c006d00900085006b00730092008b0071006d008e008a006b006f00830081006b006f007f007c006a006d00780075006a006c006e006f00660057005f0063006300430050005000500045004f004e00490040004500400045,
    0x29002b004500410040003f004d003f0052004e004d004c0048004e004b00420053004a00410043005000470047003e00530049004900420059004e0047003d0030002f00370030004300450046004400430042004500460049004c004b004b0029002b004500410040003f004d003f0052004e004d004c0048004e004b0042,
    0x4a0000004a004c0052003d004f00530053003a004a0056004d00440054004700450036004f0047003e0037004b0042004600420053004a004a00460050004a004b00400047004900490045004d004b0042004100480043004a0041004c00470030002f00370030004300450046004400430042004500460049004c004b004b,
    0x4e006c0057005e0057006e005b006a0043004b004c00550045002c0047004f005600460044006d00480048005b0053004b0047005b004e0048004d005a004f004a005000600059004700460059004e004e004a004f0058004d004900520055004a004a0059004f004d0020004c004c0050001c0050004e004c0008004e004f,
    0x5b0060005b0060004c00430052004900490045005c004e0046004e0052004f005f00500048003b005700530052004100310049004d00470035004000490044004100350041003e00390046004e00440039004b004e00420046004d004c00410049004e00530041003f00490050003f004f004e00570041004900220047005c,
    0x4a004a0059004f004d0020004c004c0050001c0050004e004c0008004e004f004a0000004a004c0052003d004f00530053003a004a0056004d00440054004700450036004f0047003e0037004b0042004600420053004a004a00460050004a004b00400047004900490045004d004b0042004100480043004a0041004c0047,
    0x49004e00530041003f00490050003f004f004e00570041004900220047005c004e006c0057005e0057006e005b006a0043004b004c00550045002c0047004f005600460044006d00480048005b0053004b0047005b004e0048004d005a004f004a005000600059004700460059004e004e004a004f0058004d004900520055,
    0x59006f004e005b0055005800510056004e00580050005d0052005200590066005b0060005b0060004c00430052004900490045005c004e0046004e0052004f005f00500048003b005700530052004100310049004d00470035004000490044004100350041003e00390046004e00440039004b004e00420046004d004c0041,
    0x5200750054005b0055008100540059005c00730055005d0059006b005400590056006f0054005a00540086005200550050004e0050004e005100b40051004f0052006e004e0052005b00750054005d005b007000500062005600740052005400510071004e005a0055006a00500058005400600050005b00560082004e005d,
    0x820071006c0073007000700070006f00690074006e006a00660074006a006c006a0072006a0068006f0070006c00640071006f0067006800560069004d004e0062004e0064005f004e006e005d005f005a0085004b00580058006e005500600061007a004d006c0057009100560058005b0093005c005a005200820059005e,
    0x510071004e005a0055006a00500058005400600050005b00560082004e005d0059006f004e005b0055005800510056004e00580050005d00520052005900660064006b005f0077006c0068006a00740070006a007300770066006c00680076007200710068006f006d0073006d00740061006e006e007600750070006c006f,
    0x61007a004d006c0057009100560058005b0093005c005a005200820059005e005200750054005b0055008100540059005c00730055005d0059006b005400590056006f0054005a00540086005200550050004e0050004e005100b40051004f0052006e004e0052005b00750054005d005b0070005000620056007400520054,
    0x7200710068006f006d0073006d00740061006e006e007600750070006c006f00820071006c0073007000700070006f00690074006e006a00660074006a006c006a0072006a0068006f0070006c00640071006f0067006800560069004d004e0062004e0064005f004e006e005d005f005a0085004b00580058006e00550060,
    0x460046003b0036003e004d003a004000400045003f004e003d0045003e0040004900440042003f0043004a003b00340042003c00440040003c003d0046003f0044004700450043004500440049003c004600480047003a004b0049004a003d0064006b005f0077006c0068006a00740070006a007300770066006c00680076,
    0x400045004000450046004a00460049003e004e004d00440040004900450044003d00490045004400490048004400400043004b004a004500420040003c0044003c0042003d003c0044004800470042004500470044003f0046004b00480041004b004b0049004000430050003a00430045004e0038003600400040003e0037,
    0x6f00830081006b006f007f007c006a006d00780075006a006c006e006f00660057005f006300630062007d00720061006d0090007b006f00730092007f007a006d008e007b007b006f00830077007a006f007f0075007f006d0078006f0076006c006e006800680057005f0057006500430050005000500045004f004e0049,
    0x4600480047003a004b0049004a003d00440047004600450048004a0046004e0045004a0049004f004600480048004e004200450042004c0044004c0049004e0043004c0046004f0046004d0047004f0047004e0047004d004500490048004b0062007d0078005c006d00900085006b00730092008b0071006d008e008a006b,
    0x4500470044003f0046004b00480041004b004b0049004000430050003a00430045004e0038003600400040003e003700460046003b0036003e004d003a004000400045003f004e003d0045003e0040004900440042003f0043004a003b00340042003c00440040003c003d0046003f0044004700450043004500440049003c,
    0x6f007f0075007f006d0078006f0076006c006e006800680057005f0057006500430050005000500045004f004e004900400045004000450046004a00460049003e004e004d00440040004900450044003d00490045004400490048004400400043004b004a004500420040003c0044003c0042003d003c0044004800470042,
    0x47004e0047004d004500490048004b0062007d0078005c006d00900085006b00730092008b0071006d008e008a006b006f00830081006b006f007f007c006a006d00780075006a006c006e006f00660057005f006300630062007d00720061006d0090007b006f00730092007f007a006d008e007b007b006f00830077007a,
    0x3400330039004c003500330038004c0037003d0040004e003b0035003c004d003300340039004e0035003a0044004600350037003e0048003800390041004800440047004600450048004a0046004e0045004a0049004f004600480048004e004200450042004c0044004c0049004e0043004c0046004f0046004d0047004f,
    0x4e005300570060004c004d0055006200420046004d004f004100450044005a0049004a004a005e005f004c0057005c004900480049005d001c0032003800470041003d004500580044004600490051003f00400042004e004400440044004d0029002d00340045002f00330037004a003200340039004b0036003d003c0049,
    0x50004e0054004b0053004b0058004b0055004b005b00520049005000500041004e004b005400450050004800570047004e005000560046004f004c005500470044003e004d003e004e004800550043004f004700580042005d0055005f00570053004f0060005f0047004e005d005800520057005a004f004d004f00530053,
    0x29002d00340045002f00330037004a003200340039004b0036003d003c0049003400330039004c003500330038004c0037003d0040004e003b0035003c004d003300340039004e0035003a0044004600350037003e004800380039004100480050004c0054004d0053004c0052004d005d004d005b0058005c005700530048,
    0x53004f0060005f0047004e005d005800520057005a004f004d004f00530053004e005300570060004c004d0055006200420046004d004f004100450044005a0049004a004a005e005f004c0057005c004900480049005d001c0032003800470041003d004500580044004600490051003f00400042004e004400440044004d,
    0x50004c0054004d0053004c0052004d005d004d005b0058005c0057005300480050004e0054004b0053004b0058004b0055004b005b00520049005000500041004e004b005400450050004800570047004e005000560046004f004c005500470044003e004d003e004e004800550043004f004700580042005d0055005f0057,
    0x8b0093007b0066006e006e0063005f007900770074005f0082007f007c005c007c007b0077005c0082007d0078005d007c00780075005b007500750070005a007e0073006e005d0078006f006e005b0077006f0065005b0073006d00630060006900680060005a005f005c00570055005e006000590054005f0061005c005d,
    0x730076006d006e00730075006a00720072007300690072004e0059002b0042005d005a003b0057006000650049004b0062006a0040004a006c006c004e004c00750076006200550070007200600058006a0077006c005c0071008200750061007b008400790064009f009b008f006d008c0090007e00670086008d00830063,
    0x6900680060005a005f005c00570055005e006000590054005f0061005c005d00630067005c005b0069006b005e00650072006d0065006f006f007c00680074006d00740063006f0071007600680071006d00740064006f0070007f006f00760066007600660070006b0078006c00700070007c0070007a006e007400690073,
    0x7b008400790064009f009b008f006d008c0090007e00670086008d00830063008b0093007b0066006e006e0063005f007900770074005f0082007f007c005c007c007b0077005c0082007d0078005d007c00780075005b007500750070005a007e0073006e005d0078006f006e005b0077006f0065005b0073006d00630060,
    0x66007600660070006b0078006c00700070007c0070007a006e00740069007300730076006d006e00730075006a00720072007300690072004e0059002b0042005d005a003b0057006000650049004b0062006a0040004a006c006c004e004c00750076006200550070007200600058006a0077006c005c0071008200750061,
    0x410045004a004c00410045004a004f00400043004c004e004e0049004b004c004e004e004e004b00450047004e00490038003f004c0048003600370048004b00630067005c005b0069006b005e00650072006d0065006f006f007c00680074006d00740063006f0071007600680071006d00740064006f0070007f006f0076,
    0x460044004f004800460044004d004400460044004b003f00440043004f00420029003200300044003f0035004300480037003500420044003e003d004700460039003f0048003e00440043004e004e00430047004e004c00420049004e004b0040004b0051004900390039004500490031002c003d0045004300440046004d,
    0x31002c003d0045004300440046004d00410045004a004c00410045004a004f00400043004c004e004e0049004b004c004e004e004e004b00450047004e00490038003f004c0048003600370048004b003c00450044003d00420049004b00450045004a004e004700440047004e00460040003e00480042004700450050004a,
    0x40003e00480042004700450050004a00460044004f004800460044004d004400460044004b003f00440043004f00420029003200300044003f0035004300480037003500420044003e003d004700460039003f0048003e00440043004e004e00430047004e004c00420049004e004b0040004b005100490039003900450049,
    0x30002f00370030004300450046004400430042004500460049004c004b004b0030002f00370030004300450046004400430042004500460049004c004b004b0030002f00370030004300450046004400430042004500460049004c004b004b003c00450044003d00420049004b00450045004a004e004700440047004e0046]

/-- H264 9.3.1.1, from the rows of its tables. -/
def FirstOfContext_n : Table where
  name := "FirstOfContext_n"
  «section» := "9.3.1.1"
  sizes := [.num 4096]
  values := .numbers [4096] 16 (-94) [
    0x9c0087008f805d009100670067805d005e005e005e805d005e005e0060805d006e0077007f805d00910091009100910094009400940094009300930093009300c600c600c600c600dd00dd00dd00dd00a800a800a800a80094009400940094004f004f004f004f00a800a800a800a80094009400940094004f004f004f004f,
    0xd300c300c6805d00dd00dd00dd805d00bf00a300c6805d0088008200b8805d005e006000a1805d005e005e005e805d006800740089805d00860080009e805d009700940090805d00a700a400a7805d00970090008f805d00970092009c805d00c400ad009f805d00b300a500ac805d006e009f0097805d00c100d400d4805d,
    0x9d00960098805d00be00c200b6805d00b200b500b4805d009800a900a1805d009700990095805d00d200be00be805d00c500b000af805d00b700a300a3805d00950089008b805d008a0092009b805d00b600b800bd805d00bb00a300b4805d00970092009c805d00c400ad009f805d00b300a500ac805d00a800aa00a1805d,
    0x9d009d009d009d009d009d009d009d009d009d009d009d0087008700870087009a009b0098805d009000a600a6805d00bf00b400ae805d00a900a400a8805d00ad00ab00a8805d009500a000a1805d00c300bd00b6805d00b800b400af805d00a900af00a3805d009d00990094805d00c800b300bc805d00b300a800aa805d,
    0xb900bf00b100dd00b700c400bc00dd00b400c000b000c900b200af00a100a800bd00be00c300b000b900b900c000c400dd00dd00dc00dd00dd00ae00be00a300b6009100ac00950080006d008b0069009c009c009c009c008700870087008700a600a600a600a600bf00bf00bf00bf00b400b400b400b400b100b100b100b1,
    0xb900b900b500b800c600c600ba00bb00ad00a700a800a400dd00dd00bb00c600b100b2009700b2009b009f009f00a200950085008c009d00ac00ba00ca00d100b200bc00be00d800aa00b700b700d100ae00ae00ba00d900dd00dd00dd00dd00b800c400bb00d000c500cc00c400dd00aa00c100b900bd00dd00d500cc00dd,
    0xb700cc00a200b200a600b5009000a200a100aa0094009d00a600ba00ab00a500b000b700a900ab00b600b900ac00b500b400c500b300bb00c000b600b600db00a500a800a300aa00a200a200a200b000960093008e009600ba009b00a300dd00a60095009900b900ad0096009a00bf009f0095009400a800dd00dd00dc00dd,
    0x9300a90082008a008700a4007b008c008800950076008b008d009900770084009100a60081008a009c00a5009b008100a300ac009e0092008a00a00081009000a800dd00aa00ac009800dd0097009b00a500dd00a1009e00a500dd00a400a0009700c1009d009600a000ce00af009b009900ac0088009f00a300c70090009c,
    0xa90092009700b500bc009f009c00b1009e00a8009a00b4007d00b2009d00b2009e00a1009600b600b1009b009600bc00ae009a009b00b900a90098009300c300a6009b009300c200a10094009300ca00b800dd00c2009c00a10074008f007f00920072008c007100b100a900a7009000ac00d500a7009100aa00b700bb006f,
    0xa8008c0099009f007500910099009c0065008a009a00a3007c008d008e008c00af0089009200a500a2007e008a00a9009c0077008500a600a00087009000a900ab009b009d00bd00a30098009b00c2009f00a5009e00c400b9009500a20099007900a4009100a8008100a3008500a600a8009b009700a4009d009700a300bc,
    0x89005e009c007f007f00450085007b00860048008d00700088005e009100830083006d008a0071007d0033008c0067007b0053008f00700080007d008a00770088007a008600670085008b007a005e00dd00b700a300a6003c0080009a009c004c008800ac0094008300840089009700da00a0008a00a600a00084007f0083,
    0x8b004100ac0095008e0065009500880098005900b00080008f001f0093008f00830024008200870092003c008b008b009600550095008a008e0041009200880088005900930085008a00680097008b008a005a00910084009a004f009d009b0098005e0098009c0095000000940098008d00520094008b0082004c008c007c,
    0x6d007000720058007f0068007c004f007b005e00790053007700580071004d006f00560067004200460050006400470032004e006400430050004c005d0047005e0043005e004a0068004200620045005b00420061004d004500400057004d004c00450065004b009d008200b200b7007f005e007d008c00a3005f008c0091,
    0x960096009e008300bb00a00099008e00880094009d0074006e00780087006e006a008b0089005e00720088008400630073008b007d0061007a007c007b005b00820081008100560082007d007e005a006e0081007c004e008a00ab00a10074007d00a600990061008000a900a1005800a7008700a4006f007200770080005f,
    0xa1009300880085009700850076007900c200c300ab00a100dd00dd00c400b900ba00b500b000a800bc00b200a900a600b700ae00a4009d00b300ab00990098009900a0009e009c0093009300920094009c009b008b009000b000a5008a008800d100ce00aa00a500dd00d200ca00bf008400a100b700a2009700a700bc009a,
    0xba00a800a800b600b100a3009e00ae00ad00a3009800aa00a900a6009500a700a400980089009f00a000970084009c009b00920082009a008e008a007b009500b000aa009800ba00dd00d800d500b400c000cd00b500ab00c600c900b100ac00b600b900a500a200b300ab0099009e00ab00a90095008c00a5009b008e008a,
    0xa70083008600a5009900710079009c0098006600700093009c0066006c008e008400620063007f00af0092009800ac00c100b700bf00d300af00a700af00bf00b100a100a600be00ac0095009800b400980092009900a80098007d008800a700a9007e007d00ad00a30080007b00b200ad00a000a400bf00ca00b400b800cc,
    0xd600d200ca009800d400d300c9009c00cf00c400c500a900d300d300c8009900d400d700cc009a00d300c700c0009c00d000da00cc00a500dd00dc00d000a000d600cc00b500ad00dd00da00c800b200dd00dc00c800bb805d805d805d805d00b500ac00b300bf00b100a400ad00b800b400a700a400b400aa009b009800ad,
    0xaf00a30090009c009e00960090008e00a700a1009b008800a5009e0098007e00ab00a6009a008200b900af00a4008a00bc00b300b3007b00b400b000ae0079009700ae00a1008600ba00b700b4008200dd00d000bc009c00c800cd00bb008a00c100bd00b900a200c400c200bd00a500bc00bd00be00ad00da00d800ce00a0,
    0x9a00a5009d00aa008a00a0008f009800940091009300aa009f009c009000aa009900a0008a00ab0095009f008700a000ac0097009500b600a2009e008d00b3009e00a1008700b300ab009b009200b300a2009e008f00b600a100ab009100be00a200a1008c00bf00a100a3008700c6009700a30094009e009e00a3008f008c,
    0xab00860090009500b00090008400a900aa0099008a00a200940087007e009c009400870086009c00a8008e009200a7009f00870084009f00a30087008000a200960083009300a900950081008900a400a4008d007d00a8009e0083008a00aa00a4009a00a400bd00b400a6009900bd00aa00a400a300c100a400a9009e00b1,
    0x4b004d005200860037003c0042008a0035003a003f0078002b0034003d00720036004000470075003e004000490075002f0042004f006e00350048004f006d00360045005c00690040004e0067006b004900520069006c0052005e0069006e00550058006c0071005100580069006400880090008900a400ab00a00097009e,
    0x4e003d005e003b00ad009f00db00cb0094009500bf00a3008b008300a900bc0084007800b000b0006f006c009700ab005f005d0079009d005f005e00780097006d005400670090005c003b00540081004a0037004b007b001b001400330079002c001e004400740030001f00310073002700170046006f00690067007b008d,
    0x78008f009d005e007d008e009a005b009c008a00a50098008d007c009f0081007a0072008d006b00870059008a0060007a005b0087005e00700054007d0059006e0052007e0057007400410071004f007700460074004f006d00400068004c006d003d0066003e005f004000640040004d0039005a00440050003a005e003c,
    0x7f007e00860073009b00b100b400a0009600a5009b0085009300940093007800d900a40097007b00ac009000880069009a0085007b006a00920088007e0063009a00800086006900880076007600630087007a0075005d007b0072007e0061007c00730075005b006e00740072004f00750074007600570076008b009f007c,
    0x920099009f0090009900a000a000a2009300a000a4009600a1009b009c00a400a600a100a100a200a900a500a400ae00a400b100a300af009d00a800a700a500a500a700a200b700a900ae00a000ba00a600af00a400b300a600ab00a300d000a800af00a500ce00ac00b300ad00d6009b0094009900900090008f0091007d,
    0x9900970096009500960092008e0094008f0088008b0089008a008200880080008300760081007500a500a500a000a9009e0097009900b000840079007900940075006800670080006a0061006100640065005e005c0061005d005900570050005a00550055004f0054005100550051005c0054005c005100a20099009d00a8,
    0x93009b00a000a000a10097009b00a300a6009c00a100a400a900a000a500a700a400aa00b100b4009d00a400a800ad00a500a200a700a700a900a600ae00b600a600ac00af00b800a600a600ab00b800a800aa00af00bf00ac00af00b300c800ad00b000aa00ba00a200a100a000a200a1009f009c009e009d009d009a009b,
    0xac00ba00ca00d100b200bc00be00d800aa00b700b700d100ae00ae00ba00d9009e0097009c00a1008400790080008200750068006f0072006a0061006400670065005e00600061005d0059005c005d005a0055005700560054005100500053005c00540051005400a200980099009900920094009900980099009a00a0009e,
    0xdd00dd00bb00c600b100b2009700b2009b009f009f00a200950085008c009d00ac00ba00ca00d100b200bc00be00d800aa00b700b700d100ae00ae00ba00d900dd00dd00dc00dd00b900b900b500b800c600c600ba00bb00ad00a700a800a400dd00dd00bb00c600b100b2009700b2009b009f009f00a200950085008c009d,
    0xa500dd00a400a0009700c1009d009600a000ce00af009b009900ac0088009f00a300c70090009c00b700cc00a200b200a600b5009000a200a100aa0094009d00a600ba00ab00a500b000b700a900ab00b600b900ac00b500b400c500b300bb00dd00dd00dc00dd00b900b900b500b800c600c600ba00bb00ad00a700a800a4,
    0xa10074008f007f00920072008c007100b100a900a7009000ac00d500a7009100aa00b700bb006f009300a90082008a008700a4007b008c008800950076008b008d009900770084009100a60081008a009c00a5009b008100a300ac009e0092008a00a00081009000a800dd00aa00ac009800dd0097009b00a500dd00a1009e,
    0xb9009500a20099007900a4009100a8008100a3008500a600a8009b009700a4009d009700a300bc00a90092009700b500bc009f009c00b1009e00a8009a00b4007d00b2009d00b2009e00a1009600b600b1009b009600bc00ae009a009b00b900a90098009300c300a6009b009300c200a10094009300ca00b800dd00c2009c,
    0x8a00a00081009000a800dd00aa00ac009800dd0097009b00a500dd00a1009e00a500dd00a400a0009700c1009d009600a000ce00af009b009900ac0088009f00a300c70090009c00b700cc00a200b200a600b5009000a200a100aa0094009d00a600ba00ab00a500b000b700a900ab00b600b900ac00b500b400c500b300bb,
    0xa90098009300c300a6009b009300c200a10094009300ca00b800dd00c2009c00a10074008f007f00920072008c007100b100a900a7009000ac00d500a7009100aa00b700bb006f009300a90082008a008700a4007b008c008800950076008b008d009900770084009100a60081008a009c00a5009b008100a300ac009e0092,
    0x7b0053008f00700080007d008a00770088007a008600670085008b007a005e00b9009500a20099007900a4009100a8008100a3008500a600a8009b009700a4009d009700a300bc00a90092009700b500bc009f009c00b1009e00a8009a00b4007d00b2009d00b2009e00a1009600b600b1009b009600bc00ae009a009b00b9,
    0x9600550095008a008e0041009200880088005900930085008a00680097008b008a005a00910084009a004f009d009b0098005e0098009c0095000000940098008d00520094008b0082004c008c007c0089005e009c007f007f00450085007b00860048008d00700088005e009100830083006d008a0071007d0033008c0067,
    0x32004e006400430050004c005d0047005e0043005e004a0068004200620045005b00420061004d004500400057004d004c00450065004b009d008200b200b7007f005e007d008c00a3005f008c0091008b004100ac0095008e0065009500880098005900b00080008f001f0093008f00830024008200870092003c008b008b,
    0x860048008d00700088005e009100830083006d008a0071007d0033008c0067007b0053008f00700080007d008a00770088007a008600670085008b007a005e00a7008700a4006f007200770080005f006d007000720058007f0068007c004f007b005e00790053007700580071004d006f0056006700420046005000640047,
    0x98005900b00080008f001f0093008f00830024008200870092003c008b008b009600550095008a008e0041009200880088005900930085008a00680097008b008a005a00910084009a004f009d009b0098005e0098009c0095000000940098008d00520094008b0082004c008c007c0089005e009c007f007f00450085007b,
    0x7b005e00790053007700580071004d006f00560067004200460050006400470032004e006400430050004c005d0047005e0043005e004a0068004200620045005b00420061004d004500400057004d004c00450065004b009d008200b200b7007f005e007d008c00a3005f008c0091008b004100ac0095008e006500950088,
    0x9300a000a4009600a1009b009c00a400a600a100a100a200a900a500a400ae00a400b100a300af009d00a800a700a500a500a700a200b700a900ae00a000ba00a600af00a400b300a600ab00a300d000a800af00a500ce00ac00b300ad00d600a7008700a4006f007200770080005f006d007000720058007f0068007c004f,
    0x99009a00a0009e0093009b00a000a000a10097009b00a300a6009c00a100a400a900a000a500a700a400aa00b100b4009d00a400a800ad00a500a200a700a700a900a600ae00b600a600ac00af00b800a600a600ab00b800a800aa00af00bf00ac00af00b300c800a20099009d00a800920099009f0090009900a000a000a2,
    0x65005e00600061005d0059005c005d005a0055005700560054005100500053005c005400510054009e0097009900b000840079007900940075006800670080006a0061006100640065005e005c0061005d005900570050005a00550055004f0054005100550051005c0054005c005100a20098009900990092009400990098,
    0xa800af00a500ce00ac00b300ad00d600ad00b000aa00ba00a200a100a000a200a1009f009c009e009d009d009a009b009900970096009500960092008e0094008f0088008b0089008a008200880080008300760081007500a500a500a000a9009e0097009c00a1008400790080008200750068006f0072006a006100640067,
    0xa600a600ab00b800a800aa00af00bf00ac00af00b300c800a20099009d00a800920099009f0090009900a000a000a2009300a000a4009600a1009b009c00a400a600a100a100a200a900a500a400ae00a400b100a300af009d00a800a700a500a500a700a200b700a900ae00a000ba00a600af00a400b300a600ab00a300d0,
    0x5d005900570050005a00550055004f0054005100550051005c0054005c005100a200980099009900920094009900980099009a00a0009e0093009b00a000a000a10097009b00a300a6009c00a100a400a900a000a500a700a400aa00b100b4009d00a400a800ad00a500a200a700a700a900a600ae00b600a600ac00af00b8,
    0x8300760081007500a500a500a000a9009e0097009c00a1008400790080008200750068006f0072006a0061006400670065005e00600061005d0059005c005d005a0055005700560054005100500053005c005400510054009e0097009900b000840079007900940075006800670080006a0061006100640065005e005c0061,
    0xd300d300c8009900d400d700cc009a00d300c700c0009c00d000da00cc00a500dd00dc00d000a000d600cc00b500ad00dd00da00c800b200dd00dc00c800bb00ad00b000aa00ba00a200a100a000a200a1009f009c009e009d009d009a009b009900970096009500960092008e0094008f0088008b0089008a008200880080,
    0xa5009e0098007e00ab00a6009a008200b900af00a4008a00bc00b300b3007b00b400b000ae0079009700ae00a1008600ba00b700b4008200dd00d000bc009c00c800cd00bb008a00c100bd00b900a200c400c200bd00a500bc00bd00be00ad00da00d800ce00a000d600d200ca009800d400d300c9009c00cf00c400c500a9,
    0x9f009c009000aa009900a0008a00ab0095009f008700a000ac0097009500b600a2009e008d00b3009e00a1008700b300ab009b009200b300a2009e008f00b600a100ab009100be00a200a1008c00bf00a100a3008700c6009700a30094009e009e00a3008f008c00af00a30090009c009e00960090008e00a700a1009b0088,
    0xda00d800ce00a000d600d200ca009800d400d300c9009c00cf00c400c500a900d300d300c8009900d400d700cc009a00d300c700c0009c00d000da00cc00a500dd00dc00d000a000d600cc00b500ad00dd00da00c800b200dd00dc00c800bb00a400a9009e00b1009a00a5009d00aa008a00a0008f009800940091009300aa,
    0x9e00a3008f008c00af00a30090009c009e00960090008e00a700a1009b008800a5009e0098007e00ab00a6009a008200b900af00a4008a00bc00b300b3007b00b400b000ae0079009700ae00a1008600ba00b700b4008200dd00d000bc009c00c800cd00bb008a00c100bd00b900a200c400c200bd00a500bc00bd00be00ad,
    0xa400a9009e00b1009a00a5009d00aa008a00a0008f009800940091009300aa009f009c009000aa009900a0008a00ab0095009f008700a000ac0097009500b600a2009e008d00b3009e00a1008700b300ab009b009200b300a2009e008f00b600a100ab009100be00a200a1008c00bf00a100a3008700c6009700a30094009e,
    0x2700170046006f00690067007b008d004b004d005200860037003c0042008a0035003a003f0078002b0034003d00720036004000470075003e004000490075002f0042004f006e00350048004f006d00360045005c00690040004e0067006b004900520069006c0052005e0069006e00550058006c00710051005800690064,
    0x4d0039005a00440050003a005e003c004e003d005e003b00ad009f00db00cb0094009500bf00a3008b008300a900bc0084007800b000b0006f006c009700ab005f005d0079009d005f005e00780097006d005400670090005c003b00540081004a0037004b007b001b001400330079002c001e004400740030001f00310073,
    0x4900520069006c0052005e0069006e00550058006c00710051005800690064009c008a00a50098008d007c009f0081007a0072008d006b00870059008a0060007a005b0087005e00700054007d0059006e0052007e0057007400410071004f007700460074004f006d00400068004c006d003d0066003e005f004000640040,
    0x4a0037004b007b001b001400330079002c001e004400740030001f00310073002700170046006f00690067007b008d004b004d005200860037003c0042008a0035003a003f0078002b0034003d00720036004000470075003e004000490075002f0042004f006e00350048004f006d00360045005c00690040004e0067006b,
    0x7700460074004f006d00400068004c006d003d0066003e005f004000640040004d0039005a00440050003a005e003c004e003d005e003b00ad009f00db00cb0094009500bf00a3008b008300a900bc0084007800b000b0006f006c009700ab005f005d0079009d005f005e00780097006d005400670090005c003b00540081,
    0xbc00b200a900a600b700ae00a4009d00b300ab00990098009900a0009e009c0093009300920094009c009b008b009000b000a5008a008800d100ce00aa00a5009c008a00a50098008d007c009f0081007a0072008d006b00870059008a0060007a005b0087005e00700054007d0059006e0052007e0057007400410071004f,
    0xa000970084009c009b00920082009a008e008a007b009500b000aa009800ba00dd00d800d500b400c000cd00b500ab00c600c900b100ac00b600b900a500a200b300ab0099009e00ab00a90095008c00a5009b008e008a00a1009300880085009700850076007900c200c300ab00a100dd00dd00c400b900ba00b500b000a8,
    0xdd00dd00c400b900ba00b500b000a800bc00b200a900a600b700ae00a4009d00b300ab00990098009900a0009e009c0093009300920094009c009b008b009000b000a5008a008800d100ce00aa00a500ca00b400b800cc00ba00a800a800b600b100a3009e00ae00ad00a3009800aa00a900a6009500a700a400980089009f,
    0xa900a6009500a700a400980089009f00a000970084009c009b00920082009a008e008a007b009500b000aa009800ba00dd00d800d500b400c000cd00b500ab00c600c900b100ac00b600b900a500a200b300ab0099009e00ab00a90095008c00a5009b008e008a00a1009300880085009700850076007900c200c300ab00a1,
    0xdd00dd00dc00dd00b900b900b500b800c600c600ba00bb00ad00a700a800a400dd00dd00dc00dd00b900b900b500b800c600c600ba00bb00ad00a700a800a400dd00dd00dc00dd00b900b900b500b800c600c600ba00bb00ad00a700a800a400ca00b400b800cc00ba00a800a800b600b100a3009e00ae00ad00a3009800aa]

/-- H264 9.3.3.1, from the rows of its tables. -/
def Increments : Table where
  name := "Increments"
  «section» := "9.3.3.1"
  sizes := [.num 2800]
  values := .numbers [2800] 9 (-110) [
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d3a9b0d87238dfcc26d369b4da6d369b4da6d369b4da6d369b4da6d369b4da61,
    0x369b4e271361c0df71371b4da6d369b4da6d369b4da6d369b4da6d369b4da6c379b8da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4c66d369b4da6d369b4da6d369b4da6d,
    0x361c4c26d369b4da6d369b4da6d369b4da6d369b4da6d369b4da63369b4da6d369b4da6d369b4da6d369b4da6d369b4e06f371b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x389b0de6e369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369c4e26c381bec46e369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d399cce673,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369d0e874399c8e25d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4e271,
    0x399cce67339178da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d3a1d0e873391c4ba6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369c4e271389c4e05f369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da73,
    0x301b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36988da6d369b4dc6e371b4da6d369b4da6e369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369c4e25c,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da60301b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d36980c060,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6e369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d,
    0x369b4da6d369b4006d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d]

/-- H264 9.3.3.1.2, from the rows of its tables. -/
def ByPrior : Table where
  name := "ByPrior"
  «section» := "9.3.3.1.2"
  sizes := [.num 42]
  values := .numbers [42] 6 (0) [
    0xc20010a40c200312014400109b0c20031110c204108e1c6003143185003103]

/-- H264 9.3.3.2.1.1, from the rows of its tables. -/
def rangeTabLPS : Table where
  name := "rangeTabLPS"
  «section» := "9.3.3.2.1.1"
  sizes := [.num 64, .num 4]
  values := .numbers [64, 4] 8 (2) [
    0x6c5d4e4072625343786757477e6d5c4b8573614f8c79665394806c589c87725da48e7862ad967e67b79e856dc1a78c72cbb09479d6b99c7ee1c3a57eeeceae7e,
    0x2e27211b3029231c332c251e362e271f393129213c342b233f362e2543393027463d33294a40362c4e43392e53473c31574b3f335c4f43366154463966584a3c,
    0x13100d0a14110e0b15120f0c1613100c1714110d1915120e1a17130f1c1814101d1915111f1b1612211c1813231e1914251f1a1527211c1629231d182b251f19,
    0x70605040807050409070604090806050a0807050a0907050b0907060c0a08060c0a09070d0b09070e0c0a080f0d0a08100d0b09110e0c09120f0c0a]

/-- H264 9.3.3.2.1.1, from the rows of its tables. -/
def NextOfLps : Table where
  name := "NextOfLps"
  «section» := "9.3.3.2.1.1"
  sizes := [.num 64]
  values := .numbers [64] 6 (0) [
    0xfe69a59659249238e38a286186081f79e79d75c6db69a6586175965554d34924103cf34d30b2c92481c6144102081000]

/-- H264 9.3.3.2.1.1, from the rows of its tables. -/
def NextOfMps : Table where
  name := "NextOfMps"
  «section» := "9.3.3.2.1.1"
  sizes := [.num 64]
  values := .numbers [64] 6 (1) [
    0xfbdf7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040]

/-- H264 9.3.3.1.3, from the rows of its tables. -/
def AddedInFrames : Table where
  name := "AddedInFrames"
  «section» := "9.3.3.1.3"
  sizes := [.num 63]
  values := .numbers [63] 4 (0) [
    0xcaebdcb9ae96bdcb689ae9876bdcb67789a9877763344445544433445543210]

/-- H264 9.3.3.1.3, from the rows of its tables. -/
def AddedInFields : Table where
  name := "AddedInFields"
  «section» := "9.3.3.1.3"
  sizes := [.num 63]
  values := .numbers [63] 4 (0) [
    0xeeeeeaa99dd8aa99dd8aa99bcb8aa99bcb8aa99bcb8aa965487776543322110]

/-- H264 9.3.3.1.3, from the rows of its tables. -/
def AddedForLast : Table where
  name := "AddedForLast"
  «section» := "9.3.3.1.3"
  sizes := [.num 63]
  values := .numbers [63] 4 (0) [
    0x888777766665555444444443333333322222222222222221111111111111110]

/-- H264 9.3.2.5, from the rows of its tables. -/
def BinsOfI : Table where
  name := "BinsOfI"
  «section» := "9.3.2.5"
  sizes := [.num 50]
  values := .numbers [50] 6 (-26) [
    0x420c4cb11461c8beec2d24a2ccaeab2934e3d09e64524d49239625565d881f85ea1d01c6d9]

/-- H264 9.3.2.5, from the rows of its tables. -/
def BinsOfP : Table where
  name := "BinsOfP"
  «section» := "9.3.2.5"
  sizes := [.num 8]
  values := .numbers [8] 4 (-6) [
    0x43259807]

/-- H264 9.3.2.5, from the rows of its tables. -/
def BinsOfB : Table where
  name := "BinsOfB"
  «section» := "9.3.2.5"
  sizes := [.num 46]
  values := .numbers [46] 6 (-24) [
    0x8302e105187b2b20928ba68aa704c96d92634e3d08a14524d47de81d8dc5566da657]

/-- H264 9.3.2.5, from the rows of its tables. -/
def BinsOfSubP : Table where
  name := "BinsOfSubP"
  «section» := "9.3.2.5"
  sizes := [.num 6]
  values := .numbers [6] 3 (-4) [
    0x8c9d]

/-- H264 9.3.2.5, from the rows of its tables. -/
def BinsOfSubB : Table where
  name := "BinsOfSubB"
  «section» := "9.3.2.5"
  sizes := [.num 24]
  values := .numbers [24] 5 (-13) [
    0x443216f6c54c742672a454b83dcc]

/-- H264 9.3.2, from the rows of its tables. -/
def OffsetsOf : Table where
  name := "OffsetsOf"
  «section» := "9.3.2"
  sizes := [.num 38]
  values := .numbers [38] 9 (-1) [
    0x190004549c4a0011c0046001140041000f40037000c0002900094421c0006400160903c000c000100801]

/-- H264 9.3.2, from the rows of its tables. -/
def LastBinsOf : Table where
  name := "LastBinsOf"
  «section» := "9.3.2"
  sizes := [.num 38]
  values := .numbers [38] 3 (-1) [
    0x10540410420c3145134043cc11f9]

/-- H264 9.3.2, from the rows of its tables. -/
def OffsetsOfCoded : Table where
  name := "OffsetsOfCoded"
  «section» := "9.3.2"
  sizes := [.num 12]
  values := .numbers [12] 10 (-1) [
    0x3f5001d9003f5001cd003f500056]

/-- H264 9.3.2, from the rows of its tables. -/
def OffsetsOfMap : Table where
  name := "OffsetsOfMap"
  «section» := "9.3.2"
  sizes := [.num 12]
  values := .numbers [12] 10 (-1) [
    0x2cf0021100295001e5001930006a]

/-- H264 9.3.2, from the rows of its tables. -/
def OffsetsOfMapInFields : Table where
  name := "OffsetsOfMapInFields"
  «section» := "9.3.2"
  sizes := [.num 12]
  values := .numbers [12] 10 (-1) [
    0x2de00335002a400309001b500116]

/-- H264 9.3.2, from the rows of its tables. -/
def OffsetsOfLast : Table where
  name := "OffsetsOfLast"
  «section» := "9.3.2"
  sizes := [.num 12]
  values := .numbers [12] 10 (-1) [
    0x2ed00269002b30023d001a2000a7]

/-- H264 9.3.2, from the rows of its tables. -/
def OffsetsOfLastInFields : Table where
  name := "OffsetsOfLastInFields"
  «section» := "9.3.2"
  sizes := [.num 12]
  values := .numbers [12] 10 (-1) [
    0x2f60038d002bc00361001c400153]

/-- H264 9.3.2, from the rows of its tables. -/
def OffsetsOfLevels : Table where
  name := "OffsetsOfLevels"
  «section» := "9.3.2"
  sizes := [.num 12]
  values := .numbers [12] 10 (-1) [
    0x2ff003d7002c5003b9001ab000e4]

/-- H264 9.3.3.1, from the rows of its tables. -/
def AddedToCoded : Table where
  name := "AddedToCoded"
  «section» := "9.3.3.1"
  sizes := [.num 14]
  values := .numbers [14] 5 (0) [
    0x108200882001062080]

/-- H264 9.3.3.1, from the rows of its tables. -/
def AddedToMap : Table where
  name := "AddedToMap"
  «section» := "9.3.3.1"
  sizes := [.num 14]
  values := .numbers [14] 6 (0) [
    0x1d3c001d3c002fb1d3c0]

/-- H264 9.3.3.1, from the rows of its tables. -/
def AddedToLast : Table where
  name := "AddedToLast"
  «section» := "9.3.3.1"
  sizes := [.num 14]
  values := .numbers [14] 6 (0) [
    0x1d3c001d3c002fb1d3c0]

/-- H264 9.3.3.1, from the rows of its tables. -/
def AddedToLevels : Table where
  name := "AddedToLevels"
  «section» := "9.3.3.1"
  sizes := [.num 14]
  values := .numbers [14] 6 (0) [
    0x14280014280027794280]

end Codecs.H264
