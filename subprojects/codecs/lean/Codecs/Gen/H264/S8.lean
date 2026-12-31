-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 8 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 8, from its words. -/
def decode_macroblock : Function where
  name := "decode_macroblock"
  «section» := "8"
  parameters := []
  body := [
    .assign (.name "Component") .is (.num 0),
    .branch (.between .ne (.name "mb_type") (.name "I_PCM"))
      (.block [
        .branch (.between .and (.between .and (.between .eq (.name "CodedBlockPatternLuma") (.num 0)) (.between .eq (.name "CodedBlockPatternChroma") (.num 0))) (.between .ne (.call "MbModeOf" [.name "CurrMbAddr"]) (.name "Intra_16x16")))
          (.step (.call "no_levels" [])) .skip,
        .step (.call "process_8_5_9" [])]) .skip,
    .step (.call "process_8_3" []),
    .branch (.between .ne (.name "mb_type") (.name "I_PCM"))
      (.block [
        .branch (.between .eq (.name "ChromaArrayType") (.num 3))
          (.block [
            .assign (.name "Component") .is (.num 0),
            .step (.call "process_8_5_9" [])]) .skip,
        .branch (.between .eq (.call "MbModeOf" [.name "CurrMbAddr"]) (.name "Intra_16x16"))
          (.step (.call "process_8_5_2" [])) .skip,
        .branch (.between .ne (.name "ChromaArrayType") (.num 0))
          (.step (.call "process_8_5_4" [])) .skip]) .skip]

/-- H264 8, from its words. -/
def process_8 : Function where
  name := "process_8"
  «section» := "8"
  parameters := []
  body := [
    .step (.call "section 8, 3" []),
    .step (.call "section 8, 4" []),
    .step (.call "section 8, 12" []),
    .step (.call "section 8, 13" []),
    .step (.call "section 8, 29" []),
    .step (.call "section 8, 31" []),
    .step (.call "section 8, 44" [])]

end Codecs.H264
