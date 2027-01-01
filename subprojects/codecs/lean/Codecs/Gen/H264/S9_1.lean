-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 9.1 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 9.1, from its words. -/
def code_num : Function where
  name := "code_num"
  «section» := "9.1"
  parameters := []
  body := [
    .assign (.name "leadingZeroBits") .is (.before .minus (.num 1)),
    .forLoop (.assign (.name "b") .is (.num 0)) (.before .not (.name "b")) (.step (.after (.name "leadingZeroBits") true))
      (.assign (.name "b") .is (.call "read_bits" [.num 1])),
    .give (some (.between .plus (.between .minus (.paren (.between .left (.num 1) (.name "leadingZeroBits"))) (.num 1)) (.call "read_bits" [.name "leadingZeroBits"])))]

/-- H264 9.1, from its words. -/
def ue : Function where
  name := "ue"
  «section» := "9.1"
  parameters := []
  body := [
    .give (some (.call "code_num" []))]

/-- H264 9.1, from its words. -/
def se : Function where
  name := "se"
  «section» := "9.1"
  parameters := []
  body := [
    .give (some (.call "signed_code" [.call "code_num" []]))]

/-- H264 9.1, from its words. -/
def te : Function where
  name := "te"
  «section» := "9.1"
  parameters := ["range"]
  body := [
    .give (some (.choice (.between .gt (.name "range") (.num 1)) (.call "code_num" []) (.before .not (.call "read_bits" [.num 1]))))]

/-- H264 9.1.1, from its words. -/
def signed_code : Function where
  name := "signed_code"
  «section» := "9.1.1"
  parameters := ["k"]
  body := [
    .give (some (.choice (.between .eq (.between .mod (.name "k") (.num 2)) (.num 1)) (.between .over (.paren (.between .plus (.name "k") (.num 1))) (.num 2)) (.before .minus (.paren (.between .over (.name "k") (.num 2))))))]

/-- H264 9.1.2, from its words. -/
def me : Function where
  name := "me"
  «section» := "9.1.2"
  parameters := []
  body := [
    .assign (.name "k") .is (.call "code_num" []),
    .branch (.between .or (.between .eq (.name "ChromaArrayType") (.num 1)) (.between .eq (.name "ChromaArrayType") (.num 2)))
      (.give (some (.choice (.call "MbIsInter" [.name "CurrMbAddr"]) (.at (.name "PatternsOfInter") (.name "k")) (.at (.name "PatternsOfIntra") (.name "k"))))) .skip,
    .give (some (.choice (.call "MbIsInter" [.name "CurrMbAddr"]) (.at (.name "PatternsOfInterAlone") (.name "k")) (.at (.name "PatternsOfIntraAlone") (.name "k"))))]

/-- H264 9.1.2, from the rows of its tables. -/
def PatternsOfIntra : Table where
  name := "PatternsOfIntra"
  «section» := "9.1.2"
  sizes := [.num 48]
  values := .numbers [48] 6 (0) [
    0xa66a248a181958919851244810206caa58dc6954cc2850d0badae738d2c779d6d700f7ef]

/-- H264 9.1.2, from the rows of its tables. -/
def PatternsOfInter : Table where
  name := "PatternsOfInter"
  «section» := "9.1.2"
  sizes := [.num 48]
  values := .numbers [48] 6 (0) [
    0xa6665679d6d771a553614491badae7a248a1b2a9637c918e34b1ef3cc2850e0204081400]

/-- H264 9.1.2, from the rows of its tables. -/
def PatternsOfIntraAlone : Table where
  name := "PatternsOfIntraAlone"
  «section» := "9.1.2"
  sizes := [.num 16]
  values := .numbers [16] 4 (0) [
    0x968421ca53edb70f]

/-- H264 9.1.2, from the rows of its tables. -/
def PatternsOfInterAlone : Table where
  name := "PatternsOfInterAlone"
  «section» := "9.1.2"
  sizes := [.num 16]
  values := .numbers [16] 4 (0) [
    0x96edb7fca5384210]

end Codecs.H264
