-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 7.2 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 7.2, from its words. -/
def byte_aligned : Function where
  name := "byte_aligned"
  «section» := "7.2"
  parameters := []
  body := [
    .give (some (.between .eq (.between .mod (.call "get_position" []) (.num 8)) (.num 0)))]

/-- H264 7.2, from its words. -/
def more_rbsp_data : Function where
  name := "more_rbsp_data"
  «section» := "7.2"
  parameters := []
  body := [
    .assign (.name "last") .is (.between .minus (.between .times (.num 8) (.name "Input_Size")) (.num 1)),
    .whileLoop (.between .and (.between .gt (.name "last") (.call "get_position" [])) (.before .not (.call "bit_at" [.name "last"])))
      (.step (.after (.name "last") false)),
    .give (some (.between .gt (.name "last") (.call "get_position" [])))]

/-- H264 7.2, from its words. -/
def more_rbsp_trailing_data : Function where
  name := "more_rbsp_trailing_data"
  «section» := "7.2"
  parameters := []
  body := [
    .give (some (.between .lt (.call "get_position" []) (.between .times (.num 8) (.name "Input_Size"))))]

/-- H264 7.2, from its words. -/
def next_bits : Function where
  name := "next_bits"
  «section» := "7.2"
  parameters := ["n"]
  body := [
    .assign (.name "value") .is (.num 0),
    .branch (.between .le (.between .plus (.call "get_position" []) (.name "n")) (.between .times (.num 8) (.name "Input_Size")))
      (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "n")) (.step (.after (.name "i") true))
        (.assign (.name "value") .is (.between .plus (.between .times (.num 2) (.name "value")) (.call "bit_at" [.between .plus (.call "get_position" []) (.name "i")])))) .skip,
    .give (some (.name "value"))]

/-- H264 7.2, from its words. -/
def read_bits : Function where
  name := "read_bits"
  «section» := "7.2"
  parameters := ["n"]
  body := [
    .assign (.name "value") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "n")) (.step (.after (.name "i") true))
      (.assign (.name "value") .is (.between .plus (.between .times (.num 2) (.name "value")) (.call "read_bit" []))),
    .give (some (.name "value"))]

/-- H264 7.2, from its words. -/
def i : Function where
  name := "i"
  «section» := "7.2"
  parameters := ["n"]
  body := [
    .assign (.name "value") .is (.call "read_bits" [.name "n"]),
    .give (some (.choice (.between .and (.between .gt (.name "n") (.num 0)) (.between .ge (.name "value") (.paren (.between .left (.num 1) (.paren (.between .minus (.name "n") (.num 1))))))) (.between .minus (.name "value") (.paren (.between .left (.num 1) (.name "n")))) (.name "value")))]

end Codecs.H264
