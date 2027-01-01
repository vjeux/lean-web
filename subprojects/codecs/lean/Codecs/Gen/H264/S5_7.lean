-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 5.7 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 5.7. -/
def Clip1_Y : Function where
  name := "Clip1_Y"
  «section» := "5.7"
  parameters := ["x"]
  body := [
    .give (some (.call "Clip3" [.num 0, .between .minus (.paren (.between .left (.num 1) (.name "BitDepth_Y"))) (.num 1), .name "x"]))]

/-- H264 5.7. -/
def Clip1_C : Function where
  name := "Clip1_C"
  «section» := "5.7"
  parameters := ["x"]
  body := [
    .give (some (.call "Clip3" [.num 0, .between .minus (.paren (.between .left (.num 1) (.name "BitDepth_C"))) (.num 1), .name "x"]))]

/-- H264 5.7. -/
def Median : Function where
  name := "Median"
  «section» := "5.7"
  parameters := ["x", "y", "z"]
  body := [
    .give (some (.between .minus (.between .minus (.between .plus (.between .plus (.name "x") (.name "y")) (.name "z")) (.call "Min" [.name "x", .call "Min" [.name "y", .name "z"]])) (.call "Max" [.name "x", .call "Max" [.name "y", .name "z"]])))]

/-- H264 5.7. -/
def Round : Function where
  name := "Round"
  «section» := "5.7"
  parameters := ["x"]
  body := [
    .give (some (.between .times (.call "Sign" [.name "x"]) (.call "Floor" [.between .plus (.call "Abs" [.name "x"]) (.decimal 5 1)])))]

/-- H264 5.7, from its words. -/
def bits_for : Function where
  name := "bits_for"
  «section» := "5.7"
  parameters := ["n"]
  body := [
    .assign (.name "bits") .is (.num 0),
    .whileLoop (.between .lt (.paren (.between .left (.num 1) (.name "bits"))) (.name "n"))
      (.step (.after (.name "bits") true)),
    .give (some (.name "bits"))]

/-- H264 5.7, from its words. -/
def Clip3 : Function where
  name := "Clip3"
  «section» := "5.7"
  parameters := ["x", "y", "z"]
  body := [
    .give (some (.choice (.between .lt (.name "z") (.name "x")) (.name "x") (.choice (.between .gt (.name "z") (.name "y")) (.name "y") (.name "z"))))]

/-- H264 5.7, from its words. -/
def InverseRasterScan : Function where
  name := "InverseRasterScan"
  «section» := "5.7"
  parameters := ["a", "b", "c", "d", "e"]
  body := [
    .give (some (.choice (.between .eq (.name "e") (.num 0)) (.between .times (.paren (.between .mod (.name "a") (.paren (.between .over (.name "d") (.name "b"))))) (.name "b")) (.between .times (.paren (.between .over (.name "a") (.paren (.between .over (.name "d") (.name "b"))))) (.name "c"))))]

/-- H264 5.7, from its words. -/
def Sign : Function where
  name := "Sign"
  «section» := "5.7"
  parameters := ["x"]
  body := [
    .give (some (.choice (.between .ge (.name "x") (.num 0)) (.num 1) (.before .minus (.num 1))))]

end Codecs.H264
