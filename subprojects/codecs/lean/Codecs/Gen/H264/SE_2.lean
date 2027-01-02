-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section E.2 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 E.2.1, from its words. -/
def has_no_references : Function where
  name := "has_no_references"
  «section» := "E.2.1"
  parameters := []
  body := [
    .give (some (.between .and (.name "constraint_set3_flag") (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "profile_idc") (.num 44)) (.between .eq (.name "profile_idc") (.num 86))) (.between .eq (.name "profile_idc") (.num 100))) (.between .eq (.name "profile_idc") (.num 110))) (.between .eq (.name "profile_idc") (.num 122))) (.between .eq (.name "profile_idc") (.num 244))))))]

/-- H264 E.2.2, from its words. -/
def factor_of : Function where
  name := "factor_of"
  «section» := "E.2.2"
  parameters := ["kind"]
  body := [
    .branch (.call "is_of_first_profiles" [])
      (.give (some (.choice (.name "kind") (.num 1000) (.num 1200)))) .skip,
    .give (some (.choice (.name "kind") (.at (.name "cpbBrVclFactorOf") (.call "row_of_factors" [])) (.at (.name "cpbBrNalFactorOf") (.call "row_of_factors" []))))]

/-- H264 E.2.2, from its words. -/
def most_rate : Function where
  name := "most_rate"
  «section» := "E.2.2"
  parameters := ["kind"]
  body := [
    .give (some (.choice (.between .and (.between .le (.call "LevelOf" []) (.num 62)) (.between .gt (.at (.name "MaxBROf") (.call "LevelOf" [])) (.num 0))) (.between .times (.call "factor_of" [.name "kind"]) (.at (.name "MaxBROf") (.call "LevelOf" []))) (.num 0)))]

/-- H264 E.2.2, from its words. -/
def most_size : Function where
  name := "most_size"
  «section» := "E.2.2"
  parameters := ["kind"]
  body := [
    .give (some (.choice (.between .and (.between .le (.call "LevelOf" []) (.num 62)) (.between .gt (.at (.name "MaxCPBOf") (.call "LevelOf" [])) (.num 0))) (.between .times (.call "factor_of" [.name "kind"]) (.at (.name "MaxCPBOf") (.call "LevelOf" []))) (.num 0)))]

/-- H264 E.2.2, from its words. -/
def infer_buffers : Function where
  name := "infer_buffers"
  «section» := "E.2.2"
  parameters := []
  body := [
    .assign (.name "LastNalBuffer") .is (.num 0),
    .assign (.name "LastVclBuffer") .is (.num 0),
    .forLoop (.assign (.name "kind") .is (.num 0)) (.between .lt (.name "kind") (.num 2)) (.step (.after (.name "kind") true))
      (.block [
        .assign (.at (.at (.name "RatesOf") (.name "kind")) (.num 0)) .is (.call "most_rate" [.name "kind"]),
        .assign (.at (.at (.name "SizesOf") (.name "kind")) (.num 0)) .is (.call "most_size" [.name "kind"])])]

/-- H264 E.2.1, from the rows of its tables. -/
def SampleShapes_1 : Table where
  name := "SampleShapes_1"
  «section» := "E.2.1"
  sizes := [.num 17]
  values := .numbers [17] 8 (0) [
    0x20304a0400f125020141828100a0c0100]

/-- H264 E.2.1, from the rows of its tables. -/
def SampleShapes_2 : Table where
  name := "SampleShapes_2"
  «section» := "E.2.1"
  sizes := [.num 17]
  values := .numbers [17] 7 (0) [
    0x1040f1a1162d08b162d08b162c080]

end Codecs.H264
