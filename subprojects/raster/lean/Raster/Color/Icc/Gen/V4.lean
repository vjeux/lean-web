/-!
# What ICC.1:2022 gives names to

Written by `cargo xtask gen` from the text. Do not edit.
-/

namespace Raster.Icc.Gen.V4

/-- The types of tags (10). -/
def types : List String := [
  "XYZ ", "chrm", "cicp", "clro", "clrt", "curv", "data", "dtim", "dict", "mft2", "mft1", "mAB ", "mBA ", "meas", "mluc", "mpet", "ncl2", "para",
  "pseq", "psid", "rcs2", "sf32", "sig ", "text", "uf32", "ui16", "ui32", "ui64", "ui08", "view"]

/-- The tags, each with the types that it can have (9.2). -/
def tags : List (String × List String) := [
  ("A2B0", ["mft1", "mft2", "mAB "]), ("A2B1", ["mft1", "mft2", "mAB "]), ("A2B2", ["mft1", "mft2", "mAB "]), ("bXYZ", ["XYZ "]),
  ("bTRC", ["curv", "para"]), ("B2A0", ["mft1", "mft2", "mBA "]), ("B2A1", ["mft1", "mft2", "mBA "]), ("B2A2", ["mft1", "mft2", "mBA "]),
  ("B2D0", ["mpet"]), ("B2D1", ["mpet"]), ("B2D2", ["mpet"]), ("B2D3", ["mpet"]), ("calt", ["dtim"]), ("targ", ["text"]), ("chad", ["sf32"]),
  ("chrm", ["chrm"]), ("cicp", ["cicp"]), ("clro", ["clro"]), ("clrt", ["clrt"]), ("clot", ["clrt"]), ("ciis", ["sig "]), ("cprt", ["mluc"]),
  ("dmnd", ["mluc"]), ("dmdd", ["mluc"]), ("D2B0", ["mpet"]), ("D2B1", ["mpet"]), ("D2B2", ["mpet"]), ("D2B3", ["mpet"]),
  ("gamt", ["mft1", "mft2", "mBA "]), ("kTRC", ["curv", "para"]), ("gXYZ", ["XYZ "]), ("gTRC", ["curv", "para"]), ("lumi", ["XYZ "]),
  ("meas", ["meas"]), ("meta", ["dict"]), ("wtpt", ["XYZ "]), ("ncl2", ["ncl2"]), ("resp", ["rcs2"]), ("rig0", ["sig "]),
  ("pre0", ["mft1", "mft2", "mAB ", "mBA "]), ("pre1", ["mft1", "mft2", "mBA "]), ("pre2", ["mft1", "mft2", "mBA "]), ("desc", ["mluc"]),
  ("pseq", ["pseq"]), ("psid", ["psid"]), ("rXYZ", ["XYZ "]), ("rTRC", ["curv", "para"]), ("rig2", ["sig "]), ("tech", ["sig "]), ("vued", ["mluc"]),
  ("view", ["view"])]

/-- Classes of profiles (7.2.5). -/
def classes : List String := [
  "scnr", "mntr", "prtr", "link", "spac", "abst", "nmcl"]

/-- Color spaces of data (7.2.6). -/
def spaces : List String := [
  "XYZ ", "Lab ", "Luv ", "YCbr", "Yxy ", "RGB ", "GRAY", "HSV ", "HLS ", "CMYK", "CMY ", "2CLR", "3CLR", "4CLR", "5CLR", "6CLR", "7CLR", "8CLR",
  "9CLR", "ACLR", "BCLR", "CCLR", "DCLR", "ECLR", "FCLR"]

/-- Platforms (7.2.10). -/
def platforms : List String := [
  "APPL", "MSFT", "SGI ", "SUNW"]

/-- What the colorimetry of a profile is of (9.2.21). -/
def states : List String := [
  "scoe", "sape", "fpce", "rhoc", "rpoc"]

/-- Gamuts that a perceptual transform is made for (9.2.39). -/
def gamuts : List String := [
  "prmg"]

/-- Kinds of devices (9.2.49). -/
def technologies : List String := [
  "fscn", "dcam", "rscn", "ijet", "twax", "epho", "esta", "dsub", "rpho", "fprn", "vidm", "vidc", "pjtv", "CRT ", "PMD ", "AMD ", "LCD ", "OLED",
  "KPCD", "imgs", "grav", "offs", "silk", "flex", "mpfs", "mpfr", "dmpc", "dcpj"]

/-- Ways to measure a density (10.21). -/
def units : List String := [
  "StaA", "StaE", "StaI", "StaT", "StaM", "DN  ", "DN P", "DNN ", "DNNP"]

/-! Tags that a profile has to have, by the clauses that say so. -/

namespace Required

/-- 8.2 -/
def common : List String := [
  "desc", "cprt", "wtpt", "chad"]

/-- 8.3.2 -/
def inputTables : List String := [
  "A2B0"]

/-- 8.3.3 -/
def inputMatrix : List String := [
  "rXYZ", "gXYZ", "bXYZ", "rTRC", "gTRC", "bTRC"]

/-- 8.3.4 -/
def inputGray : List String := [
  "kTRC"]

/-- 8.4.2 -/
def displayTables : List String := [
  "A2B0", "B2A0"]

/-- 8.4.3 -/
def displayMatrix : List String := [
  "rXYZ", "gXYZ", "bXYZ", "rTRC", "gTRC", "bTRC"]

/-- 8.4.4 -/
def displayGray : List String := [
  "kTRC"]

/-- 8.5.2 -/
def outputTables : List String := [
  "A2B0", "A2B1", "A2B2", "B2A0", "B2A1", "B2A2", "gamt", "clrt"]

/-- 8.5.3 -/
def outputGray : List String := [
  "kTRC"]

/-- 8.6 -/
def link : List String := [
  "desc", "cprt", "pseq", "A2B0", "clrt", "clot"]

/-- 8.7 -/
def space : List String := [
  "B2A0", "A2B0"]

/-- 8.8 -/
def abstract_ : List String := [
  "A2B0"]

/-- 8.9 -/
def named : List String := [
  "ncl2"]

end Required

end Raster.Icc.Gen.V4
