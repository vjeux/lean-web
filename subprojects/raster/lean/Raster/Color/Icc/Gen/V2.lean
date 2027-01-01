/-!
# What ICC.1:2001-04 gives names to

Written by `cargo xtask gen` from the text. Do not edit.
-/

namespace Raster.Icc.Gen.V2

/-- The types of tags (6.5). -/
def types : List String := [
  "XYZ ", "chrm", "crdi", "curv", "data", "dtim", "devs", "mft2", "mft1", "meas", "ncl2", "ncol", "pseq", "rcs2", "sf32", "scrn", "sig ", "desc",
  "text", "uf32", "ui16", "ui32", "ui64", "ui08", "bfd ", "view"]

/-- The tags, each with the types that it can have (6.4). -/
def tags : List (String × List String) := [
  ("A2B0", ["mft1", "mft2"]), ("A2B1", ["mft1", "mft2"]), ("A2B2", ["mft1", "mft2"]), ("bXYZ", ["XYZ "]), ("bTRC", ["curv"]),
  ("B2A0", ["mft1", "mft2"]), ("B2A1", ["mft1", "mft2"]), ("B2A2", ["mft1", "mft2"]), ("calt", ["dtim"]), ("targ", ["text"]), ("chad", ["sf32"]),
  ("chrm", ["chrm"]), ("cprt", ["text"]), ("crdi", ["crdi"]), ("dmnd", ["desc"]), ("dmdd", ["desc"]), ("devs", ["devs"]), ("gamt", ["mft1", "mft2"]),
  ("kTRC", ["curv"]), ("gXYZ", ["XYZ "]), ("gTRC", ["curv"]), ("lumi", ["XYZ "]), ("meas", ["meas"]), ("bkpt", ["XYZ "]), ("wtpt", ["XYZ "]),
  ("ncol", ["ncol"]), ("ncl2", ["ncl2"]), ("resp", ["rcs2"]), ("pre0", ["mft1", "mft2"]), ("pre1", ["mft1", "mft2"]), ("pre2", ["mft1", "mft2"]),
  ("desc", ["desc"]), ("pseq", ["pseq"]), ("psd0", ["data"]), ("psd1", ["data"]), ("psd2", ["data"]), ("psd3", ["data"]), ("ps2s", ["data"]),
  ("ps2i", ["data"]), ("rXYZ", ["XYZ "]), ("rTRC", ["curv"]), ("scrd", ["desc"]), ("scrn", ["scrn"]), ("tech", ["sig "]), ("bfd ", ["bfd "]),
  ("vued", ["desc"]), ("view", ["view"])]

/-- Classes of profiles (6.1.4). -/
def classes : List String := [
  "scnr", "mntr", "prtr", "link", "spac", "abst", "nmcl"]

/-- Color spaces of data (6.1.5). -/
def spaces : List String := [
  "XYZ ", "Lab ", "Luv ", "YCbr", "Yxy ", "RGB ", "GRAY", "HSV ", "HLS ", "CMYK", "CMY ", "2CLR", "3CLR", "4CLR", "5CLR", "6CLR", "7CLR", "8CLR",
  "9CLR", "ACLR", "BCLR", "CCLR", "DCLR", "ECLR", "FCLR"]

/-- Platforms (6.1.7). -/
def platforms : List String := [
  "APPL", "MSFT", "SGI ", "SUNW", "TGNT"]

/-- Kinds of devices (6.4.44). -/
def technologies : List String := [
  "fscn", "dcam", "rscn", "ijet", "twax", "epho", "esta", "dsub", "rpho", "fprn", "vidm", "vidc", "pjtv", "CRT ", "PMD ", "AMD ", "KPCD", "imgs",
  "grav", "offs", "silk", "flex"]

/-- Settings of a device (6.5.6). -/
def settings : List String := [
  "rsln", "mtyp", "hftn"]

/-- Ways to measure a density (6.5.13). -/
def units : List String := [
  "StaA", "StaE", "StaI", "StaT", "StaM", "DN  ", "DN P", "DNN ", "DNNP"]

/-! Tags that a profile has to have, by the clauses that say so. -/

namespace Required

/-- 6.3.1.1 -/
def inputGray : List String := [
  "desc", "kTRC", "wtpt", "cprt"]

/-- 6.3.1.2 -/
def inputMatrix : List String := [
  "desc", "rXYZ", "gXYZ", "bXYZ", "rTRC", "gTRC", "bTRC", "wtpt", "cprt"]

/-- 6.3.1.3 -/
def inputTables : List String := [
  "desc", "A2B0", "wtpt", "cprt"]

/-- 6.3.2.1 -/
def displayGray : List String := [
  "desc", "kTRC", "wtpt", "cprt"]

/-- 6.3.2.2 -/
def displayMatrix : List String := [
  "desc", "rXYZ", "gXYZ", "bXYZ", "rTRC", "gTRC", "bTRC", "wtpt", "cprt"]

/-- 6.3.3.1 -/
def outputGray : List String := [
  "desc", "kTRC", "wtpt", "cprt"]

/-- 6.3.3.2 -/
def outputTables : List String := [
  "desc", "A2B0", "B2A0", "gamt", "A2B1", "B2A1", "A2B2", "B2A2", "wtpt", "cprt"]

/-- 6.3.4.1 -/
def link : List String := [
  "desc", "A2B0", "pseq", "cprt"]

/-- 6.3.4.2 -/
def space : List String := [
  "desc", "B2A0", "A2B0", "wtpt", "cprt"]

/-- 6.3.4.3 -/
def abstract_ : List String := [
  "desc", "A2B0", "wtpt", "cprt"]

/-- 6.3.4.4 -/
def named : List String := [
  "desc", "ncl2", "wtpt", "cprt"]

end Required

end Raster.Icc.Gen.V2
