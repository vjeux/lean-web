import Fonts.FileTest
import Fonts.Gen.Base
import Fonts.Gen.Cff
import Fonts.Gen.Cmap
import Fonts.Gen.Colr
import Fonts.Gen.Cpal
import Fonts.Gen.Dsig
import Fonts.Gen.Gdef
import Fonts.Gen.Gpos
import Fonts.Gen.Gsub
import Fonts.Gen.Hints
import Fonts.Gen.Jstf
import Fonts.Gen.Kern
import Fonts.Gen.MathTable
import Fonts.Gen.Meta
import Fonts.Gen.Metrics
import Fonts.Gen.Name
import Fonts.Gen.Pclt
import Fonts.Gen.Post
import Fonts.Gen.Sbix
import Fonts.Gen.Stat
import Fonts.Gen.Svg
import Fonts.Table.Bitmap
import Fonts.Table.Merg
import Fonts.Variations.Tuple

/-!
# Versions of tables, in the kernel

A table whose major version nobody knows is not read (`otff#table-version-numbers/28`). A higher minor version is, and so is a higher
version of one number, which says as much as a minor one: what the table has more, nothing here knows of.
-/

namespace Fonts.VersionTest

open Fonts.FileTest

/-- A reader by the name that a fault has for it, with the major versions that it knows. -/
structure Reader where
  name : String
  known : List Nat
  read : Bytes → Read Unit

/-- What a reader says of a table that begins with these numbers and has zeros after them. -/
def Reader.says (r : Reader) (start : List UInt8) : Option Fault := fault (r.read (window (start ++ List.replicate 100 0)))

/-- Whether a reader reads the tables of the versions that it knows, whatever comes after the major one, and says of the others that it
does not know them. -/
def Reader.isRight (r : Reader) (start : Int → List Int → List UInt8) : Bool :=
  [0, 1, 2, 3, 4, 0x0100].all fun major => [0, 9].all fun minor =>
    r.says (start major [minor]) = if r.known.contains major.toNat then none else some (.version r.name)

/-- spec 064 FR1, FR10: the readers of all tables that say a major and a minor version. -/
theorem major_versions :
    [⟨"Base.Header", [1], (discard <| Base.Header.read ·)⟩, ⟨"EbdtHeader", [2], (discard <| Bitmap.EbdtHeader.read ·)⟩,
      ⟨"CbdtHeader", [3], (discard <| Bitmap.CbdtHeader.read ·)⟩, ⟨"EblcHeader", [2], (discard <| Bitmap.EblcHeader.read ·)⟩,
      ⟨"CblcHeader", [3], (discard <| Bitmap.CblcHeader.read ·)⟩, ⟨"ScalingTable", [2], (discard <| Bitmap.ScalingTable.read ·)⟩,
      ⟨"FeatureVariations", [1], (discard <| Common.FeatureVariations.read ·)⟩,
      ⟨"FeatureTableSubstitution", [1], (discard <| Common.FeatureTableSubstitution.read ·)⟩,
      ⟨"Gdef.Header", [1], (discard <| Gdef.Header.read ·)⟩, ⟨"Gpos.Header", [1], (discard <| Gpos.Header.read ·)⟩,
      ⟨"Gsub.Header", [1], (discard <| Gsub.Header.read ·)⟩, ⟨"Head", [1], (discard <| Head.read ·)⟩,
      ⟨"Hhea", [1], (discard <| Hhea.read ·)⟩, ⟨"Vorg", [1], (discard <| Vorg.read ·)⟩].all
        fun r : Reader => r.isRight fun major rest => words (major :: rest) := by
  decide +kernel

/-- spec 064 FR1, FR10: the others of them. -/
theorem major_versions_of_the_others :
    [⟨"Jstf.Header", [1], (discard <| Jstf.Header.read ·)⟩, ⟨"MathTable.Header", [1], (discard <| MathTable.Header.read ·)⟩,
      ⟨"Hvar", [1], (discard <| Hvar.read ·)⟩, ⟨"Vvar", [1], (discard <| Vvar.read ·)⟩, ⟨"Mvar", [1], (discard <| Mvar.read ·)⟩,
      ⟨"Pclt", [1], (discard <| Pclt.Pclt.read ·)⟩, ⟨"Fvar", [1], (discard <| Fvar.read ·)⟩, ⟨"Avar", [1], (discard <| Avar.read ·)⟩,
      ⟨"Stat.Header", [1], (discard <| Stat.Header.read ·)⟩, ⟨"Cvar", [1], (discard <| Cvar.read 1 ·)⟩,
      ⟨"Gvar", [1], (discard <| Gvar.read ·)⟩].all fun r : Reader => r.isRight fun major rest => words (major :: rest) := by
  decide +kernel

/-- spec 064 FR1, FR10: a version whose major part is a byte, one that comes after a tag, and those that have both parts in one number, the
minor one from its highest digit on: 0x00005000 is 0.5. -/
theorem major_versions_of_other_forms :
    ((⟨"Cff2Header", [2], (discard <| Cff2Header.read ·)⟩ : Reader).isRight fun major _ => [.ofNat (major.toNat % 0x100 + major.toNat / 0x100), 0]) ∧
    ((⟨"TTCHeader", [1, 2], (discard <| TTCHeader.read ·)⟩ : Reader).isRight fun major rest =>
      long (Tag.of "ttcf").code ++ words (major :: rest)) ∧
    [⟨"MaxpBase", [0, 1], (discard <| MaxpBase.read ·)⟩, ⟨"Vhea", [1], (discard <| Vhea.read ·)⟩,
      ⟨"Vhea10", [1], (discard <| Vhea10.read ·)⟩, ⟨"PostHeader", [1, 2, 3], (discard <| Post.PostHeader.read ·)⟩].all
        fun r : Reader => r.isRight fun major rest => words (major :: rest.map (· * 0x1000)) := by
  decide +kernel

/-- spec 064 FR1, FR10: a table with a version of one number is read in any version, for only what comes after it can be new. -/
theorem versions_of_one_number :
    [(discard <| Cmap.Header.read ·), (discard <| Cpal.Header.read ·), (discard <| Hints.GaspHeader.read ·),
      (discard <| Hints.HdmxHeader.read 1 ·), (discard <| Hints.Ltsh.read ·), (discard <| Hints.VdmxHeader.read ·),
      (discard <| Kern.KernHeader.read ·), (discard <| Merg.MergHeader.read ·), (discard <| Name.NamingTable.read ·),
      (discard <| Sbix.Header.read 1 ·), (discard <| Svg.Header.read ·), (discard <| Colr.Header.read ·)].all (fun read : Bytes → Read Unit =>
        [0, 1, 2, 9].all fun version => (⟨"", [], read⟩ : Reader).says (words [version]) = none) ∧
    [(discard <| Meta.MetaHeader.read ·), (discard <| Dsig.DsigHeader.read ·)].all (fun read : Bytes → Read Unit =>
        [0, 1, 2, 9].all fun version => (⟨"", [], read⟩ : Reader).says (long version) = none) := by
  decide +kernel

/-- spec 064 FR1: what a version has more than the one before it is there in every later one too. `COLR` 2 has the fields of 1, `STAT` 1.0
ends before the name for a font without others (`stat#style-attributes-header`), and only `maxp` 1.0 has a profile. -/
theorem fields_of_versions :
    let paints (version : Int) := do return (← Colr.Header.read (window (words ([version, 0] ++ List.replicate 15 0)))).baseGlyphListOffset.isSome
    [0, 1, 2].map (fun version => (paints version).toOption) = [some false, some true, some true] ∧
    let name (minor : Int) (rest : List Int) := do
      return (← Stat.Header.read (window (words ([1, minor, 8, 0, 0, 0, 0, 0, 0] ++ rest)))).elidedFallbackNameID
    (name 0 []).toOption = some none ∧ (name 0 [2]).toOption = some none ∧ (name 1 [2]).toOption = some (some 2) ∧
    (name 2 [17]).toOption = some (some 17) ∧ fault (name 1 []) = some (.broken "a read beyond the end") ∧
    let zones (version : Int) := do
      let f ← Font.ofFile (fontFile 0x00010000 [("maxp", words ([version / 0x10000, version % 0x10000, 7, 0, 0, 0, 0, 2] ++ List.replicate 8 0))])
      let (base, profile?) ← f.maxp
      return (base.numGlyphs, profile?.map MaxpTrueType.maxZones)
    (zones 0x00005000).toOption = some (7, none) ∧ (zones 0x00010000).toOption = some (7, some 2) ∧
    (zones 0x00011000).toOption = some (7, some 2) := by
  decide +kernel

end Fonts.VersionTest
