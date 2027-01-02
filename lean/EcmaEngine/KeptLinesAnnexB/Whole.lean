import EcmaEngine.KeptLinesAnnexB.Algorithms1
import EcmaEngine.KeptLinesAnnexB.Algorithms2
import EcmaEngine.KeptLinesAnnexB.Algorithms3
import EcmaEngine.KeptLinesAnnexB.Algorithms4
import EcmaEngine.KeptLinesAnnexB.Operations

/-!
# What the check of the code finds of ES2026 with Annex B (§6.1.7.3)

The parts of the tables are all that there is.
-/

namespace EcmaEngine.KeptLinesAnnexB

open Ecma Ecma.Machine EcmaEngine.Everywhere EcmaEngine.Lines EcmaEngine.Invariants

open EcmaEngine.KeptLines (isKeeping)

set_option maxRecDepth 100000

/-- spec 010 FR12: every algorithm of ES2026 with Annex B is one that the check accepts, or one that is looked at step by step. -/
theorem algorithms_keep {parser : ParserOps} {a : AlgId} {d : Def} (h : (lower Gen.Es2026.AnnexB.program parser).def? a = some d) : isKeeping (a, d) = true :=
  def_all (of_parts _ 4 _ (by decide +kernel) ⟨⟨⟨⟨algs1, algs2⟩, algs3, algs4⟩, ⟨algs5, algs6⟩, algs7, algs8⟩, ⟨⟨algs9, algs10⟩, algs11, algs12⟩, ⟨algs13, algs14⟩, algs15, algs16⟩)
    (of_parts _ 3 _ (by decide +kernel) ⟨⟨⟨sdos1, sdos2⟩, sdos3, sdos4⟩, ⟨sdos5, sdos6⟩, sdos7, sdos8⟩) errors own h

end EcmaEngine.KeptLinesAnnexB
