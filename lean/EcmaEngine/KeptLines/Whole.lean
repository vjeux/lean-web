import EcmaEngine.KeptLines.Algorithms1
import EcmaEngine.KeptLines.Algorithms2
import EcmaEngine.KeptLines.Algorithms3
import EcmaEngine.KeptLines.Algorithms4
import EcmaEngine.KeptLines.Operations

/-!
# What the check of the code finds of ES2026 (§6.1.7.3)

The parts of the tables are all that there is.
-/

namespace EcmaEngine.KeptLines

open Ecma Ecma.Machine EcmaEngine.Everywhere EcmaEngine.Lines EcmaEngine.Invariants

set_option maxRecDepth 100000

/-- spec 010 FR12: every algorithm of ES2026 is one that the check accepts, or one that is looked at step by step. -/
theorem algorithms_keep {parser : ParserOps} {a : AlgId} {d : Def} (h : (lower Gen.Es2026.program parser).def? a = some d) : isKeeping (a, d) = true :=
  def_all (of_parts _ 4 _ (by decide +kernel) ⟨⟨⟨⟨algs1, algs2⟩, algs3, algs4⟩, ⟨algs5, algs6⟩, algs7, algs8⟩, ⟨⟨algs9, algs10⟩, algs11, algs12⟩, ⟨algs13, algs14⟩, algs15, algs16⟩)
    (of_parts _ 3 _ (by decide +kernel) ⟨⟨⟨sdos1, sdos2⟩, sdos3, sdos4⟩, ⟨sdos5, sdos6⟩, sdos7, sdos8⟩) errors own h

end EcmaEngine.KeptLines
