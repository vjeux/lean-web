import Ecma.Gen.Es2026.AnnexB.Program
import EcmaEngine.KeptLines.Check

/-!
# What the kernel finds of ES2026 with Annex B: the last quarter of the algorithms

Each part of the tables has a theorem of its own, for the kernel keeps what it computes until a theorem is done.
-/

namespace EcmaEngine.KeptLinesAnnexB

open Ecma Ecma.Machine EcmaEngine.Everywhere EcmaEngine.Lines EcmaEngine.Invariants

open EcmaEngine.KeptLines (isKeeping)

set_option maxRecDepth 100000

theorem algs13 : all (inAlg Gen.Es2026.AnnexB.program isKeeping) (left (left (right (right Gen.Es2026.AnnexB.program.algs)))) = true := by decide +kernel
theorem algs14 : all (inAlg Gen.Es2026.AnnexB.program isKeeping) (right (left (right (right Gen.Es2026.AnnexB.program.algs)))) = true := by decide +kernel
theorem algs15 : all (inAlg Gen.Es2026.AnnexB.program isKeeping) (left (right (right (right Gen.Es2026.AnnexB.program.algs)))) = true := by decide +kernel
theorem algs16 : all (inAlg Gen.Es2026.AnnexB.program isKeeping) (right (right (right (right Gen.Es2026.AnnexB.program.algs)))) = true := by decide +kernel

end EcmaEngine.KeptLinesAnnexB
