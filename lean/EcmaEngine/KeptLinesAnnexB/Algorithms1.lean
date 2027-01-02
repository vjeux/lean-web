import Ecma.Gen.Es2026.AnnexB.Program
import EcmaEngine.KeptLines.Check

/-!
# What the kernel finds of ES2026 with Annex B: the first quarter of the algorithms

Each part of the tables has a theorem of its own, for the kernel keeps what it computes until a theorem is done.
-/

namespace EcmaEngine.KeptLinesAnnexB

open Ecma Ecma.Machine EcmaEngine.Everywhere EcmaEngine.Lines EcmaEngine.Invariants

open EcmaEngine.KeptLines (isKeeping)

set_option maxRecDepth 100000

theorem algs1 : all (inAlg Gen.Es2026.AnnexB.program isKeeping) (left (left (left (left Gen.Es2026.AnnexB.program.algs)))) = true := by decide +kernel
theorem algs2 : all (inAlg Gen.Es2026.AnnexB.program isKeeping) (right (left (left (left Gen.Es2026.AnnexB.program.algs)))) = true := by decide +kernel
theorem algs3 : all (inAlg Gen.Es2026.AnnexB.program isKeeping) (left (right (left (left Gen.Es2026.AnnexB.program.algs)))) = true := by decide +kernel
theorem algs4 : all (inAlg Gen.Es2026.AnnexB.program isKeeping) (right (right (left (left Gen.Es2026.AnnexB.program.algs)))) = true := by decide +kernel

end EcmaEngine.KeptLinesAnnexB
