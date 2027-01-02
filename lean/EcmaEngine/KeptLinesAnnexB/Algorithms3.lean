import Ecma.Gen.Es2026.AnnexB.Program
import EcmaEngine.KeptLines.Check

/-!
# What the kernel finds of ES2026 with Annex B: the third quarter of the algorithms

Each part of the tables has a theorem of its own, for the kernel keeps what it computes until a theorem is done.
-/

namespace EcmaEngine.KeptLinesAnnexB

open Ecma Ecma.Machine EcmaEngine.Everywhere EcmaEngine.Lines EcmaEngine.Invariants

open EcmaEngine.KeptLines (isKeeping)

set_option maxRecDepth 100000

theorem algs9 : all (inAlg Gen.Es2026.AnnexB.program isKeeping) (left (left (left (right Gen.Es2026.AnnexB.program.algs)))) = true := by decide +kernel
theorem algs10 : all (inAlg Gen.Es2026.AnnexB.program isKeeping) (right (left (left (right Gen.Es2026.AnnexB.program.algs)))) = true := by decide +kernel
theorem algs11 : all (inAlg Gen.Es2026.AnnexB.program isKeeping) (left (right (left (right Gen.Es2026.AnnexB.program.algs)))) = true := by decide +kernel
theorem algs12 : all (inAlg Gen.Es2026.AnnexB.program isKeeping) (right (right (left (right Gen.Es2026.AnnexB.program.algs)))) = true := by decide +kernel

end EcmaEngine.KeptLinesAnnexB
