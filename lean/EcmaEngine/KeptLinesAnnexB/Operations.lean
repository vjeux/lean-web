import Ecma.Gen.Es2026.AnnexB.Program
import EcmaEngine.KeptLines.Check

/-!
# What the kernel finds of ES2026 with Annex B: the syntax-directed operations, the early errors, and the algorithms of our own

Each part of the tables has a theorem of its own, for the kernel keeps what it computes until a theorem is done.
-/

namespace EcmaEngine.KeptLinesAnnexB

open Ecma Ecma.Machine EcmaEngine.Everywhere EcmaEngine.Lines EcmaEngine.Invariants

open EcmaEngine.KeptLines (isKeeping)

set_option maxRecDepth 100000

theorem sdos1 : all (inSdo Gen.Es2026.AnnexB.program isKeeping) (left (left (left Gen.Es2026.AnnexB.program.sdos))) = true := by decide +kernel
theorem sdos2 : all (inSdo Gen.Es2026.AnnexB.program isKeeping) (right (left (left Gen.Es2026.AnnexB.program.sdos))) = true := by decide +kernel
theorem sdos3 : all (inSdo Gen.Es2026.AnnexB.program isKeeping) (left (right (left Gen.Es2026.AnnexB.program.sdos))) = true := by decide +kernel
theorem sdos4 : all (inSdo Gen.Es2026.AnnexB.program isKeeping) (right (right (left Gen.Es2026.AnnexB.program.sdos))) = true := by decide +kernel
theorem sdos5 : all (inSdo Gen.Es2026.AnnexB.program isKeeping) (left (left (right Gen.Es2026.AnnexB.program.sdos))) = true := by decide +kernel
theorem sdos6 : all (inSdo Gen.Es2026.AnnexB.program isKeeping) (right (left (right Gen.Es2026.AnnexB.program.sdos))) = true := by decide +kernel
theorem sdos7 : all (inSdo Gen.Es2026.AnnexB.program isKeeping) (left (right (right Gen.Es2026.AnnexB.program.sdos))) = true := by decide +kernel
theorem sdos8 : all (inSdo Gen.Es2026.AnnexB.program isKeeping) (right (right (right Gen.Es2026.AnnexB.program.sdos))) = true := by decide +kernel
theorem errors : inErrors Gen.Es2026.AnnexB.program isKeeping Gen.Es2026.AnnexB.program.earlyErrors = true := by decide +kernel
theorem own : inOwn Gen.Es2026.AnnexB.program isKeeping = true := by decide +kernel

end EcmaEngine.KeptLinesAnnexB
