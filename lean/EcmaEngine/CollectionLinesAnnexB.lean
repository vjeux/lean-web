import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Machine.Addresses.Frames
import EcmaEngine.Lines

/-!
# The same of ES2026 with Annex B

No instruction takes what is in [[UnregisterToken]] or puts anything but a new Record into [[Intrinsics]], and only the algorithm that collects looks for garbage. The kernel asks each instruction.
Each part of the tables has a theorem of its own, for the kernel keeps what it computes until a theorem is done.
-/

namespace EcmaEngine.CollectionLinesAnnexB

open Ecma Ecma.Machine Ecma.Machine.Addresses EcmaEngine.Everywhere EcmaEngine.Lines

set_option maxRecDepth 100000

theorem algs1 : all (inAlg Gen.Es2026.AnnexB.program (eachLine Instr.isFine)) (left (left (left Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem algs2 : all (inAlg Gen.Es2026.AnnexB.program (eachLine Instr.isFine)) (right (left (left Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem algs3 : all (inAlg Gen.Es2026.AnnexB.program (eachLine Instr.isFine)) (left (right (left Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem algs4 : all (inAlg Gen.Es2026.AnnexB.program (eachLine Instr.isFine)) (right (right (left Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem algs5 : all (inAlg Gen.Es2026.AnnexB.program (eachLine Instr.isFine)) (left (left (right Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem algs6 : all (inAlg Gen.Es2026.AnnexB.program (eachLine Instr.isFine)) (right (left (right Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem algs7 : all (inAlg Gen.Es2026.AnnexB.program (eachLine Instr.isFine)) (left (right (right Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem algs8 : all (inAlg Gen.Es2026.AnnexB.program (eachLine Instr.isFine)) (right (right (right Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem sdos1 : all (inSdo Gen.Es2026.AnnexB.program (eachLine Instr.isFine)) (left (left Gen.Es2026.AnnexB.program.sdos)) = true := by decide +kernel
theorem sdos2 : all (inSdo Gen.Es2026.AnnexB.program (eachLine Instr.isFine)) (right (left Gen.Es2026.AnnexB.program.sdos)) = true := by decide +kernel
theorem sdos3 : all (inSdo Gen.Es2026.AnnexB.program (eachLine Instr.isFine)) (left (right Gen.Es2026.AnnexB.program.sdos)) = true := by decide +kernel
theorem sdos4 : all (inSdo Gen.Es2026.AnnexB.program (eachLine Instr.isFine)) (right (right Gen.Es2026.AnnexB.program.sdos)) = true := by decide +kernel
theorem errors : inErrors Gen.Es2026.AnnexB.program (eachLine Instr.isFine) Gen.Es2026.AnnexB.program.earlyErrors = true := by decide +kernel
theorem own : inOwn Gen.Es2026.AnnexB.program (eachLine Instr.isFine) = true := by decide +kernel

/-- spec 013 FR5: every instruction of ES2026 with Annex B is one that gets no further than what its activation has, or looks for garbage. -/
theorem lines_are_fine {parser : ParserOps} {a : AlgId} {pc : Nat} {l : Line} (h : fetch (lower Gen.Es2026.AnnexB.program parser) a pc = some l) : l.instr.isFine = true :=
  fetch_all (of_parts _ 3 _ (by decide +kernel) ⟨⟨⟨algs1, algs2⟩, algs3, algs4⟩, ⟨algs5, algs6⟩, algs7, algs8⟩)
    (of_parts _ 2 _ (by decide +kernel) ⟨⟨sdos1, sdos2⟩, sdos3, sdos4⟩) errors own h

end EcmaEngine.CollectionLinesAnnexB
