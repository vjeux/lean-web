import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Machine.Addresses.WeakCheck
import EcmaEngine.Lines

/-!
# The same of ES2026 with Annex B

No instruction takes what is in [[UnregisterToken]] or puts anything but a new Record into [[Intrinsics]], and only the algorithm that collects looks for garbage. The kernel asks each instruction.
Each part of the tables has a theorem of its own, for the kernel keeps what it computes until a theorem is done.
-/

namespace EcmaEngine.CollectionLinesAnnexB

open Ecma Ecma.Machine Ecma.Machine.Addresses EcmaEngine.Everywhere EcmaEngine.Lines

set_option maxRecDepth 100000

theorem algs1 : all (inAlg Gen.Es2026.AnnexB.program isGood) (left (left (left Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem algs2 : all (inAlg Gen.Es2026.AnnexB.program isGood) (right (left (left Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem algs3 : all (inAlg Gen.Es2026.AnnexB.program isGood) (left (right (left Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem algs4 : all (inAlg Gen.Es2026.AnnexB.program isGood) (right (right (left Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem algs5 : all (inAlg Gen.Es2026.AnnexB.program isGood) (left (left (right Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem algs6 : all (inAlg Gen.Es2026.AnnexB.program isGood) (right (left (right Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem algs7 : all (inAlg Gen.Es2026.AnnexB.program isGood) (left (right (right Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem algs8 : all (inAlg Gen.Es2026.AnnexB.program isGood) (right (right (right Gen.Es2026.AnnexB.program.algs))) = true := by decide +kernel
theorem sdos1 : all (inSdo Gen.Es2026.AnnexB.program isGood) (left (left Gen.Es2026.AnnexB.program.sdos)) = true := by decide +kernel
theorem sdos2 : all (inSdo Gen.Es2026.AnnexB.program isGood) (right (left Gen.Es2026.AnnexB.program.sdos)) = true := by decide +kernel
theorem sdos3 : all (inSdo Gen.Es2026.AnnexB.program isGood) (left (right Gen.Es2026.AnnexB.program.sdos)) = true := by decide +kernel
theorem sdos4 : all (inSdo Gen.Es2026.AnnexB.program isGood) (right (right Gen.Es2026.AnnexB.program.sdos)) = true := by decide +kernel
theorem errors : inErrors Gen.Es2026.AnnexB.program isGood Gen.Es2026.AnnexB.program.earlyErrors = true := by decide +kernel
theorem own : inOwn Gen.Es2026.AnnexB.program isGood = true := by decide +kernel

/-- spec 013 FR5: each algorithm of ES2026 with Annex B keeps to what a collection asks, for what comes after it and before it. -/
theorem all_good {parser : ParserOps} {a : AlgId} {d : Def} (h : (lower Gen.Es2026.AnnexB.program parser).def? a = some d) : isGood (a, d) = true :=
  def_all (of_parts _ 3 _ (by decide +kernel) ⟨⟨⟨algs1, algs2⟩, algs3, algs4⟩, ⟨algs5, algs6⟩, algs7, algs8⟩)
    (of_parts _ 2 _ (by decide +kernel) ⟨⟨sdos1, sdos2⟩, sdos3, sdos4⟩) errors own h

end EcmaEngine.CollectionLinesAnnexB
