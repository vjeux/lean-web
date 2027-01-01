import Ecma.Gen.Es2026.Program
import EcmaEngine.Flow
import EcmaEngine.Lines

/-!
# What the check of the code finds of ES2026 (§6.1.7.3)

The kernel looks at every algorithm of ES2026 with `isKeeping`: no algorithm writes [[Extensible]], [[Prototype]] or an internal method of an object that it has not made itself, and none but those of
`byHand` changes a property. Each part of the tables has a theorem of its own, for the kernel keeps what it computes until a theorem is done.
-/

namespace EcmaEngine.KeptLines

open Ecma Ecma.Machine EcmaEngine.Everywhere EcmaEngine.Lines EcmaEngine.Invariants

set_option maxRecDepth 100000

/-- An algorithm that is as the check asks for it. -/
def isKeeping (p : AlgId × Def) : Bool := match p.2 with
  | .proc q => isChecked p.1 q
  | .host => true

theorem algs1 : all (inAlg Gen.Es2026.program isKeeping) (left (left (left Gen.Es2026.program.algs))) = true := by decide +kernel
theorem algs2 : all (inAlg Gen.Es2026.program isKeeping) (right (left (left Gen.Es2026.program.algs))) = true := by decide +kernel
theorem algs3 : all (inAlg Gen.Es2026.program isKeeping) (left (right (left Gen.Es2026.program.algs))) = true := by decide +kernel
theorem algs4 : all (inAlg Gen.Es2026.program isKeeping) (right (right (left Gen.Es2026.program.algs))) = true := by decide +kernel
theorem algs5 : all (inAlg Gen.Es2026.program isKeeping) (left (left (right Gen.Es2026.program.algs))) = true := by decide +kernel
theorem algs6 : all (inAlg Gen.Es2026.program isKeeping) (right (left (right Gen.Es2026.program.algs))) = true := by decide +kernel
theorem algs7 : all (inAlg Gen.Es2026.program isKeeping) (left (right (right Gen.Es2026.program.algs))) = true := by decide +kernel
theorem algs8 : all (inAlg Gen.Es2026.program isKeeping) (right (right (right Gen.Es2026.program.algs))) = true := by decide +kernel
theorem sdos1 : all (inSdo Gen.Es2026.program isKeeping) (left (left Gen.Es2026.program.sdos)) = true := by decide +kernel
theorem sdos2 : all (inSdo Gen.Es2026.program isKeeping) (right (left Gen.Es2026.program.sdos)) = true := by decide +kernel
theorem sdos3 : all (inSdo Gen.Es2026.program isKeeping) (left (right Gen.Es2026.program.sdos)) = true := by decide +kernel
theorem sdos4 : all (inSdo Gen.Es2026.program isKeeping) (right (right Gen.Es2026.program.sdos)) = true := by decide +kernel
theorem errors : inErrors Gen.Es2026.program isKeeping Gen.Es2026.program.earlyErrors = true := by decide +kernel
theorem own : inOwn Gen.Es2026.program isKeeping = true := by decide +kernel

/-- spec 010 FR12: every algorithm of ES2026 is one that the check accepts, or one that is looked at step by step. -/
theorem algorithms_keep {parser : ParserOps} {a : AlgId} {d : Def} (h : (lower Gen.Es2026.program parser).def? a = some d) : isKeeping (a, d) = true :=
  def_all (of_parts _ 3 _ (by decide +kernel) ⟨⟨⟨algs1, algs2⟩, algs3, algs4⟩, ⟨algs5, algs6⟩, algs7, algs8⟩)
    (of_parts _ 2 _ (by decide +kernel) ⟨⟨sdos1, sdos2⟩, sdos3, sdos4⟩) errors own h

end EcmaEngine.KeptLines
