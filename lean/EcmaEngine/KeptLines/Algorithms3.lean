import Ecma.Gen.Es2026.Program
import EcmaEngine.KeptLines.Check

/-!
# What the kernel finds of ES2026: the last algorithms

Each part of the tables has a theorem of its own, for the kernel keeps what it computes until a theorem is done.
-/

namespace EcmaEngine.KeptLines

open Ecma Ecma.Machine EcmaEngine.Everywhere EcmaEngine.Lines EcmaEngine.Invariants

set_option maxRecDepth 100000

theorem algs7 : all (inAlg Gen.Es2026.program isKeeping) (left (right (right Gen.Es2026.program.algs))) = true := by decide +kernel
theorem algs8 : all (inAlg Gen.Es2026.program isKeeping) (right (right (right Gen.Es2026.program.algs))) = true := by decide +kernel

end EcmaEngine.KeptLines
