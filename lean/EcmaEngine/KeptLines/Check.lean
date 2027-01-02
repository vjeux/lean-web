import EcmaEngine.Flow
import EcmaEngine.Lines

/-!
# What the kernel asks of every algorithm of a text (§6.1.7.3)

No algorithm writes [[Extensible]], [[Prototype]] or an internal method of an object that it has not made itself, and none but those of `byHand` changes a property. `KeptLines` and `KeptLinesAnnexB` ask it of
ES2026 without Annex B and with it. Each has its tables in parts, and a module for a few of them: the kernel takes about a minute for a text, and the parts need not wait for each other.
-/

namespace EcmaEngine.KeptLines

open Ecma Ecma.Machine EcmaEngine.Everywhere EcmaEngine.Lines EcmaEngine.Invariants

/-- An algorithm that is as the check asks for it. -/
def isKeeping (p : AlgId × Def) : Bool := match p.2 with
  | .proc q => isChecked p.1 q
  | .host => true

end EcmaEngine.KeptLines
