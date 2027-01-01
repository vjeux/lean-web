import Crypto.Basic.Word
import Crypto.Cipher.Gen.Ripemd160
import Crypto.Hash.Padding

/-!
# RIPEMD-160

The paper of its authors (Dobbertin, Bosselaers and Preneel, 1996), 3 and A. Its message is padded as MD4's is, and its words have their lowest byte first.
-/

namespace Crypto.Ripemd160

/-- The chaining variable, or the five registers of a line. -/
structure State where
  (a b c d e : UInt32)
deriving DecidableEq

/-- The nonlinear function of a round, 0 to 4 (A). -/
@[inline] def f (round : Nat) (x y z : UInt32) : UInt32 :=
  match round with
  | 0 => x ^^^ y ^^^ z
  | 1 => x &&& y ||| ~~~x &&& z
  | 2 => (x ||| ~~~y) ^^^ z
  | 3 => x &&& z ||| y &&& ~~~z
  | _ => x ^^^ (y ||| ~~~z)

/-- What a step takes: its round, which of the sixteen words, how far it rotates, and its constant. -/
structure Step where
  (round word : Nat)
  (shift constant : UInt32)

/-- The 80 steps of a line (A). `turned` says that its functions come from the last to the first, as those of the right line do. -/
def steps (turned : Bool) (k : List UInt32) (r s : List Nat) : List Step :=
  ((List.range 80).zip (r.zip s)).map fun (j, word, shift) =>
    ⟨if turned then (79 - j) / 16 else j / 16, word, shift.toUInt32, k.getD (j / 16) 0⟩

def left : List Step := steps false Gen.k Gen.r Gen.s
def right : List Step := steps true Gen.k' Gen.r' Gen.s'

/-- The steps of a line (A, the pseudo-code): T := rol_s(A + f(j, B, C, D) + X[r(j)] + K(j)) + E, and the registers move on. -/
def line (x : Nat → UInt32) : List Step → State → State
  | [], h => h
  | s :: rest, h => line x rest ⟨h.e, rotl32 (h.a + f s.round h.b h.c h.d + x s.word + s.constant) s.shift + h.e, h.b, rotl32 h.c 10, h.d⟩

/-- The chaining variable after the block of 64 bytes at a place in a padded message: both lines begin with it, and their registers are added to it crosswise (A). -/
def step (h : State) (padded : ByteArray) (start : Nat) : State :=
  let x := fun i => read32LE padded (start + 4 * i)
  let (l, r) := (line x left h, line x right h)
  ⟨h.b + l.c + r.d, h.c + l.d + r.e, h.d + l.e + r.a, h.e + l.a + r.b, h.a + l.b + r.c⟩

/-- The chaining variable after `n` blocks, the first of them at a place in a padded message. -/
def blocks (padded : ByteArray) : (n start : Nat) → State → State
  | 0, _, h => h
  | n + 1, start, h => blocks padded n (start + 64) (step h padded start)

/-- The initial value (A). -/
def initial : State :=
  match Gen.initial with
  | [a, b, c, d, e] => ⟨a, b, c, d, e⟩
  | _ => ⟨0, 0, 0, 0, 0⟩

/-- RIPEMD-160 of a string of bits. -/
def digest (message : Bits) : ByteArray :=
  let padded := closedMessage 64 8 message ++ ofNatLE 8 message.length
  let h := blocks padded (padded.size / 64) 0 initial
  [h.a, h.b, h.c, h.d, h.e].foldl push32LE .empty

@[simp] theorem size_digest (message : Bits) : (digest message).size = 20 := by simp [digest]

end Crypto.Ripemd160
