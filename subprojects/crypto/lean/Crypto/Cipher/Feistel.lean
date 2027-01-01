import Crypto.Cipher.Block

/-!
# Feistel ciphers

Camellia, SM4 and DES change one part of a block by a function of the others. Each ends with the parts in the other order, and then the same steps with the keys from the last to the first undo
it, whatever the function is.
-/

namespace Crypto.Feistel

variable {S K : Type}

/-- Steps, each with its own key, one after the other. -/
@[specialize] def run (step : K → S → S) : (keys : List K) → S → S
  | [], s => s
  | k :: keys, s => run step keys (step k s)

theorem run_append (step : K → S → S) (keys more : List K) (s : S) : run step (keys ++ more) s = run step more (run step keys s) := by
  induction keys generalizing s with
  | nil => rfl
  | cons k keys ih => exact ih _

/-- When a step undoes itself between two turns, the keys from the last to the first undo all steps. -/
theorem run_turn {step : K → S → S} {turn : S → S} {other : K → K} (h : ∀ k s, step (other k) (turn (step k s)) = turn s)
    (keys : List K) (s : S) : run step (keys.reverse.map other) (turn (run step keys s)) = turn s := by
  induction keys generalizing s with
  | nil => rfl
  | cons k keys ih =>
    rw [List.reverse_cons, List.map_append, run_append, run, ih]
    exact h k s

end Crypto.Feistel
