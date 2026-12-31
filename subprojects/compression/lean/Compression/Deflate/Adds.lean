import Compression.Deflate.Compress

/-!
# What every compressor of DEFLATE owes

A compressor that finds copies in its own way still puts symbols into a block, and what these add to the output is all that a theorem about it has to know: `Adds` says that some symbols, behind an output, give another one, with copies that the
format allows. Whoever writes such symbols with the codes of a block has written what the format has for them (`Adds.encodes`), so a compressor owes no more than that its symbols add its input.
-/

namespace Compression.Deflate

/-- Symbols behind an output, and what the output is with them. A copy is of 3 to 258 bytes that are already there or that it writes itself, from 1 to 32,768 bytes back (§3.2.5), and as `reaches` allows. -/
inductive Adds (reaches : (length distance : Nat) → Bool) : (out : ByteArray) → List Symbol → (out' : ByteArray) → Prop where
  | nil {out} : Adds reaches out [] out
  | literal {out b ss out'} : Adds reaches (out.push b) ss out' → Adds reaches out (.literal b :: ss) out'
  | copy {out length distance ss out'} : 3 ≤ length → length ≤ 258 → 1 ≤ distance → distance ≤ 32768 → distance ≤ out.size → reaches length distance = true →
    Adds reaches (copyBack distance length out) ss out' → Adds reaches out (.copy length distance :: ss) out'

variable {reaches : (length distance : Nat) → Bool}

theorem Adds.append {out mid out' : ByteArray} {ss ss' : List Symbol} (h : Adds reaches out ss mid) (h' : Adds reaches mid ss' out') :
    Adds reaches out (ss ++ ss') out' := by
  induction h with
  | nil => exact h'
  | literal _ ih => exact .literal (ih h')
  | copy h1 h2 h3 h4 h5 h6 _ ih => exact .copy h1 h2 h3 h4 h5 h6 (ih h')

/-- A symbol is one that the format has. -/
def Symbol.IsSmall : Symbol → Prop
  | literal _ => True
  | copy length distance => 3 ≤ length ∧ length ≤ 258 ∧ 1 ≤ distance ∧ distance ≤ 32768

theorem Adds.isSmall {out out' : ByteArray} {ss : List Symbol} (h : Adds reaches out ss out') : ∀ s ∈ ss, s.IsSmall := by
  induction h with
  | nil => exact nofun
  | literal _ ih => intro s hs; rcases List.mem_cons.1 hs with rfl | hs; exact trivial; exact ih s hs
  | copy h1 h2 h3 h4 _ _ _ ih => intro s hs; rcases List.mem_cons.1 hs with rfl | hs; exact ⟨h1, h2, h3, h4⟩; exact ih s hs

/-- spec 062 FR17: symbols that add something to an output are written with the codes of a block as the format has it, when each of them has the bits of its code. -/
theorem Adds.encodes {codes : Codes} {history out out' : ByteArray} {symbols : List Symbol} {bitsOf : Symbol → List Bool} (h : Adds reaches out symbols out')
    (hl : ∀ b, .literal b ∈ symbols → codes.literals.Leads (bitsOf (.literal b)) b.toNat)
    (hc : ∀ length distance, .copy length distance ∈ symbols → ∃ bits bits', bitsOf (.copy length distance) = bits ++ bits' ∧
      Coded codes.literals Gen.Deflate.lengths Gen.Deflate.firstLength length bits ∧ Coded codes.distances Gen.Deflate.distances 0 distance bits') :
    EncodesAll codes reaches history out symbols (symbols.flatMap bitsOf) out' := by
  induction h with
  | nil => exact .nil
  | @literal out b ss out' _ ih =>
    rw [List.flatMap_cons]
    exact .cons (.literal (hl b (List.mem_cons_self ..)))
      (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) fun l d hd => hc l d (List.mem_cons_of_mem _ hd))
  | @copy out length distance ss out' h1 h2 h3 h4 h5 h6 _ ih =>
    rw [List.flatMap_cons]
    obtain ⟨bits, bits', he, c1, c2⟩ := hc length distance (List.mem_cons_self ..)
    rw [he]
    refine .cons (.copy c1 c2 h6 (by omega)) ?_
    rw [Symbol.piece_near h5]
    exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) fun l d hd => hc l d (List.mem_cons_of_mem _ hd)

end Compression.Deflate
