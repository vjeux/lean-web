import Compression.Deflate.Compress
import Compression.Encoders.Zlib.CodesLaws

/-!
# The lengths of the codes are said so that a decoder reads them (`scan_tree`, `send_tree`)
-/

namespace Compression.Encoders.Zlib

open Compression.Deflate (LengthsBits)

/-- The bits for a symbol of the code for lengths, with its extra bits. -/
def Run.bits (codes : Array (Nat × Nat)) (run : Run) : List Bool :=
  numberBits codes[run.symbol]!.2 codes[run.symbol]!.1 ++ numberBits run.extra run.more

/-- How many of the same lengths can be said at once, at most and at least, by the length before and by the one that comes. -/
def Fits (before : Option Nat) (most least length : Nat) : Prop :=
  if length = 0 then most = 138 ∧ least = 3 else if before = some length then most = 6 ∧ least = 3 else most = 7 ∧ least = 4

theorem repeats_are : Gen.Deflate.repeats[0]? = some (3, 2) ∧ Gen.Deflate.repeats[1]? = some (3, 3) ∧ Gen.Deflate.repeats[2]? = some (11, 7) := by
  decide +kernel

variable {codes : Array (Nat × Nat)} {c : Code}

/-- Some lengths of a kind are read as what they are, with the ones that come after them. -/
theorem runsOf_reads {before : Option Nat} {length count most least : Nat} {read lengths : List Nat} {bits : List Bool} (hf : Fits before most least length)
    (h1 : 1 ≤ count) (h2 : count ≤ most) (hl : length ≤ 15) (hb : ∀ l, before = some l → read.head? = some l)
    (hs : ∀ run ∈ runsOf before length count least, Sends codes c run.symbol)
    (h : LengthsBits c (List.replicate count length ++ read) lengths bits) :
    LengthsBits c read (List.replicate count length ++ lengths) ((runsOf before length count least).flatMap (·.bits codes) ++ bits) := by
  have most15 : Gen.Deflate.mostCodeLength = 15 := rfl
  -- One after the other.
  have ones : ∀ (count : Nat) (read : List Nat), Sends codes c length → LengthsBits c (List.replicate count length ++ read) lengths bits →
      LengthsBits c read (List.replicate count length ++ lengths) ((List.replicate count (⟨length, 0, 0⟩ : Run)).flatMap (·.bits codes) ++ bits) := by
    intro count
    induction count with
    | zero => intro read _ h; exact h
    | succ count ih =>
      intro read hs h
      rw [List.replicate_succ, List.replicate_succ, List.flatMap_cons, List.cons_append, List.append_assoc]
      have := ih (length :: read) hs (by rwa [List.replicate_succ', List.append_assoc] at h)
      have bits : (⟨length, 0, 0⟩ : Run).bits codes = numberBits codes[length]!.2 codes[length]!.1 := List.append_nil _
      rw [bits]
      exact .one (by omega) hs.2 this
  unfold runsOf at hs ⊢
  unfold Fits at hf
  split
  · next hc =>
    rw [ite_eq_left hc] at hs
    exact ones count read (hs ⟨length, 0, 0⟩ (List.mem_replicate.2 ⟨by omega, rfl⟩)) h
  · next hc =>
    rw [ite_eq_right hc] at hs
    split
    · next h0 =>
      rw [ite_eq_left h0] at hs
      rw [ite_eq_right h0] at hf
      -- A copy of the length before, so many times.
      have copy : ∀ (count : Nat) (read : List Nat), read.head? = some length → 3 ≤ count → count ≤ 6 → Sends codes c 16 →
          LengthsBits c (List.replicate count length ++ read) lengths bits →
          LengthsBits c read (List.replicate count length ++ lengths) ((⟨16, 2, count - 3⟩ : Run).bits codes ++ bits) := by
        intro count read hr h3 h6 hs h
        have same : read.headD 0 = length := by
          cases read with
          | nil => cases hr
          | cons a read => exact Option.some.inj hr
        have := LengthsBits.again (code := c) (read := read) (lengths := lengths) (symbol := 0) (more := count - 3) repeats_are.1 (by omega)
          (by rw [most15]; exact hs.2) (fun _ e => by rw [e] at hr; cases hr) (by rw [ite_eq_left rfl, same, Nat.add_sub_cancel' h3]; exact h)
        rw [ite_eq_left rfl, same, Nat.add_sub_cancel' h3] at this
        exact this
      split
      · next hbe =>
        rw [ite_eq_left hbe] at hs
        rw [ite_eq_left hbe.symm] at hf
        rw [List.flatMap_singleton]
        exact copy count read (hb length hbe.symm) (by omega) (by omega) (hs _ (List.mem_singleton.2 rfl)) h
      · next hbe =>
        rw [ite_eq_right hbe] at hs
        rw [ite_eq_right (Ne.symm hbe)] at hf
        rw [List.flatMap_cons, List.flatMap_singleton, List.append_assoc]
        have split : List.replicate count length = length :: List.replicate (count - 1) length := by
          rw [← List.replicate_succ]; congr 1; omega
        rw [split, List.cons_append]
        have first : (⟨length, 0, 0⟩ : Run).bits codes = numberBits codes[length]!.2 codes[length]!.1 := List.append_nil _
        rw [first]
        refine .one (by omega) (hs _ (List.mem_cons_self ..)).2 ?_
        refine copy (count - 1) (length :: read) rfl (by omega) (by omega) (hs ⟨16, 2, count - 1 - 3⟩ (by simp)) ?_
        rw [show List.replicate (count - 1) length ++ length :: read = List.replicate count length ++ read by
          rw [show count = count - 1 + 1 by omega, List.replicate_succ', List.append_assoc, Nat.add_sub_cancel]; rfl]
        exact h
    · next h0 =>
      have h0 : length = 0 := Decidable.not_not.1 h0
      subst h0
      rw [ite_eq_right (by simp)] at hs
      rw [ite_eq_left rfl] at hf
      split
      · next h10 =>
        rw [ite_eq_left h10] at hs
        rw [List.flatMap_singleton]
        have := LengthsBits.again (code := c) (read := read) (lengths := lengths) (symbol := 1) (more := count - 3) repeats_are.2.1 (by omega)
          (by rw [most15]; exact (hs _ (List.mem_singleton.2 rfl)).2) (fun e => by cases e) (by rw [ite_eq_right (by decide), Nat.add_sub_cancel' (by omega)]; exact h)
        rw [ite_eq_right (by decide), Nat.add_sub_cancel' (by omega)] at this
        exact this
      · next h10 =>
        rw [ite_eq_right h10] at hs
        rw [List.flatMap_singleton]
        have := LengthsBits.again (code := c) (read := read) (lengths := lengths) (symbol := 2) (more := count - 11) repeats_are.2.2 (by omega)
          (by rw [most15]; exact (hs _ (List.mem_singleton.2 rfl)).2) (fun e => by cases e) (by rw [ite_eq_right (by decide), Nat.add_sub_cancel' (by omega)]; exact h)
        rw [ite_eq_right (by decide), Nat.add_sub_cancel' (by omega)] at this
        exact this

/-- How many of the length that comes next can be said at once. -/
def limits (length next : Nat) : Nat × Nat := if next = 0 then (138, 3) else if next = length then (6, 3) else (7, 4)

theorem scan_cons (before : Option Nat) (count most least l next : Nat) (lengths : List Nat) : scan before count most least (l :: next :: lengths) =
    if count + 1 < most ∧ next = l then scan before (count + 1) most least (next :: lengths)
    else runsOf before l (count + 1) least ++ scan (some l) 0 (limits l next).1 (limits l next).2 (next :: lengths) := by
  rw [scan]
  simp only [List.head?_cons, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq]
  rfl

theorem fits_limits (l next : Nat) : Fits (some l) (limits l next).1 (limits l next).2 next ∧ 0 < (limits l next).1 := by
  unfold Fits limits
  by_cases h0 : next = 0
  · simp [h0]
  · by_cases h1 : next = l
    · subst h1; simp [h0]
    · simp [h0, h1, Ne.symm h1]

/-- All that `scan` finds is read as the lengths that it was found in, before those that come after them. -/
theorem scan_reads {after : List Nat} {bits : List Bool} : ∀ (lengths : List Nat) (l : Nat) (before : Option Nat) (count most least : Nat) (read : List Nat),
    Fits before most least l → count < most → (∀ x ∈ l :: lengths, x ≤ 15) → (∀ l, before = some l → read.head? = some l) →
    (∀ run ∈ scan before count most least (l :: lengths), Sends codes c run.symbol) →
    (∀ read, LengthsBits c read after bits) →
    LengthsBits c read (List.replicate count l ++ (l :: lengths) ++ after) ((scan before count most least (l :: lengths)).flatMap (·.bits codes) ++ bits)
  | [], l, before, count, most, least, read, hf, hc, hl, hb, hs, ha => by
    have none : scan before count most least [l] = runsOf before l (count + 1) least := by
      unfold scan
      simp [scan]
    rw [none] at hs ⊢
    have := runsOf_reads hf (Nat.succ_pos _) (by omega) (hl l (List.mem_cons_self ..)) hb hs (ha _)
    rwa [List.replicate_succ'] at this
  | next :: lengths, l, before, count, most, least, read, hf, hc, hl, hb, hs, ha => by
    rw [scan_cons] at hs ⊢
    split
    · next h =>
      rw [ite_eq_left h] at hs
      obtain ⟨h1, rfl⟩ := h
      have := scan_reads lengths next before (count + 1) most least read hf h1 (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hb hs ha
      rw [List.replicate_succ'] at this
      simpa [List.append_assoc] using this
    · next h =>
      rw [ite_eq_right h] at hs
      have fits := fits_limits l next
      generalize (limits l next).1 = most' at *
      generalize (limits l next).2 = least' at *
      have r1 := scan_reads lengths next (some l) 0 most' least' (List.replicate (count + 1) l ++ read) fits.1 fits.2
        (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (fun x hx => by cases hx; rfl) (fun run hr => hs run (List.mem_append_right _ hr)) ha
      have r3 := runsOf_reads hf (Nat.succ_pos _) (by omega) (hl l (List.mem_cons_self ..)) hb (fun run hr => hs run (List.mem_append_left _ hr)) r1
      rw [List.flatMap_append, List.append_assoc]
      rw [List.replicate_succ'] at r3
      simpa [List.append_assoc] using r3

/-- The same for all lengths of a tree. -/
theorem scanTree_reads {after : List Nat} {bits : List Bool} {lengths : List Nat} (hl : ∀ x ∈ lengths, x ≤ 15) (hs : ∀ run ∈ scanTree lengths, Sends codes c run.symbol)
    (ha : ∀ read, LengthsBits c read after bits) (read : List Nat) :
    LengthsBits c read (lengths ++ after) ((scanTree lengths).flatMap (·.bits codes) ++ bits) := by
  cases lengths with
  | nil => exact ha read
  | cons l lengths =>
    unfold scanTree at hs ⊢
    by_cases h0 : l = 0
    · subst h0
      rw [ite_eq_left (by rfl)] at hs ⊢
      exact (scan_reads lengths 0 none 0 138 3 read (by unfold Fits; rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩) (by decide) hl nofun hs ha)
    · rw [ite_eq_right (by simpa using h0)] at hs ⊢
      exact (scan_reads lengths l none 0 7 4 read (by unfold Fits; rw [ite_eq_right h0, ite_eq_right nofun]; exact ⟨rfl, rfl⟩) (by decide) hl nofun hs ha)

/-! ## Every run is small -/

theorem runsOf_small {before : Option Nat} {length count most least : Nat} (hf : Fits before most least length) (h1 : 1 ≤ count) (h2 : count ≤ most) (hl : length ≤ 15) :
    ∀ run ∈ runsOf before length count least, run.symbol < 19 ∧ run.more < 2 ^ run.extra := by
  intro run hr
  unfold runsOf at hr
  unfold Fits at hf
  split at hr
  · rw [(List.mem_replicate.1 hr).2]; exact ⟨by dsimp only; omega, (by decide : 0 < 2 ^ 0)⟩
  · next hc =>
    split at hr
    · next h0 =>
      rw [ite_eq_right h0] at hf
      split at hr
      · next hb =>
        rw [ite_eq_left hb.symm] at hf
        rw [List.mem_singleton.1 hr]; exact ⟨(by decide : 16 < 19), by dsimp only; omega⟩
      · next hb =>
        rw [ite_eq_right (Ne.symm hb)] at hf
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨by dsimp only; omega, (by decide : 0 < 2 ^ 0)⟩
        · rw [List.mem_singleton.1 hr]; exact ⟨(by decide : 16 < 19), by dsimp only; omega⟩
    · next h0 =>
      have h0 : length = 0 := Decidable.not_not.1 h0
      rw [ite_eq_left h0] at hf
      split at hr
      · rw [List.mem_singleton.1 hr]; exact ⟨(by decide : 17 < 19), by dsimp only; omega⟩
      · rw [List.mem_singleton.1 hr]; exact ⟨(by decide : 18 < 19), by dsimp only; omega⟩

theorem scan_small : ∀ (lengths : List Nat) (l : Nat) (before : Option Nat) (count most least : Nat), Fits before most least l → count < most →
    (∀ x ∈ l :: lengths, x ≤ 15) → ∀ run ∈ scan before count most least (l :: lengths), run.symbol < 19 ∧ run.more < 2 ^ run.extra
  | [], l, before, count, most, least, hf, hc, hl => by
    have none : scan before count most least [l] = runsOf before l (count + 1) least := by
      unfold scan
      simp [scan]
    rw [none]
    exact runsOf_small hf (Nat.succ_pos _) (by omega) (hl l (List.mem_cons_self ..))
  | next :: lengths, l, before, count, most, least, hf, hc, hl => by
    rw [scan_cons]
    split
    · next h =>
      obtain ⟨h1, rfl⟩ := h
      exact scan_small lengths next before (count + 1) most least hf h1 fun x hx => hl x (List.mem_cons_of_mem _ hx)
    · have ⟨f1, f2⟩ := fits_limits l next
      intro run hr
      rcases List.mem_append.1 hr with hr | hr
      · exact runsOf_small hf (Nat.succ_pos _) (by omega) (hl l (List.mem_cons_self ..)) run hr
      · exact scan_small lengths next (some l) 0 _ _ f1 f2 (fun x hx => hl x (List.mem_cons_of_mem _ hx)) run hr

theorem scanTree_small {lengths : List Nat} (hl : ∀ x ∈ lengths, x ≤ 15) : ∀ run ∈ scanTree lengths, run.symbol < 19 ∧ run.more < 2 ^ run.extra := by
  cases lengths with
  | nil => intro run hr; simp [scanTree, scan] at hr
  | cons l lengths =>
    unfold scanTree
    by_cases h0 : l = 0
    · subst h0
      rw [ite_eq_left (by rfl)]
      exact scan_small lengths 0 none 0 138 3 (by unfold Fits; rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩) (by decide) hl
    · rw [ite_eq_right (by simpa using h0)]
      exact scan_small lengths l none 0 7 4 (by unfold Fits; rw [ite_eq_right h0, ite_eq_right nofun]; exact ⟨rfl, rfl⟩) (by decide) hl

/-- `send_tree` sends the bits of all runs. -/
theorem sendTree_spec : ∀ (runs : List Run), (∀ run ∈ runs, Sends codes c run.symbol ∧ run.more < 2 ^ run.extra) → ∀ {b : Bits}, b.Right →
    (sendTree codes runs b).Right ∧ (sendTree codes runs b).list = b.list ++ runs.flatMap (·.bits codes)
  | [], _, _, hb => ⟨hb, (List.append_nil _).symm⟩
  | run :: runs, h, b, hb => by
    have ⟨h1, h2⟩ := h run (List.mem_cons_self ..)
    have ⟨a1, a2⟩ := Bits.send_spec hb h1.1
    have ⟨b1, b2⟩ : (if run.extra = 0 then b.send codes[run.symbol]!.1 codes[run.symbol]!.2 else (b.send codes[run.symbol]!.1 codes[run.symbol]!.2).send run.more run.extra).Right ∧
        (if run.extra = 0 then b.send codes[run.symbol]!.1 codes[run.symbol]!.2 else (b.send codes[run.symbol]!.1 codes[run.symbol]!.2).send run.more run.extra).list =
          b.list ++ run.bits codes := by
      split
      · next h0 => exact ⟨a1, by rw [a2, Run.bits, h0]; exact congrArg _ (List.append_nil _).symm⟩
      · have ⟨c1, c2⟩ := Bits.send_spec a1 h2
        exact ⟨c1, by rw [c2, a2, Run.bits, List.append_assoc]⟩
    have ⟨c1, c2⟩ := sendTree_spec runs (fun r hr => h r (List.mem_cons_of_mem _ hr)) b1
    exact ⟨c1, by rw [List.flatMap_cons, ← List.append_assoc, ← b2]; exact c2⟩

end Compression.Encoders.Zlib
