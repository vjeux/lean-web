import Compression.Decode
import Compression.Lzw.Expand

/-!
# What holds of the LZW decoder
-/

namespace Compression.Lzw

open Reader

theorem number_pos {ε : Type} {n : Nat} {data : ByteArray} {pos a pos' : Nat}
    (h : (number n : Reader ε Nat) data pos = .ok a pos') : pos' = pos + n := by
  unfold number at h
  split at h <;> cases h
  rfl

/-- What a code is follows from the bytes that it is in. -/
theorem settled_readCode (width mask : Nat) : (readCode width mask).Settled where
  moved before data pos := by
    unfold readCode
    rw [show 8 * ((8 * before.size + pos + width + 7) / 8) - (8 * before.size + pos) = 8 * ((pos + width + 7) / 8) - pos by omega,
      (Reader.steady_number _).moved, Nat.add_assoc (8 * before.size) pos width]
    cases (Reader.number (8 * ((pos + width + 7) / 8) - pos) data pos : Read Error Nat) <;> rfl
  forward h := by
    unfold readCode at h
    split at h <;> cases h
    omega
  inside {data pos a pos'} hp h := by
    unfold readCode at h
    split at h <;> cases h
    next hn =>
      have := (steady_number _).inside hp hn
      have := number_pos hn
      omega
  same {data data' pos a pos'} h hd := by
    unfold readCode at h ⊢
    split at h <;> cases h
    next hn =>
      have := number_pos hn
      rw [(steady_number _).settled.same hn (hd.mono (by omega))]
  error _ h := by
    unfold readCode at h
    split at h <;> cases h
    next hn => exact absurd hn (number_ne_error _ _ _ _)

theorem settled_next (rules : Rules) (size : Nat) (s : State) : (next rules size s).Settled := by
  unfold next
  exact settled_bind (settled_readCode (s.size + 1) s.mask) fun _ => Steady.settled (by steady)

/-- Every code takes a bit at least. -/
theorem eager_next (rules : Rules) (size : Nat) (s : State) : (next rules size s).Eager := by
  unfold next
  refine eager_bind (fun h => ?_) fun _ => by steady
  unfold readCode at h
  split at h <;> cases h
  omega

theorem lawful (rules : Rules) (size : Nat) (memory : Table) : (format rules size memory).Lawful where
  steady s _ := settled_next rules size s
  budget {s out data pos p s' pos'} hp h := by
    have := eager_next rules size s h
    have := (settled_next rules size s).inside hp h
    show 8 * data.size - pos' < 8 * data.size - pos
    omega

/-- What a decoder does with a code size that its rules take. -/
theorem decode_taken {rules : Rules} {size : Nat} (h : rules.takes size = true) (data : ByteArray) (limits : Limits)
    (memory : Table) (area : Option Nat) : decode size data limits rules memory area = match area with
      | none => (format rules size memory).decode data limits
      | some n => ((format rules size memory).upTo n).decode data limits := by
  unfold decode expand
  rw [h]
  cases area <;> rfl

/-- spec 062 FR7: a code size that an image may not have is an error, whatever follows it, and also when the image has no
values. -/
theorem code_size_comes_first {rules : Rules} {size : Nat} (h : rules.takes size = false) (data : ByteArray) (limits : Limits)
    (memory : Table) (area : Option Nat) : decode size data limits rules memory area = ⟨.empty, 0, .error .codeSize⟩ := by
  unfold decode expand
  rw [h]
  rfl

/-- spec 062 FR4: a series is exactly the bytes that are used, up to End of Information, or up to the last value that an image
has room for; whatever follows them, the result is the same, fewer ask for more, and an error stays. That holds by each
browser's rules, and whatever table it begins with. -/
theorem lzw_is_faithful (size : Nat) (limits : Limits) (rules : Rules) (memory : Table) (area : Option Nat) :
    Faithful limits (decode size · limits rules memory area) := by
  cases h : rules.takes size with
  | false => simp only [code_size_comes_first h]; exact faithful_refusal limits _
  | true =>
    simp only [decode_taken h]
    cases area with
    | none => exact Format.faithful (lawful rules size memory) limits
    | some n => exact Format.faithful (Format.lawful_upTo (lawful rules size memory) n) limits

/-- spec 062 FR2: limits stop a series when it says more, and change nothing else. It does not say a window. -/
theorem lzw_obeys (size : Nat) (limits : Limits) (rules : Rules) (memory : Table) (area : Option Nat) :
    Format.Obeys limits (fun _ _ => False) (decode size · limits rules memory area) (decode size · {} rules memory area) := by
  cases h : rules.takes size with
  | false => simp only [code_size_comes_first h]; exact Format.obeys_refusal limits _
  | true =>
    simp only [decode_taken h]
    cases area with
    | none => exact Format.obeys (lawful rules size memory) (fun _ => rfl) limits
    | some n => exact Format.obeys (Format.lawful_upTo (lawful rules size memory) n) (fun _ => rfl) limits

/-- spec 062 FR1, FR2: an image that has `n` values, and a code size that it may have, gets the first `n` of its series, and is
done when there are as many. When there are fewer, it is as if nothing was known about their number. -/
theorem an_image_has_its_area {size : Nat} {rules : Rules} (h : rules.takes size = true) (data : ByteArray) (limits : Limits)
    (memory : Table) (n : Nat) :
    Format.IsUpTo n (decode size data limits rules memory (some n)) (decode size data limits rules memory) := by
  rw [decode_taken h, decode_taken h]
  exact Format.decode_upTo (lawful rules size memory) (fun _ => rfl) data limits n

/-! ## What the table holds -/

/-- A code that stands for something when the table has entries for the codes below `next`: a value, or one with an entry. -/
def Stands (size next code : Nat) : Prop := code < clearCode size ∨ firstCode size ≤ code ∧ code < next

/-- What holds in a decoder that refuses codes without an entry: every entry stands for an older code and one more value. -/
structure State.Sound (size : Nat) (s : State) : Prop where
  settled : s.entry = none
  least : firstCode size ≤ s.next
  most : s.next ≤ 4096
  room : s.next ≤ s.table.size
  mask : s.mask < 4096
  older : ∀ c, firstCode size ≤ c → c < s.next → Stands size c (s.table.entry c).before
  before : ∀ b f, s.before = some (b, f) → Stands size s.next b

/-- Codes that stand for something lead to a value, and the fuel is enough. -/
theorem seriesOf_some {table : Table} {size next : Nat} (hn : next ≤ 4096)
    (older : ∀ c, firstCode size ≤ c → c < next → Stands size c (table.entry c).before) :
    ∀ (fuel code : Nat) (after : List UInt8), Stands size next code → code < fuel →
      ∃ value values, seriesOf table size fuel code after = some (value :: values) := by
  intro fuel
  induction fuel with
  | zero => intro code _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro code after hc hf
    unfold seriesOf
    split
    · exact ⟨_, _, rfl⟩
    · next hv =>
      rcases hc with hc | ⟨h1, h2⟩
      · exact absurd hc hv
      · rw [ite_eq_left (by unfold places; omega)]
        have ho := older code h1 h2
        refine ih _ _ ?_ ?_
        · rcases ho with ho | ⟨h3, h4⟩
          · exact .inl ho
          · exact .inr ⟨h3, by omega⟩
        · rcases ho with ho | ⟨h3, h4⟩ <;> omega

/-- Two tables with the same entries say the same. -/
theorem seriesOf_same {table table' : Table} {size next : Nat}
    (older : ∀ c, firstCode size ≤ c → c < next → Stands size c (table.entry c).before)
    (same : ∀ c, firstCode size ≤ c → c < next → table.entry c = table'.entry c) :
    ∀ (fuel code : Nat) (after : List UInt8), Stands size next code →
      seriesOf table size fuel code after = seriesOf table' size fuel code after := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
    intro code after hc
    unfold seriesOf
    split
    · rfl
    · next hv =>
      rcases hc with hc | ⟨h1, h2⟩
      · exact absurd hc hv
      · split
        · rw [← same code h1 h2]
          refine ih _ _ ?_
          rcases older code h1 h2 with ho | ⟨h3, h4⟩
          · exact .inl ho
          · exact .inr ⟨h3, by omega⟩
        · rfl

theorem size_start (rules : Rules) {size : Nat} (h : size ≤ 11) (memory : Table) :
    firstCode size ≤ (Table.start rules size memory).size := by
  have : 2 ^ size ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) h
  unfold Table.start firstCode clearCode places
  simp only [List.size_toArray, List.length_map, List.length_range, Nat.one_shiftLeft]
  omega

theorem sound_new {size : Nat} (h : size ≤ 11) {table : Table} (ht : firstCode size ≤ table.size) :
    (State.new size table).Sound size := by
  have h1 : 2 ^ size ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) h
  have h2 : 2 ^ (size + 1) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨rfl, Nat.le_refl _, ?_, ht, ?_, fun c h h' => ?_, nofun⟩
  · show 1 <<< size + 2 ≤ 4096
    rw [Nat.one_shiftLeft]
    omega
  · show 1 <<< (size + 1) - 1 < 4096
    rw [Nat.one_shiftLeft]
    omega
  · exact absurd (show c < firstCode size from h') (by omega)

theorem grow_eq (s : State) : s.grow.table = s.table ∧ s.grow.entry = s.entry ∧ s.grow.next = s.next := by
  unfold State.grow
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem grow_mask {s : State} (h : s.mask < 4096) : s.grow.mask < 4096 := by
  unfold State.grow
  split
  · next hs =>
    have hs : s.size < 11 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.2
    have : 2 ^ (s.size + 2) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
    show 1 <<< (s.size + 2) - 1 < 4096
    rw [Nat.one_shiftLeft]
    omega
  · exact h

theorem sound_enter {rules : Rules} (hr : rules.goesOn = false) {size : Nat} {s : State} (hs : s.Sound size) {code : Nat}
    (first : UInt8) (hb : s.before = none → code < clearCode size)
    (hc : s.before ≠ none → Stands size (s.next + 1) code) (h12 : code < 4096) :
    ((s.enter rules code first).settle).Sound size := by
  obtain ⟨table, entry, next, width, mask, before⟩ := s
  obtain ⟨settled, least, most, room, small, older, stands⟩ := hs
  dsimp only at settled least most room small older stands hb hc
  subst settled
  unfold State.enter
  cases before with
  | none =>
    simp only [hr, Bool.false_eq_true, ite_false]
    generalize hg : State.grow _ = g
    obtain ⟨h1, h2, h3⟩ := hg ▸ grow_eq ⟨table, none, next, width, mask, none⟩
    have h4 := hg ▸ grow_mask (s := ⟨table, none, next, width, mask, none⟩) small
    clear hg
    obtain ⟨table', entry', next', width', mask', before'⟩ := g
    dsimp only at h1 h2 h3 h4
    subst h1 h2 h3
    refine ⟨rfl, least, most, room, h4, older, fun b f h => ?_⟩
    cases h
    exact .inl (hb rfl)
  | some p =>
    obtain ⟨b, f⟩ := p
    have hc := hc nofun
    simp only [hr, Bool.false_eq_true, ite_false]
    split
    · next hn =>
      generalize hg : State.grow _ = g
      obtain ⟨h1, h2, h3⟩ := hg ▸ grow_eq ⟨table, some ⟨b, first⟩, next + 1, width, mask, some (b, f)⟩
      have h4 := hg ▸ grow_mask (s := ⟨table, some ⟨b, first⟩, next + 1, width, mask, some (b, f)⟩) small
      clear hg
      obtain ⟨table', entry', next', width', mask', before'⟩ := g
      dsimp only at h1 h2 h3 h4
      subst h1 h2 h3
      show State.Sound size ⟨Table.enter table' (next + 1 - 1) ⟨b, first⟩, none, next + 1, width', mask', some (code, first)⟩
      rw [Nat.add_sub_cancel]
      refine ⟨rfl, by dsimp only; omega, hn, Table.size_enter table' room _, h4, fun c hc hc' => ?_, fun b' f' h => ?_⟩
      · dsimp only at hc' ⊢
        rw [Table.entry_enter table' room]
        split
        · next he => rw [he]; exact stands b f rfl
        · exact older c hc (by omega)
      · cases h
        exact hc
    · refine ⟨rfl, least, most, room, small, older, fun b' f' h => ?_⟩
      cases h
      rcases hc with hc | ⟨h1, h2⟩
      · exact .inl hc
      · exact .inr ⟨h1, show code < next by omega⟩

theorem readCode_le {width mask : Nat} {data : ByteArray} {pos code pos' : Nat}
    (h : readCode width mask data pos = .ok code pos') : code ≤ mask := by
  unfold readCode at h
  split at h <;> cases h
  exact Nat.and_le_right

theorem readCode_ne_error (width mask : Nat) (data : ByteArray) (pos : Nat) (e : Error) :
    readCode width mask data pos ≠ .error e := by
  unfold readCode
  intro h
  split at h <;> cases h
  next hn => exact number_ne_error _ _ _ _ hn

theorem next_sound {rules : Rules} (hr : rules.goesOn = false) {size : Nat} (hsize : size ≤ 11) {s : State}
    (hs : s.Sound size) (data : ByteArray) (pos : Nat) :
    next rules size s data pos ≠ .error .endlessSeries ∧
      ∀ p s' pos', next rules size s data pos = .ok (.more p s') pos' → s'.settle.Sound size := by
  unfold next
  have ⟨settled, least, most, room, small, older, stands⟩ := hs
  show Reader.bind _ _ data pos ≠ _ ∧ ∀ p s' pos', Reader.bind _ _ data pos = _ → _
  unfold Reader.bind
  cases hc : readCode (s.size + 1) s.mask data pos with
  | needsInput => exact ⟨nofun, nofun⟩
  | error e => exact absurd hc (readCode_ne_error _ _ _ _ _)
  | ok code pos' =>
    have hle := readCode_le hc
    dsimp only
    split
    · exact ⟨nofun, fun p s' pos' h => by cases h; exact sound_new hsize (Nat.le_trans least room)⟩
    next h1 =>
    split
    · exact ⟨nofun, nofun⟩
    next h2 =>
    cases hb : s.before with
    | none =>
      dsimp only
      split
      · next hv =>
        exact ⟨nofun, fun p s' pos' h => by
          cases h; exact sound_enter hr hs _ (fun _ => hv) (fun h => absurd hb h) (by omega)⟩
      · simp only [hr, Bool.false_and, Bool.false_eq_true, ite_false]
        exact ⟨nofun, nofun⟩
    | some old =>
      obtain ⟨b, f⟩ := old
      dsimp only
      simp only [hr, Bool.not_false, Bool.and_true, decide_eq_true_eq]
      split
      · exact ⟨nofun, nofun⟩
      next hn =>
      have hcode : Stands size (s.next + 1) code := by unfold Stands firstCode; omega
      have hv : ∃ value values, (if code < s.next then seriesOf s.table size places code []
          else seriesOf s.table size (places - 1) b [f]) = some (value :: values) := by
        split
        · refine seriesOf_some most older places code [] ?_ (by unfold places; omega)
          unfold Stands at hcode ⊢
          omega
        · have := stands b f hb
          refine seriesOf_some most older (places - 1) b [f] this ?_
          unfold Stands firstCode at this
          unfold places
          unfold firstCode at least
          omega
      obtain ⟨value, values, hv⟩ := hv
      rw [hv]
      exact ⟨nofun, fun p s' pos' h => by
        cases h; exact sound_enter hr hs _ (fun h => absurd (h.symm.trans hb) nofun) (fun _ => hcode) (by omega)⟩

/-- By these rules every code that is taken stands for a series that ends. -/
def SeriesEnd (rules : Rules) : Prop :=
  ∀ size data limits memory area, (decode size data limits rules memory area).ended ≠ .error .endlessSeries

/-- spec 062 FR2, FR7: a decoder that refuses codes without an entry finds a value for every other code: the bound on the steps
from an entry to the one before it is never reached. Those that go on have series without an end
(`Compression.Lzw.WrongTest.rules_that_go_on_are_refused`). -/
theorem no_series_is_endless {rules : Rules} (hr : rules.goesOn = false) (hm : rules.most ≤ 11) : SeriesEnd rules := by
  intro size data limits memory area
  cases ht : rules.takes size with
  | false => rw [code_size_comes_first ht]; nofun
  | true =>
  have hsize : size ≤ 11 := by
    unfold Rules.takes at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    omega
  have all : (decode size data limits rules memory).ended ≠ .error .endlessSeries := by
    rw [decode_taken ht]
    exact Format.decode_ne_error (lawful rules size memory) (I := State.Sound size)
      (sound_new hsize (size_start rules hsize memory)) (fun s _ data pos hs => next_sound hr hsize hs data pos) data limits
  cases area with
  | none => exact all
  | some n =>
    obtain ⟨less, more⟩ := an_image_has_its_area ht data limits memory n
    rcases Nat.lt_or_ge (decode size data limits rules memory).output.size n with h | h
    · rw [less h]; exact all
    · rw [(more h).1]; nofun

/-! ## Series that end -/

/-- That the series of a code has `count` codes, each before the last one with an entry that leads to the next, and the last one
a value. -/
inductive Ends (table : Table) (size : Nat) : (count code : Nat) → Prop where
  | value {code} : code < clearCode size → Ends table size 1 code
  | entry {count code} : clearCode size ≤ code → code < places → Ends table size count (table.entry code).before →
      Ends table size (count + 1) code

theorem Ends.unique {table : Table} {size count count' code : Nat} (h : Ends table size count code)
    (h' : Ends table size count' code) : count = count' := by
  induction h generalizing count' with
  | value hv => cases h' with
    | value => rfl
    | entry hc => omega
  | entry hc _ _ ih => cases h' with
    | value hv => omega
    | entry _ _ h' => rw [ih h']

/-- The codes of such a series are all different: one that came again would go on as it did before. -/
theorem Ends.codes {table : Table} {size count code : Nat} (h : Ends table size count code) :
    ∃ codes : List Nat, codes.length = count ∧ codes.Nodup ∧ ∀ c ∈ codes, (c < places ∨ c < clearCode size ∧ count = 1) ∧
      ∃ left ≤ count, Ends table size left c := by
  induction h with
  | @value code hv =>
    refine ⟨[code], rfl, List.pairwise_singleton _ _, fun c hc => ?_⟩
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨.inr ⟨hv, rfl⟩, 1, Nat.le_refl _, .value hv⟩
  | @entry count code hc hp h ih =>
    obtain ⟨codes, hl, hn, hall⟩ := ih
    refine ⟨code :: codes, by rw [List.length_cons, hl], List.nodup_cons.2 ⟨fun hm => ?_, hn⟩, fun c hm => ?_⟩
    · obtain ⟨_, left, hle, hleft⟩ := hall code hm
      have := hleft.unique (.entry hc hp h)
      omega
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨.inl hp, _, Nat.le_refl _, .entry hc hp h⟩
      · obtain ⟨hc', left, hle, hleft⟩ := hall c hm
        refine ⟨.inl ?_, left, by omega, hleft⟩
        rcases hc' with hc' | ⟨hc', _⟩ <;> omega

theorem Ends.count_le {table : Table} {size count code : Nat} (h : Ends table size count code) : count ≤ places := by
  obtain ⟨codes, hl, hn, hall⟩ := h.codes
  by_cases h1 : count = 1
  · rw [h1]; decide
  · have := hn.length_le_of_subset (l₂ := List.range places) fun c hc => List.mem_range.2 <| by
      rcases (hall c hc).1 with h | ⟨_, h⟩
      · exact h
      · exact absurd h h1
    rwa [hl, List.length_range] at this

theorem ends_of_seriesOf {table : Table} {size : Nat} {s : List UInt8} : ∀ {fuel code : Nat} {after : List UInt8},
    seriesOf table size fuel code after = some s → ∃ count, Ends table size count code
  | 0, _, _, h => by cases h
  | fuel + 1, code, after, h => by
    unfold seriesOf at h
    split at h
    · next hv => exact ⟨1, .value hv⟩
    split at h
    · next hv hp =>
      obtain ⟨count, hc⟩ := ends_of_seriesOf h
      exact ⟨count + 1, .entry (by omega) hp hc⟩
    · cases h

theorem seriesOf_of_ends {table : Table} {size count code : Nat} (h : Ends table size count code) :
    ∀ {fuel fuel' : Nat} (after : List UInt8), count ≤ fuel → count ≤ fuel' →
      seriesOf table size fuel code after = seriesOf table size fuel' code after := by
  induction h with
  | value hv =>
    intro fuel fuel' after h1 h2
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨fuel', rfl⟩ : ∃ n, fuel' = n + 1 := ⟨fuel' - 1, by omega⟩
    unfold seriesOf
    rw [ite_eq_left hv, ite_eq_left hv]
  | entry hc hp _ ih =>
    intro fuel fuel' after h1 h2
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨fuel', rfl⟩ : ∃ n, fuel' = n + 1 := ⟨fuel' - 1, by omega⟩
    have hv := Nat.not_lt.2 hc
    unfold seriesOf
    simp only [hv, hp, ite_true, ite_false]
    exact ih _ (by omega) (by omega)

/-- With fewer steps than it has codes a series has no result. -/
theorem seriesOf_short {table : Table} {size count code : Nat} (h : Ends table size count code) :
    ∀ {fuel : Nat} (after : List UInt8), fuel < count → seriesOf table size fuel code after = none := by
  induction h with
  | value => intro fuel after hf; obtain rfl : fuel = 0 := by omega
             rfl
  | entry hv hp _ ih =>
    intro fuel after hf
    cases fuel with
    | zero => rfl
    | succ fuel =>
      have hv := Nat.not_lt.2 hv
      unfold seriesOf
      simp only [hv, hp, ite_true, ite_false]
      exact ih _ (by omega)

/-- spec 062 FR2: a series that has an end has it after as many steps as there are places for codes. So when these are used up,
its codes lead to one another. -/
theorem a_series_ends_within_its_places {table : Table} {size fuel code : Nat} {after s : List UInt8}
    (h : seriesOf table size fuel code after = some s) : seriesOf table size places code after = some s := by
  obtain ⟨count, hc⟩ := ends_of_seriesOf h
  rcases Nat.lt_or_ge fuel count with hf | hf
  · rw [seriesOf_short hc after hf] at h; cases h
  · rw [← h]; exact seriesOf_of_ends hc after hc.count_le hf

/-! ## The table that a decoder begins with -/

/-- States that differ at most in what the table has for codes that do not stand for anything. -/
structure Alike (size : Nat) (s t : State) : Prop where
  sound : s.Sound size
  entry : s.entry = t.entry
  next : s.next = t.next
  width : s.size = t.size
  mask : s.mask = t.mask
  before : s.before = t.before
  room : t.next ≤ t.table.size
  same : ∀ c, firstCode size ≤ c → c < s.next → s.table.entry c = t.table.entry c

theorem alike_enter {rules : Rules} (hr : rules.goesOn = false) {size : Nat} {s t : State} (h : Alike size s t) (code : Nat)
    (first : UInt8) (hs : (s.enter rules code first).settle.Sound size) :
    Alike size (s.enter rules code first).settle (t.enter rules code first).settle := by
  obtain ⟨table, entry, next, width, mask, before⟩ := s
  obtain ⟨table', entry', next', width', mask', before'⟩ := t
  obtain ⟨⟨settled, least, most, room, _, _, _⟩, he, hn, hw, hm, hb, room', same⟩ := h
  dsimp only at settled least most room he hn hw hm hb room' same
  subst he hn hw hm hb settled
  -- The tables are the same up to the new entry when they get the same one.
  have entered (e : Entry) : ∀ c, firstCode size ≤ c → c < next + 1 →
      (Table.enter table (next + 1 - 1) e).entry c = (Table.enter table' (next + 1 - 1) e).entry c := by
    intro c hc hc'
    rw [Nat.add_sub_cancel, Table.entry_enter table room, Table.entry_enter table' room']
    split
    · rfl
    · exact same c hc (by omega)
  have grown (e : Entry) : next + 1 ≤ (Table.enter table' (next + 1 - 1) e).size := Table.size_enter table' room' e
  revert hs
  unfold State.enter State.grow State.settle
  cases before with
  | none =>
    simp only [hr, Bool.false_eq_true, ite_false]
    by_cases hg : (decide (mask < next) && decide (width < 11)) = true <;> simp only [hg, ite_true] <;>
      exact fun hs => ⟨hs, rfl, rfl, rfl, rfl, rfl, room', same⟩
  | some p =>
    simp only [hr, Bool.false_eq_true, ite_false]
    by_cases hn : next < 4096 <;> simp only [hn, ite_true, ite_false]
    · by_cases hg : (decide (mask < next + 1) && decide (width < 11)) = true <;> simp only [hg, ite_true] <;>
        exact fun hs => ⟨hs, rfl, rfl, rfl, rfl, rfl, grown _, entered _⟩
    · exact fun hs => ⟨hs, rfl, rfl, rfl, rfl, rfl, room', same⟩

theorem alike_new {size : Nat} (h : size ≤ 11) {table table' : Table} (ht : firstCode size ≤ table.size)
    (ht' : firstCode size ≤ table'.size) : Alike size (.new size table) (.new size table') :=
  ⟨sound_new h ht, rfl, rfl, rfl, rfl, rfl, ht',
    fun c hc hc' => absurd (show c < firstCode size from hc') (by omega)⟩

theorem alike_next {rules : Rules} (hr : rules.goesOn = false) {size : Nat} (hsize : size ≤ 11) {s t : State}
    (h : Alike size s t) (data : ByteArray) (pos : Nat) :
    Format.Same (fun s t => Alike size s.settle t.settle) (next rules size s data pos) (next rules size t data pos) := by
  have go := (next_sound hr hsize h.sound data pos).2
  revert go
  unfold next
  show (∀ p s' pos', Reader.bind _ _ data pos = _ → _) → Format.Same _ (Reader.bind _ _ data pos) (Reader.bind _ _ data pos)
  unfold Reader.bind
  rw [← h.width, ← h.mask]
  cases hc : readCode (s.size + 1) s.mask data pos with
  | needsInput => exact fun _ => .needsInput
  | error e => exact fun _ => .error e
  | ok code pos' =>
    have hle := readCode_le hc
    dsimp only
    split
    · exact fun _ => .more
        (alike_new hsize (Nat.le_trans h.sound.least h.sound.room) (Nat.le_trans (h.next ▸ h.sound.least) h.room))
    next h1 =>
    split
    · exact fun _ => .last _ _
    next h2 =>
    rw [← h.before, ← h.next]
    cases hb : s.before with
    | none =>
      dsimp only
      split
      · exact fun go => .more (alike_enter hr h code _ (go _ _ _ rfl))
      · simp only [hr, Bool.false_and, Bool.false_eq_true, ite_false]
        exact fun _ => .error _
    | some old =>
      obtain ⟨b, f⟩ := old
      dsimp only
      simp only [hr, Bool.not_false, Bool.and_true, decide_eq_true_eq]
      split
      · exact fun _ => .error _
      next hn =>
      have he : (if code < s.next then seriesOf s.table size places code [] else seriesOf s.table size (places - 1) b [f]) =
          if code < s.next then seriesOf t.table size places code [] else seriesOf t.table size (places - 1) b [f] := by
        split
        · exact seriesOf_same h.sound.older h.same _ _ _ (by unfold Stands firstCode; omega)
        · exact seriesOf_same h.sound.older h.same _ _ _ (h.sound.before b f hb)
      rw [← he]
      generalize (if code < s.next then _ else _ : Option (List UInt8)) = series
      rcases series with _ | _ | ⟨value, values⟩
      · exact fun _ => .error _
      · exact fun _ => .error _
      · exact fun go => .more (alike_enter hr h code _ (go _ _ _ rfl))

/-- By these rules an image decodes to the same whatever table the decoder begins with. -/
def ForgetsMemory (rules : Rules) : Prop :=
  ∀ size data limits memory area, decode size data limits rules memory area = decode size data limits rules #[] area

/-- spec 062 FR13: no decoder that refuses codes without an entry depends on the table that it begins with. Those that go on do
(`Compression.Lzw.WrongTest.rules_that_go_on_are_refused`). -/
theorem memory_is_not_seen {rules : Rules} (hr : rules.goesOn = false) (hm : rules.most ≤ 11) : ForgetsMemory rules := by
  intro size data limits memory area
  cases ht : rules.takes size with
  | false => rw [code_size_comes_first ht, code_size_comes_first ht]
  | true =>
  have hsize : size ≤ 11 := by
    unfold Rules.takes at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    omega
  have step s t (data : ByteArray) pos (h : Alike size s t) := (alike_next hr hsize h data pos).mono fun h =>
    And.intro (rfl : 0 = 0) h
  have start := alike_new hsize (size_start rules hsize memory) (size_start rules hsize #[])
  rw [decode_taken ht, decode_taken ht]
  cases area with
  | none =>
    exact Format.decode_simulation (lawful rules size memory) (lawful rules size #[]) (R := Alike size) start
      (fun s t _ data pos h => step s t data pos h) data limits
  | some n =>
    exact Format.decode_simulation (Format.lawful_upTo (lawful rules size memory) n)
      (Format.lawful_upTo (lawful rules size #[]) n) (R := Alike size) start
      (fun s t _ data pos h => Format.same_upTo (step s t data pos h) n) data limits

end Compression.Lzw
