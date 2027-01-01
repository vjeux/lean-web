import Compression.Encoders.Brotli.Stream
import Compression.Encoders.Brotli.WayLaws

/-!
# What Brotli's encoder has stays right when more input comes

Between two blocks the encoder keeps its trees and the commands that no meta-block has yet. With more input behind what there was both are as right as before, and the last copy may go on over the new bytes.
-/

namespace Compression.Encoders.Brotli

open Compression.Brotli (Past)

variable {input input' : ByteArray}

/-- An input that begins another one. -/
structure Begins (input input' : ByteArray) : Prop where
  size : input.size ≤ input'.size
  same : ∀ i < input.size, input'[i]! = input[i]!

theorem begins_append (input more : ByteArray) : Begins input (input ++ more) where
  size := by rw [ByteArray.size_append]; omega
  same := fun i h => getElem!_append_left more h

theorem Begins.extract (h : Begins input input') {a b : Nat} (hb : b ≤ input.size) : input'.extract a b = input.extract a b := by
  have := h.size
  refine ByteArray.ext_getElem ?_ fun i h1 h2 => ?_
  · rw [ByteArray.size_extract, ByteArray.size_extract]; omega
  · rw [ByteArray.size_extract] at h1 h2
    have e := h.same (a + i) (by omega)
    rw [getElem!_pos input' (a + i) (by omega), getElem!_pos input (a + i) (by omega)] at e
    rw [ByteArray.getElem_extract, ByteArray.getElem_extract]; exact e

/-! ## The trees -/

theorem Less.grow (h : Begins input input') {a b : Nat} (ha : a + 128 ≤ input.size) (hb : b + 128 ≤ input.size) (hl : Less input a b) : Less input' a b := by
  obtain ⟨k, hk, same, less⟩ := hl
  exact ⟨k, hk, fun j hj => by rw [h.same _ (by omega), h.same _ (by omega)]; exact same j hj, by rw [h.same _ (by omega), h.same _ (by omega)]; exact less⟩

theorem keyAt_grow (h : Begins input input') {p : Nat} (hp : p + 128 ≤ input.size) : keyAt input' p = keyAt input p := by
  unfold keyAt
  rw [h.same p (by omega), h.same (p + 1) (by omega), h.same (p + 2) (by omega), h.same (p + 3) (by omega)]

theorem Ordered.grow (h : Begins input input') {F F' : Array Nat} (same : ∀ i : Nat, F'[i]! = F[i]!) {key oldest prev : Nat} {lo hi : Option Nat} (o : Ordered input F key oldest prev lo hi)
    (hl : ∀ a, lo = some a → a + 128 ≤ input.size) (hh : ∀ a, hi = some a → a + 128 ≤ input.size) : Ordered input' F' key oldest prev lo hi := by
  induction o with
  | old h => exact .old h
  | @node p lo hi h1 h2 hk size h3 h4 _ _ ih1 ih2 =>
    refine .node ?_ ?_ (by rw [keyAt_grow h size]; exact hk) (Nat.le_trans size h.size) (by rw [same]; exact h3) (by rw [same]; exact h4) ?_ ?_
    · cases lo with
      | none => trivial
      | some a => exact Less.grow h (hl a rfl) size h1
    · cases hi with
      | none => trivial
      | some a => exact Less.grow h size (hh a rfl) h2
    · rw [same]; exact ih1 hl fun a ha => by cases ha; exact size
    · rw [same]; exact ih2 (fun a ha => by cases ha; exact size) hh

theorem hash_lt (a b c d : UInt8) {bits : Nat} (h : bits < 32) (h0 : 0 < bits) : hash bits a b c d < 2 ^ bits := by
  show (((a.toUInt32 ||| b.toUInt32 <<< 8 ||| c.toUInt32 <<< 16 ||| d.toUInt32 <<< 24) * 0x1E35A7BD) >>> (32 - bits).toUInt32).toNat < _
  generalize (a.toUInt32 ||| b.toUInt32 <<< 8 ||| c.toUInt32 <<< 16 ||| d.toUInt32 <<< 24) * 0x1E35A7BD = n
  rw [UInt32.toNat_shiftRight]
  have small : (32 - bits).toUInt32.toNat % 32 = 32 - bits := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat']
    have : (32 - bits) % 2 ^ 32 = 32 - bits := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le 32 bits) (by decide))
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  rw [small, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show bits + (32 - bits) = 32 by omega]
  exact UInt32.toNat_lt n

theorem getElem!_zeros {n i : Nat} : (Array.replicate n 0)[i]! = 0 := by
  by_cases h : i < (Array.replicate n 0).size
  · rw [getElem!_pos _ i h, Array.getElem_replicate]
  · rw [getElem!_neg _ i h]; rfl

/-- Trees with nothing in them are right anywhere. -/
theorem zeros_right {forest : Array Nat} {cur n : Nat} (hn : ∀ input p, keyAt input p < n) : Trees.Right { buckets := .replicate n 0, forest } input cur where
  buckets := fun input p => by dsimp only; rw [Array.size_replicate]; exact hn input p
  before := fun key _ => by dsimp only; rw [getElem!_zeros]; exact Nat.zero_le _
  ordered := fun key _ => by dsimp only; rw [getElem!_zeros]; exact .old (Nat.zero_le _)

theorem key_small (input : ByteArray) (p : Nat) : keyAt input p < 2 ^ 17 := hash_lt _ _ _ _ (by decide) (by decide)

theorem Trees.Good.reset {t : Trees} {c cur : Nat} (h : t.Good input c) : t.reset.Good input cur := ⟨zeros_right key_small, h.room⟩

/-- spec 062 FR17: with more input, and room for it, the trees are as right as before. -/
theorem Trees.Good.grow {t : Trees} {cur : Nat} (ht : t.Right input cur) (h : Begins input input') : (t.grow input'.size).Good input' cur := by
  have window : windowSize = 2 ^ 22 := rfl
  have grown : ∃ n, t.grow input'.size = { t with forest := t.forest ++ Array.replicate n 0 } ∧ 2 * min input'.size windowSize ≤ t.forest.size + n := by
    unfold Trees.grow
    dsimp only
    split
    · next hs => exact ⟨0, by simp, hs⟩
    · next hs => exact ⟨_, rfl, by omega⟩
  obtain ⟨n, e, room⟩ := grown
  rw [e]
  have same (i : Nat) : (t.forest ++ Array.replicate n 0)[i]! = t.forest[i]! := by
    simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.getElem?_replicate]
    split
    · rfl
    · next h => rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]; split <;> rfl
  exact {
    right := {
      buckets := ht.buckets
      before := ht.before
      ordered := fun key hk => (ht.ordered key hk).grow h same (fun _ h => by cases h) fun _ h => by cases h }
    room := fun q hq => by
      dsimp only
      rw [Array.size_append, Array.size_replicate]
      have small : q % windowSize < windowSize := Nat.mod_lt _ (by rw [window]; decide)
      have le := Nat.mod_le q windowSize
      omega }

/-! ## The commands -/

theorem Copied.grow (h : Begins input input') {pos distance symbol code copy : Nat} {past past' : Past} (hc : Copied input pos past distance symbol code copy past') (hs : pos + copy ≤ input.size) :
    Copied input' pos past distance symbol code copy past' := by
  cases hc with
  | string h1 h2 same =>
    have : distance ≤ pos := Nat.le_trans h2 (Nat.min_le_right _ _)
    exact .string h1 h2 fun k hk => by rw [h.same _ (by omega), h.same _ (by omega)]; exact same k hk
  | word h1 h2 found => exact .word h1 h2 (by rw [h.extract hs]; exact found)

/-- A command with a copy stays right. One without is the last one of a meta-block, and is written at once. -/
theorem Command.Right.grow (h : Begins input input') {c : Command} {p : DistanceParams} {pos : Nat} {past past' : Past} (hc : c.Right p input pos past past') (h0 : c.copy ≠ 0) :
    c.Right p input' pos past past' where
  symbol := hc.symbol
  code := hc.code
  insert := hc.insert
  size := Nat.le_trans hc.size h.size
  last := fun h => absurd h h0
  copied := fun h0 => by
    obtain ⟨distance, copied, rest⟩ := hc.copied h0
    exact ⟨distance, copied.grow h hc.size, rest⟩

/-- Every command of a list has a copy. -/
def Copies (commands : List Command) : Prop := ∀ c ∈ commands, 2 ≤ c.copy

theorem Commands.grow (h : Begins input input') {p : DistanceParams} {stop : Nat} {past' : Past} : ∀ {commands : List Command} {pos : Nat} {past : Past},
    Commands p input pos past commands stop past' → Copies commands → Commands p input' pos past commands stop past'
  | [], _, _, .none h, _ => .none h
  | c :: _, _, _, .cons hc hr, h2 => .cons (hc.grow h (by have := h2 c (.head _); omega)) (hr.grow h fun c hc => h2 c (.tail _ hc))

/-- What stands before the last command, and that command. -/
theorem Commands.split {p : DistanceParams} {stop : Nat} {past' : Past} {last : Command} : ∀ {commands : List Command} {pos : Nat} {past : Past}, Commands p input pos past (commands ++ [last]) stop past' →
    ∃ at_ past₁, Commands p input pos past commands at_ past₁ ∧ last.Right p input at_ past₁ past' ∧ at_ + last.insert + last.copy = stop
  | [], pos, past, h => by
    cases h with
    | cons h hr => cases hr with | none e => exact ⟨pos, past, .none rfl, h, e⟩
  | c :: commands, pos, past, h => by
    cases h with
    | cons h hr =>
      obtain ⟨at_, past₁, a, b, c⟩ := hr.split
      exact ⟨at_, past₁, .cons h a, b, c⟩

/-- The copy of a command that says the last distance, or one that is near enough, is a string from there, and more bytes that are the same make it longer. -/
theorem Copied.longer {pos distance symbol code copy count : Nat} {past past' : Past} (h : Copied input pos past distance symbol code copy past') (h0 : symbol = 0 → past.last = distance)
    (near : symbol < 16 ∨ distance = past'.last) (most : past'.last ≤ mostAt pos) (more : ∀ k < count, input[pos + copy + k]! = input[pos + copy + k - past'.last]!) :
    code = copy ∧ Copied input pos past distance symbol (code + count) (copy + count) past' := by
  cases h with
  | string h1 h2 same =>
    have last : (if symbol = 0 then past else ⟨distance, past.last, past.second, past.third⟩ : Past).last = distance := by
      split
      · next h => exact h0 h
      · rfl
    rw [last] at more
    refine ⟨rfl, .string h1 h2 fun k hk => ?_⟩
    by_cases hc : k < code
    · exact same k hc
    · have := more (k - code) (by omega)
      rwa [show pos + code + (k - code) = pos + k by omega] at this
  | word h16 h2 _ => omega

/-- What `extend` leaves. -/
structure Extended (input : ByteArray) (from_ : Nat) (first : Past) (stop : Nat) (c : Chosen) (past : Past) : Prop where
  commands : Commands {} input from_ first c.commands.toList stop past
  copies : Copies c.commands.toList
  last : c.last = past.toList
  insert : c.insert = 0
  size : stop ≤ input.size

/-- spec 062 FR17: `ExtendLastCommand`: the last copy goes on over the bytes that came since, and the command is right with them. -/
theorem extend_spec (h : Begins input input') {c : Chosen} {from_ : Nat} {first past : Past} (he : Extended input from_ first input.size c past) (hsize : input'.size < from_ + 2 ^ 24) :
    Extended input' from_ first (input.size + (extend input' input.size c).1) (extend input' input.size c).2 past := by
  have bigger := h.size
  have same : Extended input' from_ first (input.size + 0) c past := ⟨he.commands.grow h he.copies, he.copies, he.last, he.insert, by omega⟩
  unfold extend
  split
  · exact same
  · next last hb =>
    dsimp only
    split
    · next cond =>
      obtain ⟨cond, near⟩ := cond
      obtain ⟨before, hc⟩ := Array.back?_eq_some_iff.1 hb
      have list : c.commands.toList = before.toList ++ [last] := by rw [hc]; simp
      have commands := same.commands
      have copies := he.copies
      rw [list] at commands copies
      obtain ⟨at_, past₁, all, right, stop⟩ := commands.split
      have copy2 : 2 ≤ last.copy := copies last (by simp)
      obtain ⟨distance, copied, d1, d2, d3⟩ := right.copied (by omega)
      have code := Stands.code d3
      have bounds := copied.bounds
      have distance0 : c.last.headD 0 = past.last := by rw [he.last]; rfl
      rw [distance0] at near cond ⊢
      have place : input.size - last.copy = at_ + last.insert := by omega
      rw [place] at near
      have most : past.last ≤ mostAt (at_ + last.insert) := by unfold mostAt; rw [Nat.min_comm]; exact near
      have inside : mostAt (at_ + last.insert) ≤ at_ + last.insert := Nat.min_le_right _ _
      have ⟨m1, m2, m3, _⟩ := matchLength_spec (input := input') (i := input.size - past.last) (j := input.size) (input'.size - input.size) 0
      generalize matchLength input' (input.size - past.last) input.size (input'.size - input.size) 0 = count at *
      -- It is a string at the last distance.
      have ⟨string, longer⟩ := copied.longer (count := count)
        (fun h0 => by
          rw [h0] at d3
          have : past₁.special 0 = past₁.last := by unfold Past.special; simp [Gen.Brotli.specialDistances]
          rw [← this]; exact d3.1)
        (by
          by_cases h16 : last.distance < 16
          · exact .inl h16
          · have := code.2 (by omega)
            unfold shortCodes at cond
            exact .inr (by omega))
        most fun k hk => by
          rw [show at_ + last.insert + last.copy + k = input.size + k by omega, ← m3 k (Nat.zero_le _) hk]
          congr 1; omega
      have from_le := all.le
      have command : (last.longer count).Right {} input' at_ past₁ past := {
        symbol := ⟨decide (last.distance = 0), rfl, fun h => of_decide_eq_true h⟩
        code := ⟨by show 2 ≤ last.code + count; omega, by show last.code + count < 2118 + 2 ^ 24; omega⟩
        insert := right.insert
        size := by show at_ + last.insert + (last.copy + count) ≤ input'.size; omega
        last := fun h => by have h : last.copy + count = 0 := h; omega
        copied := fun _ => ⟨distance, longer, d1, d2, d3⟩ }
      have set : (c.commands.set! (c.commands.size - 1) (last.longer count)).toList = before.toList ++ [last.longer count] := by
        rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, hc]
        simp
      exact {
        commands := by
          dsimp only
          rw [set]
          exact Commands.append (.cons command (.none (by show at_ + last.insert + (last.copy + count) = _; omega))) all
        copies := by
          dsimp only
          rw [set]
          intro c' hc'
          rcases List.mem_append.1 hc' with hc' | hc'
          · exact copies c' (by simp [hc'])
          · rw [List.mem_singleton] at hc'
            subst hc'
            show 2 ≤ last.copy + count
            omega
        last := he.last
        insert := he.insert
        size := by omega }
    · exact same

end Compression.Encoders.Brotli
