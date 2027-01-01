import Compression.Encoders.Brotli.PlanLaws

/-!
# Every symbol that is written was counted

The histograms of a meta-block are made in a walk over its commands, and the commands are written in another one. Both go over the same blocks, so each symbol has a count in the code by which it is written.
-/

namespace Compression.Encoders.Brotli

variable {input : ByteArray}

/-! ## The encoder walks as the histograms do -/

/-- The type of every block that is still to come. -/
def Walk.Below (w : Walk) (types : Nat) : Prop := w.type < types ∧ ∀ p ∈ w.rest, p.1 < types ∧ 1 ≤ p.2

theorem Walk.next_remaining {w : Walk} {types : Nat} (h : w.Below types) (hr : 0 < w.remaining) : w.next.remaining + 1 = w.remaining ∧ w.next.Below types := by
  obtain ⟨type, left, rest⟩ := w
  obtain ⟨h1, h2⟩ := h
  unfold Walk.remaining at hr ⊢
  unfold Walk.next
  dsimp only at h1 h2 hr ⊢
  split
  · next h0 =>
    cases rest with
    | nil => simp at hr; omega
    | cons p rest =>
      obtain ⟨t, l⟩ := p
      have := h2 (t, l) (.head _)
      dsimp only at this ⊢
      refine ⟨by simp only [List.map_cons, List.sum_cons]; omega, this.1, fun p hp => h2 p (.tail _ hp)⟩
  · exact ⟨by dsimp only; omega, h1, h2⟩

/-- A category that can go on: it has codes for the switch to another block when there is one. -/
def Category.Ready (c : Category) : Prop := c.walk.rest ≠ [] → c.switches ≠ none

theorem Category.next_walk {c : Category} (h : c.Ready) : c.next.2.walk = c.walk.next ∧ c.next.2.Ready := by
  obtain ⟨switches, codes, ⟨type, left, rest⟩, before⟩ := c
  unfold Category.Ready at h ⊢
  unfold Category.next Walk.next
  dsimp only at h ⊢
  split
  · cases rest with
    | nil => exact ⟨rfl, h⟩
    | cons p rest =>
      obtain ⟨t, l⟩ := p
      cases switches with
      | none => exact absurd rfl (h (List.cons_ne_nil _ _))
      | some s => exact ⟨rfl, fun _ => by simp⟩
  · exact ⟨rfl, h⟩

/-- The walk after some symbols. -/
def Walk.after (w : Walk) : Nat → Walk
  | 0 => w
  | n + 1 => w.next.after n

theorem storeLiterals_walk {isText : Bool} {map : Array Nat} : ∀ (count pos : Nat) (c : Category) (b : Zlib.Bits), c.Ready →
    (storeLiterals input isText map count pos c b).1.walk = c.walk.after count ∧ (storeLiterals input isText map count pos c b).1.Ready
  | 0, _, _, _, h => ⟨rfl, h⟩
  | count + 1, pos, c, b, h => by
    have ⟨a, b'⟩ := c.next_walk h
    rw [storeLiterals_succ]
    have ⟨d, e⟩ := storeLiterals_walk (isText := isText) (map := map) count (pos + 1) c.next.2 (sendAll b (literalFields input isText map pos c)) b'
    exact ⟨by rw [d, a]; rfl, e⟩

/-! ## What the histograms have -/

/-- Each place has a histogram of as many symbols. -/
def Sized (all : Array Histogram) (count size : Nat) : Prop := all.size = count ∧ ∀ i < count, all[i]!.counts.size = size

/-- Histograms with more in them. -/
def More (a b : Array Histogram) : Prop := ∀ i s : Nat, a[i]!.counts[s]! ≠ 0 → b[i]!.counts[s]! ≠ 0

theorem More.refl (a : Array Histogram) : More a a := fun _ _ h => h
theorem More.trans {a b c : Array Histogram} (h : More a b) (h' : More b c) : More a c := fun i s hs => h' i s (h i s hs)

theorem count_spec {all : Array Histogram} {count size place symbol : Nat} (h : Sized all count size) (hp : place < count) (hs : symbol < size) :
    Sized (all.modify place (·.add symbol)) count size ∧ More all (all.modify place (·.add symbol)) ∧ (all.modify place (·.add symbol))[place]!.counts[symbol]! ≠ 0 := by
  have get (i : Nat) : (all.modify place (·.add symbol))[i]! = if place = i ∧ i < all.size then all[i]!.add symbol else all[i]! := getElem!_modify
  refine ⟨⟨by rw [Array.size_modify]; exact h.1, fun i hi => ?_⟩, fun i s hne => ?_, ?_⟩
  · rw [get]
    split
    · unfold Histogram.add; dsimp only; rw [Array.size_modify]; exact h.2 i hi
    · exact h.2 i hi
  · rw [get]
    split
    · rw [add_counts]; split
      · omega
      · exact hne
    · exact hne
  · rw [get, ite_eq_left ⟨rfl, by rw [h.1]; exact hp⟩, add_counts, ite_eq_left ⟨rfl, by rw [h.2 place hp]; exact hs⟩]
    omega

/-- A literal's context has six bits. -/
theorem contextAt_lt (isText : Bool) (pos : Nat) : contextAt input isText pos < 64 := by
  have t0 : ∀ i < 256, Gen.Brotli.lut0[i]!.toNat < 2 ^ 6 := below_all (by decide +kernel)
  have t1 : ∀ i < 256, Gen.Brotli.lut1[i]!.toNat < 2 ^ 6 := below_all (by decide +kernel)
  have t2 : ∀ i < 256, Gen.Brotli.lut2[i]!.toNat < 2 ^ 3 := below_all (by decide +kernel)
  have utf8 (a b : UInt8) : Gen.Brotli.UTF8 a b < 64 := Nat.or_lt_two_pow (t0 _ (UInt8.toNat_lt a)) (t1 _ (UInt8.toNat_lt b))
  have signed (a b : UInt8) : Gen.Brotli.Signed a b < 64 := by
    refine Nat.or_lt_two_pow (n := 6) ?_ (Nat.lt_trans (t2 _ (UInt8.toNat_lt b)) (by decide))
    have := t2 _ (UInt8.toNat_lt a)
    rw [Nat.shiftLeft_eq]; omega
  unfold contextAt
  dsimp only
  split
  · exact utf8 _ _
  · exact signed _ _

/-- Each literal of a stretch has a count, by the walk over the blocks. -/
def LiteralsIn (isText : Bool) (all : Array Histogram) (input : ByteArray) : (count pos : Nat) → Walk → Prop
  | 0, _, _ => True
  | count + 1, pos, w => all[64 * w.next.type + contextAt input isText pos]!.counts[input[pos]!.toNat]! ≠ 0 ∧ LiteralsIn isText all input count (pos + 1) w.next

theorem LiteralsIn.more {isText : Bool} {a b : Array Histogram} (h : More a b) : ∀ {count pos : Nat} {w : Walk}, LiteralsIn isText a input count pos w → LiteralsIn isText b input count pos w
  | 0, _, _, _ => trivial
  | _ + 1, _, _, hl => ⟨h _ _ hl.1, LiteralsIn.more h hl.2⟩

theorem countLiterals_spec {isText : Bool} {types : Nat} : ∀ (count pos : Nat) (w : Walk) (all : Array Histogram), Sized all (64 * types) 256 → w.Below types → count ≤ w.remaining →
    (countLiterals input isText count pos w all).1 = w.after count ∧ Sized (countLiterals input isText count pos w all).2 (64 * types) 256 ∧ More all (countLiterals input isText count pos w all).2 ∧
      LiteralsIn isText (countLiterals input isText count pos w all).2 input count pos w ∧ (w.after count).Below types ∧ (w.after count).remaining + count = w.remaining
  | 0, pos, w, all, h, hb, _ => ⟨rfl, h, .refl all, trivial, hb, rfl⟩
  | count + 1, pos, w, all, h, hb, hr => by
    have ⟨r1, r2⟩ := w.next_remaining hb (by omega)
    have small := contextAt_lt (input := input) isText pos
    have ⟨a, b, c⟩ := count_spec (place := 64 * w.next.type + contextAt input isText pos) (symbol := input[pos]!.toNat) h (by have := r2.1; omega) (UInt8.toNat_lt _)
    unfold countLiterals
    have ⟨d, e, f, g, i, j⟩ := countLiterals_spec (isText := isText) count (pos + 1) w.next _ a r2 (by omega)
    exact ⟨d, e, b.trans f, ⟨f _ _ c, g⟩, i, by show (w.next.after count).remaining + (count + 1) = _; omega⟩

/-! ## All commands -/

/-- What one command says has a count in the histograms, where the walks are. -/
structure CommandIn (isText : Bool) (input : ByteArray) (all : Counts) (c : Command) (pos : Nat) (l m d : Walk) : Prop where
  command : all.ofCommands[m.next.type]!.counts[c.symbol]! ≠ 0
  literals : LiteralsIn isText all.ofLiterals input c.insert pos l
  distance : c.hasDistance = true → all.ofDistances[4 * d.next.type + c.distanceContext]!.counts[c.distance]! ≠ 0

/-- The same for each command, with the walks that the ones before it leave. -/
def CommandsIn (isText : Bool) (input : ByteArray) (all : Counts) : List Command → (pos : Nat) → (l m d : Walk) → Prop
  | [], _, _, _, _ => True
  | c :: rest, pos, l, m, d => CommandIn isText input all c pos l m d ∧
      CommandsIn isText input all rest (pos + c.insert + c.copy) (l.after c.insert) m.next (if c.hasDistance then d.next else d)

/-- The histograms of the three categories have the sizes that they begin with. -/
structure CountsSized (c : Counts) (tl tc td : Nat) : Prop where
  literals : Sized c.ofLiterals (64 * tl) 256
  commands : Sized c.ofCommands tc 704
  distances : Sized c.ofDistances (4 * td) 544

structure CountsMore (a b : Counts) : Prop where
  literals : More a.ofLiterals b.ofLiterals
  commands : More a.ofCommands b.ofCommands
  distances : More a.ofDistances b.ofDistances

theorem distanceContext_lt (c : Command) : c.distanceContext < 4 := by
  unfold Command.distanceContext
  dsimp only
  split
  · next h => rw [Bool.and_eq_true, decide_eq_true_eq] at h; omega
  · decide

/-- spec 062 FR17: `BrotliBuildHistogramsWithContext`: each symbol of each command has a count where its block and its context lead. -/
theorem countCommands_spec {isText : Bool} {tl tc td : Nat} : ∀ (commands : List Command) (pos : Nat) (c : Counts), CountsSized c tl tc td → c.literals.Below tl → c.commands.Below tc → c.distances.Below td →
    (∀ x ∈ commands, x.symbol < 704 ∧ (x.hasDistance = true → x.distance < 544)) → (commands.map (·.insert)).sum ≤ c.literals.remaining → commands.length ≤ c.commands.remaining →
    (commands.map (·.distances)).sum ≤ c.distances.remaining →
    CountsSized (countCommands input isText commands pos c) tl tc td ∧ CountsMore c (countCommands input isText commands pos c) ∧
      CommandsIn isText input (countCommands input isText commands pos c) commands pos c.literals c.commands c.distances
  | [], _, c, h, _, _, _, _, _, _, _ => ⟨h, ⟨.refl _, .refl _, .refl _⟩, trivial⟩
  | x :: rest, pos, ⟨literals, commands, distances, ofLiterals, ofCommands, ofDistances⟩, h, hl, hc, hd, hx, hL, hC, hD => by
    rw [List.map_cons, List.sum_cons] at hL hD
    rw [List.length_cons] at hC
    dsimp only at hl hc hd hL hC hD
    have own := hx x (.head _)
    have ⟨c1, c2⟩ := commands.next_remaining hc (by omega)
    have ⟨m1, m2, m3⟩ := count_spec (place := commands.next.type) (symbol := x.symbol) h.commands c2.1 own.1
    have ⟨l1, l2, l3, l4, l5, l6⟩ := countLiterals_spec (input := input) (isText := isText) x.insert pos literals ofLiterals h.literals hl (by omega)
    have sizes := h.distances
    dsimp only at m1 m2 m3 l1 l2 l3 l4 sizes
    unfold countCommands
    dsimp only
    generalize countLiterals input isText x.insert pos literals ofLiterals = counted at l1 l2 l3 l4 ⊢
    obtain ⟨literals', ofLiterals'⟩ := counted
    dsimp only at l1 l2 l3 l4 ⊢
    subst l1
    by_cases hasD : x.hasDistance = true
    · have one : x.distances = 1 := by unfold Command.distances; rw [hasD]; rfl
      rw [one] at hD
      have ⟨d1, d2⟩ := distances.next_remaining hd (by omega)
      have small := distanceContext_lt x
      have ⟨n1, n2, n3⟩ := count_spec (place := 4 * distances.next.type + x.distanceContext) (symbol := x.distance) sizes (by have := d2.1; omega) (own.2 hasD)
      rw [ite_eq_left hasD]
      have ⟨i1, i2, i3⟩ := countCommands_spec (isText := isText) rest (pos + x.insert + x.copy)
        { literals := literals.after x.insert, commands := commands.next, distances := distances.next, ofLiterals := ofLiterals', ofCommands := ofCommands.modify commands.next.type (·.add x.symbol)
          ofDistances := ofDistances.modify (4 * distances.next.type + x.distanceContext) (·.add x.distance) }
        ⟨l2, m1, n1⟩ l5 c2 d2 (fun y hy => hx y (.tail _ hy)) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      generalize countCommands input isText rest _ _ = all at i1 i2 i3 ⊢
      refine ⟨i1, ⟨l3.trans i2.literals, m2.trans i2.commands, n2.trans i2.distances⟩, ⟨i2.commands _ _ m3, l4.more i2.literals, fun _ => i2.distances _ _ n3⟩, ?_⟩
      rw [ite_eq_left hasD]; exact i3
    · have zero : x.distances = 0 := by unfold Command.distances; exact ite_eq_right hasD
      rw [zero] at hD
      rw [ite_eq_right hasD]
      have ⟨i1, i2, i3⟩ := countCommands_spec (isText := isText) rest (pos + x.insert + x.copy)
        { literals := literals.after x.insert, commands := commands.next, distances, ofLiterals := ofLiterals', ofCommands := ofCommands.modify commands.next.type (·.add x.symbol), ofDistances }
        ⟨l2, m1, sizes⟩ l5 c2 hd (fun y hy => hx y (.tail _ hy)) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      generalize countCommands input isText rest _ _ = all at i1 i2 i3 ⊢
      refine ⟨i1, ⟨l3.trans i2.literals, m2.trans i2.commands, i2.distances⟩, ⟨i2.commands _ _ m3, l4.more i2.literals, fun h => absurd h hasD⟩, ?_⟩
      rw [ite_eq_right hasD]; exact i3

/-! ## The plan has all of it -/

/-- What a plan makes of the histograms: where a histogram has a symbol, the code that its type and context lead to has it too. -/
structure PlanHas (plan : Plan) (all : Counts) (size : Nat) : Prop where
  literals : ∀ i < 64 * plan.literals.types, ∀ s < 256, all.ofLiterals[i]!.counts[s]! ≠ 0 → plan.literalMap[i]! < plan.ofLiterals.size ∧ plan.ofLiterals[plan.literalMap[i]!]![s]! ≠ 0
  commands : ∀ i < plan.commands.types, ∀ s < 704, all.ofCommands[i]!.counts[s]! ≠ 0 → i < plan.ofCommands.size ∧ plan.ofCommands[i]![s]! ≠ 0
  distances : ∀ i < 4 * plan.distances.types, ∀ s < size, all.ofDistances[i]!.counts[s]! ≠ 0 → plan.distanceMap[i]! < plan.ofDistances.size ∧ plan.ofDistances[plan.distanceMap[i]!]![s]! ≠ 0

theorem literalsCounted_of {isText : Bool} {plan : Plan} {all : Counts} {size : Nat} (h : PlanHas plan all size) : ∀ {count pos : Nat} {c : Category}, c.Ready → c.walk.Below plan.literals.types →
    count ≤ c.walk.remaining → LiteralsIn isText all.ofLiterals input count pos c.walk → LiteralsCounted isText plan input count pos c
  | 0, _, _, _, _, _, _ => trivial
  | count + 1, pos, c, hr, hb, hn, hl => by
    have ⟨w1, w2⟩ := c.next_walk hr
    have ⟨r1, r2⟩ := c.walk.next_remaining hb (by omega)
    have small := contextAt_lt (input := input) isText pos
    obtain ⟨l1, l2⟩ := hl
    unfold LiteralsCounted
    dsimp only
    rw [w1]
    have ⟨a, b⟩ := h.literals (64 * c.walk.next.type + contextAt input isText pos) (by have := r2.1; omega) input[pos]!.toNat (UInt8.toNat_lt _) l1
    exact ⟨r2.1, a, b, literalsCounted_of h w2 (by rw [w1]; exact r2) (by rw [w1]; omega) (by rw [w1]; exact l2)⟩

theorem storeCommand_walks {isText : Bool} {plan : Plan} {pos : Nat} {e : Encoder} {b : Zlib.Bits} {c : Command} (hl : e.literals.Ready) (hc : e.commands.Ready) (hd : e.distances.Ready) :
    (storeCommand input isText plan pos e b c).1.literals.walk = e.literals.walk.after c.insert ∧ (storeCommand input isText plan pos e b c).1.literals.Ready ∧
    (storeCommand input isText plan pos e b c).1.commands.walk = e.commands.walk.next ∧ (storeCommand input isText plan pos e b c).1.commands.Ready ∧
    (storeCommand input isText plan pos e b c).1.distances.walk = (if c.hasDistance then e.distances.walk.next else e.distances.walk) ∧ (storeCommand input isText plan pos e b c).1.distances.Ready := by
  rw [storeCommand_eq]
  have ⟨c1, c2⟩ := e.commands.next_walk hc
  have ⟨d1, d2⟩ := e.distances.next_walk hd
  have ⟨l1, l2⟩ := storeLiterals_walk (input := input) (isText := isText) (map := plan.literalMap) c.insert pos e.literals (sendAll b (lengthFields c e)) hl
  unfold afterDistance
  by_cases h : c.hasDistance = true
  · rw [ite_eq_left h, ite_eq_left h]; exact ⟨l1, l2, c1, c2, d1, d2⟩
  · rw [ite_eq_right h, ite_eq_right h]; exact ⟨l1, l2, c1, c2, rfl, hd⟩

/-- spec 062 FR17: whatever the commands say is in the codes of the plan by which the encoder writes it. -/
theorem allCounted_of {isText : Bool} {p : DistanceParams} {plan : Plan} {all : Counts} (h : PlanHas plan all p.alphabet) : ∀ (commands : List Command) (pos : Nat) (e : Encoder) (b : Zlib.Bits),
    e.literals.Ready → e.commands.Ready → e.distances.Ready → e.literals.walk.Below plan.literals.types → e.commands.walk.Below plan.commands.types → e.distances.walk.Below plan.distances.types →
    (∀ x ∈ commands, x.symbol < 704 ∧ (x.hasDistance = true → x.distance < p.alphabet)) → (commands.map (·.insert)).sum ≤ e.literals.walk.remaining → commands.length ≤ e.commands.walk.remaining →
    (commands.map (·.distances)).sum ≤ e.distances.walk.remaining → CommandsIn isText input all commands pos e.literals.walk e.commands.walk e.distances.walk →
    AllCounted isText p plan input commands pos e b
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | x :: rest, pos, e, b, rl, rc, rd, hl, hc, hd, hx, hL, hC, hD, hin => by
    rw [List.map_cons, List.sum_cons] at hL hD
    rw [List.length_cons] at hC
    have own := hx x (.head _)
    obtain ⟨i1, i2⟩ := hin
    have ⟨c1, c2⟩ := e.commands.walk.next_remaining hc (by omega)
    have ⟨w1, w2⟩ := e.commands.next_walk rc
    have ⟨v1, v2⟩ := e.distances.next_walk rd
    have ⟨s1, s2, s3, s4, s5, s6⟩ := storeCommand_walks (input := input) (isText := isText) (plan := plan) (pos := pos) (b := b) (c := x) rl rc rd
    have afterL : ∀ (n : Nat) (w : Walk), w.Below plan.literals.types → n ≤ w.remaining → (w.after n).Below plan.literals.types ∧ (w.after n).remaining + n = w.remaining := by
      intro n
      induction n with
      | zero => intro w hw _; exact ⟨hw, rfl⟩
      | succ n ih =>
        intro w hw hn
        have ⟨a, b⟩ := w.next_remaining hw (by omega)
        have ⟨c, d⟩ := ih w.next b (by omega)
        exact ⟨c, by show (w.next.after n).remaining + (n + 1) = _; omega⟩
    have ⟨l1, l2⟩ := afterL x.insert e.literals.walk hl (by omega)
    refine ⟨{ command := ?_, literals := literalsCounted_of h rl hl (by omega) i1.literals, distance := fun hasD => ?_ }, ?_⟩
    · rw [w1]; exact h.commands _ c2.1 _ own.1 i1.command
    · have one : x.distances = 1 := by unfold Command.distances; rw [hasD]; rfl
      have ⟨d1, d2⟩ := e.distances.walk.next_remaining hd (by omega)
      have small := distanceContext_lt x
      rw [v1]
      exact h.distances _ (by have := d2.1; omega) _ (own.2 hasD) (i1.distance hasD)
    · refine allCounted_of h rest _ _ _ s2 s4 s6 (by rw [s1]; exact l1) (by rw [s3]; exact c2) ?_ (fun y hy => hx y (.tail _ hy)) (by rw [s1]; omega) (by rw [s3]; omega) ?_ (by rw [s1, s3, s5]; exact i2)
      · rw [s5]
        by_cases hasD : x.hasDistance = true
        · have one : x.distances = 1 := by unfold Command.distances; rw [hasD]; rfl
          rw [ite_eq_left hasD]; exact (e.distances.walk.next_remaining hd (by omega)).2
        · rw [ite_eq_right hasD]; exact hd
      · rw [s5]
        by_cases hasD : x.hasDistance = true
        · have one : x.distances = 1 := by unfold Command.distances; rw [hasD]; rfl
          have := (e.distances.walk.next_remaining hd (by omega)).1
          rw [ite_eq_left hasD]; omega
        · rw [ite_eq_right hasD]; omega

/-! ## The plan of a meta-block -/

theorem getElem!_map {α β : Type} [Inhabited α] [Inhabited β] {a : Array α} {f : α → β} {i : Nat} (h : i < a.size) : (a.map f)[i]! = f a[i]! := by
  rw [getElem!_pos _ i (by simpa using h), Array.getElem_map, getElem!_pos a i h]

theorem sized_empty {count size : Nat} : Sized (Array.replicate count (Histogram.empty size)) count size := by
  refine ⟨Array.size_replicate .., fun i hi => ?_⟩
  rw [getElem!_pos _ i (by rw [Array.size_replicate]; exact hi), Array.getElem_replicate]
  unfold Histogram.empty; dsimp only; rw [Array.size_replicate]

/-- The walk over right blocks has all symbols, and its types are those of the blocks. -/
theorem walk_right {b : Blocks} {symbols : Nat} (h : b.Right symbols) : b.walk.Below b.types ∧ b.walk.remaining = symbols := by
  unfold Blocks.walk
  by_cases h1 : b.types = 1
  · rcases h.one h1 with ⟨h2, h3⟩ | h2
    · rw [h2, h1]; exact ⟨⟨Nat.one_pos, fun p hp => absurd hp List.not_mem_nil⟩, by rw [h3]; rfl⟩
    · rw [h2, h1]; exact ⟨⟨Nat.one_pos, fun p hp => absurd hp List.not_mem_nil⟩, rfl⟩
  · obtain ⟨length, rest, h2, _, _, follow, _, total⟩ := h.several (by have := h.some_; omega)
    rw [h2]
    have all : ∀ (l : List (Nat × Nat)) (last : Nat), Follow b.types last l → ∀ p ∈ l, p.1 < b.types ∧ 1 ≤ p.2 := by
      intro l
      induction l with
      | nil => intro _ _ p hp; exact absurd hp List.not_mem_nil
      | cons q l ih =>
        intro last hf p hp
        obtain ⟨t, m⟩ := q
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨hf.1, hf.2.2.1⟩
        · exact ih t hf.2.2.2.2 p hp
    exact ⟨⟨h.some_, all rest 0 follow⟩, total⟩

theorem literalsOf_size {input : ByteArray} : ∀ (commands : List Command) (pos : Nat) (all : Array Nat), (plan.literalsOf input commands pos all).size = all.size + (commands.map (·.insert)).sum
  | [], _, _ => rfl
  | c :: rest, pos, all => by
    unfold plan.literalsOf
    rw [literalsOf_size rest]
    have pushes : ∀ (n : Nat) (all : Array Nat), ((List.range n).foldl (fun all k => all.push input[pos + k]!.toNat) all).size = all.size + n := by
      intro n
      induction n with
      | zero => intro all; rfl
      | succ n ih => intro all; rw [List.range_succ, List.foldl_append]; show (Array.push _ _).size = _; rw [Array.size_push, ih]; omega
    rw [pushes, List.map_cons, List.sum_cons]; omega

/-- spec 062 FR17: whatever a meta-block's commands are, its plan is one that a header can say, and every symbol of theirs is in the code by which it is written. -/
theorem plan_spec {input : ByteArray} {start : Nat} {isText : Bool} {p : DistanceParams} {commands : List Command} (hL : (commands.map (·.insert)).sum ≤ 2 ^ 24) (hC : commands.length ≤ 2 ^ 24)
    (ha : p.alphabet ≤ 544) (hx : ∀ x ∈ commands, x.symbol < 704 ∧ (x.hasDistance = true → x.distance < p.alphabet)) :
    (plan input start isText p commands).Right (commands.map (·.insert)).sum commands.length (commands.map (·.distances)).sum ∧
      ∃ all : Counts, PlanHas (plan input start isText p commands) all p.alphabet ∧
        CommandsIn isText input all commands start (plan input start isText p commands).literals.walk (plan input start isText p commands).commands.walk (plan input start isText p commands).distances.walk := by
  have distances : ((commands.filter (·.hasDistance)).map (·.distance)).toArray.size = (commands.map (·.distances)).sum := by
    rw [List.size_toArray, List.length_map]
    clear hL hC hx
    induction commands with
    | nil => rfl
    | cons c rest ih =>
      rw [List.map_cons, List.sum_cons]
      unfold Command.distances
      by_cases h : c.hasDistance = true
      · rw [List.filter_cons_of_pos h, List.length_cons, ite_eq_left h, ih]; unfold Command.distances; omega
      · rw [List.filter_cons_of_neg h, ite_eq_right h, ih]; unfold Command.distances; omega
  have fewer : (commands.map (·.distances)).sum ≤ commands.length := by
    rw [← distances, List.size_toArray, List.length_map]; exact List.length_filter_le _ _
  have literalsSize : (plan.literalsOf input commands start #[]).size = (commands.map (·.insert)).sum := by rw [literalsOf_size]; exact Nat.zero_add _
  have r1 := split_right (s := ofLiterals) (data := plan.literalsOf input commands start #[]) (by omega)
  have r2 := split_right (s := ofCommands) (data := (commands.map (·.symbol)).toArray) (by simpa using hC)
  have r3 := split_right (s := ofDistances) (data := ((commands.filter (·.hasDistance)).map (·.distance)).toArray) (by omega)
  rw [literalsSize] at r1
  rw [List.size_toArray, List.length_map] at r2
  rw [distances] at r3
  unfold plan
  dsimp only
  generalize split ofLiterals _ = ofL at *
  generalize split ofCommands _ = ofC at *
  generalize split ofDistances _ = ofD at *
  have ⟨w1, w2⟩ := walk_right r1
  have ⟨w3, w4⟩ := walk_right r2
  have ⟨w5, w6⟩ := walk_right r3
  have counted := countCommands_spec (input := input) (isText := isText) (tl := ofL.types) (tc := ofC.types) (td := ofD.types) commands start
    { literals := ofL.walk, commands := ofC.walk, distances := ofD.walk, ofLiterals := .replicate (64 * ofL.types) (.empty 256), ofCommands := .replicate ofC.types (.empty 704)
      ofDistances := .replicate (4 * ofD.types) (.empty 544) }
    ⟨sized_empty, sized_empty, sized_empty⟩ w1 w3 w5 (fun x h => ⟨(hx x h).1, fun hd => by have := (hx x h).2 hd; omega⟩) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  unfold histograms
  generalize countCommands input isText commands start _ = all at counted ⊢
  obtain ⟨sized, _, inside⟩ := counted
  have t1 := r1.some_
  have t3 := r3.some_
  have ⟨a1, a2, a3, a4, a5⟩ := cluster_spec (all := all.ofLiterals) (size := 256) (by have := sized.literals.1; omega) (fun i hi => sized.literals.2 i (by have := sized.literals.1; omega))
  have ⟨b1, b2, b3, b4, b5⟩ := cluster_spec (all := all.ofDistances) (size := 544) (by have := sized.distances.1; omega) (fun i hi => sized.distances.2 i (by have := sized.distances.1; omega))
  generalize cluster all.ofLiterals = cl at *
  generalize cluster all.ofDistances = cd at *
  obtain ⟨l, literalMap⟩ := cl
  obtain ⟨d, distanceMap⟩ := cd
  dsimp only at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 inside ⊢
  have inMap {m : Array Nat} {n i : Nat} (h : ∀ v ∈ m.toList, v < n) (hi : i < m.size) : m[i]! < n := h _ (by simpa using getElem!_mem hi)
  refine ⟨{
      literals := r1, commands := r2, distances := r3, literalMap := a1.trans sized.literals.1, distanceMap := b1.trans sized.distances.1
      someLiterals := by rw [Array.size_map]; exact a2, someDistances := by rw [Array.size_map]; exact b2
      eachLiteral := by rw [Array.size_map]; exact ⟨a3, a4⟩, eachDistance := by rw [Array.size_map]; exact ⟨b3, b4⟩
      ofCommands := by rw [Array.size_map]; exact sized.commands.1 }, all, ?_, inside⟩
  exact {
    literals := fun i hi s hs hne => by
      have hi : i < all.ofLiterals.size := by rw [sized.literals.1]; exact hi
      have small := inMap a3 (show i < literalMap.size by omega)
      dsimp only
      rw [Array.size_map, getElem!_map small]
      exact ⟨small, (smoothed_keeps _ _).2 s (a5 i hi s hs hne)⟩
    commands := fun i hi s hs hne => by
      have hi : i < all.ofCommands.size := by rw [sized.commands.1]; exact hi
      dsimp only
      rw [Array.size_map, getElem!_map hi]
      exact ⟨hi, (smoothed_keeps _ _).2 s hne⟩
    distances := fun i hi s hs hne => by
      have hi : i < all.ofDistances.size := by rw [sized.distances.1]; exact hi
      have small := inMap b3 (show i < distanceMap.size by omega)
      dsimp only
      rw [Array.size_map, getElem!_map small]
      exact ⟨small, (smoothed_keeps _ _).2 s (b5 i hi s (by omega) hne)⟩ }

end Compression.Encoders.Brotli
