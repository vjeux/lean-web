import Compression.Encoders.Brotli.WordsLaws
import Compression.Encoders.Brotli.Zopfli

/-!
# The commands that Brotli's encoder chooses give its input

`backward_references_hq.c` looks for the cheapest way through a block. What it takes each time is one of several right commands, so nothing here is about costs: every place of the block has a command that ends there and begins where
another one ends, or nothing leads to it.

The file, at the commit of Firefox that `external.toml` has:
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/backward_references_hq.c>.
-/

namespace Compression.Encoders.Brotli

open Compression.Brotli (Past findWord findWord_builtIn transform?)

variable {input : ByteArray}

/-! ## What was found at each place -/

def AllFound (input : ByteArray) (start : Nat) (found : Array (List Match)) : Prop := ∀ i, ∀ f ∈ found[i]!, MatchRight input (start + i) f

theorem getElem!_push {α : Type} [Inhabited α] {a : Array α} {i : Nat} {v : α} : (a.push v)[i]! = if i = a.size then v else a[i]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

theorem getElem!_append_nils {a : Array (List Match)} {n i : Nat} : (a ++ Array.replicate n ([] : List Match))[i]! = a[i]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.getElem?_replicate]
  split
  · rfl
  · next h => rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]; split <;> rfl

/-! What `findMatches` is for no step and for one more. The equations that Lean makes by itself take it too long. -/

theorem findMatches_zero {d : Dictionary} {size start stop depth pos : Nat} {t : Trees} {found : Array (List Match)} : findMatches d input size start stop depth 0 pos t found = (t, found) := rfl

theorem findMatches_succ {d : Dictionary} {size start stop depth fuel pos : Nat} {t : Trees} {found : Array (List Match)} : findMatches d input size start stop depth (fuel + 1) pos t found =
    if size ≤ pos + 3 then (t, found)
    else
      let (t, own) := findAll t d input (start + pos) (size - pos) depth
      match own.back? with
      | none => findMatches d input size start stop depth fuel (pos + 1) t (found.push [])
      | some f =>
        if longest < f.length then
          findMatches d input size start stop depth fuel (pos + f.length) (t.putRange input (start + pos + 1) (min (start + pos + f.length) stop) depth)
            (found.push [f] ++ Array.replicate (f.length - 1) [])
        else findMatches d input size start stop depth fuel (pos + 1) t (found.push own.toList) := rfl

theorem findMatches_spec {d : Dictionary} (hd : d.Right) {size start stop depth : Nat} (hs : start + size = input.size)
    (hstop : stop = if treeLength ≤ size then start + size - treeLength + 1 else start) :
    ∀ (fuel pos : Nat) (t : Trees) (found : Array (List Match)), found.size = pos → AllFound input start found → t.Good input (min (start + pos) (start + size - 127)) →
      (findMatches d input size start stop depth fuel pos t found).1.Good input (start + size - 127) ∧ AllFound input start (findMatches d input size start stop depth fuel pos t found).2 := by
  have h128 : treeLength = 128 := rfl
  have h325 : longest = 325 := rfl
  intro fuel
  induction fuel with
  | zero =>
    intro pos t found _ hf ht
    rw [findMatches_zero]
    exact ⟨ht.later (Nat.min_le_right _ _), hf⟩
  | succ fuel ih =>
    intro pos t found hp hf ht
    rw [findMatches_succ]
    split
    · exact ⟨ht.later (Nat.min_le_right _ _), hf⟩
    · next h3 =>
      have ⟨a, b⟩ := findAll_spec (depth := depth) hd ht (Nat.min_le_left _ _) (show start + pos + (size - pos) ≤ input.size by omega) (by omega)
      generalize findAll t d input (start + pos) (size - pos) depth = r at a b ⊢
      obtain ⟨t', own⟩ := r
      dsimp only at a b ⊢
      have b := b.later (show _ ≤ min (start + (pos + 1)) (start + size - 127) by split <;> omega)
      split
      · refine ih (pos + 1) t' _ (by simp [hp]) (fun i f hf' => ?_) b
        rw [getElem!_push] at hf'
        split at hf'
        · exact absurd hf' List.not_mem_nil
        · exact hf i f hf'
      · next f he =>
        have right := a f (by
          have := Array.mem_of_back? he
          exact this)
        split
        · next long =>
          have len : 1 ≤ f.length := by omega
          refine ih (pos + f.length) _ _ ?_ (fun i g hg => ?_) ?_
          · rw [Array.size_append, Array.size_push, Array.size_replicate]; omega
          · rw [getElem!_append_nils, getElem!_push] at hg
            split at hg
            · next hi => rw [List.mem_singleton] at hg; subst hg; rw [hi, hp]; exact right
            · exact hf i g hg
          · refine (b.putRange (start := start + pos + 1) (stop := min (start + pos + f.length) stop) (by omega) fun h => ?_).later ?_
            · rw [hstop] at h ⊢; split at h <;> (split <;> omega)
            · rw [hstop]; split <;> (split <;> omega)
        · refine ih (pos + 1) t' _ (by simp [hp]) (fun i g hg => ?_) b
          rw [getElem!_push] at hg
          split at hg
          · next hi => rw [hi, hp]; exact a g (by simpa using hg)
          · exact hf i g hg

/-! ## Nodes and ways -/

/-- The last distances as the encoder keeps them. -/
def _root_.Compression.Brotli.Past.toList (p : Past) : List Nat := [p.last, p.second, p.third, p.fourth]

/-- spec 062 FR17: the short codes stand for the same distances on both sides (RFC 7932 §4). -/
theorem special_eq (past : Past) {code : Nat} (h : code < 16) : past.special code = (shortDistance past.toList code).toNat := by
  have small : ∀ code < 16, (Gen.Brotli.specialDistances[code]!).1 < 4 := by decide
  have := small code h
  unfold Past.special shortDistance
  generalize Gen.Brotli.specialDistances[code]! = s at *
  obtain ⟨which, more⟩ := s
  dsimp only at this ⊢
  match which, this with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- A node whose command is right where its literals begin. -/
structure NodeRight (input : ByteArray) (pos : Nat) (past past' : Past) (n : Node) : Prop where
  two : 2 ≤ n.copy
  size : pos + n.insert + n.copy ≤ input.size
  some_ : 1 ≤ n.distance
  copied : Copied input (pos + n.insert) past n.distance n.distanceCode n.code n.copy past'
  short : n.short ≤ 16 ∧ (n.short ≠ 0 → past.special (n.short - 1) = n.distance)

/-- Whether the distance of a node goes to the last ones, as `ComputeDistanceShortcut` sees it, when its command ends at `stop`. -/
abbrev Node.Pushes (n : Node) (stop : Nat) : Prop := n.distance + n.copy ≤ stop ∧ n.distance ≤ mostBackward ∧ 0 < n.distanceCode

theorem NodeRight.pushes {pos : Nat} {past past' : Past} {n : Node} (h : NodeRight input pos past past' n) :
    past' = if n.Pushes (pos + n.insert + n.copy) then ⟨n.distance, past.last, past.second, past.third⟩ else past := by
  have most : mostAt (pos + n.insert) = min mostBackward (pos + n.insert) := rfl
  have all : ∀ {distance symbol code copy : Nat}, Copied input (pos + n.insert) past distance symbol code copy past' →
      past' = if distance + copy ≤ pos + n.insert + copy ∧ distance ≤ mostBackward ∧ 0 < symbol then ⟨distance, past.last, past.second, past.third⟩ else past := by
    intro distance symbol code copy copied
    cases copied with
    | string h1 h2 _ =>
      by_cases h0 : symbol = 0
      · rw [ite_eq_left h0, ite_eq_right (by omega)]
      · rw [ite_eq_right h0, ite_eq_left (by omega)]
    | word h16 h2 _ => rw [ite_eq_right (by omega)]
  exact all h.copied

/-- The way to a place: nodes that lead there from the beginning of the block, each a right command behind the one before it, with the last distances that they leave. Each place on it has its shortcut. -/
inductive Way (input : ByteArray) (start : Nat) (first : Past) (nodes : Array Node) : (pos : Nat) → (past : Past) → Prop where
  | zero (h : nodes[0]!.shortcut = 0) : Way input start first nodes 0 first
  | step {s i : Nat} {past past' : Past} (h : Way input start first nodes s past) (right : NodeRight input (start + s) past past' nodes[i]!) (hi : i = s + nodes[i]!.insert + nodes[i]!.copy)
      (short : nodes[i]!.shortcut = if nodes[i]!.Pushes (start + i) then i else nodes[s]!.shortcut) : Way input start first nodes i past'

/-- A way needs only the places up to its end. -/
theorem Way.frame {start : Nat} {first past : Past} {nodes nodes' : Array Node} {pos : Nat} (h : Way input start first nodes pos past) (same : ∀ j ≤ pos, nodes'[j]! = nodes[j]!) :
    Way input start first nodes' pos past := by
  induction h with
  | zero h => exact .zero (by rw [same 0 (Nat.le_refl 0)]; exact h)
  | @step s i past past' _ right hi short ih =>
    have := right.two
    have e := same i (Nat.le_refl i)
    exact .step (ih fun j hj => same j (by omega)) (by rw [e]; exact right) (by rw [e]; exact hi) (by rw [e, same s (by omega)]; exact short)

/-- spec 062 FR17: `ComputeDistanceCache` gives the last distances behind a way, by its shortcuts. -/
theorem Way.last {start : Nat} {first past : Past} {nodes : Array Node} {pos : Nat} (h : Way input start first nodes pos past) : ∀ fuel ≤ 4, lastDistances nodes first.toList fuel pos = past.toList.take fuel := by
  induction h with
  | zero h =>
    intro fuel _
    cases fuel with
    | zero => rfl
    | succ fuel => unfold lastDistances; dsimp only; rw [h, ite_eq_left rfl]
  | @step s i past past' _ right hi short ih =>
    intro fuel hf
    have two := right.two
    cases fuel with
    | zero => rfl
    | succ fuel =>
      have push := right.pushes
      rw [show start + s + nodes[i]!.insert + nodes[i]!.copy = start + i by omega] at push
      by_cases hp : nodes[i]!.Pushes (start + i)
      · rw [ite_eq_left hp] at push short
        unfold lastDistances
        dsimp only
        rw [short, ite_eq_right (by omega), show i - nodes[i]!.copy - nodes[i]!.insert = s by omega, ih fuel (by omega), push]
        rcases (by omega : fuel = 0 ∨ fuel = 1 ∨ fuel = 2 ∨ fuel = 3) with rfl | rfl | rfl | rfl <;> rfl
      · rw [ite_eq_right hp] at push short
        have := ih (fuel + 1) hf
        unfold lastDistances at this ⊢
        rw [short, push]; exact this

/-- Nothing leads to a place. -/
def Node.Unreached (n : Node) : Prop := n.copy = 1 ∧ n.insert = 0

/-- The nodes when the places below `upto` were looked at: each has a way to it, or nothing leads there; and what leads to another place begins at one of those. -/
structure Filled (input : ByteArray) (start size : Nat) (first : Past) (nodes : Array Node) (upto : Nat) : Prop where
  sizes : nodes.size = size + 1
  done : ∀ i < upto, i ≤ size → nodes[i]!.Unreached ∨ ∃ past, Way input start first nodes i past
  ahead : ∀ i, upto ≤ i → i ≤ size → nodes[i]!.Unreached ∨ i = 0 ∨ ∃ s past past', s < upto ∧ Way input start first nodes s past ∧ NodeRight input (start + s) past past' nodes[i]! ∧
    i = s + nodes[i]!.insert + nodes[i]!.copy

/-- Places where a command can begin. -/
def StartsRight (input : ByteArray) (start : Nat) (first : Past) (nodes : Array Node) (upto : Nat) (starts : List Start) : Prop :=
  ∀ s ∈ starts, s.pos < upto ∧ ∃ past, Way input start first nodes s.pos past ∧ s.last = past.toList

theorem mem_push {starts : List Start} {s t : Start} (h : t ∈ push starts s) : t = s ∨ t ∈ starts := by
  have go : ∀ l : List Start, t ∈ push.insert s l → t = s ∨ t ∈ l := by
    intro l
    induction l with
    | nil => intro h; unfold push.insert at h; rw [List.mem_singleton] at h; exact .inl h
    | cons u l ih =>
      intro h
      unfold push.insert at h
      split at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (.head _)
        · rcases ih h with h | h
          · exact .inl h
          · exact .inr (.tail _ h)
      · rcases List.mem_cons.1 h with h | h
        · exact .inl h
        · exact .inr h
  rcases go _ h with h | h
  · exact .inl h
  · exact .inr (List.mem_of_mem_take h)

theorem StartsRight.frame {start upto upto' : Nat} {first : Past} {nodes nodes' : Array Node} {starts : List Start} (h : StartsRight input start first nodes upto starts) (hu : upto ≤ upto')
    (same : ∀ j < upto, nodes'[j]! = nodes[j]!) : StartsRight input start first nodes' upto' starts := fun s hs => by
  have ⟨a, past, b, c⟩ := h s hs
  exact ⟨by omega, past, b.frame fun j hj => same j (by omega), c⟩

/-- `EvaluateNode`: the place has its shortcut then, and a command may begin there when it has a way. -/
theorem evaluate_spec {m : Model} {start size pos : Nat} {first : Past} {starts : List Start} {nodes : Array Node} (h : Filled input start size first nodes pos) (hp : pos ≤ size)
    (hk : StartsRight input start first nodes pos starts) : Filled input start size first (evaluate start first.toList m pos starts nodes).2 (pos + 1) ∧
      StartsRight input start first (evaluate start first.toList m pos starts nodes).2 (pos + 1) (evaluate start first.toList m pos starts nodes).1 := by
  have sizes := h.sizes
  unfold evaluate
  dsimp only
  generalize hsc : (if pos = 0 then 0 else if nodes[pos]!.distance + nodes[pos]!.copy ≤ start + pos ∧ nodes[pos]!.distance ≤ mostBackward ∧ 0 < nodes[pos]!.distanceCode then pos else
    nodes[pos - nodes[pos]!.copy - nodes[pos]!.insert]!.shortcut) = shortcut
  have others (j : Nat) (hj : j ≠ pos) : (nodes.modify pos ({ · with shortcut := shortcut }))[j]! = nodes[j]! := by rw [getElem!_modify, ite_eq_right fun h => hj h.1.symm]
  have own : (nodes.modify pos ({ · with shortcut := shortcut }))[pos]! = { nodes[pos]! with shortcut := shortcut } := by rw [getElem!_modify, ite_eq_left ⟨rfl, by omega⟩]
  have size' : (nodes.modify pos ({ · with shortcut := shortcut })).size = size + 1 := by rw [Array.size_modify]; exact sizes
  generalize nodes.modify pos ({ · with shortcut := shortcut }) = nodes' at *
  have waysStay {s : Nat} {past : Past} (hs : s < pos) (w : Way input start first nodes s past) : Way input start first nodes' s past := w.frame fun j hj => others j (by omega)
  have here : (pos = 0 ∨ nodes[pos]!.copy ≠ 1) → ∃ past, Way input start first nodes' pos past := by
    intro hr
    by_cases h0 : pos = 0
    · subst h0
      exact ⟨first, .zero (by rw [own]; dsimp only; rw [← hsc, ite_eq_left rfl])⟩
    · rcases h.ahead pos (Nat.le_refl _) hp with un | h0' | ⟨s, past, past', s1, s2, s3, s4⟩
      · rcases hr with hr | hr
        · exact absurd hr h0
        · exact absurd un.1 hr
      · exact absurd h0' h0
      · refine ⟨past', .step (waysStay s1 s2) (by rw [own]; exact ⟨s3.two, s3.size, s3.some_, s3.copied, s3.short⟩) (by rw [own]; exact s4) ?_⟩
        rw [own, others s (by omega)]
        show shortcut = if nodes[pos]!.Pushes (start + pos) then pos else nodes[s]!.shortcut
        rw [← hsc, ite_eq_right h0, show pos - nodes[pos]!.copy - nodes[pos]!.insert = s by omega]
  have filled : Filled input start size first nodes' (pos + 1) := {
    sizes := size'
    done := fun i hi hi' => by
      by_cases he : i = pos
      · subst he
        by_cases hr : i = 0 ∨ nodes[i]!.copy ≠ 1
        · exact .inr (here hr)
        · have hr : i ≠ 0 ∧ nodes[i]!.copy = 1 := by omega
          rcases h.ahead i (Nat.le_refl _) hp with un | h0' | ⟨_, _, _, _, _, s3, _⟩
          · exact .inl (by rw [own]; exact un)
          · exact absurd h0' hr.1
          · have := s3.two; omega
      · rcases h.done i (by omega) hi' with un | ⟨past, w⟩
        · exact .inl (by rw [others i he]; exact un)
        · exact .inr ⟨past, waysStay (by omega) w⟩
    ahead := fun i hi hi' => by
      rw [others i (by omega)]
      rcases h.ahead i (by omega) hi' with un | h0 | ⟨s, past, past', s1, s2, s3, s4⟩
      · exact .inl un
      · exact .inr (.inl h0)
      · exact .inr (.inr ⟨s, past, past', by omega, waysStay s1 s2, s3, s4⟩) }
  have old : StartsRight input start first nodes' (pos + 1) starts := hk.frame (by omega) fun j hj => others j (by omega)
  split
  · next hc =>
    obtain ⟨past, w⟩ := here hc.1
    refine ⟨filled, fun t ht => ?_⟩
    rcases mem_push ht with rfl | ht
    · refine ⟨Nat.lt_succ_self _, past, w, ?_⟩
      dsimp only
      rw [w.last 4 (Nat.le_refl 4)]
      rfl
    · exact old t ht
  · exact ⟨filled, old⟩

/-! ## All commands that begin at a place -/

/-- Nodes whose places up to one stay, and behind it each may get a right node that begins a command at a place before it. -/
structure Grown (input : ByteArray) (start size : Nat) (first : Past) (upto : Nat) (nodes nodes' : Array Node) : Prop where
  filled : Filled input start size first nodes' upto
  same : ∀ j < upto, nodes'[j]! = nodes[j]!

theorem Grown.refl {start size upto : Nat} {first : Past} {nodes : Array Node} (h : Filled input start size first nodes upto) : Grown input start size first upto nodes nodes := ⟨h, fun _ _ => rfl⟩

theorem Grown.trans {start size upto : Nat} {first : Past} {a b c : Array Node} (h : Grown input start size first upto a b) (h' : Grown input start size first upto b c) :
    Grown input start size first upto a c := ⟨h'.filled, fun j hj => (h'.same j hj).trans (h.same j hj)⟩

/-- `UpdateZopfliNode` with a right node. -/
theorem update_spec {start size upto reached pos length : Nat} {first : Past} {nodes : Array Node} {n : Node} (h : Filled input start size first nodes upto) (hp : upto ≤ pos + length)
    (hs : pos + length ≤ size) {s : Nat} {past past' : Past} (h1 : s < upto) (w : Way input start first nodes s past) (right : NodeRight input (start + s) past past' n)
    (hn : pos + length = s + n.insert + n.copy) : Grown input start size first upto nodes (update nodes reached pos length n).1 := by
  unfold update
  split
  · dsimp only
    have sizes := h.sizes
    have own : (nodes.set! (pos + length) n)[pos + length]! = n := by
      rw [Array.set!_eq_setIfInBounds, getElem!_pos _ _ (by rw [Array.size_setIfInBounds]; omega)]; simp
    have others (j : Nat) (hj : j ≠ pos + length) : (nodes.set! (pos + length) n)[j]! = nodes[j]! := by
      simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm hj)]
    have size' : (nodes.set! (pos + length) n).size = size + 1 := by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact sizes
    generalize nodes.set! (pos + length) n = nodes' at *
    have stay {s : Nat} {past : Past} (hs : s < upto) (w : Way input start first nodes s past) : Way input start first nodes' s past := w.frame fun j hj => others j (by omega)
    refine ⟨{ sizes := size', done := fun i hi hi' => ?_, ahead := fun i hi hi' => ?_ }, fun j hj => others j (by omega)⟩
    · rcases h.done i hi hi' with un | ⟨past, w⟩
      · exact .inl (by rw [others i (by omega)]; exact un)
      · exact .inr ⟨past, stay hi w⟩
    · by_cases he : i = pos + length
      · subst he
        rw [own]
        exact .inr (.inr ⟨s, past, past', h1, stay h1 w, right, hn⟩)
      · rw [others i he]
        rcases h.ahead i hi hi' with un | h0 | ⟨s, past, past', s1, s2, s3, s4⟩
        · exact .inl un
        · exact .inr (.inl h0)
        · exact .inr (.inr ⟨s, past, past', s1, stay s1 s2, s3, s4⟩)
  · exact .refl h

/-- Several nodes one after the other. -/
theorem grown_foldl {α : Type} {start size upto : Nat} {first : Past} {nodes : Array Node} {step : Array Node × Nat → α → Array Node × Nat} : ∀ (l : List α) (s : Array Node × Nat),
    Grown input start size first upto nodes s.1 → (∀ a ∈ l, ∀ s : Array Node × Nat, Grown input start size first upto nodes s.1 → Grown input start size first upto s.1 (step s a).1) →
    Grown input start size first upto nodes (l.foldl step s).1
  | [], _, h, _ => h
  | a :: l, s, h, hs => grown_foldl l _ (h.trans (hs a (.head _) s h)) fun b hb => hs b (.tail _ hb)

/-- spec 062 FR17: what the loops of `UpdateNodes` over the short codes lead to are right commands: the strings at the last distances. -/
theorem tryShort_spec {size start pos inscode : Nat} {first : Past} {m : Model} {s : Start} {base : Float32} (hs : start + size = input.size) (hp : pos ≤ size) (hsp : s.pos ≤ pos)
    {past : Past} (hl : s.last = past.toList) : ∀ (left code best : Nat) (nodes : Array Node) (reached : Nat), code + left = 16 → 1 ≤ best → Filled input start size first nodes (pos + 1) →
      Way input start first nodes s.pos past → Grown input start size first (pos + 1) nodes (tryShort input size start pos m s inscode base left code best nodes reached).1 := by
  intro left
  induction left with
  | zero => intro code best nodes reached _ _ h _; unfold tryShort; exact .refl h
  | succ left ih =>
    intro code best nodes reached hc hb h w
    unfold tryShort
    dsimp only
    split
    · exact .refl h
    · split
      · exact .refl h
      · split
        · exact ih (code + 1) best nodes reached (by omega) hb h w
        · next h1 =>
          split
          · exact ih (code + 1) best nodes reached (by omega) hb h w
          · have special := special_eq past (show code < 16 by omega)
            rw [hl] at h1 ⊢
            generalize shortDistance past.toList code = backward at *
            simp only [not_or, Int.not_le, Nat.not_lt] at h1
            obtain ⟨h1, h2⟩ := h1
            have most : mostAt (start + pos) = min mostBackward (start + pos) := rfl
            have pos1 : 1 ≤ backward.toNat := by omega
            have ⟨m1, m2, m3, _⟩ := matchLength_spec (input := input) (i := start + pos - backward.toNat) (j := start + pos) (size - pos) 0
            generalize matchLength input (start + pos - backward.toNat) (start + pos) (size - pos) 0 = length at *
            have grown := grown_foldl (input := input) (start := start) (size := size) (upto := pos + 1) (first := first)
              (step := fun (nodes, reached) k =>
                let l := best + 1 + k
                let copycode := copyCode l
                let symbol := combine inscode copycode (code = 0)
                let cost := (if symbol < 128 then base else base + m.distances[code]!.toFloat32) + (Gen.Brotli.copyLengths[copycode]!).2.toUInt32.toFloat32 + m.commands[symbol]!.toFloat32
                update nodes reached pos l { copy := l, code := l, distance := backward.toNat, short := code + 1, insert := pos - s.pos, cost, shortcut := 0 })
              (List.range (length - best)) (nodes, reached) (.refl h) fun k hk r hr => by
                rw [List.mem_range] at hk
                have ahead : Way input start first r.1 s.pos past := w.frame fun j hj => hr.same j (by omega)
                refine update_spec hr.filled (by omega) (by omega) (show s.pos < pos + 1 by omega) ahead
                  (past' := if code = 0 then past else ⟨backward.toNat, past.last, past.second, past.third⟩) ?_ (by dsimp only; omega)
                have at_ : start + s.pos + (pos - s.pos) = start + pos := by omega
                refine { two := by dsimp only; omega, size := by dsimp only; omega, some_ := pos1, copied := ?_, short := ⟨by dsimp only; omega, fun _ => special⟩ }
                show Copied input (start + s.pos + (pos - s.pos)) past backward.toNat (if code + 1 = 0 then backward.toNat + shortCodes - 1 else code + 1 - 1) (best + 1 + k) (best + 1 + k) _
                rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, at_]
                refine .string pos1 (by omega) fun j hj => ?_
                rw [← m3 j (Nat.zero_le _) (by omega)]
                congr 1; omega
            generalize (List.range (length - best)).foldl _ (nodes, reached) = r at grown ⊢
            refine grown.trans (ih (code + 1) (max best length) r.1 r.2 (by omega) (by omega) grown.filled (w.frame fun j hj => grown.same j (by omega)))

/-- spec 062 FR17: what the loop of `UpdateNodes` over what was found leads to are right commands: each string, or a part of it, and each word as a whole. -/
theorem tryFound_spec {p : DistanceParams} {size start pos inscode : Nat} {first : Past} {m : Model} {s : Start} {base : Float32} (hs : start + size = input.size) (hsp : s.pos ≤ pos)
    {past : Past} : ∀ (found : List Match) (length : Nat) (nodes : Array Node) (reached : Nat), (∀ f ∈ found, MatchRight input (start + pos) f) → 2 ≤ length →
      Filled input start size first nodes (pos + 1) → Way input start first nodes s.pos past →
      Grown input start size first (pos + 1) nodes (tryFound p start pos m s inscode base found length nodes reached).1 := by
  intro found
  induction found with
  | nil => intro length nodes reached _ _ h _; unfold tryFound; exact .refl h
  | cons f found ih =>
    intro length nodes reached hf hl h w
    unfold tryFound
    dsimp only
    have right := hf f (.head _)
    have most : mostAt (start + pos) = min mostBackward (start + pos) := rfl
    have at_ : start + s.pos + (pos - s.pos) = start + pos := by omega
    generalize hlen : (if length < f.length ∧ (min (start + pos) mostBackward < f.distance ∨ longest < f.length) then f.length else length) = from_
    have grown := grown_foldl (input := input) (start := start) (size := size) (upto := pos + 1) (first := first)
      (step := fun (nodes, reached) k =>
        let l := from_ + k
        let code := if min (start + pos) mostBackward < f.distance then f.code else l
        let copycode := copyCode code
        let symbol := combine inscode copycode false
        let cost := base + ((encodeDistance p (f.distance + shortCodes - 1)).2.1).toUInt32.toFloat32 + m.distances[(encodeDistance p (f.distance + shortCodes - 1)).1]!.toFloat32 +
          (Gen.Brotli.copyLengths[copycode]!).2.toUInt32.toFloat32 + m.commands[symbol]!.toFloat32
        update nodes reached pos l { copy := l, code, distance := f.distance, short := 0, insert := pos - s.pos, cost, shortcut := 0 })
      (List.range (f.length + 1 - from_)) (nodes, reached) (.refl h) fun k hk r hr => by
        rw [List.mem_range] at hk
        have big : 2 ≤ from_ := by rw [← hlen]; split <;> omega
        have ahead : Way input start first r.1 s.pos past := w.frame fun j hj => hr.same j (by omega)
        have hr := hr.filled
        rcases right with str | ⟨distance, l, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩
        · have size := str.size
          have near : ¬min (start + pos) mostBackward < f.distance := by have := str.most; omega
          dsimp only
          rw [ite_eq_right near]
          refine update_spec hr (by omega) (by omega) (show s.pos < pos + 1 by omega) ahead (past' := ⟨f.distance, past.last, past.second, past.third⟩) ?_ (by dsimp only; omega)
          refine { two := by dsimp only; omega, size := by dsimp only; omega, some_ := str.some_, copied := ?_, short := ⟨Nat.zero_le _, fun h => absurd rfl h⟩ }
          show Copied input (start + s.pos + (pos - s.pos)) past f.distance (if (0 : Nat) = 0 then f.distance + shortCodes - 1 else 0 - 1) (from_ + k) (from_ + k) _
          rw [ite_eq_left rfl, at_]
          have some_ := str.some_
          have never : ¬f.distance + shortCodes - 1 = 0 := by unfold shortCodes; omega
          have := Copied.string (past := past) (symbol := f.distance + shortCodes - 1) (copy := from_ + k) str.some_ str.most fun j hj => str.same j (by omega)
          rwa [ite_eq_right never] at this
        · have far : min (start + pos) mostBackward < f.distance := by omega
          -- A word is taken as a whole, for `length` was no more than its own.
          have k0 : from_ + k = f.length := by
            rw [← hlen] at hk ⊢
            split at hk
            · next h => rw [ite_eq_left h]; omega
            · next h => rw [ite_eq_right h]; have : ¬length < f.length := fun h' => h ⟨h', .inl far⟩; omega
          dsimp only
          rw [ite_eq_left far, k0]
          refine update_spec hr (by omega) (by omega) (show s.pos < pos + 1 by omega) ahead (past' := past) ?_ (by dsimp only; omega)
          refine { two := by dsimp only; omega, size := by dsimp only; omega, some_ := by dsimp only; omega, copied := ?_, short := ⟨Nat.zero_le _, fun h => absurd rfl h⟩ }
          show Copied input (start + s.pos + (pos - s.pos)) past f.distance (if (0 : Nat) = 0 then f.distance + shortCodes - 1 else 0 - 1) f.code f.length _
          rw [ite_eq_left rfl, at_]
          refine .word (by unfold shortCodes; omega) (by omega) ?_
          rw [show f.distance - mostAt (start + pos) - 1 = distance by omega, w2, ← w3, w4.extract (by omega)]
    generalize (List.range (f.length + 1 - from_)).foldl _ (nodes, reached) = r at grown ⊢
    have big : 2 ≤ max from_ (f.length + 1) := by have : 2 ≤ from_ := by { rw [← hlen]; split <;> omega }; omega
    exact grown.trans (ih _ r.1 r.2 (fun g hg => hf g (.tail _ hg)) big grown.filled (w.frame fun j hj => grown.same j (by omega)))

theorem leastCopy_le {nodes : Array Node} {size pos : Nat} : ∀ (fuel : Nat) (cost : Float32) (length bucket next : Nat), length ≤ leastCopy nodes size pos fuel cost length bucket next
  | 0, _, _, _, _ => Nat.le_refl _
  | fuel + 1, cost, length, bucket, next => by
    unfold leastCopy
    split
    · dsimp only
      split
      · exact Nat.le_trans (Nat.le_succ _) (leastCopy_le fuel _ _ _ _)
      · exact Nat.le_trans (Nat.le_succ _) (leastCopy_le fuel _ _ _ _)
    · exact Nat.le_refl _

/-- spec 062 FR17: `UpdateNodes`: a place has its way then, and each command that begins there is right. -/
theorem updateNodes_spec {p : DistanceParams} {size start pos : Nat} {first : Past} {m : Model} {found : List Match} {starts : List Start} {nodes : Array Node} (hs : start + size = input.size)
    (hp : pos ≤ size) (hf : ∀ f ∈ found, MatchRight input (start + pos) f) (h : Filled input start size first nodes pos) (hk : StartsRight input start first nodes pos starts) :
    Filled input start size first (updateNodes p input size start first.toList m pos found starts nodes).2.2 (pos + 1) ∧
      StartsRight input start first (updateNodes p input size start first.toList m pos found starts nodes).2.2 (pos + 1) (updateNodes p input size start first.toList m pos found starts nodes).2.1 := by
  have ⟨e1, e2⟩ := evaluate_spec (m := m) h hp hk
  unfold updateNodes
  generalize evaluate start first.toList m pos starts nodes = s at *
  obtain ⟨starts', nodes'⟩ := s
  dsimp only at e1 e2 ⊢
  have least := leastCopy_le (nodes := nodes') (size := size) (pos := pos) (size + 1) ((starts'.headD default).cost + m.leastCommand + m.between (starts'.headD default).pos pos) 2 4 10
  generalize leastCopy nodes' size pos (size + 1) _ 2 4 10 = length at *
  have all : ∀ (l : List Start) (s : Array Node × Nat × Nat), Grown input start size first (pos + 1) nodes' s.1 → (∀ t ∈ l, t ∈ starts') →
      Grown input start size first (pos + 1) nodes' (l.foldl (fun (nodes, reached, k) s =>
        let inscode := insertCode (pos - s.pos)
        let base := s.more + (Gen.Brotli.insertLengths[inscode]!).2.toUInt32.toFloat32 + m.between 0 pos
        let (nodes, reached) := tryShort input size start pos m s inscode base 16 0 (length - 1) nodes reached
        let (nodes, reached) := if k < 2 then tryFound p start pos m s inscode base found length nodes reached else (nodes, reached)
        (nodes, reached, k + 1)) s).1 := by
    intro l
    induction l with
    | nil => intro s hg _; exact hg
    | cons t l ih =>
      intro s hg ht
      rw [List.foldl_cons]
      refine ih _ ?_ fun u hu => ht u (.tail _ hu)
      obtain ⟨nodes₁, reached, k⟩ := s
      dsimp only at hg ⊢
      have ⟨t1, past, t2, t3⟩ := e2 t (ht t (.head _))
      have w1 : Way input start first nodes₁ t.pos past := t2.frame fun j hj => hg.same j (by omega)
      have g1 := tryShort_spec (m := m) (base := t.more + (Gen.Brotli.insertLengths[insertCode (pos - t.pos)]!).2.toUInt32.toFloat32 + m.between 0 pos) (inscode := insertCode (pos - t.pos)) hs hp (by omega) t3 16 0
        (length - 1) nodes₁ reached rfl (by omega) hg.filled w1
      generalize tryShort input size start pos m t _ _ 16 0 (length - 1) nodes₁ reached = r at g1 ⊢
      obtain ⟨nodes₂, reached₂⟩ := r
      dsimp only at g1 ⊢
      have w2 : Way input start first nodes₂ t.pos past := w1.frame fun j hj => g1.same j (by omega)
      split
      · have g2 := tryFound_spec (p := p) (m := m) (base := t.more + (Gen.Brotli.insertLengths[insertCode (pos - t.pos)]!).2.toUInt32.toFloat32 + m.between 0 pos) (inscode := insertCode (pos - t.pos)) hs
          (by omega) found length nodes₂ reached₂ hf least g1.filled w2
        exact (hg.trans g1).trans g2
      · exact hg.trans g1
  have g := all (starts'.take candidates) (nodes', 0, 0) (.refl e1) fun t ht => List.mem_of_mem_take ht
  generalize (starts'.take candidates).foldl _ (nodes', 0, 0) = r at g ⊢
  exact ⟨g.filled, e2.frame (Nat.le_refl _) g.same⟩

/-- How many places are left out behind one (`BROTLI_LONG_COPY_QUICK_STEP`, and a string longer than `longest`). -/
def leftOut (reached : Nat) (found : List Match) : Nat :=
  let skip := if reached < 16384 then 0 else reached
  (match found with
    | [f] => if longest < f.length then max f.length skip else skip
    | _ => skip) - 1

theorem iterate_skip {p : DistanceParams} {size start fuel pos skip : Nat} {first : List Nat} {m : Model} {found : Array (List Match)} {starts : List Start} {nodes : Array Node} :
    iterate p input size start first m found (fuel + 1) pos (skip + 1) starts nodes = if size ≤ pos + 3 then nodes else
      iterate p input size start first m found fuel (pos + 1) skip (evaluate start first m pos starts nodes).1 (evaluate start first m pos starts nodes).2 := rfl

theorem iterate_step {p : DistanceParams} {size start fuel pos : Nat} {first : List Nat} {m : Model} {found : Array (List Match)} {starts : List Start} {nodes : Array Node} :
    iterate p input size start first m found (fuel + 1) pos 0 starts nodes = if size ≤ pos + 3 then nodes else
      iterate p input size start first m found fuel (pos + 1) (leftOut (updateNodes p input size start first m pos found[pos]! starts nodes).1 found[pos]!)
        (updateNodes p input size start first m pos found[pos]! starts nodes).2.1 (updateNodes p input size start first m pos found[pos]! starts nodes).2.2 := rfl

/-- All places of the block are filled in the end. -/
theorem iterate_spec {p : DistanceParams} {size start : Nat} {first : Past} {m : Model} {found : Array (List Match)} (hs : start + size = input.size) (hf : AllFound input start found) :
    ∀ (fuel pos skip : Nat) (starts : List Start) (nodes : Array Node), pos ≤ size → Filled input start size first nodes pos → StartsRight input start first nodes pos starts →
      ∃ upto ≤ size, Filled input start size first (iterate p input size start first.toList m found fuel pos skip starts nodes) upto := by
  intro fuel
  induction fuel with
  | zero => intro pos skip starts nodes hp h _; exact ⟨pos, hp, h⟩
  | succ fuel ih =>
    intro pos skip starts nodes hp h hk
    cases skip with
    | succ skip =>
      rw [iterate_skip]
      split
      · exact ⟨pos, hp, h⟩
      · have ⟨e1, e2⟩ := evaluate_spec (m := m) h hp hk
        exact ih (pos + 1) _ _ _ (by omega) e1 e2
    | zero =>
      rw [iterate_step]
      split
      · exact ⟨pos, hp, h⟩
      · have ⟨e1, e2⟩ := updateNodes_spec (p := p) (m := m) (found := found[pos]!) hs hp (hf pos) h hk
        exact ih (pos + 1) _ _ _ (by omega) e1 e2

/-! ## The commands of the best way -/

/-- The nodes of a way from one place to another, each a right command. -/
inductive Chain (input : ByteArray) (start : Nat) : (pos : Nat) → (past : Past) → List Node → (stop : Nat) → (past' : Past) → Prop where
  | none {pos : Nat} {past : Past} : Chain input start pos past [] pos past
  | cons {pos stop : Nat} {past past₁ past' : Past} {n : Node} {rest : List Node} (h : NodeRight input (start + pos) past past₁ n)
      (hr : Chain input start (pos + n.insert + n.copy) past₁ rest stop past') : Chain input start pos past (n :: rest) stop past'

/-- From a place that has a way the nodes lead back to the beginning. -/
theorem path_way {start : Nat} {first : Past} {nodes : Array Node} {pos : Nat} {past : Past} (w : Way input start first nodes pos past) : ∀ (fuel : Nat) (way : List Node) (stop : Nat) (past' : Past),
    pos < fuel → Chain input start pos past way stop past' → way ≠ [] → Chain input start 0 first (path nodes fuel pos way) stop past' := by
  induction w with
  | zero _ =>
    intro fuel way stop past' hf hc _
    cases fuel with
    | zero => omega
    | succ fuel => unfold path; rw [ite_eq_left rfl]; exact hc
  | @step s i past past₁ _ right hi short ih =>
    intro fuel way stop past' hf hc hne
    have two := right.two
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold path
      rw [ite_eq_right (by omega)]
      dsimp only
      have full : way.isEmpty = false := by cases way with | nil => exact absurd rfl hne | cons => rfl
      rw [ite_eq_right (by rw [full]; simp), show i - nodes[i]!.copy - nodes[i]!.insert = s by omega]
      refine ih fuel _ stop past' (by omega) (.cons right ?_) (List.cons_ne_nil _ _)
      rw [← hi]; exact hc

/-- spec 062 FR17: `ComputeShortestPathFromNodes` gives right commands, one behind the other from the beginning of the block. The last places may have none: then the way ends before them. -/
theorem path_spec {start size upto : Nat} {first : Past} {nodes : Array Node} (h : Filled input start size first nodes upto) : ∀ (fuel pos : Nat), pos < fuel → pos ≤ size →
    ∃ stop past, stop ≤ pos ∧ Chain input start 0 first (path nodes fuel pos []) stop past := by
  intro fuel
  induction fuel with
  | zero => intro pos hp; omega
  | succ fuel ih =>
    intro pos hf hp
    unfold path
    by_cases h0 : pos = 0
    · subst h0; rw [ite_eq_left rfl]; exact ⟨0, first, Nat.le_refl 0, .none⟩
    · rw [ite_eq_right h0]
      dsimp only
      have back (s : Nat) (past past' : Past) (w : Way input start first nodes s past) (right : NodeRight input (start + s) past past' nodes[pos]!) (hi : pos = s + nodes[pos]!.insert + nodes[pos]!.copy) :
          ∃ stop past, stop ≤ pos ∧ Chain input start 0 first (path nodes fuel (pos - nodes[pos]!.copy - nodes[pos]!.insert) [nodes[pos]!]) stop past := by
        have two := right.two
        rw [show pos - nodes[pos]!.copy - nodes[pos]!.insert = s by omega]
        refine ⟨pos, past', Nat.le_refl _, path_way w fuel _ pos past' (by omega) (.cons right ?_) (List.cons_ne_nil _ _)⟩
        rw [← hi]; exact .none
      have reached (w : ∃ s past past', Way input start first nodes s past ∧ NodeRight input (start + s) past past' nodes[pos]! ∧ pos = s + nodes[pos]!.insert + nodes[pos]!.copy) :
          ∃ stop past, stop ≤ pos ∧ Chain input start 0 first (if ([] : List Node).isEmpty = true ∧ nodes[pos]!.insert = 0 ∧ nodes[pos]!.copy = 1 then path nodes fuel (pos - 1) [] else
            path nodes fuel (pos - nodes[pos]!.copy - nodes[pos]!.insert) [nodes[pos]!]) stop past := by
        obtain ⟨s, past, past', s2, s3, s4⟩ := w
        have := s3.two
        rw [ite_eq_right (by omega)]
        exact back s past past' s2 s3 s4
      have unreached (un : nodes[pos]!.Unreached) :
          ∃ stop past, stop ≤ pos ∧ Chain input start 0 first (if ([] : List Node).isEmpty = true ∧ nodes[pos]!.insert = 0 ∧ nodes[pos]!.copy = 1 then path nodes fuel (pos - 1) [] else
            path nodes fuel (pos - nodes[pos]!.copy - nodes[pos]!.insert) [nodes[pos]!]) stop past := by
        rw [ite_eq_left ⟨rfl, un.2, un.1⟩]
        have ⟨stop, past, a, b⟩ := ih (pos - 1) (by omega) (by omega)
        exact ⟨stop, past, by omega, b⟩
      by_cases hu : pos < upto
      · rcases h.done pos hu hp with un | ⟨past, w⟩
        · exact unreached un
        · cases w with
          | zero _ => exact absurd rfl h0
          | step w right hi _ => exact reached ⟨_, _, _, w, right, hi⟩
      · rcases h.ahead pos (by omega) hp with un | h0' | ⟨s, past, past', _, s2, s3, s4⟩
        · exact unreached un
        · exact absurd h0' h0
        · exact reached ⟨s, past, past', s2, s3, s4⟩

/-! ## The commands that come of it -/

theorem most_params : ({} : DistanceParams).most = 2 ^ 26 - 4 := by decide

theorem DistanceParams.most_ge (p : DistanceParams) : p.ndirect + 2 ^ 26 - 4 ≤ p.most := by
  unfold DistanceParams.most
  have a : 2 ^ (24 + p.npostfix + 2) = 2 ^ 26 * 2 ^ p.npostfix := by rw [show 24 + p.npostfix + 2 = 26 + p.npostfix by omega, Nat.pow_add]
  have b : 2 ^ (p.npostfix + 2) = 4 * 2 ^ p.npostfix := by rw [Nat.pow_add]; omega
  have c := Nat.two_pow_pos p.npostfix
  rw [a, b]
  omega

/-- spec 062 FR17: what `InitCommand` makes of a right copy is a right command, when its distance has a code. -/
theorem command_right {p : DistanceParams} {insert copy code distance distanceCode pos : Nat} {past past' : Past} (h0 : copy ≠ 0) (hcode : 2 ≤ code ∧ code < 2118 + 2 ^ 24)
    (hins : insert < 22594 + 2 ^ 24) (hsize : pos + insert + copy ≤ input.size) (hd : 1 ≤ distance)
    (hc : Copied input (pos + insert) past distance distanceCode code copy past')
    (hs : distanceCode < 16 → past.special distanceCode = distance) (hl : 16 ≤ distanceCode → distanceCode = distance + 15) (hmost : distanceCode ≤ p.most) :
    (Command.of p insert copy code distanceCode).Right p input pos past past' := by
  unfold Command.of
  by_cases small : distanceCode < 16 + p.ndirect
  · rw [encodeDistance_small small]
    dsimp only
    refine { symbol := ⟨decide (distanceCode = 0), rfl, fun h => of_decide_eq_true h⟩, code := hcode, insert := hins, size := hsize, last := fun h => by dsimp only at h; omega,
             copied := fun _ => ⟨distance, hc, ?_, by dsimp only; decide, ?_⟩ }
    · unfold DistanceParams.alphabet Gen.Brotli.distanceAlphabet
      dsimp only
      have := Nat.two_pow_pos p.npostfix
      rw [Nat.shiftLeft_eq]
      omega
    · dsimp only
      by_cases h16 : distanceCode < 16
      · rw [ite_eq_left h16]; exact ⟨hs h16, by omega, rfl⟩
      · rw [ite_eq_right h16, ite_eq_left small]; have := hl (by omega); exact ⟨by omega, rfl⟩
  · obtain ⟨symbol, bits, extra, e1, e2, e3, e4, e5, e6, _⟩ := encodeDistance_large (p := p) (code := distanceCode) (by omega)
    rw [e1]
    dsimp only
    have := hl (by omega)
    have copied : Copied input (pos + insert) past distance symbol code copy past' := by
      cases hc with
      | string h1 h same =>
        have := Copied.string (past := past) (symbol := symbol) h1 h same
        rw [ite_eq_right (by omega)] at this ⊢
        exact this
      | word _ h found => exact .word (by omega) h found
    refine { symbol := ⟨decide (symbol = 0), rfl, fun h => of_decide_eq_true h⟩, code := hcode, insert := hins, size := hsize, last := fun h => by dsimp only at h; omega,
             copied := fun _ => ⟨distance, copied, e6 hmost, e3, ?_⟩ }
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨e4, by rw [e5]; omega⟩

/-- The words of the dictionary have 4 to 24 bytes before their transformation, and there are fewer than 2¹⁸ of them in all forms of a length. -/
theorem findWord_bounds {code id : Nat} {l : List UInt8} (h : findWord code [{}] id = some l) : 4 ≤ code ∧ code ≤ 24 ∧ id < 2 ^ 18 := by
  rw [findWord_builtIn] at h
  have sizes : ∀ n < 25, Gen.Brotli.sizeBits[n]?.getD 0 ≤ 11 ∧ (n < 4 → Gen.Brotli.sizeBits[n]?.getD 0 = 0) := by decide
  split at h
  · cases h
  · next h0 =>
    have c24 : code ≤ 24 := by
      refine Nat.le_of_not_lt fun hlt => h0 ?_
      rw [Array.getElem?_eq_none (show Gen.Brotli.sizeBits.size ≤ code from hlt)]; rfl
    have ⟨s1, s2⟩ := sizes code (by omega)
    refine ⟨Nat.le_of_not_lt fun hlt => h0 (s2 hlt), c24, ?_⟩
    generalize Gen.Brotli.sizeBits[code]?.getD 0 = bits at *
    unfold transform? at h
    split at h
    · next ht =>
      have small : id >>> bits < Gen.Brotli.transforms.size := by
        refine Nat.lt_of_not_le fun hle => ?_
        rw [Array.getElem?_eq_none hle] at ht; cases ht
      have all : Gen.Brotli.transforms.size = 121 := by decide +kernel
      rw [all, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos bits)] at small
      have := Nat.pow_le_pow_right (n := 2) (by decide) s1
      omega
    · cases h

/-- No distance is more than that of the last word behind the largest window. -/
theorem Copied.bounds {pos distance symbol code copy : Nat} {past past' : Past} (h : Copied input pos past distance symbol code copy past') : distance ≤ 2 ^ 22 + 2 ^ 18 ∧ 1 ≤ distance := by
  have most : mostAt pos ≤ 2 ^ 22 - 16 := Nat.min_le_left _ _
  cases h with
  | string h1 h2 _ => exact ⟨by omega, h1⟩
  | word _ h2 found => have ⟨_, _, c⟩ := findWord_bounds found; exact ⟨by omega, by omega⟩

/-- spec 062 FR17: the command of a right node, whose literals may have begun before the block. -/
theorem node_command {p : DistanceParams} {n : Node} {pos from_ before : Nat} {past past' : Past} (h : NodeRight input pos past past' n) (hf : from_ + before = pos)
    (hc : n.copy ≤ 2 ^ 24) (hi : n.insert + before < 22594 + 2 ^ 24) : (Command.of p (n.insert + before) n.copy n.code n.distanceCode).Right p input from_ past past' := by
  have copied := h.copied
  have at_ : from_ + (n.insert + before) = pos + n.insert := by omega
  have bounds := copied.bounds
  have code : 2 ≤ n.code ∧ n.code < 2118 + 2 ^ 24 := by
    have two := h.two
    generalize n.distance = distance at copied
    generalize n.distanceCode = symbol at copied
    have all : ∀ {code copy : Nat}, Copied input (pos + n.insert) past distance symbol code copy past' → 2 ≤ copy → copy ≤ 2 ^ 24 → 2 ≤ code ∧ code < 2118 + 2 ^ 24 := by
      intro code copy copied two large
      cases copied with
      | string h1 h2 _ => exact ⟨two, by omega⟩
      | word _ h2 found => have ⟨a, b, _⟩ := findWord_bounds found; exact ⟨by omega, by omega⟩
    exact all copied two hc
  have most := p.most_ge
  have short := h.short
  have some_ := h.some_
  have distanceCode : n.distanceCode = if n.short = 0 then n.distance + 15 else n.short - 1 := rfl
  refine command_right (by have := h.two; omega) code hi (by have := h.size; omega) some_ (by rw [at_]; exact copied) (fun h16 => ?_) (fun h16 => ?_) ?_
  · rw [distanceCode] at h16 ⊢
    by_cases h0 : n.short = 0
    · rw [ite_eq_left h0] at h16; omega
    · rw [ite_eq_right h0]; exact short.2 h0
  · rw [distanceCode] at h16 ⊢
    by_cases h0 : n.short = 0
    · rw [ite_eq_left h0]
    · rw [ite_eq_right h0] at h16; omega
  · rw [distanceCode]
    split <;> omega

/-- How many literals the commands of a stretch have at most: the bytes of a meta-block. -/
theorem create_spec {p : DistanceParams} {size start : Nat} (hs : start + size = input.size) (hb : size ≤ 2 ^ 18) : ∀ {way : List Node} {pos stop : Nat} {past past' : Past} (c : Chosen) (from_ : Nat),
    Chain input start pos past way stop past' → stop ≤ size → c.last = past.toList → from_ + c.insert = start + pos → c.insert + (size - pos) < 22594 + 2 ^ 24 →
    ∃ more : List Command, (∀ c ∈ more, 2 ≤ c.copy) ∧ (create p size start way pos c).commands.toList = c.commands.toList ++ more ∧ (create p size start way pos c).last = past'.toList ∧
      ∃ at_, Commands p input from_ past more at_ past' ∧ at_ + (create p size start way pos c).insert = start + size ∧ (create p size start way pos c).insert ≤ c.insert + (size - pos) := by
  intro way
  induction way with
  | nil =>
    intro pos stop past past' c from_ hc hstop hl hf hi
    cases hc
    unfold create
    exact ⟨[], fun _ h => absurd h List.not_mem_nil, by simp, hl, from_, .none rfl, by dsimp only; omega, Nat.le_refl _⟩
  | cons n way ih =>
    intro pos stop past past' c from_ hc hstop hl hf hi
    cases hc with
    | @cons _ _ _ past₁ _ _ _ right hr =>
      have sizeN := right.size
      have push := right.pushes
      have command := node_command (p := p) right (from_ := from_) (before := c.insert) (by omega) (by omega) (by omega)
      unfold create
      dsimp only
      have last : (if (!(decide (min (start + (pos + n.insert)) mostBackward < n.distance)) && decide (0 < n.distanceCode)) = true then n.distance :: c.last.take 3 else c.last) = past₁.toList := by
        have pushes : ((!(decide (min (start + (pos + n.insert)) mostBackward < n.distance)) && decide (0 < n.distanceCode)) = true) ↔ n.Pushes (start + pos + n.insert + n.copy) := by
          rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
          show _ ↔ n.distance + n.copy ≤ start + pos + n.insert + n.copy ∧ n.distance ≤ mostBackward ∧ 0 < n.distanceCode
          omega
        rw [push, hl]
        by_cases h : n.Pushes (start + pos + n.insert + n.copy)
        · rw [ite_eq_left h, ite_eq_left (pushes.2 h)]; rfl
        · rw [ite_eq_right h, ite_eq_right fun h' => h (pushes.1 h')]
      rw [last]
      have ⟨more, m0, m1, m2, at_, m3, m4, m5⟩ := ih (past := past₁) { commands := c.commands.push (Command.of p (n.insert + c.insert) n.copy n.code n.distanceCode), last := past₁.toList, insert := 0 }
        (start + (pos + n.insert + n.copy)) hr hstop rfl (by dsimp only; omega) (by dsimp only; omega)
      refine ⟨Command.of p (n.insert + c.insert) n.copy n.code n.distanceCode :: more, fun c' hc' => ?_, by rw [m1]; simp, m2, at_, .cons command ?_, m4, by dsimp only at m5 ⊢; omega⟩
      · rcases List.mem_cons.1 hc' with rfl | hc'
        · exact right.two
        · exact m0 c' hc'
      have insert : (Command.of p (n.insert + c.insert) n.copy n.code n.distanceCode).insert = n.insert + c.insert := rfl
      have copy : (Command.of p (n.insert + c.insert) n.copy n.code n.distanceCode).copy = n.copy := rfl
      rw [insert, copy, show from_ + (n.insert + c.insert) + n.copy = start + (pos + n.insert + n.copy) by omega]
      exact m3

/-! ## A whole block -/

/-- spec 062 FR17: what `BrotliCreateHqZopfliBackwardReferences` gives for a block are right commands behind those that there are, and what is left waits for the next one. -/
theorem choose_spec {d : Dictionary} (hd : d.Right) {p : DistanceParams} {size start from_ depth : Nat} {t : Trees} {c : Chosen} {past : Past} (hs : start + size = input.size) (hb : size ≤ 2 ^ 18)
    (ht : t.Good input (min start (start + size - 127))) (hl : c.last = past.toList) (hf : from_ + c.insert = start) (hi : c.insert + size < 22594 + 2 ^ 24) :
    (choose d p input size start t c depth).1.Good input (start + size - 127) ∧ ∃ (more : List Command) (past' : Past) (at_ : Nat), (∀ c ∈ more, 2 ≤ c.copy) ∧
      (choose d p input size start t c depth).2.commands.toList = c.commands.toList ++ more ∧ (choose d p input size start t c depth).2.last = past'.toList ∧
      Commands p input from_ past more at_ past' ∧ at_ + (choose d p input size start t c depth).2.insert = input.size := by
  have ⟨g, found⟩ := findMatches_spec (depth := depth) hd hs rfl (size + 1) 0 t #[] rfl (fun i f hf => absurd hf (by rw [getElem!_neg _ i (Nat.not_lt_zero i)]; exact List.not_mem_nil)) ht
  unfold choose
  dsimp only
  generalize findMatches d input size start _ depth (size + 1) 0 t #[] = r at g found ⊢
  obtain ⟨t', all⟩ := r
  dsimp only at g found ⊢
  refine ⟨g, ?_⟩
  have attempt (m : Model) : ∃ (more : List Command) (past' : Past) (at_ : Nat), (∀ c ∈ more, 2 ≤ c.copy) ∧
      (create p size start (path (iterate p input size start c.last m all (size + 1) 0 0 [] ((Array.replicate (size + 1) Node.none).set! 0 { Node.none with copy := 0, code := 0, cost := 0 })) (size + 1) size [])
        0 c).commands.toList = c.commands.toList ++ more ∧
      (create p size start (path (iterate p input size start c.last m all (size + 1) 0 0 [] ((Array.replicate (size + 1) Node.none).set! 0 { Node.none with copy := 0, code := 0, cost := 0 })) (size + 1) size [])
        0 c).last = past'.toList ∧ Commands p input from_ past more at_ past' ∧
      at_ + (create p size start (path (iterate p input size start c.last m all (size + 1) 0 0 [] ((Array.replicate (size + 1) Node.none).set! 0 { Node.none with copy := 0, code := 0, cost := 0 })) (size + 1)
        size []) 0 c).insert = input.size := by
    have begin : Filled input start size past ((Array.replicate (size + 1) Node.none).set! 0 { Node.none with copy := 0, code := 0, cost := 0 }) 0 := {
      sizes := by simp
      done := fun i hi => absurd hi (Nat.not_lt_zero i)
      ahead := fun i _ hi => by
        by_cases h0 : i = 0
        · exact .inr (.inl h0)
        · left
          have : ((Array.replicate (size + 1) Node.none).set! 0 { Node.none with copy := 0, code := 0, cost := 0 })[i]! = Node.none := by
            have inside : i < (Array.replicate (size + 1) Node.none).size := by rw [Array.size_replicate]; omega
            rw [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm h0), Array.getElem?_eq_getElem inside,
              Array.getElem_replicate]
            rfl
          rw [this]
          exact ⟨rfl, rfl⟩ }
    have ⟨upto, _, filled⟩ := iterate_spec (p := p) (m := m) hs found (size + 1) 0 0 [] _ (Nat.zero_le _) begin fun s hs => absurd hs List.not_mem_nil
    rw [← hl] at filled
    have ⟨stop, past', s1, s2⟩ := path_spec filled (size + 1) size (Nat.lt_succ_self _) (Nat.le_refl _)
    have ⟨more, m0, m1, m2, at_, m3, m4, _⟩ := create_spec (p := p) hs hb c from_ s2 s1 hl (by omega) (by omega)
    exact ⟨more, past', at_, m0, m1, m2, m3, by rw [m4, hs]⟩
  exact attempt _

/-! ## Other distance parameters -/

/-- spec 062 FR17: `CommandRestoreDistanceCode` gives the distance back, and 15. -/
theorem distanceCode_large {c : Command} {p : DistanceParams} (h : ¬c.distance < 16 + p.ndirect) (hb : Gen.Brotli.ndistbits p.npostfix p.ndirect c.distance = c.extraBits) :
    c.distanceCode p = Gen.Brotli.distance p.npostfix p.ndirect c.distance c.extra + 15 := by
  unfold Command.distanceCode shortCodes
  rw [ite_eq_right h]
  unfold Gen.Brotli.ndistbits at hb
  unfold Gen.Brotli.distance
  have m1 : minus c.distance p.ndirect = c.distance - p.ndirect := minus_eq (by omega)
  have m2 : minus (c.distance - p.ndirect) 16 = c.distance - p.ndirect - 16 := minus_eq (by omega)
  dsimp only
  rw [m1, m2] at hb ⊢
  rw [hb]
  generalize c.distance - p.ndirect - 16 = x at *
  have pow := Nat.two_pow_pos p.npostfix
  have h1 : 1 ≤ 1 <<< p.npostfix := by rw [Nat.one_shiftLeft]; exact pow
  rw [minus_eq h1, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have some_ : 1 ≤ c.extraBits := by rw [← hb]; exact Nat.le_add_right 1 _
  have big : 4 ≤ (2 + x / 2 ^ p.npostfix % 2) * 2 ^ c.extraBits := by
    have : 2 ≤ 2 ^ c.extraBits := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) some_)
    exact Nat.le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul (by omega) this)
  rw [minus_eq big]

theorem Copied.symbol {pos distance symbol symbol' code copy : Nat} {past past' : Past} (h : Copied input pos past distance symbol code copy past') (h0 : symbol = 0 ↔ symbol' = 0)
    (h16 : 16 ≤ symbol → 16 ≤ symbol') : Copied input pos past distance symbol' code copy past' := by
  cases h with
  | string h1 h2 same =>
    have := Copied.string (past := past) (symbol := symbol') h1 h2 same
    by_cases h : symbol = 0
    · rw [ite_eq_left h]; rw [ite_eq_left (h0.1 h)] at this; exact this
    · rw [ite_eq_right h]; rw [ite_eq_right fun h' => h (h0.2 h')] at this; exact this
  | word h h2 found => exact .word (h16 h) h2 found

/-- What the symbol of a distance stands for, as `Command.Right` has it. -/
def Stands (p : DistanceParams) (past : Past) (distance : Nat) (c : Command) : Prop :=
  if c.distance < 16 then past.special c.distance = distance ∧ distance ≠ 0 ∧ c.extraBits = 0
    else if c.distance < 16 + p.ndirect then c.distance - 15 = distance ∧ c.extraBits = 0
    else Gen.Brotli.ndistbits p.npostfix p.ndirect c.distance = c.extraBits ∧ Gen.Brotli.distance p.npostfix p.ndirect c.distance c.extra = distance

/-- The code of a distance without parameters: one of the last ones, or the distance and 15. -/
theorem Stands.code {p : DistanceParams} {past : Past} {distance : Nat} {c : Command} (d3 : Stands p past distance c) :
    (c.distance < 16 → c.distanceCode p = c.distance) ∧ (16 ≤ c.distance → c.distanceCode p = distance + 15) := by
  unfold Stands at d3
  by_cases h16 : c.distance < 16
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    unfold Command.distanceCode shortCodes; rw [ite_eq_left (by omega)]
  · rw [ite_eq_right h16] at d3
    refine ⟨fun h => absurd h h16, fun _ => ?_⟩
    by_cases hn : c.distance < 16 + p.ndirect
    · rw [ite_eq_left hn] at d3
      unfold Command.distanceCode shortCodes; rw [ite_eq_left hn]; omega
    · rw [ite_eq_right hn] at d3
      rw [distanceCode_large hn d3.1, d3.2]

/-- spec 062 FR17: `RecomputeDistancePrefixes` leaves a command right, for the parameters that it is written with then. -/
theorem withParams_right {c : Command} {old new : DistanceParams} {pos : Nat} {past past' : Past} (h : c.Right old input pos past past') : (c.withParams old new).Right new input pos past past' := by
  unfold Command.withParams
  have alphabet : 16 + new.ndirect ≤ new.alphabet := by
    unfold DistanceParams.alphabet Gen.Brotli.distanceAlphabet
    exact Nat.le_add_right _ _
  split
  · next hc =>
    have h0 : c.copy ≠ 0 := by have := hc.2; unfold Command.hasDistance at this; simp at this; exact this.1
    obtain ⟨distance, copied, d1, d2, d3⟩ := h.copied h0
    have bounds := copied.bounds
    have most := new.most_ge
    have code := Stands.code d3
    generalize c.distanceCode old = dc at *
    have small : dc < 16 ↔ c.distance < 16 := by
      constructor
      · intro h; refine Nat.lt_of_not_le fun h' => ?_; have := code.2 h'; omega
      · intro h; rw [code.1 h]; exact h
    have zeros : c.distance = 0 ↔ dc = 0 := by
      by_cases h16 : c.distance < 16
      · rw [code.1 h16]
      · have := code.2 (by omega); omega
    have within : dc ≤ new.most := by
      by_cases h16 : c.distance < 16
      · rw [code.1 h16]; omega
      · rw [code.2 (by omega)]; omega
    have right := command_right (p := new) (insert := c.insert) (copy := c.copy) (code := c.code) (distance := distance) (distanceCode := dc) h0 h.code h.insert h.size bounds.2
      (copied.symbol (symbol' := dc) zeros fun h' => by have := code.2 h'; omega)
      (fun h16 => by
        have h16 := small.1 h16
        rw [ite_eq_left h16] at d3
        rw [code.1 h16]; exact d3.1)
      (fun h16 => code.2 (by omega)) within
    have distance0 : dc = 0 → (encodeDistance new dc).1 = 0 := fun h => by rw [h, encodeDistance_small (by omega)]
    obtain ⟨usesLast, s1, s2⟩ := h.symbol
    have copied' := right.copied h0
    unfold Command.of at copied'
    generalize encodeDistance new dc = t at copied' distance0 ⊢
    obtain ⟨symbol, bits, extra⟩ := t
    dsimp only at copied' distance0 ⊢
    exact { symbol := ⟨usesLast, s1, fun hu => distance0 (by have := s2 hu; rw [code.1 (by omega)]; exact this)⟩, code := h.code, insert := h.insert, size := h.size, last := h.last, copied := fun _ => copied' }
  · next hc =>
    by_cases same : old = new
    · rw [← same]; exact h
    · -- Without a distance of its own.
      have none_ : ¬c.hasDistance = true := fun h' => hc ⟨same, h'⟩
      refine { symbol := h.symbol, code := h.code, insert := h.insert, size := h.size, last := h.last, copied := fun h0 => ?_ }
      obtain ⟨distance, copied, d1, d2, d3⟩ := h.copied h0
      have h128 : c.symbol < 128 := by unfold Command.hasDistance at none_; simp [h0] at none_; exact none_
      obtain ⟨usesLast, s1, s2⟩ := h.symbol
      have implicit := (combine_spec (insertCode_spec h.insert).1 (copyCode_spec h.code.1 h.code.2).1 usesLast).2.2
      rw [← s1] at implicit
      have zero := s2 (implicit.1 h128).1
      have h16 : c.distance < 16 := by omega
      rw [ite_eq_left h16] at d3
      exact ⟨distance, copied, by omega, d2, by rw [ite_eq_left h16]; exact d3⟩

end Compression.Encoders.Brotli
