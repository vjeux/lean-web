/-!
# Tables

`cargo xtask gen` writes the Character Database as trees that these functions read (spec 061 FR1). A tree has a number for each of
its places, so no code point is left out and none has two. Its parts that are the same are there once, also those of two versions
(FR7). -/

namespace Unicode

/-- The code points: the numbers from 0 to 10FFFF. [Unicode Standard: 3.4/prose-6, prose-7] -/
def codePoints : Nat := 0x110000

/-- A number for each of a power of 2 of places. -/
inductive Trie where
  /-- All of them have this one. -/
  | all (value : Nat)
  /-- The places have the digits of these numbers, those of the first one before those of the next, and in each the lowest digit
  first. How wide a digit is and how many a number has belongs to the table. -/
  | leaf (a b c d e f g h : Nat)
  /-- The lower half of the places, and the upper one. -/
  | node (low high : Trie)

/-- One of two things, by a place. -/
def ofTwo (a b place : Nat) : Nat := match place with
  | 0 => a
  | _ => b

/-- One of four. -/
def ofFour (a b c d place : Nat) : Nat := match Nat.ble 2 place with
  | false => ofTwo a b place
  | true => ofTwo c d (Nat.sub place 2)

/-- One of eight. -/
def ofEight (a b c d e f g h place : Nat) : Nat := match Nat.ble 4 place with
  | false => ofFour a b c d place
  | true => ofFour e f g h (Nat.sub place 4)

/-- A number for each of the first `2 * half` numbers. -/
structure Table where
  /-- How many bits a digit has. -/
  width : Nat
  /-- `2 ^ width`, so that no lookup calculates it. -/
  size : Nat
  /-- How many digits a number of a leaf has. -/
  digits : Nat
  half : Nat
  root : Trie

/-- The number at a place, as compiled code finds it. `half` is where the upper half begins. -/
def Trie.getByCases (width size digits : Nat) : Trie → (half place : Nat) → Nat
  | all value, _, _ => value
  | leaf a b c d e f g h, _, place =>
    let number := ofEight a b c d e f g h (Nat.div place digits)
    Nat.mod (Nat.shiftRight number (Nat.mul width (Nat.mod place digits))) size
  | node low high, half, place => match Nat.ble half place with
    | false => low.getByCases width size digits (Nat.div half 2) place
    | true => high.getByCases width size digits (Nat.div half 2) (Nat.sub place half)

/-- The number at a place. It is `getByCases` as a recursor: theorems about every code point have the kernel look things up some hundred thousand times, and it takes less than half as long for it in this form. -/
noncomputable def Trie.get (width size digits : Nat) (t : Trie) : (half place : Nat) → Nat :=
  Trie.rec (motive := fun _ => Nat → Nat → Nat) (fun value _ _ => value)
    (fun a b c d e f g h _ place => Nat.mod (Nat.shiftRight (ofEight a b c d e f g h (Nat.div place digits)) (Nat.mul width (Nat.mod place digits))) size)
    (fun _ _ low high half place => Bool.rec (low (Nat.div half 2) place) (high (Nat.div half 2) (Nat.sub place half)) (Nat.ble half place)) t

theorem Trie.get_node (width size digits : Nat) (low high : Trie) (half place : Nat) : (node low high).get width size digits half place = match Nat.ble half place with
    | false => low.get width size digits (Nat.div half 2) place
    | true => high.get width size digits (Nat.div half 2) (Nat.sub place half) := by
  show (Bool.rec (low.get width size digits (Nat.div half 2) place) (high.get width size digits (Nat.div half 2) (Nat.sub place half)) (Nat.ble half place) : Nat) = _
  cases Nat.ble half place <;> rfl

@[csimp] theorem Trie.get_eq_getByCases : @Trie.get = @Trie.getByCases := by
  funext width size digits t half place
  induction t generalizing half place with
  | all value => rfl
  | leaf a b c d e f g h => rfl
  | node low high ihl ihh => rw [get_node, getByCases, ihl, ihh]

/-- The number that a table has for another one, and 0 where it has none. -/
def Table.get (t : Table) (i : Nat) : Nat := match Nat.blt i (Nat.add t.half t.half) with
  | true => t.root.get t.width t.size t.digits t.half i
  | false => 0

/-- `count` numbers of a table, one after the other from `start` on. -/
def Table.slice (t : Table) : (count start : Nat) → List Nat
  | 0, _ => []
  | count + 1, start => t.get start :: t.slice count (start + 1)

/-- What a table of mappings has for a code point: nothing (0), one code point, or from 200000 on 32 times the place in the pool
of all sequences where its own begins, and how many code points it has. -/
def Table.sequence (t pool : Table) (c : Nat) : Option (List Nat) := match t.get c with
  | 0 => none
  | n => match Nat.blt n 0x200000 with
    | true => some [n]
    | false => some (pool.slice (Nat.mod (Nat.sub n 0x200000) 32) (Nat.div (Nat.sub n 0x200000) 32))

/-- A number for each of some strings of code points: a search tree for the first one, whose nodes have the strings that begin
with theirs. -/
inductive Strings where
  | none
  /-- `number` is that of the string that ends with this code point, or 0 when there is none. Then come the strings whose code
  point here is below this one, those where it is above, and what the longer strings with this one go on with. -/
  | node (point number : Nat) (below above after : Strings)

/-- The number of a string, 0 when it has none. -/
def Strings.find : Strings → List Nat → Nat
  | none, _ => 0
  | _, [] => 0
  | node point number below above after, c :: rest => match Nat.blt c point, Nat.beq c point with
    | true, _ => below.find (c :: rest)
    | false, true => match rest with
      | [] => number
      | _ :: _ => after.find rest
    | false, false => above.find (c :: rest)

/-- Every string with its number, in the order of the code points. -/
def Strings.toList : Strings → List (List Nat × Nat)
  | none => []
  | node point number below above after =>
    below.toList ++ (if number = 0 then [] else [([point], number)]) ++ after.toList.map (fun (s, n) => (point :: s, n)) ++
      above.toList

/-- Whether each node is on its side of those above it: its code point is at least `low` and less than `high`. -/
def Strings.isOrdered : Strings → (low high : Nat) → Bool
  | none, _, _ => true
  | node point _ below above after, low, high =>
    Nat.ble low point && Nat.blt point high && below.isOrdered low point && above.isOrdered (point + 1) high &&
      after.isOrdered 0 codePoints

/-- The first code points of the strings in an ordered tree are within its bounds, and no string is empty. -/
theorem Strings.bounds {t : Strings} {low high : Nat} (h : t.isOrdered low high = true) {s : List Nat} {n : Nat}
    (hs : (s, n) ∈ t.toList) : ∃ c rest, s = c :: rest ∧ low ≤ c ∧ c < high ∧ n ≠ 0 := by
  induction t generalizing low high s n with
  | none => cases hs
  | node point number below above after ihb iha ihc =>
    simp only [isOrdered, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    simp only [toList, List.mem_append, List.mem_map, Prod.exists] at hs
    rcases hs with ((hs | hs) | ⟨s', n', hs, he⟩) | hs
    · obtain ⟨c, rest, rfl, hl, hr, hn⟩ := ihb h3 hs
      exact ⟨c, rest, rfl, hl, by omega, hn⟩
    · split at hs
      · cases hs
      · next hn =>
        cases List.mem_singleton.1 hs
        exact ⟨point, [], rfl, h1, h2, hn⟩
    · cases he
      obtain ⟨_, _, _, _, _, hn⟩ := ihc h5 hs
      exact ⟨point, s', rfl, h1, h2, hn⟩
    · obtain ⟨c, rest, rfl, hl, hr, hn⟩ := iha h4 hs
      exact ⟨c, rest, rfl, by omega, hr, hn⟩

/-- spec 061 FR20: in an ordered tree a string has the number that is there for it, and no other string has one. -/
theorem Strings.find_iff {t : Strings} {low high : Nat} (h : t.isOrdered low high = true) (s : List Nat) {n : Nat} (hn : n ≠ 0) :
    t.find s = n ↔ (s, n) ∈ t.toList := by
  induction t generalizing low high s with
  | none => simp [find, toList, Ne.symm hn]
  | node point number below above after ihb iha ihc =>
    have hall := h
    simp only [isOrdered, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    cases s with
    | nil =>
      refine ⟨fun h => absurd h.symm (by simpa [find] using hn), fun hs => ?_⟩
      obtain ⟨_, _, he, _⟩ := bounds hall hs
      cases he
    | cons c rest =>
      -- Where a string with this first code point can be.
      have hb : (c :: rest, n) ∈ below.toList → c < point := fun hs => by
        obtain ⟨_, _, he, _, hr, _⟩ := bounds h3 hs
        cases he; exact hr
      have ha : (c :: rest, n) ∈ above.toList → point < c := fun hs => by
        obtain ⟨_, _, he, hl, _, _⟩ := bounds h4 hs
        cases he; exact hl
      have hafter : ([], n) ∉ after.toList := fun hs => by
        obtain ⟨_, _, he, _⟩ := bounds h5 hs
        cases he
      have mem : (c :: rest, n) ∈ (node point number below above after).toList ↔
          (c :: rest, n) ∈ below.toList ∨ (c = point ∧ rest = [] ∧ number = n) ∨ (c = point ∧ (rest, n) ∈ after.toList) ∨
            (c :: rest, n) ∈ above.toList := by
        simp only [toList, List.mem_append, List.mem_map, Prod.exists, Prod.mk.injEq, List.cons.injEq, or_assoc]
        refine or_congr_right (or_congr ?_ (or_congr_left ?_))
        · by_cases h0 : number = 0
          · simp only [h0, ite_true]
            exact ⟨nofun, fun ⟨_, _, he⟩ => absurd he.symm hn⟩
          · simp only [h0, ite_false, List.mem_singleton, Prod.mk.injEq, List.cons.injEq, and_assoc]
            exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c.symm⟩, fun ⟨a, b, c⟩ => ⟨a, b, c.symm⟩⟩
        · exact ⟨fun ⟨a, b, hm, ⟨hp, hr⟩, hb⟩ => ⟨hp.symm, hr ▸ hb ▸ hm⟩, fun ⟨hp, hm⟩ => ⟨rest, n, hm, ⟨hp.symm, rfl⟩, rfl⟩⟩
      rw [mem]
      rcases Nat.lt_trichotomy c point with hlt | rfl | hgt
      · have e : Nat.blt c point = true := by simpa [Nat.blt_eq] using hlt
        simp only [find, e]
        rw [ihb h3]
        refine ⟨.inl, fun h => h.elim id fun h => ?_⟩
        rcases h with ⟨he, _⟩ | ⟨he, _⟩ | h
        · omega
        · omega
        · have := ha h; omega
      · have e : Nat.blt c c = false := by rw [Bool.eq_false_iff]; simp [Nat.blt_eq]
        have e' : Nat.beq c c = true := Nat.beq_refl c
        simp only [find, e, e']
        cases rest with
        | nil =>
          refine ⟨fun h => .inr (.inl ⟨trivial, rfl, h⟩), fun h => ?_⟩
          rcases h with h | ⟨_, _, h⟩ | ⟨_, h⟩ | h
          · have := hb h; omega
          · exact h
          · exact absurd h hafter
          · have := ha h; omega
        | cons d rest =>
          show after.find (d :: rest) = n ↔ _
          rw [ihc h5]
          refine ⟨fun h => .inr (.inr (.inl ⟨trivial, h⟩)), fun h => ?_⟩
          rcases h with h | ⟨_, h, _⟩ | ⟨_, h⟩ | h
          · have := hb h; omega
          · cases h
          · exact h
          · have := ha h; omega
      · have e : Nat.blt c point = false := by rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
        have e' : Nat.beq c point = false := by rw [Bool.eq_false_iff]; simp [Nat.beq_eq]; omega
        simp only [find, e, e']
        rw [iha h4]
        refine ⟨fun h => .inr (.inr (.inr h)), fun h => ?_⟩
        rcases h with h | ⟨he, _⟩ | ⟨he, _⟩ | h
        · have := hb h; omega
        · omega
        · omega
        · exact h

end Unicode
