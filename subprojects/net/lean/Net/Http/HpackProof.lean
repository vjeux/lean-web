import Net.Http.Hpack

namespace Net.Hpack

open Net.Http (Field Fields)

/-! ## Numbers -/

private theorem readRest_writeRest (limits : Limits) :
    ∀ (octets k far acc : Nat) (more : List UInt8),
      acc + k * 2 ^ far ≤ limits.number →
      k < 128 ^ octets →
      0 < octets →
      readRest limits octets far acc (writeRest k ++ more) = .ok (acc + k * 2 ^ far, more)
  | 0, _, _, _, _, _, _, hpos => by omega
  | o + 1, k, far, acc, more, hacc, hsmall, _ => by
    rw [writeRest]
    split
    · rename_i hk
      have hb : (UInt8.ofNat k).toNat = k := by
        simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 256)]
      simp only [List.cons_append, List.nil_append, readRest, hb, Nat.mod_eq_of_lt hk]
      have hle : ¬ limits.number < acc + k * 2 ^ far := by omega
      simp [hle, hk]
    · rename_i hk
      have hmod : k % 128 + 128 < 256 := by omega
      have hb : (UInt8.ofNat (k % 128 + 128)).toNat = k % 128 + 128 := by
        simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hmod]
      have hpow : 2 ^ (far + 7) = 2 ^ far * 128 := by
        rw [Nat.pow_add]
      have hsplit : k % 128 * 2 ^ far + k / 128 * 2 ^ (far + 7) = k * 2 ^ far := by
        rw [hpow]
        have := Nat.div_add_mod k 128
        calc k % 128 * 2 ^ far + k / 128 * (2 ^ far * 128)
            = 2 ^ far * (k % 128) + 2 ^ far * (128 * (k / 128)) := by
              simp [Nat.mul_comm, Nat.mul_left_comm]
          _ = 2 ^ far * (k % 128 + 128 * (k / 128)) := (Nat.mul_add ..).symm
          _ = (128 * (k / 128) + k % 128) * 2 ^ far := by
              rw [Nat.add_comm (k % 128), Nat.mul_comm]
          _ = k * 2 ^ far := by rw [this]
      have hacc' : (acc + k % 128 * 2 ^ far) + k / 128 * 2 ^ (far + 7) = acc + k * 2 ^ far := by
        rw [Nat.add_assoc, hsplit]
      have hstep : ¬ limits.number < acc + k % 128 * 2 ^ far := by omega
      have hcont : ¬ (k % 128 + 128 < 128) := by omega
      have hpow128 : 128 ^ (o + 1) = 128 ^ o * 128 := Nat.pow_succ 128 o
      have hsmall' : k / 128 < 128 ^ o := by
        rw [hpow128] at hsmall
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hsmall)
      have hpos' : 0 < o := by
        rcases Nat.eq_zero_or_pos o with rfl | hpos
        · simp at hsmall; omega
        · exact hpos
      simp only [List.cons_append, readRest, hb, Nat.add_mod_right,
        Nat.mod_eq_of_lt (Nat.mod_lt k (by decide : 0 < 128)), hstep, hcont, ↓reduceIte]
      rw [readRest_writeRest limits o (k / 128) (far + 7) (acc + k % 128 * 2 ^ far) more
        (by omega) hsmall' hpos', hacc']

/-- spec 069 FR23: a number that is written in some bits of a byte is read back, whatever the other bits are and whatever follows. -/
theorem readNumber_writeNumber (limits : Limits) {flags bits n : Nat} (more : List UInt8) (few : 1 ≤ bits) (many : bits ≤ 7)
    (own : flags % 2 ^ bits = 0) (byte : flags < 256) (small : n ≤ limits.number)
    (short : n < 2 ^ bits - 1 ∨ n - (2 ^ bits - 1) < 128 ^ limits.octets) (some_ : 0 < limits.octets) :
    ∃ first rest, writeNumber flags bits n = first :: rest ∧ first.toNat / 2 ^ bits = flags / 2 ^ bits ∧
      readNumber limits bits first (rest ++ more) = .ok (n, more) := by
  have hp_pos : 0 < 2 ^ bits := Nat.two_pow_pos bits
  have hp_le : 2 ^ bits ≤ 128 := by
    calc 2 ^ bits ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) many
      _ = 128 := by decide
  have hflags_mul : flags = 2 ^ bits * (flags / 2 ^ bits) := by
    have := Nat.div_add_mod flags (2 ^ bits)
    omega
  have hadd_lt (r : Nat) (hr : r < 2 ^ bits) : flags + r < 256 := by
    have hdvd : 2 ^ bits ∣ 256 := by
      have : 256 = 2 ^ 8 := by decide
      rw [this]
      exact Nat.pow_dvd_pow 2 (by omega)
    have hq : flags / 2 ^ bits < 256 / 2 ^ bits := by
      have h256 : 256 = 2 ^ bits * (256 / 2 ^ bits) := (Nat.mul_div_cancel' hdvd).symm
      rw [hflags_mul, h256] at byte
      exact Nat.lt_of_mul_lt_mul_left byte
    have h256 : 256 = 2 ^ bits * (256 / 2 ^ bits) := (Nat.mul_div_cancel' hdvd).symm
    calc flags + r < flags + 2 ^ bits := Nat.add_lt_add_left hr flags
      _ = 2 ^ bits * (flags / 2 ^ bits) + 2 ^ bits := by rw [← hflags_mul]
      _ = 2 ^ bits * (flags / 2 ^ bits + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ 2 ^ bits * (256 / 2 ^ bits) := Nat.mul_le_mul_left _ (by omega)
      _ = 256 := h256.symm
  have hadd_div (r : Nat) (hr : r < 2 ^ bits) : (flags + r) / 2 ^ bits = flags / 2 ^ bits := by
    have : flags + r = r + 2 ^ bits * (flags / 2 ^ bits) := by omega
    rw [this, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hadd_mod (r : Nat) (hr : r < 2 ^ bits) : (flags + r) % 2 ^ bits = r := by
    rw [Nat.add_mod, own, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  unfold writeNumber
  dsimp only
  split
  · rename_i hn
    have hnr : n < 2 ^ bits := by omega
    refine ⟨UInt8.ofNat (flags + n), [], rfl, ?_, ?_⟩
    · simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (hadd_lt n hnr), hadd_div n hnr]
    · simp only [List.nil_append, readNumber, UInt8.toNat_ofNat',
        Nat.mod_eq_of_lt (hadd_lt n hnr), hadd_mod n hnr, hn, ↓reduceIte]
  · rename_i hn
    have hmr : 2 ^ bits - 1 < 2 ^ bits := by omega
    refine ⟨UInt8.ofNat (flags + (2 ^ bits - 1)), writeRest (n - (2 ^ bits - 1)), rfl, ?_, ?_⟩
    · simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (hadd_lt _ hmr), hadd_div _ hmr]
    · have hrest_lt : n - (2 ^ bits - 1) < 128 ^ limits.octets := by
        cases short with
        | inl h => omega
        | inr h => exact h
      simp only [readNumber, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (hadd_lt _ hmr),
        hadd_mod _ hmr, Nat.lt_irrefl, ↓reduceIte]
      rw [readRest_writeRest limits limits.octets (n - (2 ^ bits - 1)) 0 (2 ^ bits - 1) more
        (by simp; omega) hrest_lt some_]
      simp [show 2 ^ bits - 1 + (n - (2 ^ bits - 1)) = n by omega]

/-! ## Huffman coding -/

private theorem foldl_bits_lt (bs : List Bool) (acc : Nat) :
    bs.foldl (fun n bit => 2 * n + bit.toNat) acc < (acc + 1) * 2 ^ bs.length := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    have hpow : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by rw [Nat.pow_succ, Nat.mul_comm]
    calc bs.foldl (fun n bit => 2 * n + bit.toNat) (2 * acc + b.toNat)
        < (2 * acc + b.toNat + 1) * 2 ^ bs.length := ih _
      _ ≤ (2 * acc + 2) * 2 ^ bs.length := Nat.mul_le_mul_right _ (by omega)
      _ = (acc + 1) * 2 ^ (bs.length + 1) := by
          rw [hpow, show 2 * acc + 2 = (acc + 1) * 2 by omega, Nat.mul_assoc]

private theorem testBit_foldl_bits (bs : List Bool) (acc i : Nat) (hi : i < bs.length) :
    (bs.foldl (fun n bit => 2 * n + bit.toNat) acc).testBit (bs.length - 1 - i) = bs[i] := by
  induction bs generalizing acc i with
  | nil => simp at hi
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    cases i with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero]
      -- Prove the high bits of foldl over bs stay equal to 2 * acc + b.toNat
      have hdiv : ∀ (cs : List Bool) (a : Nat),
          cs.foldl (fun n bit => 2 * n + bit.toNat) a / 2 ^ cs.length = a := by
        intro cs
        induction cs with
        | nil => intro a; simp
        | cons c cs ihc =>
          intro a
          simp only [List.foldl_cons, List.length_cons]
          have hpow : 2 ^ (cs.length + 1) = 2 ^ cs.length * 2 := Nat.pow_succ 2 cs.length
          rw [hpow, ← Nat.div_div_eq_div_mul, ihc]
          cases c <;> simp <;> omega
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv bs (2 * acc + b.toNat)]
      cases b <;> simp <;> omega
    | succ i' =>
      have hi' : i' < bs.length := by simpa using hi
      have hsub : bs.length + 1 - 1 - (i' + 1) = bs.length - 1 - i' := by omega
      rw [hsub, List.getElem_cons_succ]
      exact ih (2 * acc + b.toNat) i' hi'

private theorem bitsOfByte_byteOf (bs : List Bool) (hlen : bs.length = 8) :
    bitsOfByte (byteOf bs) = bs := by
  have hlt : bs.foldl (fun n bit => 2 * n + bit.toNat) 0 < 256 := by
    have := foldl_bits_lt bs 0
    rw [hlen] at this
    simpa using this
  have hbyte : (byteOf bs).toNat = bs.foldl (fun n bit => 2 * n + bit.toNat) 0 := by
    simp [byteOf, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  apply List.ext_getElem
  · simp [bitsOfByte, hlen]
  · intro i h1 h2
    simp only [bitsOfByte, hbyte, List.getElem_map, List.getElem_reverse, List.getElem_range,
      List.length_range]
    have hi : i < bs.length := by omega
    have hidx : 8 - 1 - i = bs.length - 1 - i := by omega
    rw [hidx]
    exact testBit_foldl_bits bs 0 i hi

private theorem eos_bits : bitsOf eos = List.replicate 30 true := by
  decide +kernel

private theorem huffmanCode_size : huffmanCode.size = 257 := by
  decide +kernel

private theorem packed_flatMap_bitsOfByte :
    ∀ (fuel : Nat) (bits : List Bool),
      bits.length < fuel →
      ∃ pad, pad ≤ 7 ∧ (packed bits fuel).flatMap bitsOfByte = bits ++ List.replicate pad true
  | _, [], _ => ⟨0, by decide, by simp [packed]⟩
  | 0, _ :: _, hfuel => by simp at hfuel
  | fuel + 1, b :: bs, hfuel => by
    let bits := b :: bs
    have htake_len : ((bits ++ (bitsOf eos).take 7).take 8).length = 8 := by
      rw [eos_bits]
      simp [bits]
    have hhead : bitsOfByte (byteOf ((bits ++ (bitsOf eos).take 7).take 8)) =
        (bits ++ List.replicate 7 true).take 8 := by
      rw [bitsOfByte_byteOf _ htake_len, eos_bits]
      simp
    have hpack : packed bits (fuel + 1) =
        byteOf ((bits ++ (bitsOf eos).take 7).take 8) :: packed (bits.drop 8) fuel := rfl
    rw [show b :: bs = bits from rfl, hpack, List.flatMap_cons, hhead]
    by_cases h8 : bits.length < 8
    · have hdrop : bits.drop 8 = [] := List.drop_eq_nil_of_le (by omega)
      refine ⟨8 - bits.length, by simp only [bits, List.length_cons] at h8 ⊢; omega, ?_⟩
      simp only [hdrop, packed, List.flatMap_nil, List.append_nil]
      rw [List.take_append, List.take_of_length_le (by omega : bits.length ≤ 8), List.take_replicate]
      rw [Nat.min_eq_left (by simp only [bits, List.length_cons] at h8 ⊢; omega)]
    · have hdrop_lt : (bits.drop 8).length < fuel := by
        simp only [List.length_drop]
        simp only [bits, List.length_cons] at hfuel h8 ⊢
        omega
      obtain ⟨pad, hpad, ih⟩ := packed_flatMap_bitsOfByte fuel (bits.drop 8) hdrop_lt
      refine ⟨pad, hpad, ?_⟩
      rw [ih, List.take_append_of_le_length (by omega : 8 ≤ bits.length),
        ← List.append_assoc, List.take_append_drop]

private def walkFrom : Tree → List Bool → Option Nat
  | .leaf s, [] => some s
  | .node z o, bit :: bs => walkFrom (if bit then o else z) bs
  | _, _ => none

private def Tree.addChecked (sym : Nat) : List Bool → Tree → Option Tree
  | [], Tree.none => some (.leaf sym)
  | [], Tree.leaf _ => Option.none
  | [], Tree.node _ _ => Option.none
  | bit :: bits, Tree.node z o =>
    if bit then (Tree.addChecked sym bits o).map (.node z ·)
    else (Tree.addChecked sym bits z).map (fun z' => .node z' o)
  | bit :: bits, Tree.none =>
    if bit then (Tree.addChecked sym bits Tree.none).map (.node Tree.none ·)
    else (Tree.addChecked sym bits Tree.none).map (fun z' => .node z' Tree.none)
  | _ :: _, Tree.leaf _ => Option.none

private theorem addChecked_spec (sym : Nat) :
    ∀ (bs : List Bool) (t t' : Tree),
      Tree.addChecked sym bs t = some t' →
      t' = t.add sym bs ∧
      walkFrom t' bs = some sym ∧
      (∀ (bs' : List Bool) (s' : Nat), walkFrom t bs' = some s' → walkFrom t' bs' = some s')
  | [], t, t', h => by
    cases t with
    | none =>
      simp only [Tree.addChecked, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, fun _ _ hw => by simp [walkFrom] at hw⟩
    | leaf _ => simp [Tree.addChecked] at h
    | node _ _ => simp [Tree.addChecked] at h
  | bit :: bits, t, t', h => by
    cases t with
    | leaf _ => simp [Tree.addChecked] at h
    | node z o =>
      cases bit with
      | false =>
        simp only [Tree.addChecked, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨z', hz', rfl⟩ := h
        obtain ⟨heq, hwalk, hpres⟩ := addChecked_spec sym bits z z' hz'
        refine ⟨by simp [Tree.add, heq], by simp [walkFrom, hwalk], ?_⟩
        intro bs' s' hw
        cases bs' with
        | nil => simp [walkFrom] at hw
        | cons b' bs' =>
          cases b' with
          | false =>
            simp only [walkFrom, Bool.false_eq_true, ↓reduceIte] at hw ⊢
            exact hpres bs' s' hw
          | true => simpa [walkFrom] using hw
      | true =>
        simp only [Tree.addChecked, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨o', ho', rfl⟩ := h
        obtain ⟨heq, hwalk, hpres⟩ := addChecked_spec sym bits o o' ho'
        refine ⟨by simp [Tree.add, heq], by simp [walkFrom, hwalk], ?_⟩
        intro bs' s' hw
        cases bs' with
        | nil => simp [walkFrom] at hw
        | cons b' bs' =>
          cases b' with
          | false => simpa [walkFrom] using hw
          | true =>
            simp only [walkFrom, ↓reduceIte] at hw ⊢
            exact hpres bs' s' hw
    | none =>
      cases bit with
      | false =>
        simp only [Tree.addChecked, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨z', hz', rfl⟩ := h
        obtain ⟨heq, hwalk, _⟩ := addChecked_spec sym bits Tree.none z' hz'
        refine ⟨by simp [Tree.add, heq], by simp [walkFrom, hwalk], ?_⟩
        intro bs' s' hw
        simp [walkFrom] at hw
      | true =>
        simp only [Tree.addChecked, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨o', ho', rfl⟩ := h
        obtain ⟨heq, hwalk, _⟩ := addChecked_spec sym bits Tree.none o' ho'
        refine ⟨by simp [Tree.add, heq], by simp [walkFrom, hwalk], ?_⟩
        intro bs' s' hw
        simp [walkFrom] at hw

private def buildFrom : List Nat → Tree → Option Tree
  | [], t => some t
  | s :: ss, t =>
    let bs := bitsOf s
    if bs.isEmpty then Option.none
    else match Tree.addChecked s bs t with
      | some t' => buildFrom ss t'
      | Option.none => Option.none

private theorem buildFrom_spec :
    ∀ (ss : List Nat) (t t' : Tree),
      buildFrom ss t = some t' →
      t' = ss.foldl (fun t s => t.add s (bitsOf s)) t ∧
      (∀ s ∈ ss, bitsOf s ≠ [] ∧ walkFrom t' (bitsOf s) = some s) ∧
      (∀ (bs' : List Bool) (s' : Nat), walkFrom t bs' = some s' → walkFrom t' bs' = some s')
  | [], t, t', h => by
    change some t = some t' at h
    have : t = t' := Option.some.inj h
    subst this
    exact ⟨rfl, fun _ hs => (by cases hs), fun _ _ hw => hw⟩
  | s :: ss, t, t', h => by
    dsimp only [buildFrom] at h
    by_cases hemp : (bitsOf s).isEmpty = true
    · simp only [hemp, ↓reduceIte] at h
      cases h
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      have hne : bitsOf s ≠ [] := by
        intro he
        exact hemp (by simp [he])
      cases hadd : Tree.addChecked s (bitsOf s) t with
      | none =>
        simp only [hadd] at h
        cases h
      | some t1 =>
        simp only [hadd] at h
        obtain ⟨heq1, hwalk1, hpres1⟩ := addChecked_spec s (bitsOf s) t t1 hadd
        obtain ⟨heq2, hmem2, hpres2⟩ := buildFrom_spec ss t1 t' h
        refine ⟨by simp [List.foldl_cons, ← heq1, heq2], ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨hne, hpres2 (bitsOf x) x hwalk1⟩
          · exact hmem2 x hx
        · intro bs' s' hw
          exact hpres2 bs' s' (hpres1 bs' s' hw)

private theorem buildFrom_ok : (buildFrom (List.range huffmanCode.size) .none).isSome = true := by
  decide +kernel

private theorem tree_code_spec :
    ∀ s < 257, bitsOf s ≠ [] ∧ walkFrom tree (bitsOf s) = some s := by
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp buildFrom_ok
  obtain ⟨heq, hmem, _⟩ := buildFrom_spec (List.range huffmanCode.size) .none t' ht'
  have htree : t' = tree := by simpa [tree] using heq
  intro s hs
  rw [← htree]
  exact hmem s (by simp [huffmanCode_size, hs])

private theorem readHuffman_of_walkFrom (t : Tree) :
    ∀ (bs : List Bool) (here : Tree) (since rest : List Bool) (sym : Nat),
      walkFrom here bs = some sym →
      bs ≠ [] →
      sym ≠ eos →
      readHuffman t here since (bs ++ rest) = (readHuffman t t [] rest).map (UInt8.ofNat sym :: ·)
  | [], _, _, _, _, _, hne, _ => (hne rfl).elim
  | [bit], here, since, rest, sym, hw, _, hsym => by
    cases here with
    | none => simp [walkFrom] at hw
    | leaf _ => simp [walkFrom] at hw
    | node z o =>
      cases bit with
      | false =>
        simp only [walkFrom, Bool.false_eq_true, ↓reduceIte] at hw
        cases z with
        | none => simp [walkFrom] at hw
        | node _ _ => simp [walkFrom] at hw
        | leaf s =>
          simp only [walkFrom, Option.some.injEq] at hw
          subst hw
          simp [readHuffman, hsym]
      | true =>
        simp only [walkFrom, ↓reduceIte] at hw
        cases o with
        | none => simp [walkFrom] at hw
        | node _ _ => simp [walkFrom] at hw
        | leaf s =>
          simp only [walkFrom, Option.some.injEq] at hw
          subst hw
          simp [readHuffman, hsym]
  | bit :: b' :: bs, here, since, rest, sym, hw, _, hsym => by
    cases here with
    | none => simp [walkFrom] at hw
    | leaf _ => simp [walkFrom] at hw
    | node z o =>
      cases bit with
      | false =>
        simp only [walkFrom, Bool.false_eq_true, ↓reduceIte] at hw
        cases hz : z with
        | none => rw [hz] at hw; simp [walkFrom] at hw
        | leaf _ => rw [hz] at hw; simp [walkFrom] at hw
        | node z' o' =>
          rw [hz] at hw
          simp only [List.cons_append, readHuffman, Bool.false_eq_true, ↓reduceIte]
          exact readHuffman_of_walkFrom t (b' :: bs) (.node z' o') (false :: since) rest sym hw
            (List.cons_ne_nil _ _) hsym
      | true =>
        simp only [walkFrom, ↓reduceIte] at hw
        cases ho : o with
        | none => rw [ho] at hw; simp [walkFrom] at hw
        | leaf _ => rw [ho] at hw; simp [walkFrom] at hw
        | node z' o' =>
          rw [ho] at hw
          simp only [List.cons_append, readHuffman, ↓reduceIte]
          exact readHuffman_of_walkFrom t (b' :: bs) (.node z' o') (true :: since) rest sym hw
            (List.cons_ne_nil _ _) hsym

private theorem readHuffman_pad (t : Tree) :
    ∀ (k m : Nat) (here : Tree) (since : List Bool) (sym : Nat),
      walkFrom here (List.replicate (k + m) true) = some sym →
      0 < m →
      since.length + k ≤ 7 →
      since.all id = true →
      readHuffman t here since (List.replicate k true) = .ok []
  | 0, _, _, since, _, _, _, hlen, hall => by
    simp [readHuffman, show since.length ≤ 7 by omega, hall]
  | k + 1, m, here, since, sym, hw, hm, hlen, hall => by
    have hrep : k + 1 + m = (k + m) + 1 := by omega
    rw [hrep, List.replicate_succ] at hw
    cases here with
    | none => simp [walkFrom] at hw
    | leaf _ => simp [walkFrom] at hw
    | node z o =>
      simp only [walkFrom, ↓reduceIte] at hw
      cases ho : o with
      | none => rw [ho] at hw; simp [walkFrom] at hw
      | leaf _ =>
        rw [ho] at hw
        have hpos : k + m ≠ 0 := by omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos
        rw [hr, List.replicate_succ] at hw
        simp [walkFrom] at hw
      | node z' o' =>
        rw [ho] at hw
        simp only [List.replicate_succ, readHuffman, ↓reduceIte]
        exact readHuffman_pad t k m (.node z' o') (true :: since) sym hw hm
          (by simp; omega) (by simp [hall])

private theorem readHuffman_encode (bs : List UInt8) (pad : Nat) (hpad : pad ≤ 7) :
    readHuffman tree tree [] (bs.flatMap (fun b => bitsOf b.toNat) ++ List.replicate pad true) =
      .ok bs := by
  induction bs with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append]
    have heos := (tree_code_spec eos (by decide)).2
    rw [eos_bits] at heos
    exact readHuffman_pad tree pad (30 - pad) tree [] eos
      (by rwa [show pad + (30 - pad) = 30 by omega])
      (by omega) (by simp; omega) rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    have hb : b.toNat < 256 := b.toNat_lt
    obtain ⟨hne, hwalk⟩ := tree_code_spec b.toNat (by omega)
    rw [readHuffman_of_walkFrom tree (bitsOf b.toNat) tree [] _ b.toNat hwalk hne
      (by simp [eos]; omega), ih]
    simp [Except.map]

private theorem readHuffman_huffman (own : Bytes) :
    readHuffman tree tree [] ((huffman own).flatMap bitsOfByte) = .ok own.toList := by
  unfold huffman
  obtain ⟨pad, hpad, heq⟩ := packed_flatMap_bitsOfByte _ _ (Nat.lt_succ_self _)
  rw [heq]
  exact readHuffman_encode own.toList pad hpad

/-! ## Limits and roundtrip -/

/-- Whether a decoder with these limits takes a number. -/
def Limits.takes (limits : Limits) (n : Nat) : Prop := n ≤ limits.number ∧ n < 128 ^ limits.octets

/-- And a string: its length as it is sent, and as it is meant. -/
def Limits.takesLiteral (limits : Limits) (own : Literal) : Prop :=
  own.bytes.size ≤ limits.string ∧ limits.takes (if own.isHuffman then (huffman own.bytes).length else own.bytes.size)

def Limits.takesAll (limits : Limits) : Representation → Prop
  | .indexed n | .resize n => limits.takes n
  | .literal _ (.index n) value => 0 < n ∧ limits.takes n ∧ limits.takesLiteral value
  | .literal _ (.literal name) value => limits.takesLiteral name ∧ limits.takesLiteral value

private theorem byteArray_toList_eq (b : Bytes) : b.toList = b.data.toList := by
  have hloop : ∀ i r, ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro i r
    fun_induction ByteArray.toList.loop b i r with
    | case1 i r hi ih =>
      rw [ih, List.reverse_cons, List.append_assoc]
      have hi' : i < b.data.toList.length := by simpa [ByteArray.size_data] using hi
      have hget : b.get! i = b.data.toList[i]'hi' := by
        have h1 : b.get! i = b[i] := by
          simp [ByteArray.get!, hi]
          rfl
        exact h1
      rw [hget]
      simp [List.drop_eq_getElem_cons hi']
    | case2 i r hi =>
      have : b.data.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa [ByteArray.size_data] using hi)
      simp [this]
  simpa [ByteArray.toList] using hloop 0 []

private theorem byteArray_toList_length (b : Bytes) : b.toList.length = b.size := by
  rw [byteArray_toList_eq, Array.length_toList, ByteArray.size_data]

private theorem byteArray_toArray_toList (b : Bytes) : b.toList.toArray = b.data := by
  rw [byteArray_toList_eq, Array.toArray_toList]

private theorem Literal.read_write (limits : Limits) (some_ : 0 < limits.octets)
    (own : Literal) (more : List UInt8) (taken : limits.takesLiteral own) :
    Literal.read limits (own.write ++ more) = .ok (own, more) := by
  cases own with
  | mk b isH =>
    let data := if isH then huffman b else b.toList
    let flags := if isH then 128 else 0
    have hflags_mod : flags % 2 ^ 7 = 0 := by cases isH <;> decide
    have hflags_lt : flags < 256 := by cases isH <;> decide
    have hdata_len : data.length = if isH then (huffman b).length else b.size := by
      cases isH <;> simp [data, byteArray_toList_length]
    have hnum : limits.takes data.length := by
      rw [hdata_len]
      exact taken.2
    obtain ⟨first, rest, hwrite, hdiv, hread⟩ := readNumber_writeNumber limits (data ++ more)
      (by decide) (by decide) hflags_mod hflags_lt hnum.1
      (Or.inr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnum.2)) some_
    have hwrite_lit : Literal.write { bytes := b, isHuffman := isH } ++ more =
        first :: (rest ++ (data ++ more)) := by
      simp [Literal.write, data, flags, hwrite, List.append_assoc]
    rw [hwrite_lit]
    have hfirst_lt : first.toNat < 256 := first.toNat_lt
    have hstr : ¬ limits.string < b.toList.length := by
      have h1 : b.size ≤ limits.string := taken.1
      rw [byteArray_toList_length]
      omega
    have hmk : ({ bytes := ⟨b.toList.toArray⟩, isHuffman := isH } : Literal) =
        { bytes := b, isHuffman := isH } := by
      simp only [Literal.mk.injEq, and_true]
      exact ByteArray.ext (byteArray_toArray_toList b)
    cases isH with
    | false =>
      have hlt : first.toNat < 128 := by simp [flags] at hdiv; omega
      simp only [Literal.read, hread, bind, Except.bind, List.length_append,
        show ¬ data.length + more.length < data.length by omega, ↓reduceIte,
        List.take_left, List.drop_left, show ¬ 128 ≤ first.toNat by omega]
      simp [data, hstr, pure, Except.pure, hmk]
    | true =>
      have hge : 128 ≤ first.toNat := by simp [flags] at hdiv; omega
      simp only [Literal.read, hread, bind, Except.bind, List.length_append,
        show ¬ data.length + more.length < data.length by omega, ↓reduceIte,
        List.take_left, List.drop_left, hge]
      simp [data, readHuffman_huffman, hstr, pure, Except.pure, hmk]

/-- spec 069 FR23: a representation is read back as it was written, whatever follows. -/
theorem Representation.read_write (limits : Limits) (some_ : 0 < limits.octets) (own : Representation) (more : List UInt8)
    (taken : limits.takesAll own) : Representation.read limits (own.write ++ more) = .ok (own, more) := by
  cases own with
  | indexed n =>
    obtain ⟨first, rest, hwrite, hdiv, hread⟩ := readNumber_writeNumber limits more
      (by decide) (by decide) (by decide : 0x80 % 2 ^ 7 = 0) (by decide : 0x80 < 256)
      taken.1 (Or.inr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) taken.2)) some_
    have h80 : 0x80 ≤ first.toNat := by simp at hdiv; omega
    simp [Representation.write, hwrite, Representation.read, h80, hread, Except.map]
  | resize n =>
    obtain ⟨first, rest, hwrite, hdiv, hread⟩ := readNumber_writeNumber limits more
      (by decide) (by decide) (by decide : 0x20 % 2 ^ 5 = 0) (by decide : 0x20 < 256)
      taken.1 (Or.inr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) taken.2)) some_
    have hlt : first.toNat < 64 := by simp at hdiv; omega
    have hge : 0x20 ≤ first.toNat := by simp at hdiv; omega
    simp [Representation.write, hwrite, Representation.read,
      show ¬ 0x80 ≤ first.toNat by omega, show ¬ 0x40 ≤ first.toNat by omega, hge, hread, Except.map]
  | literal indexing name value =>
    cases name with
    | index n =>
      obtain ⟨hpos, hn, hval⟩ := taken
      cases indexing with
      | incremental =>
        obtain ⟨first, rest, hwrite, hdiv, hread⟩ := readNumber_writeNumber limits (value.write ++ more)
          (by decide) (by decide) (by decide : 0x40 % 2 ^ 6 = 0) (by decide : 0x40 < 256)
          hn.1 (Or.inr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn.2)) some_
        have hlt : first.toNat < 128 := by simp at hdiv; omega
        have hge : 0x40 ≤ first.toNat := by simp at hdiv; omega
        have hval_rw := Literal.read_write limits some_ value more hval
        simp [Representation.write, Indexing.prefix', hwrite, Representation.read,
          show ¬ 0x80 ≤ first.toNat by omega, hge, hread,
          show n ≠ 0 by omega, hval_rw, bind, Except.bind, pure, Except.pure]
      | without =>
        obtain ⟨first, rest, hwrite, hdiv, hread⟩ := readNumber_writeNumber limits (value.write ++ more)
          (by decide) (by decide) (by decide : 0x00 % 2 ^ 4 = 0) (by decide : 0x00 < 256)
          hn.1 (Or.inr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn.2)) some_
        have hlt : first.toNat < 16 := by simp at hdiv; omega
        have hval_rw := Literal.read_write limits some_ value more hval
        simp [Representation.write, Indexing.prefix', hwrite, Representation.read,
          show ¬ 0x80 ≤ first.toNat by omega, show ¬ 0x40 ≤ first.toNat by omega,
          show ¬ 0x20 ≤ first.toNat by omega, show ¬ 0x10 ≤ first.toNat by omega, hread,
          show n ≠ 0 by omega, hval_rw, bind, Except.bind, pure, Except.pure]
      | never =>
        obtain ⟨first, rest, hwrite, hdiv, hread⟩ := readNumber_writeNumber limits (value.write ++ more)
          (by decide) (by decide) (by decide : 0x10 % 2 ^ 4 = 0) (by decide : 0x10 < 256)
          hn.1 (Or.inr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn.2)) some_
        have hlt : first.toNat < 32 := by simp at hdiv; omega
        have hge : 0x10 ≤ first.toNat := by simp at hdiv; omega
        have hval_rw := Literal.read_write limits some_ value more hval
        simp [Representation.write, Indexing.prefix', hwrite, Representation.read,
          show ¬ 0x80 ≤ first.toNat by omega, show ¬ 0x40 ≤ first.toNat by omega,
          show ¬ 0x20 ≤ first.toNat by omega, hge, hread,
          show n ≠ 0 by omega, hval_rw, bind, Except.bind, pure, Except.pure]
    | literal nameLit =>
      obtain ⟨hname, hval⟩ := taken
      cases indexing with
      | incremental =>
        obtain ⟨first, rest, hwrite, hdiv, hread⟩ := readNumber_writeNumber limits (nameLit.write ++ (value.write ++ more))
          (by decide) (by decide) (by decide : 0x40 % 2 ^ 6 = 0) (by decide : 0x40 < 256)
          (Nat.zero_le _) (Or.inl (by decide)) some_
        have hlt : first.toNat < 128 := by simp at hdiv; omega
        have hge : 0x40 ≤ first.toNat := by simp at hdiv; omega
        have hname_rw := Literal.read_write limits some_ nameLit (value.write ++ more) hname
        have hval_rw := Literal.read_write limits some_ value more hval
        simp [Representation.write, Indexing.prefix', hwrite, List.append_assoc, Representation.read,
          show ¬ 0x80 ≤ first.toNat by omega, hge, hread, hname_rw, hval_rw,
          bind, Except.bind, Except.map, pure, Except.pure]
      | without =>
        obtain ⟨first, rest, hwrite, hdiv, hread⟩ := readNumber_writeNumber limits (nameLit.write ++ (value.write ++ more))
          (by decide) (by decide) (by decide : 0x00 % 2 ^ 4 = 0) (by decide : 0x00 < 256)
          (Nat.zero_le _) (Or.inl (by decide)) some_
        have hlt : first.toNat < 16 := by simp at hdiv; omega
        have hname_rw := Literal.read_write limits some_ nameLit (value.write ++ more) hname
        have hval_rw := Literal.read_write limits some_ value more hval
        simp [Representation.write, Indexing.prefix', hwrite, List.append_assoc, Representation.read,
          show ¬ 0x80 ≤ first.toNat by omega, show ¬ 0x40 ≤ first.toNat by omega,
          show ¬ 0x20 ≤ first.toNat by omega, show ¬ 0x10 ≤ first.toNat by omega, hread,
          hname_rw, hval_rw, bind, Except.bind, Except.map, pure, Except.pure]
      | never =>
        obtain ⟨first, rest, hwrite, hdiv, hread⟩ := readNumber_writeNumber limits (nameLit.write ++ (value.write ++ more))
          (by decide) (by decide) (by decide : 0x10 % 2 ^ 4 = 0) (by decide : 0x10 < 256)
          (Nat.zero_le _) (Or.inl (by decide)) some_
        have hlt : first.toNat < 32 := by simp at hdiv; omega
        have hge : 0x10 ≤ first.toNat := by simp at hdiv; omega
        have hname_rw := Literal.read_write limits some_ nameLit (value.write ++ more) hname
        have hval_rw := Literal.read_write limits some_ value more hval
        simp [Representation.write, Indexing.prefix', hwrite, List.append_assoc, Representation.read,
          show ¬ 0x80 ≤ first.toNat by omega, show ¬ 0x40 ≤ first.toNat by omega,
          show ¬ 0x20 ≤ first.toNat by omega, hge, hread, hname_rw, hval_rw,
          bind, Except.bind, Except.map, pure, Except.pure]

/-! ## An encoder -/

private theorem Table.at?_place? {table : Table} {is : Field → Bool} {index : Nat} (h : table.place? is = some index) :
    ∃ own, table.at? index = some own ∧ is own = true := by
  have hany := List.find?_some h
  cases hat : table.at? index with
  | none => simp [hat] at hany
  | some own => exact ⟨own, rfl, by simpa [hat] using hany⟩

/-- What a literal does whose name is that of a field and whose value is too. -/
private theorem step_literal (limit : Nat) (table : Table) (indexing : Indexing) (name : Name) (value : Literal) (own : Field)
    (hname : match name with
      | .literal given => given.bytes = own.name
      | .index index => ∃ there, table.at? index = some there ∧ there.name = own.name)
    (hvalue : value.bytes = own.value) :
    step limit table (.literal indexing name value) =
      .ok (if indexing = .incremental then table.insert own else table, some own) := by
  cases name with
  | literal given =>
    simp only at hname
    simp [step, hname, hvalue, bind, Except.bind, pure, Except.pure]
  | index index =>
    obtain ⟨there, hat, hthere⟩ := hname
    simp [step, hat, hthere, hvalue, bind, Except.bind, pure, Except.pure]

/-- What an encoder picks for a field: its place, or a literal that says it. -/
private theorem Encoder.pick_cases (encoder : Encoder) (table : Table) (own : Field) :
    (∃ index, encoder.pick table own = .indexed index ∧ table.at? index = some own ∧ encoder.sensitive.contains own.name = false) ∨
      ∃ name, encoder.pick table own = .literal (if encoder.sensitive.contains own.name then .never else encoder.indexing) name
          { bytes := own.value, isHuffman := encoder.isHuffman } ∧
        match name with
        | .literal given => given.bytes = own.name
        | .index index => ∃ there, table.at? index = some there ∧ there.name = own.name := by
  unfold Encoder.pick
  dsimp only
  split
  · rename_i index h
    split at h
    · cases h
    · rename_i hs
      obtain ⟨there, hat, his⟩ := Table.at?_place? h
      have : there = own := by simpa using his
      subst this
      exact .inl ⟨index, rfl, hat, by simpa using hs⟩
  · refine .inr ⟨_, rfl, ?_⟩
    cases h : table.place? (·.name == own.name) with
    | some index =>
      obtain ⟨there, hat, his⟩ := Table.at?_place? h
      exact ⟨there, hat, by simpa using his⟩
    | none => rfl

/-- And what that does to the table, whatever its limit is: that is for an update of its size alone. -/
private theorem Encoder.step_pick (encoder : Encoder) (table : Table) (own : Field) :
    ∃ after, ∀ limit, step limit table (encoder.pick table own) = .ok (after, some own) := by
  rcases encoder.pick_cases table own with ⟨index, hpick, hat, _⟩ | ⟨name, hpick, hname⟩
  · exact ⟨table, fun _ => by rw [hpick]; simp [step, hat]⟩
  · exact ⟨_, fun limit => by rw [hpick]; exact step_literal limit table _ name _ own hname rfl⟩

/-- spec 069 FR8, FR23: what an encoder writes says just the fields that it was given, in their order, whatever the table has, whatever the encoder
chooses, and wherever in its block it stands. -/
theorem Encoder.run_pickAll (encoder : Encoder) (limit : Nat) (isBehind : Bool) (table : Table) (all : Fields) :
    ∃ after, run limit isBehind table (encoder.pickAll table all) = .ok (after, all) := by
  induction all generalizing isBehind table with
  | nil => exact ⟨table, rfl⟩
  | cons own more ih =>
    obtain ⟨after, hstep⟩ := encoder.step_pick table own
    obtain ⟨last, hrun⟩ := ih true after
    refine ⟨last, ?_⟩
    simp only [Encoder.pickAll, hstep 0]
    rcases encoder.pick_cases table own with ⟨index, hpick, _, _⟩ | ⟨name, hpick, _⟩ <;>
    · have hnow := hstep limit
      rw [hpick] at hnow ⊢
      simp only [run, hnow, bind, Except.bind, Option.isSome_some, Bool.or_true, hrun, pure, Except.pure, Option.toList_some,
        List.cons_append, List.nil_append]

private theorem Table.fitting_fitting (room : Nat) (all : List Field) : Table.fitting room (Table.fitting room all) = Table.fitting room all := by
  induction all generalizing room with
  | nil => rfl
  | cons own more ih =>
    by_cases h : sizeOf own ≤ room <;> simp [Table.fitting, h, ih]

/-- spec 069 FR8: what an encoder writes behind the updates that it owes says just its fields too, when the last size is one that the decoder lets
it have: each update is taken, and the table is the one that the encoder went by. -/
theorem Encoder.run_updates (encoder : Encoder) (limit : Nat) (table : Table) (sizes : List Nat) (all : Fields)
    (h : ∀ last, sizes.getLast? = some last → last ≤ limit) :
    ∃ after, run limit false table (updates sizes ++ encoder.pickAll (table.resizeAll sizes) all) = .ok (after, all) := by
  unfold updates Table.resizeAll
  cases hl : sizes.getLast? with
  | none => exact encoder.run_pickAll limit false table all
  | some last =>
    have hlast : last ≤ limit := h last hl
    obtain ⟨after, hrun⟩ := encoder.run_pickAll limit false ((table.resize (sizes.foldl min last)).resize last) all
    refine ⟨after, ?_⟩
    by_cases hless : sizes.foldl min last < last
    · have hleast : sizes.foldl min last ≤ limit := Nat.le_trans (Nat.le_of_lt hless) hlast
      simp [hless, run, step, hleast, hlast, hrun, bind, Except.bind, pure, Except.pure]
    · have hle : ∀ (all : List Nat) (most : Nat), all.foldl min most ≤ most := by
        intro all
        induction all with
        | nil => exact fun _ => Nat.le_refl _
        | cons one more ih => exact fun most => Nat.le_trans (ih _) (Nat.min_le_left _ _)
      have hsame : sizes.foldl min last = last := Nat.le_antisymm (hle sizes last) (Nat.le_of_not_lt hless)
      have htwice : (table.resize last).resize last = table.resize last := by simp [Table.resize, Table.fitting_fitting]
      rw [hsame, htwice] at hrun
      simp [hsame, htwice, run, step, hlast, hrun, bind, Except.bind, pure, Except.pure]

/-- spec 069 FR8: a field whose name an encoder keeps out of the tables is a literal that is never indexed, whatever the tables have, and it leaves
them as they are. -/
theorem Encoder.pick_sensitive (encoder : Encoder) (limit : Nat) (table : Table) (own : Field) (h : encoder.sensitive.contains own.name = true) :
    neverIndexed [encoder.pick table own] = [true] ∧ step limit table (encoder.pick table own) = .ok (table, some own) := by
  rcases encoder.pick_cases table own with ⟨_, _, _, hs⟩ | ⟨name, hpick, hname⟩
  · rw [h] at hs; cases hs
  · simp only [h, ↓reduceIte] at hpick
    rw [hpick]
    exact ⟨rfl, by rw [step_literal limit table _ name _ own hname rfl]; rfl⟩

end Net.Hpack
