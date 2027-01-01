import Compression.Encoders.Brotli.Store
import Compression.Encoders.Zlib.CodesLaws
import Compression.Encoders.Zlib.LengthsLaws
import Compression.Encoders.Zlib.BlockLaws

/-!
# What Brotli's encoder sends is what its fields say

The first layer of `firefox_brotli_streams_decode_to_their_input`: a list of `Field`s goes out as the bits of each, one after the other, when each value has no
more bits than its field.
-/

namespace Compression.Encoders.Brotli

open Zlib (Bits)

/-- The bits of some fields, the first one first. -/
def fieldsBits (fields : List Field) : List Bool := fields.flatMap fun (value, count) => numberBits count value

/-- Each value has no more bits than its field. -/
def Fit (fields : List Field) : Prop := ∀ f ∈ fields, f.1 < 2 ^ f.2

theorem fit_append {a b : List Field} : Fit (a ++ b) ↔ Fit a ∧ Fit b := by
  simp only [Fit, List.mem_append]
  exact ⟨fun h => ⟨fun f hf => h f (.inl hf), fun f hf => h f (.inr hf)⟩, fun ⟨ha, hb⟩ f hf => hf.elim (ha f) (hb f)⟩

theorem fieldsBits_append (a b : List Field) : fieldsBits (a ++ b) = fieldsBits a ++ fieldsBits b := by
  simp [fieldsBits]

/-- spec 062 FR17: what `sendAll` sends stands behind what there was. -/
theorem sendAll_spec : ∀ {b : Bits} (fields : List Field), b.Right → Fit fields →
    (sendAll b fields).Right ∧ (sendAll b fields).list = b.list ++ fieldsBits fields
  | b, [], h, _ => ⟨h, by simp [sendAll, fieldsBits]⟩
  | b, (value, count) :: rest, h, hf => by
    have ⟨h1, h2⟩ := Bits.send_spec h (hf (value, count) (.head _))
    have ⟨h3, h4⟩ := sendAll_spec (b := b.send value count) rest h1 fun f hm => hf f (.tail _ hm)
    refine ⟨?_, ?_⟩
    · simpa [sendAll, List.foldl_cons] using h3
    · have e : sendAll b ((value, count) :: rest) = sendAll (b.send value count) rest := by simp [sendAll, List.foldl_cons]
      rw [e, h4, h2, List.append_assoc]
      simp [fieldsBits]

end Compression.Encoders.Brotli

/-! ## Codes that use every sequence of bits -/

namespace Compression

/-- The code of a symbol in a tree that uses every sequence of bits: the edges from the root to its leaf. -/
def Full.Leads : Full → (code : List Bool) → (s : Nat) → Prop
  | .symbol t, [], s => t = s
  | .node l _, false :: bs, s => l.Leads bs s
  | .node _ r, true :: bs, s => r.Leads bs s
  | _, _, _ => False

theorem Full.finds_read {ε : Type} : {f : Full} → {code : List Bool} → {s : Nat} → f.Leads code s → (pos : Nat) →
    Reader.Finds (f.read : Reader ε Nat) pos code s
  | .symbol _, [], _, h, pos => by cases h; exact Reader.finds_pure _ pos
  | .node l _, false :: _, _, h, pos => Reader.finds_branch (b := false) (finds_read (f := l) h (pos + 1))
  | .node _ r, true :: _, _, h, pos => Reader.finds_branch (b := true) (finds_read (f := r) h (pos + 1))
  | .symbol _, _ :: _, _, h, _ => by cases h
  | .node .., [], _, h, _ => by cases h

/-- A path in a tree is one in the tree that uses every sequence of bits, where it is one. -/
theorem Tree.full?_leads : {t : Tree} → {f : Full} → t.full? = some f → {code : List Bool} → {s : Nat} → t.Leads code s → f.Leads code s
  | .symbol _, f, h, [], _, hl => by cases h; exact hl
  | .node l r, f, h, false :: bs, s, hl => by
    unfold Tree.full? at h
    split at h
    · next fl fr hl' hr' => cases h; exact full?_leads hl' (t := l) hl
    · cases h
  | .node l r, f, h, true :: bs, s, hl => by
    unfold Tree.full? at h
    split at h
    · next fl fr hl' hr' => cases h; exact full?_leads hr' (t := r) hl
    · cases h
  | .unused, _, h, _, _, _ => by cases h
  | .symbol _, _, _, _ :: _, _, hl => by cases hl
  | .node .., _, _, [], _, hl => by cases hl

end Compression

namespace Compression

/-- Each symbol of a code that uses every sequence of bits has the code that its length gives it. -/
theorem Full.leads_ofLengths {most : Nat} {lengths : List Nat} {f : Full} (h : Full.ofLengths? most lengths = some f) :
    ∀ e ∈ codesOf most lengths, f.Leads e.2 e.1 := by
  unfold Full.ofLengths? at h
  split at h
  · next t ht => exact fun e he => Tree.full?_leads h ((Tree.leads_insertAll _ _ ht).1 e he)
  · cases h

end Compression

namespace Compression.Encoders.Brotli

open Zlib (genCodes genCodesFrom genCodesFrom_spec genCodesFrom_length)

/-- The symbol `s` goes out as the code of `codes`, which a code that uses every sequence of bits reads back. -/
def Sends (codes : Array (Nat × Nat)) (f : Full) (s : Nat) : Prop :=
  codes[s]!.1 < 2 ^ codes[s]!.2 ∧ f.Leads (numberBits codes[s]!.2 codes[s]!.1) s

/-- spec 062 FR17: what `gen_codes`, which always reckons with fifteen bits, gives from the lengths of a code of at most `most` bits that uses every sequence of bits is
that code, for each symbol that has a length. -/
theorem genCodes_sends {most : Nat} (hm : most ≤ 15) {lengths : List Nat} (hl : ∀ l ∈ lengths, l ≤ most) {f : Full}
    (hf : Full.ofLengths? most lengths = some f) {s : Nat} (hs : s < lengths.length) (h0 : lengths.getD s 0 ≠ 0) : Sends (genCodes lengths) f s := by
  have ⟨_, h2, h3⟩ := genCodesFrom_spec lengths (0 :: smallestCodes lengths 15 1 0).toArray 0 s hs h0
  have at_ : (genCodes lengths)[s]! = (genCodesFrom (0 :: smallestCodes lengths 15 1 0).toArray lengths).getD s (0, 0) := by
    unfold genCodes
    rw [getElem!_pos _ _ (by rw [List.size_toArray, genCodesFrom_length]; exact hs), List.getElem_toArray, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [genCodesFrom_length]; exact hs)]
    rfl
  unfold Sends
  rw [at_]
  rw [Nat.zero_add] at h3
  have more := Zlib.smallestCodes_more lengths most (15 - most) 1 0
  rw [show most + (15 - most) = 15 by omega] at more
  rw [more, ← List.cons_append, Zlib.assignCodes_more] at h3
  · rw [more]
    exact ⟨by rw [← more]; exact h2, Full.leads_ofLengths hf _ h3⟩
  · intro l h
    have len : ∀ (left length code : Nat), (smallestCodes lengths left length code).length = left := by
      intro left
      induction left with
      | zero => intro _ _; rfl
      | succ left ih => intro length code; rw [smallestCodes]; dsimp only; rw [List.length_cons, ih]
    rw [List.length_cons, len]
    have := hl l h
    omega

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

open Reader (Finds finds_bind finds_map finds_number finds_pure)

/-- The bits of two fields are those of one, then the other. -/
theorem fieldsBits_cons (f : Field) (rest : List Field) : fieldsBits (f :: rest) = numberBits f.2 f.1 ++ fieldsBits rest := by
  simp [fieldsBits]

theorem fieldsBits_nil : fieldsBits [] = [] := rfl

/-- spec 062 FR17: a code of one symbol, as `codingOf` writes it, is read as that symbol: a simple code whose NSYM is 1 (RFC 7932 §3.4). -/
theorem finds_one_symbol (a : Brotli.Alphabet) {s : Nat} (hs : s < a.size) (hb : s < 2 ^ a.bits) (pos : Nat) :
    Finds (Brotli.readCode a : Reader Brotli.Error Brotli.Code) pos (fieldsBits [(1, 4), (s, a.bits)]) (.symbol s) := by
  have parts : fieldsBits [(1, 4), (s, a.bits)] = numberBits 2 1 ++ (numberBits 2 0 ++ numberBits a.bits s) := by
    rw [fieldsBits_cons, fieldsBits_cons, fieldsBits_nil, List.append_nil]
    rw [show (1 : Nat) = 1 + 2 ^ 2 * 0 from rfl, numberBits_add 2 2 1 0 (by decide)]
    simp
  rw [parts]
  unfold Brotli.readCode
  refine finds_bind (finds_number (by decide) pos) ?_
  rw [ite_eq_left (show (1 : Nat) = Gen.Brotli.simpleKind from rfl)]
  unfold Brotli.readSimple
  refine finds_bind (finds_number (n := Gen.Brotli.NSYM.field.count) (value := 0) (by decide) _) ?_
  have hc : Gen.Brotli.NSYM.of 0 = 1 := by decide
  rw [hc]
  dsimp only
  have hsym : Finds (Brotli.readSymbols a 1 [] : Reader Brotli.Error (List Nat)) (pos + (numberBits 2 1).length + (numberBits 2 0).length)
      (numberBits a.bits s) [s] := by
    unfold Brotli.readSymbols
    refine finds_map (finds_number hb _) ?_
    rw [ite_eq_right (by omega)]
    unfold Brotli.readSymbols
    exact finds_pure _ _
  refine finds_map hsym ?_
  rw [ite_eq_right (by simp)]
  exact finds_pure _ _

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

open Reader (Finds finds_bind finds_map finds_number finds_pure)

/-- The bits of some symbols, each in the same width. -/
def symbolsBits (bits : Nat) (symbols : List Nat) : List Bool := symbols.flatMap (numberBits bits)

/-- spec 062 FR17: the symbols of a simple code are read one after the other, behind those that were read, when each is in the alphabet and fits its width. -/
theorem finds_readSymbols (a : Brotli.Alphabet) : ∀ (symbols read : List Nat) (pos : Nat), (∀ s ∈ symbols, s < a.size ∧ s < 2 ^ a.bits) →
    Finds (Brotli.readSymbols a symbols.length read : Reader Brotli.Error (List Nat)) pos (symbolsBits a.bits symbols) (read ++ symbols)
  | [], read, pos, _ => by unfold Brotli.readSymbols; simpa [symbolsBits] using finds_pure read pos
  | s :: rest, read, pos, h => by
    have ⟨hs, hb⟩ := h s (.head _)
    unfold Brotli.readSymbols
    have e : symbolsBits a.bits (s :: rest) = numberBits a.bits s ++ symbolsBits a.bits rest := by simp [symbolsBits]
    rw [e]
    refine finds_bind (finds_number hb pos) ?_
    rw [ite_eq_right (by omega)]
    have := finds_readSymbols a rest (read ++ [s]) (pos + (numberBits a.bits s).length) fun t ht => h t (.tail _ ht)
    simpa using this

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

open Zlib (Shape sumOf)

/-- When no leaf is deeper than `most`, nothing overflows. -/
theorem Shape.overflow_zero {most : Nat} : ∀ (t : Shape) (d : Nat), (∀ leaf ∈ t.leaves d, leaf.2 ≤ most) → t.overflow most d = 0
  | .symbol s, d, h => by
    have := h (s, d) (by simp [Shape.leaves])
    simp only [Shape.overflow]
    rw [ite_eq_right (by dsimp only at this; omega)]
  | .father n m, d, h => by
    have hn := Shape.overflow_zero n (d + 1) fun leaf hl => h leaf (by simp [Shape.leaves, hl])
    have hm := Shape.overflow_zero m (d + 1) fun leaf hl => h leaf (by simp [Shape.leaves, hl])
    -- A leaf lies below a father at a greater depth, so the father is no deeper than `most` either.
    have hd : d < most := by
      have : ∀ (t : Shape) (d : Nat), ∃ leaf ∈ t.leaves d, d ≤ leaf.2 := fun t d => by
        induction t generalizing d with
        | symbol s => exact ⟨(s, d), by simp [Shape.leaves]⟩
        | father a _ ih _ =>
          have ⟨leaf, hl, hle⟩ := ih (d + 1)
          exact ⟨leaf, by simp [Shape.leaves, hl], by omega⟩
      have ⟨leaf, hl, hle⟩ := this n (d + 1)
      have := h leaf (by simp [Shape.leaves, hl])
      omega
    simp only [Shape.overflow, hn, hm]
    rw [ite_eq_right (by omega)]

/-- spec 062 FR17: the leaves of a tree whose codes are no longer than `most`, from the root on, reach Kraft's sum exactly: every sequence of bits begins with one of
their codes. -/
theorem Shape.sumOf_leaves {most : Nat} (t : Shape) (h : ∀ leaf ∈ t.leaves 0, leaf.2 ≤ most) : sumOf most (t.leaves 0) = 2 ^ most := by
  have := ((Zlib.Shape.sum_leaves most t 0).1 (Nat.zero_le _))
  rw [Shape.overflow_zero t 0 h, Nat.sub_zero] at this
  omega

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

/-- spec 062 FR17: what `depths` gives are the leaves of one tree, none of them deeper than `most`. -/
theorem depths_spec {most : Nat} {used : List (Nat × Nat)} : ∀ {fuel least : Nat} {leaves : List (Nat × Nat)}, depths most used fuel least = some leaves →
    ∃ tree least', treeOf used least' = some tree ∧ leaves = tree.leaves 0 ∧ ∀ leaf ∈ leaves, leaf.2 ≤ most
  | 0, _, _, h => by cases h
  | fuel + 1, least, leaves, h => by
    unfold depths at h
    split at h
    · cases h
    · next tree ht =>
      dsimp only at h
      split at h
      · next hall =>
        cases h
        exact ⟨tree, least, ht, rfl, fun leaf hl => by simpa using List.all_eq_true.1 hall leaf hl⟩
      · exact depths_spec h

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

open Zlib (Shape)

/-- The symbols of some nodes, one after the other. -/
def nodesSymbols (nodes : List (Nat × Shape)) : List Nat := nodes.flatMap (·.2.symbols)

theorem takeLeast_perm : ∀ {symbols unions : List (Nat × Shape)} {a : Nat × Shape} {symbols' unions' : List (Nat × Shape)},
    takeLeast symbols unions = some (a, symbols', unions') → (a :: (symbols' ++ unions')).Perm (symbols ++ unions)
  | [], [], _, _, _, h => by cases h
  | x :: symbols, [], _, _, _, h => by simp [takeLeast] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | [], y :: unions, _, _, _, h => by simp [takeLeast] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | x :: symbols, y :: unions, a, s', u', h => by
    simp only [takeLeast] at h
    by_cases hl : x.1 ≤ y.1
    · rw [ite_eq_left hl] at h; simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
    · rw [ite_eq_right hl] at h; simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact (List.perm_middle (a := y) (l₁ := x :: symbols) (l₂ := unions)).symm

theorem takeLeast_none : ∀ {symbols unions : List (Nat × Shape)}, takeLeast symbols unions = none → symbols = [] ∧ unions = []
  | [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, [], h => by simp [takeLeast] at h
  | [], _ :: _, h => by simp [takeLeast] at h
  | x :: _, y :: _, h => by simp only [takeLeast] at h; by_cases hl : x.1 ≤ y.1 <;> simp [hl] at h

/-- spec 062 FR17: the tree that `union` makes of some nodes has the symbols of all of them. -/
theorem union_symbols : ∀ {fuel : Nat} {symbols unions : List (Nat × Shape)} {t : Shape}, union fuel symbols unions = some t →
    t.symbols.Perm (nodesSymbols (symbols ++ unions))
  | 0, _, _, _, h => by cases h
  | fuel + 1, symbols, unions, t, h => by
    unfold union at h
    split at h
    · cases h
    · next a s1 u1 h1 =>
      have p1 := takeLeast_perm h1
      split at h
      · next h2 =>
        cases h
        have ⟨e1, e2⟩ := takeLeast_none h2
        subst e1 e2
        have := (List.Perm.flatMap_right (fun n : Nat × Shape => n.2.symbols) p1)
        simpa [nodesSymbols] using this
      · next b s2 u2 h2 =>
        have p2 := takeLeast_perm h2
        have ih := union_symbols h
        refine ih.trans ?_
        have all : (a :: b :: (s2 ++ u2)).Perm (symbols ++ unions) := ((p2.cons a)).trans p1
        have := List.Perm.flatMap_right (fun n : Nat × Shape => n.2.symbols) all
        refine List.Perm.trans ?_ this
        simp only [nodesSymbols, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, Shape.symbols]
        -- s2 ++ (u2 ++ [father]) against a, b, s2, u2
        have : (s2.flatMap (·.2.symbols) ++ (u2.flatMap (·.2.symbols) ++ (a.2.symbols ++ b.2.symbols))).Perm
            (a.2.symbols ++ (b.2.symbols ++ (s2.flatMap (·.2.symbols) ++ u2.flatMap (·.2.symbols)))) := by
          rw [← List.append_assoc (s2.flatMap _)]
          refine List.perm_append_comm.trans ?_
          simp only [List.append_assoc]; exact List.Perm.refl _
        exact this

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

open Zlib (Shape place place_spec sumOf)

theorem lengthsBy_eq (leaves : List (Nat × Nat)) (size : Nat) : lengthsBy leaves size = (place leaves (.replicate size 0)).toList := rfl

theorem kraft_replicate (most size : Nat) : kraft most (Array.replicate size 0).toList = 0 := by
  simp [kraft, List.map_replicate]

/-- spec 062 FR17: the lengths of leaves that are no deeper than `most`, with distinct symbols below `size`, from a tree that has no leaf at its root, give a code
that uses every sequence of bits: they reach Kraft's sum. -/
theorem lengthsBy_full {most size : Nat} {tree : Shape} (hn : ((tree.leaves 0).map (·.1)).Nodup)
    (hs : ∀ leaf ∈ tree.leaves 0, leaf.1 < size ∧ 1 ≤ leaf.2) (hm : ∀ leaf ∈ tree.leaves 0, leaf.2 ≤ most) :
    ∃ f, Full.ofLengths? most (lengthsBy (tree.leaves 0) size) = some f := by
  have ⟨p1, p2, p3, p4⟩ := place_spec (most := most) (tree.leaves 0) (.replicate size 0) hn fun leaf hl => by
    have ⟨a, b⟩ := hs leaf hl
    exact ⟨by simpa using a, by rw [getElem!_pos (Array.replicate size 0 : Array Nat) leaf.1 (by simpa using a)]; simp, b⟩
  rw [kraft_replicate, Nat.zero_add, Shape.sumOf_leaves tree hm] at p4
  have all : ∀ l ∈ lengthsBy (tree.leaves 0) size, l ≤ most := by
    intro l hl
    rw [lengthsBy_eq] at hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hi' : i < (place (tree.leaves 0) (.replicate size 0)).size := by simpa using hi
    by_cases hin : i ∈ (tree.leaves 0).map (·.1)
    · obtain ⟨leaf, hl', rfl⟩ := List.mem_map.1 hin
      have := p2 leaf hl'
      rw [getElem!_pos (place (tree.leaves 0) (.replicate size 0)) leaf.1 hi'] at this
      simp only [Array.getElem_toList]
      rw [this]
      exact hm leaf hl'
    · have := p3 i hin
      rw [getElem!_pos (place (tree.leaves 0) (.replicate size 0)) i hi', getElem!_pos (Array.replicate size 0 : Array Nat) i (by simpa [p1] using hi')] at this
      simp only [Array.getElem_toList]
      rw [this]
      simp
  exact Option.isSome_iff_exists.1 ((Full.ofLengths?_isSome all).2 (by rw [lengthsBy_eq]; exact p4))

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

open Zlib (Shape)

/-- spec 062 FR17: the tree of some symbols has those symbols and no others. -/
theorem treeOf_symbols {used : List (Nat × Nat)} {least : Nat} {tree : Shape} (h : treeOf used least = some tree) :
    tree.symbols.Perm (used.map (·.1)) := by
  unfold treeOf at h
  have p := union_symbols h
  refine p.trans ?_
  simp only [nodesSymbols, List.append_nil, List.flatMap_map, Shape.symbols]
  have sorted := List.mergeSort_perm (used.map fun (symbol, count) => (max count least, symbol))
    (fun a b => a.1 < b.1 || a.1 = b.1 && b.2 ≤ a.2)
  have := List.Perm.flatMap_right (fun p : Nat × Nat => [p.2]) sorted
  have e : ∀ l : List (Nat × Nat), l.flatMap (fun p => [p.2]) = l.map (·.2) := fun l => by induction l <;> simp_all
  rw [e, e] at this
  have e2 : (used.map fun x : Nat × Nat => match x with | (symbol, count) => (max count least, symbol)).map (·.2) = used.map (·.1) := by
    induction used <;> simp_all
  rw [e2] at this
  have e3 : ∀ l : List (Nat × Nat), l.flatMap (fun a => [a.2]) = l.map (·.2) := e
  rw [e3]
  exact this

/-- The symbols of the leaves of a tree, in the order of the tree. -/
theorem leaves_symbols (tree : Shape) : (tree.leaves 0).map (·.1) = tree.symbols := Zlib.Shape.leaves_symbols tree 0

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

open Zlib (Shape)

/-- The depths of the leaves of a tree, in its order. -/
def depthsOf (t : Shape) : List Nat := (t.leaves 0).map (·.2)

/-- The depths that a tree gives its leaves from a depth on, by recursion on the tree, as a function of the tree's shape alone. -/
def depthsFrom : Shape → Nat → List Nat
  | .symbol _, d => [d]
  | .father a b, d => depthsFrom a (d + 1) ++ depthsFrom b (d + 1)

theorem depthsFrom_eq : ∀ (t : Shape) (d : Nat), (t.leaves d).map (·.2) = depthsFrom t d
  | .symbol _, _ => rfl
  | .father a b, d => by simp [Shape.leaves, depthsFrom, depthsFrom_eq a, depthsFrom_eq b]

/-- The shape of a tree without its symbols. -/
inductive Form where
  | leaf
  | node (a b : Form)
deriving DecidableEq

def formOf : Shape → Form
  | .symbol _ => .leaf
  | .father a b => .node (formOf a) (formOf b)

def Form.depths : Form → Nat → List Nat
  | .leaf, d => [d]
  | .node a b, d => a.depths (d + 1) ++ b.depths (d + 1)

def Form.size : Form → Nat
  | .leaf => 1
  | .node a b => a.size + b.size

theorem depthsFrom_form : ∀ (t : Shape) (d : Nat), depthsFrom t d = (formOf t).depths d
  | .symbol _, _ => rfl
  | .father a b, d => by simp [depthsFrom, formOf, Form.depths, depthsFrom_form a, depthsFrom_form b]

theorem size_form : ∀ t : Shape, (formOf t).size = t.symbols.length
  | .symbol _ => rfl
  | .father a b => by simp [formOf, Form.size, Shape.symbols, size_form a, size_form b]

/-- All forms with up to `n` leaves. -/
def Form.upTo : Nat → List Form
  | 0 => []
  | n + 1 => .leaf :: ((Form.upTo n).flatMap fun a => (Form.upTo n).filterMap fun b => if a.size + b.size ≤ n + 1 then some (.node a b) else none)

theorem Form.size_pos : ∀ f : Form, 1 ≤ f.size
  | .leaf => by simp [Form.size]
  | .node a b => by have := a.size_pos; simp [Form.size]; omega

theorem Form.mem_upTo : ∀ (f : Form) (n : Nat), f.size ≤ n → f ∈ Form.upTo n
  | .leaf, n + 1, _ => by simp [Form.upTo]
  | .leaf, 0, h => by simp [Form.size] at h
  | .node a b, 0, h => by have := a.size_pos; simp [Form.size] at h; omega
  | .node a b, n + 1, h => by
    have ha := b.size_pos
    have hb := a.size_pos
    simp only [Form.size] at h
    simp only [Form.upTo, List.mem_cons, List.mem_flatMap, List.mem_filterMap]
    exact .inr ⟨a, a.mem_upTo n (by omega), b, b.mem_upTo n (by omega), by simp [h]⟩

/-- The lengths of the simple codes of more than one symbol: "if NSYM = 2, both symbols have code length 1", "if NSYM = 3, the code lengths for the symbols are 1, 2, 2", and "if NSYM = 4, the code lengths (in order of symbols decoded) depend on the
tree-select bit: 2, 2, 2, 2 (tree-select bit 0), or 1, 2, 3, 3 (tree-select bit 1)" (RFC 7932 §3.4). -/
def lengthsOfFew : List (List Nat) :=
  let of4 := [List.replicate 4 2, [1, 2, 3, 3]]
  [1, 1] :: [1, 2, 2] :: of4

/-- spec 062 FR17: the depths of a tree of two to four leaves are, in some order, those of a simple code. -/
theorem shapes_of_few (t : Shape) (h2 : 2 ≤ t.symbols.length) (h4 : t.symbols.length ≤ 4) : ∃ row ∈ lengthsOfFew, (depthsOf t).Perm row := by
  unfold depthsOf
  rw [depthsFrom_eq, depthsFrom_form]
  rw [← size_form] at h2 h4
  have all : ∀ f ∈ Form.upTo 4, 2 ≤ f.size → ∃ row ∈ lengthsOfFew, (f.depths 0).Perm row := by decide
  exact all (formOf t) ((formOf t).mem_upTo 4 h4) h2

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

/-- `pull` takes out one of the symbols with the shortest length, and keeps the others. -/
theorem pull_spec (length : Nat → Nat) : ∀ (s : Nat) (rest : List Nat),
    ((pull length s rest).1 :: (pull length s rest).2).Perm (s :: rest) ∧ ∀ t ∈ s :: rest, length (pull length s rest).1 ≤ length t
  | s, [] => ⟨.refl _, fun t ht => by simp at ht; subst ht; simp [pull]⟩
  | s, t :: rest => by
    by_cases hlt : length t < length s
    · have e : pull length s (t :: rest) = ((pull length t rest).1, s :: (pull length t rest).2) := by simp [pull, hlt]
      rw [e]
      have ⟨p, m⟩ := pull_spec length t rest
      refine ⟨(List.Perm.swap s (pull length t rest).1 _).trans (p.cons s), fun u hu => ?_⟩
      simp only [List.mem_cons] at hu
      rcases hu with hu | hu | hu
      · rw [hu]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (m t (.head _)) hlt)
      · rw [hu]; exact m _ (.head _)
      · exact m u (.tail _ hu)
    · have e : pull length s (t :: rest) = ((pull length s rest).1, t :: (pull length s rest).2) := by simp [pull, hlt]
      rw [e]
      have ⟨p, m⟩ := pull_spec length s rest
      refine ⟨(List.Perm.swap t (pull length s rest).1 _).trans ((p.cons t).trans (List.Perm.swap s t rest)), fun u hu => ?_⟩
      simp only [List.mem_cons] at hu
      rcases hu with hu | hu | hu
      · rw [hu]; exact m _ (.head _)
      · rw [hu]; exact Nat.le_trans (m s (.head _)) (Nat.le_of_not_lt hlt)
      · exact m u (.tail _ hu)

/-- spec 062 FR17: `sortByLength` puts the symbols in the order of their lengths, and keeps all of them, when the fuel is enough. -/
theorem sortByLength_spec (length : Nat → Nat) : ∀ (fuel : Nat) (symbols : List Nat), symbols.length ≤ fuel →
    (sortByLength length fuel symbols).Perm symbols ∧ ((sortByLength length fuel symbols).map length).Pairwise (· ≤ ·)
  | _, [], _ => by cases ‹Nat› <;> simp [sortByLength]
  | 0, _ :: _, h => by simp at h
  | fuel + 1, s :: rest, h => by
    simp only [sortByLength]
    have ⟨p, m⟩ := pull_spec length s rest
    have len : (pull length s rest).2.length ≤ fuel := by
      have := p.length_eq; simp at this h; omega
    have ⟨p2, s2⟩ := sortByLength_spec length fuel (pull length s rest).2 len
    refine ⟨(p2.cons _).trans p, ?_⟩
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun x hx => ?_, s2⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact m t ((p.subset (.tail _ (p2.subset ht))))

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

/-- spec 062 FR17: when the lengths of some symbols are, in some order, one of the rows, the symbols sorted by length have that row's lengths in its order. -/
theorem sorted_lengths {length : Nat → Nat} {symbols row : List Nat} (hs : symbols.length ≤ 4) (hrow : row.Pairwise (· ≤ ·))
    (hp : (symbols.map length).Perm row) : (sortByLength length 4 symbols).map length = row := by
  have ⟨p, s⟩ := sortByLength_spec length 4 symbols hs
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => Nat.le_antisymm h1 h2) s hrow ((p.map length).trans hp)

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

/-- spec 062 FR17: the symbols that come up are distinct and below the size, each exactly when its count isn't 0, with that count. -/
theorem usedOf_spec (counts : Array Nat) (size : Nat) :
    ((usedOf counts size).map (·.1)).Nodup ∧ ∀ p ∈ usedOf counts size, p.1 < size ∧ p.2 = counts[p.1]! ∧ p.2 ≠ 0 := by
  unfold usedOf
  constructor
  · have : ((List.range size).filterMap fun s => if counts[s]! = 0 then none else some (s, counts[s]!)).map (·.1) =
        (List.range size).filter fun s => counts[s]! ≠ 0 := by
      induction (List.range size) with
      | nil => rfl
      | cons s rest ih =>
        by_cases h : counts[s]! = 0
        · simp [h, ih]
        · simp [h, ih]
    rw [this]
    exact (List.nodup_range).filter _
  · intro p hp
    simp only [List.mem_filterMap, List.mem_range] at hp
    obtain ⟨s, hs, he⟩ := hp
    by_cases h : counts[s]! = 0
    · simp [h] at he
    · simp [h] at he
      subst he
      exact ⟨hs, rfl, h⟩

theorem mem_usedOf {counts : Array Nat} {size s : Nat} (hs : s < size) (h : counts[s]! ≠ 0) : (s, counts[s]!) ∈ usedOf counts size := by
  unfold usedOf
  simp only [List.mem_filterMap, List.mem_range]
  exact ⟨s, hs, by simp [h]⟩

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

open Zlib (Shape place place_spec)

/-- spec 062 FR17: where the leaves of a tree have distinct symbols below `size`, `lengthsBy` gives each symbol its leaf's depth, and every other symbol 0. -/
theorem lengthsBy_getD {size : Nat} {leaves : List (Nat × Nat)} (hn : (leaves.map (·.1)).Nodup) (hs : ∀ leaf ∈ leaves, leaf.1 < size ∧ 1 ≤ leaf.2) :
    (∀ leaf ∈ leaves, (lengthsBy leaves size).getD leaf.1 0 = leaf.2) ∧ (∀ s, s ∉ leaves.map (·.1) → (lengthsBy leaves size).getD s 0 = 0) ∧
      (lengthsBy leaves size).length = size := by
  have ⟨p1, p2, p3, _⟩ := place_spec (most := 15) leaves (.replicate size 0) hn fun leaf hl => by
    have ⟨a, b⟩ := hs leaf hl
    exact ⟨by simpa using a, by rw [getElem!_pos (Array.replicate size 0 : Array Nat) leaf.1 (by simpa using a)]; simp, b⟩
  have get (s : Nat) : (lengthsBy leaves size).getD s 0 = (place leaves (.replicate size 0))[s]! := by
    rw [lengthsBy_eq, List.getD_eq_getElem?_getD]
    by_cases h : s < (place leaves (.replicate size 0)).size
    · rw [getElem!_pos _ s h]; simp [h]
    · rw [getElem!_neg _ s h]; simp [h]
  refine ⟨fun leaf hl => by rw [get]; exact p2 leaf hl, fun s hs' => ?_, by rw [lengthsBy_eq, Array.length_toList, p1]; simp⟩
  rw [get, p3 s hs']
  by_cases h : s < size
  · rw [getElem!_pos (Array.replicate size 0 : Array Nat) s (by simpa using h)]; simp
  · rw [getElem!_neg (Array.replicate size 0 : Array Nat) s (by simpa using h)]; rfl

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

/-- Setting each of some distinct places to a value gives that value at those places, and keeps the others. -/
theorem set_foldl_getD : ∀ (pairs : List (Nat × Nat)) (all : List Nat), (pairs.map (·.1)).Nodup → (∀ p ∈ pairs, p.1 < all.length) →
    (∀ p ∈ pairs, (pairs.foldl (fun all (s, length) => all.set s length) all).getD p.1 0 = p.2) ∧
      (∀ s, s ∉ pairs.map (·.1) → (pairs.foldl (fun all (s, length) => all.set s length) all).getD s 0 = all.getD s 0) ∧
      (pairs.foldl (fun all (s, length) => all.set s length) all).length = all.length
  | [], all, _, _ => ⟨nofun, fun _ _ => rfl, rfl⟩
  | (s, l) :: rest, all, hn, hl => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have hs : s < all.length := hl (s, l) (.head _)
    have ⟨a, b, c⟩ := set_foldl_getD rest (all.set s l) hn.2 fun p hp => by rw [List.length_set]; exact hl p (.tail _ hp)
    simp only [List.foldl_cons]
    refine ⟨fun p hp => ?_, fun t ht => ?_, by rw [c, List.length_set]⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · rw [b s hn.1]
        simp [List.getD_eq_getElem?_getD, hs]
      · exact a p hp
    · simp only [List.map_cons, List.mem_cons, not_or] at ht
      rw [b t ht.2]
      simp [List.getD_eq_getElem?_getD, Ne.symm ht.1]

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

open Zlib (Shape)

/-- spec 062 FR17: of a tree with two to four leaves, whose symbols are distinct and below `size`, the symbols sorted by their lengths, the row of the simple code
and the select bit give back, by `lengthsOf`, the lengths that `lengthsBy` gives. -/
theorem simple_lengths {size : Nat} {tree : Shape} {symbols : List Nat} (hsym : symbols.Perm tree.symbols) (hn : ((tree.leaves 0).map (·.1)).Nodup)
    (hs : ∀ leaf ∈ tree.leaves 0, leaf.1 < size ∧ 1 ≤ leaf.2) (h2 : 2 ≤ tree.symbols.length) (h4 : tree.symbols.length ≤ 4) :
    let lengths := lengthsBy (tree.leaves 0) size
    let sorted := sortByLength (lengths.getD · 0) 4 symbols
    let select : Bool := sorted.length = 4 && lengths.getD (sorted.headD 0) 0 = 1
    Brotli.lengthsOf { size } sorted (Brotli.simpleLengths sorted select) = lengths := by
  intro lengths sorted select
  have ⟨g1, g2, g3⟩ := lengthsBy_getD hn hs
  -- The length of each symbol of the tree is its depth.
  have byDepth : tree.symbols.map (lengths.getD · 0) = depthsOf tree := by
    unfold depthsOf
    rw [← leaves_symbols tree, List.map_map]
    exact List.map_congr_left fun leaf hl => g1 leaf hl
  obtain ⟨row, hrow, hp⟩ := shapes_of_few tree h2 h4
  have hsorted : row.Pairwise (· ≤ ·) := by simp [lengthsOfFew] at hrow; rcases hrow with rfl | rfl | rfl | rfl <;> decide
  have h4' : symbols.length ≤ 4 := by rw [hsym.length_eq]; exact h4
  have ps : sorted.Perm tree.symbols := (sortByLength_spec (lengths.getD · 0) 4 symbols h4').1.trans hsym
  have hlen : sorted.map (lengths.getD · 0) = row := sorted_lengths h4' hsorted ((hsym.map _).trans (byDepth ▸ hp))
  -- The row is the one that `simpleLengths` has for these: by how many there are, and for four, by the first length.
  have hrowEq : Brotli.simpleLengths sorted select = row := by
    have hl : sorted.length = row.length := by rw [← hlen, List.length_map]
    have hf : lengths.getD (sorted.headD 0) 0 = row.headD 0 := by
      have e : ∀ l : List Nat, lengths.getD (l.headD 0) 0 = (l.map (lengths.getD · 0)).headD (lengths.getD 0 0) := fun l => by cases l <;> rfl
      rw [e, hlen]
      simp [lengthsOfFew] at hrow
      rcases hrow with rfl | rfl | rfl | rfl <;> rfl
    unfold Brotli.simpleLengths
    simp [lengthsOfFew] at hrow
    rcases hrow with rfl | rfl | rfl | rfl
    · have : select = false := by simp [select, hl]
      rw [this, hl]; rfl
    · have : select = false := by simp [select, hl]
      rw [this, hl]; rfl
    · have : select = false := by simp only [select, hl, hf]; decide
      rw [this, hl]; rfl
    · have : select = true := by simp only [select, hl, hf]; decide
      rw [this, hl]; rfl
  rw [hrowEq, ← hlen]
  -- Both are lists of `size` lengths, the one of each symbol: those of the tree at their places, and 0 elsewhere.
  have syms : sorted.Perm ((tree.leaves 0).map (·.1)) := by rw [leaves_symbols]; exact ps
  have nd : sorted.Nodup := syms.nodup_iff.2 hn
  have below : ∀ s ∈ sorted, s < size := fun s hs' => by
    obtain ⟨leaf, hl, rfl⟩ := List.mem_map.1 (syms.subset hs')
    exact (hs leaf hl).1
  have zipped : ((sorted.zip (sorted.map (lengths.getD · 0))).map (·.1)) = sorted := List.map_fst_zip (by simp)
  have ⟨a, b, c⟩ := set_foldl_getD (sorted.zip (sorted.map (lengths.getD · 0))) (List.replicate size 0)
    (by rw [zipped]; exact nd) (fun p hp => by
      have := List.of_mem_zip hp
      simpa using below p.1 this.1)
  unfold Brotli.lengthsOf
  apply List.ext_getElem
  · rw [c, List.length_replicate, g3]
  · intro i h1 h2
    have e (l : List Nat) (h : i < l.length) : l[i] = l.getD i 0 := by simp [List.getD_eq_getElem?_getD, h]
    rw [e _ h1, e _ h2]
    by_cases hi : i ∈ sorted
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
      have hp : (sorted[k], lengths.getD sorted[k] 0) ∈ sorted.zip (sorted.map (lengths.getD · 0)) := by
        have := List.getElem_mem (l := sorted.zip (sorted.map (lengths.getD · 0))) (n := k) (by simpa using hk)
        simpa using this
      exact a _ hp
    · rw [b i (by rw [zipped]; exact hi)]
      have : i ∉ (tree.leaves 0).map (·.1) := fun h => hi (syms.symm.subset h)
      rw [g2 i this]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

open Reader (Finds finds_bind finds_map finds_number finds_pure finds_flag)

/-- The fields of a simple code of `symbols` that `codingOf` writes: the kind, NSYM - 1, the symbols, and for four the select bit. -/
def simpleFields (bits : Nat) (symbols : List Nat) (select : Bool) : List Field :=
  [(1, 2), (symbols.length - 1, 2)] ++ symbols.map (·, bits) ++ (if symbols.length = 4 then [(select.toNat, 1)] else [])

theorem fieldsBits_symbols (bits : Nat) (symbols : List Nat) : fieldsBits (symbols.map (·, bits)) = symbolsBits bits symbols := by
  simp [fieldsBits, symbolsBits, List.flatMap_map]

/-- spec 062 FR17: a simple code of two to four distinct symbols of the alphabet is read as the code of their lengths by the row that the text has for them
(RFC 7932 §3.4). -/
theorem finds_simple (a : Brotli.Alphabet) {symbols : List Nat} (h2 : 2 ≤ symbols.length) (h4 : symbols.length ≤ 4) (hd : symbols.Nodup)
    (hs : ∀ s ∈ symbols, s < a.size ∧ s < 2 ^ a.bits) (select : Bool) (hsel : symbols.length = 4 ∨ select = false) {f : Full}
    (hf : Full.ofLengths? Gen.Brotli.mostCodeLength (Brotli.lengthsOf a symbols (Brotli.simpleLengths symbols select)) = some f) (pos : Nat) :
    Finds (Brotli.readCode a : Reader Brotli.Error Brotli.Code) pos (fieldsBits (simpleFields a.bits symbols select)) f := by
  have parts : fieldsBits (simpleFields a.bits symbols select) =
      numberBits 2 1 ++ (numberBits 2 (symbols.length - 1) ++ (symbolsBits a.bits symbols ++
        (if symbols.length = 4 then [select] else []))) := by
    unfold simpleFields
    rw [fieldsBits_append, fieldsBits_append, fieldsBits_symbols]
    simp only [fieldsBits_cons, fieldsBits_nil, List.append_nil, List.append_assoc]
    congr 3
    split
    · cases select <;> decide
    · rfl
  rw [parts]
  unfold Brotli.readCode
  refine finds_bind (finds_number (by decide) pos) ?_
  rw [ite_eq_left (show (1 : Nat) = Gen.Brotli.simpleKind from rfl)]
  unfold Brotli.readSimple
  refine finds_bind (finds_number (n := Gen.Brotli.NSYM.field.count) (value := symbols.length - 1) (by show _ < 4; omega) _) ?_
  have hc : Gen.Brotli.NSYM.of (symbols.length - 1) = symbols.length := by
    show (symbols.length - 1) >>> 0 % (1 <<< 2) + 1 = symbols.length
    have : (symbols.length - 1) % 4 = symbols.length - 1 := Nat.mod_eq_of_lt (by omega)
    simp [Nat.shiftRight_zero, this]; omega
  dsimp only
  rw [hc]
  have hsym := finds_readSymbols a symbols [] (pos + (numberBits 2 1).length + (numberBits 2 (symbols.length - 1)).length) hs
  rw [List.nil_append] at hsym
  refine finds_bind hsym ?_
  rw [ite_eq_right (by simp [hd])]
  -- More than one symbol: the select bit, for four, and then the code.
  match hsm : symbols, h2 with
  | [_], h2 => simp at h2
  | [] , h2 => simp at h2
  | s :: t :: rest, _ =>
    dsimp only
    rw [← hsm] at hf ⊢
    by_cases h4' : symbols.length = 4
    · rw [ite_eq_left (show symbols.length = Gen.Brotli.NSYM.most from h4')]
      rw [ite_eq_left h4']
      refine finds_bind (finds_flag select _) ?_
      unfold Brotli.codeOf
      rw [hf]
      exact finds_pure _ _
    · rw [ite_eq_right (show ¬symbols.length = Gen.Brotli.NSYM.most from h4')]
      rw [ite_eq_right h4']
      have hsel' : select = false := hsel.resolve_left (hsm ▸ h4')
      subst hsel'
      refine finds_bind (bits := []) (finds_pure false _) ?_
      unfold Brotli.codeOf
      rw [hf]
      simpa using finds_pure f _

end Compression.Encoders.Brotli

namespace Compression.Encoders.Brotli

open Reader (Finds finds_bind finds_map finds_number finds_pure)

/-- spec 062 FR17: each length of the code of code lengths, 0 to 5, goes out as the bits that the fixed code of §3.5 reads back as that length. -/
theorem finds_codeLengthLength : ∀ length ≤ 5, ∀ pos : Nat,
    Finds (Brotli.readCodeLengthLength : Reader Brotli.Error Nat) pos (fieldsBits [codeLengthField length]) length := by
  intro length hl pos
  unfold Brotli.readCodeLengthLength
  have tree : Brotli.codeLengthLengths.Leads (fieldsBits [codeLengthField length]) length := by
    match length, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact rfl
  refine finds_map (Tree.finds_read tree pos) ?_
  exact finds_pure _ _

end Compression.Encoders.Brotli

/-! ## Complex codes (RFC 7932 §3.5) -/

namespace Compression.Encoders.Brotli

open Reader (Finds finds_bind finds_map finds_number finds_pure)

/-- What a length takes of the room of the code of lengths. -/
def room (length : Nat) : Nat := if length = 0 then 0 else Gen.Brotli.codeLengthSpace >>> length

/-- spec 062 FR17: lengths of the code of lengths, as `codeLengthFields` writes them, are read one after the other for the symbols of an order, until the room is full or
the order has no more. -/
theorem finds_codeLengthLengths : ∀ (order written : List Nat) (used : Nat) (lengths : List Nat) (pos : Nat), (∀ l ∈ written, l ≤ 5) →
    written.length ≤ order.length → (written.length = order.length ∨ Gen.Brotli.codeLengthSpace ≤ used + (written.map room).sum) →
    (∀ before, before <+: written → before ≠ written → used + (before.map room).sum < Gen.Brotli.codeLengthSpace) → written ≠ [] ∨ order = [] →
    Finds (Brotli.readCodeLengthLengths order used lengths : Reader Brotli.Error (List Nat)) pos (fieldsBits (written.map codeLengthField))
      ((order.zip written).foldl (fun all (s, length) => all.set s length) lengths)
  | [], written, used, lengths, pos, _, hlen, _, _, _ => by
    have : written = [] := by simpa using hlen
    subst this
    unfold Brotli.readCodeLengthLengths
    exact finds_pure _ _
  | s :: order, [], used, lengths, pos, _, _, _, _, hne => by simp at hne
  | s :: order, l :: written, used, lengths, pos, h5, hlen, hend, hroom, _ => by
    unfold Brotli.readCodeLengthLengths
    have e : fieldsBits ((l :: written).map codeLengthField) = fieldsBits [codeLengthField l] ++ fieldsBits (written.map codeLengthField) := by
      rw [← fieldsBits_append]; rfl
    rw [e]
    refine finds_bind (finds_codeLengthLength l (h5 l (.head _)) pos) ?_
    dsimp only
    rw [show (if l = 0 then 0 else Gen.Brotli.codeLengthSpace >>> l) = room l from rfl]
    by_cases hw : written = []
    · subst hw
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, List.length_cons, List.length_nil] at hend
      rw [show fieldsBits (([] : List Nat).map codeLengthField) = [] from rfl]
      rcases hend with hend | hend
      · have ho : order = [] := by simpa using hend.symm
        subst ho
        split
        · exact finds_pure _ _
        · unfold Brotli.readCodeLengthLengths
          exact finds_pure _ _
      · rw [ite_eq_left hend]
        simpa using finds_pure (ε := Brotli.Error) (lengths.set s l) _
    · have small := hroom [l] (by simp) (by simpa using Ne.symm hw)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at small
      rw [ite_eq_right (by omega)]
      have := finds_codeLengthLengths order written (used + room l) (lengths.set s l) (pos + (fieldsBits [codeLengthField l]).length)
        (fun x hx => h5 x (.tail _ hx)) (by simpa using hlen)
        (by simp only [List.length_cons, List.map_cons, List.sum_cons] at hend; omega)
        (fun before hb hne => by
          have := hroom (l :: before) (by simpa using hb) (by simpa using hne)
          simp only [List.map_cons, List.sum_cons] at this
          omega) (.inl hw)
      simpa using this

end Compression.Encoders.Brotli
