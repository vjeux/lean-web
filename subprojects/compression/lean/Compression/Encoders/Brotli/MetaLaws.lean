import Compression.Encoders.Brotli.CountLaws

/-!
# The meta-blocks that Brotli's encoder writes give their input

Compressed or not, a meta-block of the encoder is one that a decoder goes through from its header to the next one, and then it has the bytes that the meta-block was made for.
-/

namespace Compression.Encoders.Brotli

open Reader (Finds finds_bind finds_map finds_number finds_pure finds_flag)
open Format (Goes)
open Compression.Brotli (Past MetaBlock State Shared Rules Window Types Block format next)

variable {input : ByteArray} {rules : Rules}

/-! ## Distance parameters -/

theorem tryDirect_right {commands : List Command} {old : DistanceParams} {npostfix : Nat} (hn : npostfix < 4) : ∀ (fuel high : Nat) (best : DistanceParams) (cost : Float), best.Right →
    (tryDirect commands.toArray old npostfix fuel high best cost).2.1.Right
  | 0, _, _, _, h => h
  | fuel + 1, high, best, cost, h => by
    unfold tryDirect
    split
    · exact h
    · next hh =>
      dsimp only
      split
      · exact h
      · split
        · exact h
        · exact tryDirect_right hn fuel _ _ _ ⟨hn, high, by omega, rfl⟩

/-- spec 062 FR17: the parameters that the encoder takes are some that a header can say. -/
theorem chooseDistances_right {commands : Array Command} : (chooseDistances commands {}).Right := by
  have start : ({} : DistanceParams).Right := ⟨by decide, 0, by decide, rfl⟩
  have each : ∀ (l : List Nat) (s : Nat × DistanceParams × Float), (∀ n ∈ l, n < 4) → s.2.1.Right → (l.foldl (fun (s : Nat × DistanceParams × Float) npostfix =>
      (((tryDirect commands {} npostfix 17 s.1 s.2.1 s.2.2).1 - 1) / 2, (tryDirect commands {} npostfix 17 s.1 s.2.1 s.2.2).2.1, (tryDirect commands {} npostfix 17 s.1 s.2.1 s.2.2).2.2)) s).2.1.Right := by
    intro l
    induction l with
    | nil => intro s _ h; exact h
    | cons n l ih =>
      intro s hl h
      rw [List.foldl_cons]
      refine ih _ (fun m hm => hl m (.tail _ hm)) ?_
      have := tryDirect_right (commands := commands.toList) (old := {}) (hl n (.head _)) 17 s.1 s.2.1 s.2.2 h
      rwa [Array.toArray_toList] at this
  exact each (List.range 4) (0, {}, infinite) (fun n hn => List.mem_range.1 hn) start

theorem DistanceParams.Right.alphabet {p : DistanceParams} (h : p.Right) : p.alphabet ≤ 544 := by
  obtain ⟨h1, high, h2, h3⟩ := h
  unfold DistanceParams.alphabet Gen.Brotli.distanceAlphabet
  rw [h3, Nat.shiftLeft_eq]
  have : 2 ^ p.npostfix ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
  have a := Nat.mul_le_mul (show high ≤ 15 by omega) this
  have b := Nat.mul_le_mul_left 48 this
  omega

/-! ## A compressed meta-block -/

theorem Together.ready {c : Category} {t : Types} {b : Block} (h : Together c t b) : c.Ready := fun hr hn => hr (h.one hn).2.1

/-- When no symbol is to come no block is either, for each has one. -/
theorem Together.over {c : Category} {t : Types} {b : Block} (h : Together c t b) (h0 : c.walk.remaining = 0) : c.walk.rest = [] := by
  cases hs : c.switches with
  | none => exact (h.one hs).2.1
  | some s =>
    obtain ⟨_, _, _, _, _, follow, _⟩ := h.several s hs
    unfold Walk.remaining at h0
    generalize c.walk.type = last at follow
    cases hr : c.walk.rest with
    | nil => rfl
    | cons q rest =>
      obtain ⟨type, length⟩ := q
      rw [hr] at follow h0
      rw [List.map_cons, List.sum_cons] at h0
      have := follow.2.2.1
      dsimp only at h0
      omega

/-- The symbols of a right command are ones that the codes have. -/
theorem Command.Right.symbols {c : Command} {p : DistanceParams} {pos : Nat} {past past' : Past} (h : c.Right p input pos past past') : c.symbol < 704 ∧ (c.hasDistance = true → c.distance < p.alphabet) := by
  obtain ⟨usesLast, hs, _⟩ := h.symbol
  refine ⟨by rw [hs]; exact (combine_spec (insertCode_spec h.insert).1 (copyCode_spec h.code.1 h.code.2).1 usesLast).1, fun hd => ?_⟩
  have h0 : c.copy ≠ 0 := by unfold Command.hasDistance at hd; simp at hd; exact hd.1
  obtain ⟨_, _, a, _⟩ := h.copied h0
  exact a

theorem Commands.symbols {p : DistanceParams} {stop : Nat} {past' : Past} : ∀ {commands : List Command} {pos : Nat} {past : Past}, Commands p input pos past commands stop past' →
    ∀ x ∈ commands, x.symbol < 704 ∧ (x.hasDistance = true → x.distance < p.alphabet)
  | [], _, _, _, x, hx => absurd hx List.not_mem_nil
  | c :: rest, _, _, .cons h hr, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.symbols
    · exact hr.symbols x hx

/-- There are no more literals than bytes, and each command has a byte. -/
theorem Commands.sums {p : DistanceParams} {stop : Nat} {past' : Past} : ∀ {commands : List Command} {pos : Nat} {past : Past}, Commands p input pos past commands stop past' →
    pos + (commands.map (·.insert)).sum ≤ stop ∧ pos + commands.length ≤ stop
  | [], _, _, .none h => ⟨by simp; omega, by simp; omega⟩
  | c :: rest, _, _, .cons h hr => by
    have ⟨a, b⟩ := hr.sums
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have : 1 ≤ c.insert + c.copy := by
      by_cases h0 : c.copy = 0
      · have := (h.last h0).2.1; omega
      · omega
    exact ⟨by omega, by omega⟩

/-- spec 062 FR17: a compressed meta-block: its header and its commands take a decoder from one header to the next, or to the end, over the bytes that it is for. -/
theorem compressed_goes {isText isLast : Bool} {p : DistanceParams} {commands : List Command} {pos : Nat} {past past' : Past} {e : Encoder} {fields : List Field} {b : Zlib.Bits}
    (hp : p.Right) (hc : Commands p input pos past commands input.size past') (hne : commands ≠ []) (hsize : input.size ≤ pos + 2 ^ 24) (hb : b.Right)
    (he : header isText p (plan input pos isText p commands) = some (e, fields)) :
    ∃ bits, (storeCommands input isText (plan input pos isText p commands) commands pos e (sendAll b (kindFields isLast (input.size - pos) ++ fields))).Right ∧
      (storeCommands input isText (plan input pos isText p commands) commands pos e (sendAll b (kindFields isLast (input.size - pos) ++ fields))).list = b.list ++ bits ∧
      ∀ start, Goes (format rules .empty) start (input.extract 0 pos) (.header (.ofBits 22) past) bits (input.extract 0 input.size) (.after isLast (.ofBits 22) past') := by
  have less : pos < input.size := by
    cases commands with
    | nil => exact absurd rfl hne
    | cons c rest => exact hc.lt
  have ⟨s1, s2⟩ := hc.sums
  have fewer : (commands.map (·.distances)).sum ≤ commands.length := by
    clear hc hne s1 s2 he
    induction commands with
    | nil => exact Nat.le_refl _
    | cons c rest ih => rw [List.map_cons, List.sum_cons, List.length_cons]; have : c.distances ≤ 1 := by { unfold Command.distances; split <;> omega }; omega
  have ⟨right, all, has, inside⟩ := plan_spec (input := input) (start := pos) (isText := isText) (by omega) (by omega) hp.alphabet hc.symbols
  generalize plan input pos isText p commands = plan at *
  have ⟨fit, r1, r2, r3, w1, w2, w3, codes, l, c, d, hd, read⟩ := header_spec hp right (by omega) (by omega) (by omega) he rules (.ofBits 22) rfl
  have ⟨fitK, readK⟩ := finds_kind (isLast := isLast) (size := input.size - pos) (by omega) (by omega)
  have ⟨b1, b2⟩ := sendAll_spec (b := b) (kindFields isLast (input.size - pos) ++ fields) hb (by rw [fit_append]; exact ⟨fitK, fit⟩)
  -- The decoder behind the header.
  generalize hm : ({ header := { window := .ofBits 22, isLast, codes }, past, left := input.size - pos, literals := l, commands := c, distances := d } : MetaBlock) = m
  have running : Running isText p plan e m := by
    rw [← hm]
    exact { window := rfl, literals := hd.literals, commands := hd.commands, distances := hd.distances, npostfix := hd.npostfix, ndirect := hd.ndirect, modes := hd.modes, literalMap := hd.literalMap
            distanceMap := hd.distanceMap, ofLiterals := hd.ofLiterals, ofCommands := hd.ofCommands, ofDistances := hd.ofDistances }
  have counted := allCounted_of has commands pos e (sendAll b (kindFields isLast (input.size - pos) ++ fields)) hd.literals.ready hd.commands.ready hd.distances.ready
    (by rw [w1]; exact (walk_right right.literals).1) (by rw [w2]; exact (walk_right right.commands).1) (by rw [w3]; exact (walk_right right.distances).1) hc.symbols (by omega) (by omega) (by omega)
    (by rw [w1, w2, w3]; exact inside)
  have ⟨bits, c1, c2, e', m', c3, c4, c5, c6, c7, c8, c9, c10⟩ := storeCommands_goes (rules := rules) commands pos past e m _ hne hc b1 running (by rw [← hm]) (by rw [← hm]) counted r2 r1 r3
  refine ⟨fieldsBits (kindFields isLast (input.size - pos) ++ fields) ++ bits, c1, by rw [c2, b2, List.append_assoc], fun start => ?_⟩
  have head : Finds ((format rules .empty).next (.header (.ofBits 22) past) (input.extract 0 pos)) start (fieldsBits (kindFields isLast (input.size - pos) ++ fields)) (.more .nothing (.command m)) := by
    show Finds (next rules .empty (.header (.ofBits 22) past) (input.extract 0 pos)) _ _ _
    unfold next
    rw [fieldsBits_append]
    refine finds_bind (readK start) ?_
    dsimp only
    -- The same three readers and the codes behind them, whose results make a meta-block here.
    have read := read (start + (fieldsBits (kindFields isLast (input.size - pos))).length)
    intro data hdata
    have read := read data hdata
    have step {α β : Type} (r : Reader Brotli.Error α) (f : α → Reader Brotli.Error β) (data : ByteArray) (pos : Nat) : (r >>= f) data pos = match r data pos with
        | .ok a pos => f a data pos
        | .needsInput => .needsInput
        | .error e => .error e := by
      show Reader.bind r f data pos = _
      unfold Reader.bind
      cases r data pos <;> rfl
    simp only [step] at read ⊢
    generalize (Brotli.readTypes : Reader Brotli.Error (Types × Block)) data _ = x1 at read ⊢
    cases x1 with
    | needsInput => cases read
    | error _ => cases read
    | ok t1 p1 =>
      dsimp only at read ⊢
      generalize (Brotli.readTypes : Reader Brotli.Error (Types × Block)) data p1 = x2 at read ⊢
      cases x2 with
      | needsInput => cases read
      | error _ => cases read
      | ok t2 p2 =>
        dsimp only at read ⊢
        generalize (Brotli.readTypes : Reader Brotli.Error (Types × Block)) data p2 = x3 at read ⊢
        cases x3 with
        | needsInput => cases read
        | error _ => cases read
        | ok t3 p3 =>
          dsimp only at read ⊢
          generalize Brotli.readCodesOf rules (.ofBits 22) t1.1 t2.1 t3.1 data p3 = x4 at read ⊢
          cases x4 with
          | needsInput => cases read
          | error _ => cases read
          | ok t4 p4 =>
            have read : Read.ok (ε := Brotli.Error) (t4, t1.2, t2.2, t3.2) p4 = .ok (codes, l, c, d) (start + (fieldsBits (kindFields isLast (input.size - pos))).length + (fieldsBits fields).length) := read
            injection read with e1 e2
            injection e1 with e1 e3
            injection e3 with e3 e4
            injection e4 with e4 e5
            subst e1 e3 e4 e5 e2
            rw [← hm]
            rfl
  -- The end of the meta-block: every type was there.
  have tail (start : Nat) : Finds ((format rules .empty).next (.whole m') (input.extract 0 input.size)) start [] (.more .nothing (.after isLast (.ofBits 22) past')) := by
    show Finds (next rules .empty (.whole m') (input.extract 0 input.size)) _ _ _
    unfold next MetaBlock.finish
    dsimp only
    have used : (m'.header.codes.literalTypes.areUsed m'.literals && m'.header.codes.commandTypes.areUsed m'.commands && m'.header.codes.distanceTypes.areUsed m'.distances) = true := by
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨c3.literals.areUsed (c3.literals.over c8), c3.commands.areUsed (c3.commands.over c7)⟩, c3.distances.areUsed (c3.distances.over c9)⟩
    rw [used]
    rw [ite_eq_right (by simp)]
    have h1 : m'.header.isLast = isLast := by rw [c4, ← hm]
    have h2 : m'.header.window = .ofBits 22 := c3.window
    rw [h1, h2, c5]
    exact finds_pure _ _
  refine .step head ?_
  have all := (c10 (start + (fieldsBits (kindFields isLast (input.size - pos) ++ fields)).length)).trans (.one (tail _))
  rw [List.append_nil] at all
  exact all

/-! ## Uncompressed meta-blocks -/

/-- The header of an uncompressed meta-block: ISLAST, the length, and ISUNCOMPRESSED, and then zeros up to where a byte begins. -/
theorem finds_kindUncompressed {size pos n : Nat} (h1 : 1 ≤ size) (h : size ≤ 2 ^ 24) (hn : pos + (fieldsBits ((0, 1) :: sizeFields size ++ [(1, 1)])).length + n =
    8 * ((pos + (fieldsBits ((0, 1) :: sizeFields size ++ [(1, 1)])).length + 7) / 8)) : Fit ((0, 1) :: sizeFields size ++ [(1, 1)]) ∧
    Finds (Brotli.readKind : Reader Brotli.Error Brotli.Kind) pos (fieldsBits ((0, 1) :: sizeFields size ++ [(1, 1)]) ++ List.replicate n false) (.uncompressed size) := by
  have ⟨n4, n6, fits, large⟩ := nibbles_spec h1 h
  unfold sizeFields at hn ⊢
  dsimp only at n4 n6 fits large hn ⊢
  generalize (if (if size = 1 then 1 else Nat.log2 (size - 1) + 1) < 16 then 16 else (if size = 1 then 1 else Nat.log2 (size - 1) + 1) + 3) / 4 = k at *
  have pattern : Gen.Brotli.nibbles[k - 4]! = k := by
    clear fits large hn
    rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6) with rfl | rfl | rfl <;> rfl
  have whole : fieldsBits ((0, 1) :: [(k - 4, 2), (size - 1, 4 * k)] ++ [(1, 1)]) = [false] ++ (numberBits 2 (k - 4) ++ (numberBits (4 * k) (size - 1) ++ [true])) := by
    simp only [List.cons_append, List.nil_append, fieldsBits_cons, fieldsBits_nil, List.append_nil]; rfl
  rw [whole] at hn ⊢
  constructor
  · intro x hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl) | rfl
    · decide
    · show k - 4 < 4; omega
    · exact fits
    · decide
  · have length (pos : Nat) : Finds (Brotli.readLength k Gen.Brotli.MLEN.1 Gen.Brotli.MLEN.2 .metaBlockLength : Reader Brotli.Error Nat) pos (numberBits (4 * k) (size - 1)) size := by
      unfold Brotli.readLength
      rw [show k * Gen.Brotli.MLEN.1 = 4 * k from Nat.mul_comm k 4]
      refine finds_map (finds_number fits pos) ?_
      rw [show (k - 1) * Gen.Brotli.MLEN.1 = 4 * (k - 1) from Nat.mul_comm _ 4, ite_eq_right ?_, Nat.sub_add_cancel h1]
      · exact finds_pure _ _
      · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact fun ⟨a, b⟩ => absurd (large a) (by omega)
    unfold Brotli.readKind
    have four : ¬k = 0 := by omega
    rw [List.append_assoc, List.append_assoc, List.append_assoc]
    refine finds_bind (bits := [false]) (finds_flag false pos) ?_
    refine finds_bind (bits := []) (a := false) (finds_pure _ _) ?_
    rw [ite_eq_right Bool.false_ne_true]
    refine finds_bind (finds_number (n := Gen.Brotli.MNIBBLES) (value := k - 4) (by show _ < 4; omega) _) ?_
    rw [pattern]
    dsimp only
    rw [ite_eq_right four]
    refine finds_bind (length _) ?_
    refine finds_bind (bits := [true]) (a := true) (finds_flag true _) ?_
    refine finds_map (a := ()) ?_ (finds_pure _ _)
    have := Reader.finds_zeros (Brotli.Error.padding) (pos + ([false] : List Bool).length + ([] : List Bool).length + (numberBits 2 (k - 4)).length + (numberBits (4 * k) (size - 1)).length + ([true] : List Bool).length)
    have same : 8 * ((pos + ([false] : List Bool).length + ([] : List Bool).length + (numberBits 2 (k - 4)).length + (numberBits (4 * k) (size - 1)).length + ([true] : List Bool).length + 7) / 8) -
        (pos + ([false] : List Bool).length + ([] : List Bool).length + (numberBits 2 (k - 4)).length + (numberBits (4 * k) (size - 1)).length + ([true] : List Bool).length) = n := by
      simp only [List.length_append, numberBits_length, List.length_cons, List.length_nil] at hn ⊢
      omega
    rwa [same] at this

/-- spec 062 FR17: `BrotliStoreUncompressedMetaBlock`, without what ends the stream. -/
theorem uncompressed_goes {b : Zlib.Bits} {bytes : ByteArray} {past : Past} {out : ByteArray} (hb : b.Right) (h1 : 1 ≤ bytes.size) (h : bytes.size ≤ 2 ^ 24) :
    (storeUncompressed b bytes false).Right ∧ (storeUncompressed b bytes false).valid = 0 ∧ ∃ bits, (storeUncompressed b bytes false).list = b.list ++ bits ∧
      Goes (format rules .empty) b.list.length out (.header (.ofBits 22) past) bits (out ++ bytes) (.header (.ofBits 22) past) := by
  have fit := (finds_kindUncompressed (size := bytes.size) (pos := b.list.length) (n := 8 * ((b.list.length + (fieldsBits ((0, 1) :: sizeFields bytes.size ++ [(1, 1)])).length + 7) / 8) -
    (b.list.length + (fieldsBits ((0, 1) :: sizeFields bytes.size ++ [(1, 1)])).length)) h1 h (by omega)).1
  have ⟨s1, s2⟩ := sendAll_spec (b := b) _ hb fit
  have ⟨w1, w2, n, w3, w4⟩ := Zlib.Bits.windup_spec s1
  rw [s2, List.length_append] at w4
  have read := (finds_kindUncompressed (size := bytes.size) (pos := b.list.length) (n := n) h1 h w4).2
  unfold storeUncompressed
  dsimp only
  rw [ite_eq_right Bool.false_ne_true]
  generalize (sendAll b ((0, 1) :: sizeFields bytes.size ++ [(1, 1)])).windup = b' at w1 w2 w3 ⊢
  have appended := Zlib.Bits.list_append (b := b') w2 bytes
  refine ⟨⟨w1.few, w1.small⟩, w2, fieldsBits ((0, 1) :: sizeFields bytes.size ++ [(1, 1)]) ++ List.replicate n false ++ bytesBits bytes, ?_, ?_⟩
  · rw [appended, w3, s2]; simp only [List.append_assoc]
  · have head : Finds ((format rules .empty).next (.header (.ofBits 22) past) out) b.list.length (fieldsBits ((0, 1) :: sizeFields bytes.size ++ [(1, 1)]) ++ List.replicate n false)
        (.more .nothing (.uncompressed (.ofBits 22) past (bytes.size - 1))) := by
      show Finds (next rules .empty (.header (.ofBits 22) past) out) _ _ _
      unfold next
      exact finds_map read (finds_pure _ _)
    refine .step head ?_
    refine Format.goes_all_bytes (F := format rules .empty) (.uncompressed (.ofBits 22) past) (.header (.ofBits 22) past) (fun more b out pos => ?_) (fun _ => rfl) (by omega) out _
    by_cases hb : b < 2 ^ 8
    · refine .inl ?_
      show Finds (next rules .empty (.uncompressed (.ofBits 22) past more) out) _ _ _
      unfold next
      refine finds_map (finds_number hb pos) ?_
      cases more <;> exact finds_pure _ _
    · exact .inr hb

end Compression.Encoders.Brotli
