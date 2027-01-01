import Compression.Encoders.Brotli.MapLaws
import Compression.Brotli.Stream

/-!
# The header that Brotli's encoder writes is that of RFC 7932 §9.2

What stands before the commands of a compressed meta-block, when its plan is one that a header can say: a decoder has the same types, contexts and codes then.
-/

namespace Compression.Encoders.Brotli

open Reader (Finds finds_bind finds_map finds_number finds_pure finds_flag)
open Compression.Brotli (Rules Window Alphabet readCodes readModes readCodesOf readKind)

/-! ## Several codes -/

/-- A code of the encoder and one of the decoder: what the first sends for each symbol that comes up, the second reads. -/
def Carries (counts : Array Nat) (size : Nat) (c : Coding) (f : Full) : Prop := ∀ s < size, counts[s]! ≠ 0 → Sends c.codes f s

/-- spec 062 FR17: all codes of a category are read, one after the other. -/
theorem finds_codes {size : Nat} (h1 : 1 ≤ size) : ∀ (all : List (Array Nat)) (codings : List Coding), all.mapM (codingOf · size) = some codings →
    Fit (codings.flatMap (·.fields)) ∧ codings.length = all.length ∧ ∃ fs : List Full, fs.length = all.length ∧
      (∀ i (h : i < all.length) (h' : i < codings.length) (h'' : i < fs.length), Carries all[i] size codings[i] fs[i]) ∧
      ∀ (pos : Nat) (read : Array Full), Finds (readCodes { size } all.length read : Reader Brotli.Error (Array Full)) pos
        (fieldsBits (codings.flatMap (·.fields))) (read ++ fs.toArray)
  | [], codings, h => by
    have : codings = [] := by simpa using h.symm
    subst this
    refine ⟨fun _ hx => absurd hx List.not_mem_nil, rfl, [], rfl, fun i h => absurd h (Nat.not_lt_zero i), fun pos read => ?_⟩
    unfold readCodes
    rw [List.flatMap_nil, fieldsBits_nil, show read ++ ([] : List Full).toArray = read by simp]
    exact finds_pure read pos
  | counts :: all, codings, h => by
    rw [List.mapM_cons] at h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rest, hrest, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    have ⟨fit, f, read, sends⟩ := codingOf_spec h1 hc
    have ⟨fits, len, fs, l, each, reads⟩ := finds_codes h1 all rest hrest
    refine ⟨?_, by simp [len], f :: fs, by simp [l], ?_, ?_⟩
    · rw [List.flatMap_cons, fit_append]; exact ⟨fit, fits⟩
    · intro i h h' h''
      cases i with
      | zero => exact sends
      | succ i => exact each i (by simpa using h) (by simpa using h') (by simpa using h'')
    · intro pos before
      rw [List.flatMap_cons, fieldsBits_append, List.length_cons]
      unfold readCodes
      refine finds_bind (read pos) ?_
      have := reads (pos + (fieldsBits c.fields).length) (before.push f)
      rwa [show before.push f ++ fs.toArray = before ++ (f :: fs).toArray by simp] at this

theorem finds_modes (mode : Nat) (hm : mode < 4) : ∀ (count : Nat) (read : Array Nat) (pos : Nat),
    Finds (readModes count read : Reader Brotli.Error (Array Nat)) pos (fieldsBits (List.replicate count (mode, 2))) (read ++ Array.replicate count mode)
  | 0, read, pos => by
    unfold readModes
    rw [List.replicate_zero, fieldsBits_nil, show read ++ Array.replicate 0 mode = read by simp]
    exact finds_pure read pos
  | count + 1, read, pos => by
    unfold readModes
    rw [List.replicate_succ, fieldsBits_cons]
    refine finds_bind (finds_number (n := Gen.Brotli.CMODE) hm pos) ?_
    have := finds_modes mode hm count (read.push mode) (pos + (numberBits 2 mode).length)
    rwa [show read.push mode ++ Array.replicate count mode = read ++ Array.replicate (count + 1) mode by
      apply Array.ext'; simp [List.replicate_succ]] at this

/-! ## The lengths of a meta-block -/

theorem nibbles_spec {size : Nat} (h1 : 1 ≤ size) (h : size ≤ 2 ^ 24) :
    let bits := if size = 1 then 1 else Nat.log2 (size - 1) + 1
    let n := (if bits < 16 then 16 else bits + 3) / 4
    4 ≤ n ∧ n ≤ 6 ∧ size - 1 < 2 ^ (4 * n) ∧ (4 < n → 2 ^ (4 * (n - 1)) ≤ size - 1) := by
  intro bits n
  by_cases hs : size = 1
  · subst hs; decide
  · have ⟨b1, b2⟩ := log2_spec (n := size - 1) (by omega)
    have b24 : Nat.log2 (size - 1) < 24 := (Nat.log2_lt (by omega)).2 (by omega)
    have hb : bits = Nat.log2 (size - 1) + 1 := ite_eq_right hs
    have hn : n = (if bits < 16 then 16 else bits + 3) / 4 := rfl
    rw [hb] at hn
    clear_value bits n
    generalize Nat.log2 (size - 1) = b at *
    by_cases h16 : b + 1 < 16
    · rw [ite_eq_left h16] at hn
      subst hn
      refine ⟨by decide, by decide, Nat.lt_of_lt_of_le b2 (Nat.pow_le_pow_right (by decide) (by omega)), fun h => by omega⟩
    · rw [ite_eq_right h16] at hn
      subst hn
      refine ⟨by omega, by omega, Nat.lt_of_lt_of_le b2 (Nat.pow_le_pow_right (by decide) (by omega)), fun _ => ?_⟩
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) b1

/-- spec 062 FR17: `BrotliEncodeMlen` and what stands around it, for a compressed meta-block. -/
theorem finds_kind {isLast : Bool} {size : Nat} (h1 : 1 ≤ size) (h : size ≤ 2 ^ 24) :
    Fit (kindFields isLast size) ∧ ∀ pos, Finds (readKind : Reader Brotli.Error Brotli.Kind) pos (fieldsBits (kindFields isLast size)) (.compressed isLast size) := by
  have ⟨n4, n6, fits, large⟩ := nibbles_spec h1 h
  unfold kindFields sizeFields
  dsimp only at n4 n6 fits large ⊢
  generalize (if (if size = 1 then 1 else Nat.log2 (size - 1) + 1) < 16 then 16 else (if size = 1 then 1 else Nat.log2 (size - 1) + 1) + 3) / 4 = n at *
  have pattern : Gen.Brotli.nibbles[n - 4]! = n := by
    clear fits large
    rcases (by omega : n = 4 ∨ n = 5 ∨ n = 6) with rfl | rfl | rfl <;> rfl
  constructor
  · rw [fit_append, fit_append]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases isLast <;> (intro x hx; revert x; decide)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · show n - 4 < 4; omega
      · exact fits
    · cases isLast <;> (intro x hx; revert x; decide)
  · intro pos
    have length (pos : Nat) : Finds (Brotli.readLength n Gen.Brotli.MLEN.1 Gen.Brotli.MLEN.2 .metaBlockLength : Reader Brotli.Error Nat) pos
        (numberBits (4 * n) (size - 1)) size := by
      unfold Brotli.readLength
      rw [show n * Gen.Brotli.MLEN.1 = 4 * n from Nat.mul_comm n 4]
      refine finds_map (finds_number fits pos) ?_
      rw [show (n - 1) * Gen.Brotli.MLEN.1 = 4 * (n - 1) from Nat.mul_comm _ 4, ite_eq_right ?_, Nat.sub_add_cancel h1]
      · exact finds_pure _ _
      · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact fun ⟨a, b⟩ => absurd (large a) (by omega)
    unfold readKind
    have four : ¬n = 0 := by omega
    have whole : fieldsBits ((if isLast then [(1, 1), (0, 1)] else [(0, 1)]) ++ [(n - 4, 2), (size - 1, 4 * n)] ++ if isLast then [] else [(0, 1)]) =
        (if isLast then [true, false] else [false]) ++ (numberBits 2 (n - 4) ++ (numberBits (4 * n) (size - 1) ++ if isLast then [] else [false])) := by
      rw [fieldsBits_append, fieldsBits_append, List.append_assoc]
      cases isLast <;> simp only [fieldsBits_cons, fieldsBits_nil, List.append_nil, List.append_assoc] <;> rfl
    rw [whole]
    cases isLast with
    | true =>
      refine finds_bind (bits := [true]) (bits' := [false] ++ _) (finds_flag true pos) ?_
      refine finds_bind (bits := [false]) (finds_flag false _) ?_
      rw [ite_eq_right Bool.false_ne_true]
      refine finds_bind (finds_number (n := Gen.Brotli.MNIBBLES) (value := n - 4) (by show _ < 4; omega) _) ?_
      rw [pattern]
      dsimp only
      rw [ite_eq_right four]
      refine finds_bind (length _) ?_
      refine finds_bind (bits := []) (a := false) (bits' := []) (finds_pure _ _) ?_
      exact finds_pure _ _
    | false =>
      refine finds_bind (bits := [false]) (finds_flag false pos) ?_
      refine finds_bind (bits := []) (a := false) (finds_pure _ _) ?_
      rw [ite_eq_right Bool.false_ne_true]
      refine finds_bind (finds_number (n := Gen.Brotli.MNIBBLES) (value := n - 4) (by show _ < 4; omega) _) ?_
      rw [pattern]
      dsimp only
      rw [ite_eq_right four]
      refine finds_bind (length _) ?_
      refine finds_bind (bits := [false]) (a := false) (bits' := []) (finds_flag false _) ?_
      exact finds_pure _ _

/-! ## The whole header -/

/-- What a plan has to be for a header to say it: its blocks have as many symbols as the meta-block, its maps have a code for each type and context, and every code
comes up. -/
structure Plan.Right (plan : Plan) (literals commands distances : Nat) : Prop where
  literals : plan.literals.Right literals
  commands : plan.commands.Right commands
  distances : plan.distances.Right distances
  literalMap : plan.literalMap.size = 64 * plan.literals.types
  distanceMap : plan.distanceMap.size = 4 * plan.distances.types
  someLiterals : 1 ≤ plan.ofLiterals.size
  someDistances : 1 ≤ plan.ofDistances.size
  eachLiteral : (∀ v ∈ plan.literalMap.toList, v < plan.ofLiterals.size) ∧ ∀ v < plan.ofLiterals.size, v ∈ plan.literalMap.toList
  eachDistance : (∀ v ∈ plan.distanceMap.toList, v < plan.ofDistances.size) ∧ ∀ v < plan.ofDistances.size, v ∈ plan.distanceMap.toList
  ofCommands : plan.ofCommands.size = plan.commands.types

/-- A distance parameter that a header can say: NDIRECT has four bits above NPOSTFIX. -/
def DistanceParams.Right (p : DistanceParams) : Prop := p.npostfix < 4 ∧ ∃ high < 16, p.ndirect = high * 2 ^ p.npostfix

/-- What a decoder has after a header of the encoder. -/
structure Header (isText : Bool) (p : DistanceParams) (plan : Plan) (e : Encoder) (codes : Brotli.Codes) (l c d : Brotli.Block) : Prop where
  literals : Together e.literals codes.literalTypes l
  commands : Together e.commands codes.commandTypes c
  distances : Together e.distances codes.distanceTypes d
  npostfix : codes.npostfix = p.npostfix
  ndirect : codes.ndirect = p.ndirect
  modes : codes.modes = Array.replicate plan.literals.types (if isText then 2 else 3)
  literalMap : codes.literalMap = plan.literalMap
  distanceMap : codes.distanceMap = plan.distanceMap
  ofLiterals : ∀ i < plan.ofLiterals.size, Carries plan.ofLiterals[i]! 256 e.literals.codes[i]! codes.literals[i]!
  ofCommands : ∀ i < plan.ofCommands.size, Carries plan.ofCommands[i]! 704 e.commands.codes[i]! codes.commands[i]!
  ofDistances : ∀ i < plan.ofDistances.size, Carries plan.ofDistances[i]! p.alphabet e.distances.codes[i]! codes.distances[i]!

theorem codes_get {all : Array (Array Nat)} {size : Nat} {codings : List Coding} {fs : List Full} (l : codings.length = all.toList.length) (l' : fs.length = all.toList.length)
    (each : ∀ i (h : i < all.toList.length) (h' : i < codings.length) (h'' : i < fs.length), Carries all.toList[i] size codings[i] fs[i]) :
    ∀ i < all.size, Carries all[i]! size codings.toArray[i]! (#[] ++ fs.toArray)[i]! := by
  intro i hi
  have h : i < all.toList.length := by simpa using hi
  have := each i h (by omega) (by omega)
  rw [getElem!_pos all i hi, getElem!_pos codings.toArray i (by simp; omega), getElem!_pos (#[] ++ fs.toArray) i (by simp; omega)]
  simpa using this

/-- spec 062 FR17: the header of a meta-block, behind its length, is read as what the plan says. -/
theorem header_spec {isText : Bool} {p : DistanceParams} {plan : Plan} {literals commands distances : Nat} (hp : p.Right) (h : plan.Right literals commands distances)
    (hl : literals ≤ 2 ^ 24) (hc : commands ≤ 2 ^ 24) (hd : distances ≤ 2 ^ 24) {e : Encoder} {fields : List Field} (he : header isText p plan = some (e, fields))
    (rules : Rules) (window : Window) (hw : window.large = none) :
    Fit fields ∧ e.literals.walk.remaining = literals ∧ e.commands.walk.remaining = commands ∧ e.distances.walk.remaining = distances ∧
      e.literals.walk = plan.literals.walk ∧ e.commands.walk = plan.commands.walk ∧ e.distances.walk = plan.distances.walk ∧
      ∃ codes l c d, Header isText p plan e codes l c d ∧ ∀ pos, Finds (do
        let (literalTypes, literals) ← Brotli.readTypes
        let (commandTypes, commands) ← Brotli.readTypes
        let (distanceTypes, distances) ← Brotli.readTypes
        let codes ← readCodesOf rules window literalTypes commandTypes distanceTypes
        pure (codes, literals, commands, distances) : Reader Brotli.Error (Brotli.Codes × Brotli.Block × Brotli.Block × Brotli.Block)) pos (fieldsBits fields) (codes, l, c, d) := by
  unfold header at he
  obtain ⟨⟨ofL, fl⟩, hL, he⟩ := Option.bind_eq_some_iff.1 he
  obtain ⟨⟨ofC, fc⟩, hC, he⟩ := Option.bind_eq_some_iff.1 he
  obtain ⟨⟨ofD, fd⟩, hD, he⟩ := Option.bind_eq_some_iff.1 he
  obtain ⟨mapL, hmL, he⟩ := Option.bind_eq_some_iff.1 he
  obtain ⟨mapD, hmD, he⟩ := Option.bind_eq_some_iff.1 he
  obtain ⟨codesL, hcL, he⟩ := Option.bind_eq_some_iff.1 he
  obtain ⟨codesC, hcC, he⟩ := Option.bind_eq_some_iff.1 he
  obtain ⟨codesD, hcD, he⟩ := Option.bind_eq_some_iff.1 he
  cases he
  have toList {all : Array (Array Nat)} {size : Nat} {codings : Array Coding} (h : all.mapM (codingOf · size) = some codings) :
      all.toList.mapM (codingOf · size) = some codings.toList := by
    rw [← Array.toList_mapM, h]
    rfl
  have ⟨fitL, rL, tL, bL, nL, togL, readL⟩ := switchesOf_spec h.literals hl hL codesL
  have ⟨fitC, rC, tC, bC, nC, togC, readC⟩ := switchesOf_spec h.commands hc hC codesC
  have ⟨fitD, rD, tD, bD, nD, togD, readD⟩ := switchesOf_spec h.distances hd hD codesD
  have ⟨fitML, readML⟩ := mapFields_spec h.someLiterals h.eachLiteral.1 h.eachLiteral.2 hmL rules
  have ⟨fitMD, readMD⟩ := mapFields_spec h.someDistances h.eachDistance.1 h.eachDistance.2 hmD rules
  have ⟨fitCL, lenL, fsL, flL, eachL, readCL⟩ := finds_codes (by decide) _ _ (toList hcL)
  have ⟨fitCC, lenC, fsC, flC, eachC, readCC⟩ := finds_codes (by decide) _ _ (toList hcC)
  have alphabet : 1 ≤ p.alphabet := by
    unfold DistanceParams.alphabet Gen.Brotli.distanceAlphabet
    exact Nat.le_trans (by decide : 1 ≤ 16) (Nat.le_trans (Nat.le_add_right 16 p.ndirect) (Nat.le_add_right _ _))
  have ⟨fitCD, lenD, fsD, flD, eachD, readCD⟩ := finds_codes alphabet _ _ (toList hcD)
  obtain ⟨hp4, high, high16, hnd⟩ := hp
  have pow := Nat.two_pow_pos p.npostfix
  have highEq : p.ndirect / 2 ^ p.npostfix = high := by rw [hnd]; exact Nat.mul_div_cancel _ pow
  generalize hmode : (if isText then 2 else 3 : Nat) = mode at *
  have mode4 : mode < 4 := by rw [← hmode]; cases isText <;> decide
  refine ⟨?_, rL, rC, rD, rfl, rfl, rfl, {
      literalTypes := tL, commandTypes := tC, distanceTypes := tD, npostfix := p.npostfix, ndirect := p.ndirect, modes := #[] ++ Array.replicate plan.literals.types mode,
      literalMap := plan.literalMap, distanceMap := plan.distanceMap, literals := #[] ++ fsL.toArray, commands := #[] ++ fsC.toArray, distances := #[] ++ fsD.toArray },
    bL, bC, bD, ?_, fun pos => ?_⟩
  · rw [fit_append, fit_append, fit_append, fit_append, fit_append, fit_append, fit_append, fit_append, fit_append]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨fitL, fitC⟩, fitD⟩, ?_⟩, ?_⟩, fitML⟩, fitMD⟩, fitCL⟩, fitCC⟩, fitCD⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hp4
      · show p.ndirect / 2 ^ p.npostfix < 16; rw [highEq]; exact high16
    · intro x hx; rw [(List.mem_replicate.1 hx).2]; exact mode4
  · exact {
      literals := togL, commands := togC, distances := togD, npostfix := rfl, ndirect := rfl, modes := by simp [hmode], literalMap := rfl, distanceMap := rfl
      ofLiterals := by simpa using codes_get (by simpa using lenL) flL eachL
      ofCommands := by simpa using codes_get (by simpa using lenC) flC eachC
      ofDistances := by simpa using codes_get (by simpa using lenD) flD eachD }
  · simp only [fieldsBits_append, List.append_assoc]
    refine finds_bind (readL _) (finds_bind (readC _) (finds_bind (readD _) ?_))
    refine finds_map (a := _) ?_ (finds_pure _ _)
    unfold readCodesOf
    rw [fieldsBits_cons, fieldsBits_cons, fieldsBits_nil, List.append_nil, List.append_assoc]
    refine finds_bind (finds_number (n := Gen.Brotli.NPOSTFIX) hp4 _) ?_
    refine finds_bind (finds_number (n := Gen.Brotli.NDIRECT) (value := p.ndirect / 2 ^ p.npostfix) (by rw [highEq]; exact high16) _) ?_
    rw [show (p.ndirect / 2 ^ p.npostfix) <<< p.npostfix = p.ndirect by rw [highEq, Nat.shiftLeft_eq, hnd], nL]
    refine finds_bind (finds_modes mode mode4 _ #[] _) ?_
    have sizeL : Gen.Brotli.literalContexts * plan.literals.types = plan.literalMap.toList.length := by rw [Array.length_toList, h.literalMap]; rfl
    have sizeD : Gen.Brotli.distanceContexts * plan.distances.types = plan.distanceMap.toList.length := by rw [Array.length_toList, h.distanceMap]; rfl
    rw [sizeL, nD, sizeD]
    refine finds_bind (readML _) ?_
    dsimp only
    refine finds_bind (readMD _) ?_
    dsimp only
    rw [nC]
    have a1 := readCL
    have a2 := readCC
    have a3 := readCD
    rw [Array.length_toList] at a1 a2 a3
    rw [h.ofCommands] at a2
    refine finds_bind (a1 _ _) (finds_bind (a2 _ _) ?_)
    unfold Brotli.distanceAlphabet
    rw [hw]
    refine finds_map (a3 _ _) ?_
    exact finds_pure _ _

end Compression.Encoders.Brotli
