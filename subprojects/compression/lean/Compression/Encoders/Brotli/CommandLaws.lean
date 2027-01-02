import Compression.Deflate.Search
import Compression.Encoders.Brotli.HeaderLaws
import Compression.Encoders.Brotli.Search

/-!
# The commands that Brotli's encoder writes are those of RFC 7932 §5 and §9.3

The symbols of `prefix.h` and `command.h` are those of the text: what a decoder makes of the symbol of a command and its extra bits are the two lengths, and of a distance
symbol the distance.

The files, at the commit of Firefox that `external.toml` has:
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/command.h>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/prefix.h>.
-/

namespace Compression.Encoders.Brotli

open Reader (Finds finds_bind finds_map finds_number finds_pure finds_flag)

/-- What holds of each number below one, when a program says so of each. -/
theorem below_all {p : Nat → Prop} [DecidablePred p] {n : Nat} (h : (List.range n).all (fun i => decide (p i)) = true) : ∀ i < n, p i := fun i hi =>
  of_decide_eq_true (List.all_eq_true.1 h i (List.mem_range.2 hi))

/-! ## Lengths (§5) -/

/-- The two codes that a symbol was made of come out of it again, and it is below 128 exactly when it says that the distance is the last one. -/
theorem combine_spec {i c : Nat} (hi : i < 24) (hc : c < 24) (usesLast : Bool) : combine i c usesLast < 704 ∧ Brotli.lengthCodes (combine i c usesLast) = (i, c) ∧
    (combine i c usesLast < Gen.Brotli.implicitDistances ↔ usesLast = true ∧ i < 8 ∧ c < 16) := by
  have all : ∀ i < 24, ∀ c < 24, ∀ usesLast : Bool, combine i c usesLast < 704 ∧ Brotli.lengthCodes (combine i c usesLast) = (i, c) ∧
      (combine i c usesLast < Gen.Brotli.implicitDistances ↔ usesLast = true ∧ i < 8 ∧ c < 16) := by decide +kernel
  exact all i hi c hc usesLast

theorem insertCode_spec {n : Nat} (h : n < 22594 + 2 ^ 24) : insertCode n < 24 ∧ (Gen.Brotli.insertLengths[insertCode n]!).1 ≤ n ∧
    n - (Gen.Brotli.insertLengths[insertCode n]!).1 < 2 ^ (Gen.Brotli.insertLengths[insertCode n]!).2 := by
  have small : ∀ n < 2114, insertCode n < 24 ∧ (Gen.Brotli.insertLengths[insertCode n]!).1 ≤ n ∧
      n - (Gen.Brotli.insertLengths[insertCode n]!).1 < 2 ^ (Gen.Brotli.insertLengths[insertCode n]!).2 := below_all (by decide +kernel)
  by_cases h1 : n < 2114
  · exact small n h1
  · have e : insertCode n = if n < 6210 then 21 else if n < 22594 then 22 else 23 := by
      unfold insertCode
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e]
    split
    · exact ⟨by decide, by show 2114 ≤ n; omega, by show n - 2114 < 2 ^ 12; omega⟩
    · split
      · exact ⟨by decide, by show 6210 ≤ n; omega, by show n - 6210 < 2 ^ 14; omega⟩
      · exact ⟨by decide, by show 22594 ≤ n; omega, by show n - 22594 < 2 ^ 24; omega⟩

theorem copyCode_spec {n : Nat} (h2 : 2 ≤ n) (h : n < 2118 + 2 ^ 24) : copyCode n < 24 ∧ (Gen.Brotli.copyLengths[copyCode n]!).1 ≤ n ∧
    n - (Gen.Brotli.copyLengths[copyCode n]!).1 < 2 ^ (Gen.Brotli.copyLengths[copyCode n]!).2 := by
  have small : ∀ n < 2118, 2 ≤ n → copyCode n < 24 ∧ (Gen.Brotli.copyLengths[copyCode n]!).1 ≤ n ∧
      n - (Gen.Brotli.copyLengths[copyCode n]!).1 < 2 ^ (Gen.Brotli.copyLengths[copyCode n]!).2 := below_all (by decide +kernel)
  by_cases h1 : n < 2118
  · exact small n h1 h2
  · have e : copyCode n = 23 := by
      unfold copyCode
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e]
    exact ⟨by decide, by show 2118 ≤ n; omega, by show n - 2118 < 2 ^ 24; omega⟩

/-- The context of a distance is that of the length that is written: 0, 1 and 2 for 2, 3 and 4, and 3 for what is longer (§7.2). -/
theorem distanceContext_spec {c : Command} {i length : Nat} {usesLast : Bool} (hi : i < 24) (h2 : 2 ≤ length) (h : length < 2118 + 2 ^ 24)
    (hs : c.symbol = combine i (copyCode length) usesLast) (h128 : 128 ≤ c.symbol) : c.distanceContext = min (length - 2) 3 := by
  have all : ∀ i < 24, ∀ k < 24, ∀ usesLast : Bool, 128 ≤ combine i k usesLast →
      (if (combine i k usesLast / 64 = 0 || combine i k usesLast / 64 = 2 || combine i k usesLast / 64 = 4 || combine i k usesLast / 64 = 7) &&
        combine i k usesLast % 8 ≤ 2 then combine i k usesLast % 8 else 3) = min k 3 := by decide +kernel
  have := all i hi (copyCode length) (copyCode_spec h2 h).1 usesLast (hs ▸ h128)
  unfold Command.distanceContext
  rw [hs]
  refine this.trans ?_
  by_cases h6 : length < 6
  · have : copyCode length = length - 2 := by unfold copyCode; rw [ite_eq_left (by omega)]
    rw [this]
  · have : 3 ≤ copyCode length := by
      have small : ∀ n < 2118, 6 ≤ n → 3 ≤ copyCode n := below_all (by decide +kernel)
      by_cases h1 : length < 2118
      · exact small length h1 (by omega)
      · unfold copyCode
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        decide
    omega

/-! ## Distances (§4) -/

/-- A short code or a direct distance is its own symbol. -/
theorem encodeDistance_small {p : DistanceParams} {code : Nat} (h : code < 16 + p.ndirect) : encodeDistance p code = (code, 0, 0) := ite_eq_left h

/-- What the bits of a distance behind the direct ones are: `n` extra bits above NPOSTFIX bits, with one bit between two fixed ones at the top. -/
theorem distance_parts (k x : Nat) : ∃ n pre, pre < 2 ∧ 1 ≤ n ∧ Nat.log2 (2 ^ (k + 2) + x) - 1 = n + k ∧ (2 ^ (k + 2) + x) / 2 ^ (n + k) % 2 = pre ∧
    (2 + pre) * 2 ^ (n + k) ≤ 2 ^ (k + 2) + x ∧ 2 ^ (k + 2) + x < (2 + pre) * 2 ^ (n + k) + 2 ^ (n + k) := by
  have pk := Nat.two_pow_pos (k + 2)
  have ⟨b1, b2⟩ := log2_spec (n := 2 ^ (k + 2) + x) (by omega)
  have low : k + 2 ≤ Nat.log2 (2 ^ (k + 2) + x) := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show Nat.log2 (2 ^ (k + 2) + x) + 1 ≤ k + 2 by omega)
    omega
  generalize 2 ^ (k + 2) + x = d at *
  obtain ⟨n, hn⟩ : ∃ n, Nat.log2 d = n + k + 1 ∧ 1 ≤ n := ⟨Nat.log2 d - k - 1, by omega, by omega⟩
  rw [hn.1] at b1 b2 ⊢
  have pow := Nat.two_pow_pos (n + k)
  rw [show n + k + 1 + 1 = (n + k) + 2 by omega, Nat.pow_add] at b2
  rw [Nat.pow_succ] at b1
  have quo : 2 ≤ d / 2 ^ (n + k) ∧ d / 2 ^ (n + k) < 4 := by
    constructor
    · rw [Nat.le_div_iff_mul_le pow]; omega
    · rw [Nat.div_lt_iff_lt_mul pow]; omega
  have dm := Nat.div_add_mod d (2 ^ (n + k))
  have ml := Nat.mod_lt d pow
  refine ⟨n, d / 2 ^ (n + k) % 2, Nat.mod_lt _ (by decide), hn.2, by omega, rfl, ?_⟩
  generalize d / 2 ^ (n + k) = q at *
  constructor
  · rcases (by omega : q = 2 ∨ q = 3) with rfl | rfl <;> simp <;> omega
  · rcases (by omega : q = 2 ∨ q = 3) with rfl | rfl <;> simp <;> omega

/-- spec 062 FR17: what the symbol and the extra bits of a distance code stand for is the distance, by the formulas of the text. `code` is the distance and 15. -/
theorem encodeDistance_large {p : DistanceParams} {code : Nat} (h : 16 + p.ndirect ≤ code) :
    ∃ symbol bits extra, encodeDistance p code = (symbol, bits, extra) ∧ 16 + p.ndirect ≤ symbol ∧ extra < 2 ^ bits ∧
      Gen.Brotli.ndistbits p.npostfix p.ndirect symbol = bits ∧ Gen.Brotli.distance p.npostfix p.ndirect symbol extra = code - 15 ∧
      (code ≤ p.most → symbol < p.alphabet) ∧ 1 ≤ bits := by
  obtain ⟨k, nd⟩ := p
  dsimp only at h ⊢
  obtain ⟨x, rfl⟩ : ∃ x, code = 16 + nd + x := ⟨code - (16 + nd), by omega⟩
  obtain ⟨n, pre, hpre, hn, hlog, hq, low, high⟩ := distance_parts k x
  have pk := Nat.two_pow_pos k
  have pn := Nat.two_pow_pos n
  -- The number behind the direct distances by its parts: two bits, the extra ones, and the last NPOSTFIX.
  have split : 2 ^ (n + k) = 2 ^ n * 2 ^ k := Nat.pow_add 2 n k
  have dm := Nat.div_add_mod (2 ^ (k + 2) + x - (2 + pre) * 2 ^ (n + k)) (2 ^ k)
  have ml := Nat.mod_lt (2 ^ (k + 2) + x - (2 + pre) * 2 ^ (n + k)) pk
  have small : (2 ^ (k + 2) + x - (2 + pre) * 2 ^ (n + k)) / 2 ^ k < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul pk, ← split]; omega
  have same : (2 ^ (k + 2) + x) % 2 ^ k = (2 ^ (k + 2) + x - (2 + pre) * 2 ^ (n + k)) % 2 ^ k := by
    obtain ⟨y, hy⟩ : ∃ y, 2 ^ (k + 2) + x = (2 + pre) * 2 ^ (n + k) + y := ⟨2 ^ (k + 2) + x - (2 + pre) * 2 ^ (n + k), by omega⟩
    rw [hy, Nat.add_sub_cancel_left, split, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]
  generalize he : (2 ^ (k + 2) + x - (2 + pre) * 2 ^ (n + k)) / 2 ^ k = extra at *
  generalize hl : (2 ^ (k + 2) + x - (2 + pre) * 2 ^ (n + k)) % 2 ^ k = lcode at *
  have four : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add]; omega
  have value : 4 * 2 ^ k + x = (2 + pre) * (2 ^ n * 2 ^ k) + 2 ^ k * extra + lcode := by rw [← split, ← four]; omega
  have sym : (2 * (n - 1) + pre) * 2 ^ k + lcode = 2 ^ k * (2 * (n - 1) + pre) + lcode := by rw [Nat.mul_comm]
  have hcode : ((2 * (n - 1) + pre) * 2 ^ k + lcode) / 2 ^ k = 2 * (n - 1) + pre := by
    rw [sym, Nat.mul_add_div pk, Nat.div_eq_of_lt ml, Nat.add_zero]
  have lcodeEq : ((2 * (n - 1) + pre) * 2 ^ k + lcode) % 2 ^ k = lcode := by rw [sym, Nat.mul_add_mod, Nat.mod_eq_of_lt ml]
  have rest : minus (minus (16 + nd + (2 * (n - 1) + pre) * 2 ^ k + lcode) nd) 16 = (2 * (n - 1) + pre) * 2 ^ k + lcode := by
    generalize (2 * (n - 1) + pre) * 2 ^ k = a
    rw [minus_eq (a := 16 + nd + a + lcode) (by omega), minus_eq (by omega)]
    omega
  refine ⟨16 + nd + (2 * (n - 1) + pre) * 2 ^ k + lcode, n, extra, ?_, by omega, small, ?_, ?_, ?_, hn⟩
  · unfold encodeDistance shortCodes
    rw [ite_eq_right (by dsimp only; omega)]
    dsimp only
    rw [show 16 + nd + x - 16 - nd = x by omega, hlog, hq, same, show n + k - k = n by omega, he]
  · unfold Gen.Brotli.ndistbits
    rw [rest, Nat.shiftRight_eq_div_pow, Nat.pow_succ, ← Nat.div_div_eq_div_mul, hcode]
    omega
  · unfold Gen.Brotli.distance
    dsimp only
    rw [rest]
    have bits : 1 + ((2 * (n - 1) + pre) * 2 ^ k + lcode) >>> (k + 1) = n := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ, ← Nat.div_div_eq_div_mul, hcode]; omega
    have h1 : 1 ≤ 1 <<< k := by rw [Nat.one_shiftLeft]; exact pk
    rw [bits, Nat.shiftRight_eq_div_pow, hcode, minus_eq h1, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, lcodeEq, Nat.and_one_is_mod,
      show (2 * (n - 1) + pre) % 2 = pre by omega, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have big : 4 ≤ (2 + pre) * 2 ^ n := by
      have : 2 ≤ 2 ^ n := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
      exact Nat.le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul (by omega) this)
    rw [minus_eq big, show 16 + nd + x - 15 = nd + x + 1 by omega]
    have e : ((2 + pre) * 2 ^ n - 4 + extra) * 2 ^ k + 4 * 2 ^ k = (2 + pre) * (2 ^ n * 2 ^ k) + 2 ^ k * extra := by
      rw [← Nat.add_mul, show (2 + pre) * 2 ^ n - 4 + extra + 4 = (2 + pre) * 2 ^ n + extra by omega, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm extra]
    omega
  · intro hmost
    -- The largest code has 24 extra bits.
    unfold DistanceParams.most at hmost
    dsimp only at hmost
    have n24 : n ≤ 24 := by
      refine Nat.le_of_not_lt fun hlt => ?_
      have a : 2 * 2 ^ (n + k) ≤ 2 ^ (k + 2) + x := Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) low
      have b := Nat.pow_le_pow_right (n := 2) (by decide) (show 25 + k ≤ n + k by omega)
      have c : 2 ^ (24 + k + 2) = 2 * 2 ^ (25 + k) := by rw [show 24 + k + 2 = (25 + k) + 1 by omega, Nat.pow_succ]; omega
      have d : 2 ^ (k + 2) ≤ 2 ^ (24 + k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    unfold DistanceParams.alphabet Gen.Brotli.distanceAlphabet
    dsimp only
    rw [Nat.shiftLeft_eq]
    have : (2 * (n - 1) + pre) * 2 ^ k + 2 ^ k ≤ 48 * 2 ^ k := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega

/-! ## What a command gives -/

open Compression.Brotli (Past MetaBlock State Shared Rules Window Types Block format next)

/-- The last distances of the decoder, as the encoder keeps them. -/
def Past.toList (p : Past) : List Nat := [p.last, p.second, p.third, p.fourth]

/-- The largest distance of a copy at a place of the input (§9.1), with the window of 22 bits. -/
def mostAt (pos : Nat) : Nat := min mostBackward pos

/-- What the copy of a command is at a place, where `past` are the last distances before it and `symbol` is that of its distance: some bytes behind the ones so far, and the last distances after it. -/
inductive Copied (input : ByteArray) (pos : Nat) (past : Past) (distance symbol : Nat) : (code copy : Nat) → (past' : Past) → Prop where
  /-- A string that came before. -/
  | string {copy : Nat} (h1 : 1 ≤ distance) (h : distance ≤ mostAt pos) (same : ∀ k < copy, input[pos + k]! = input[pos + k - distance]!) :
      Copied input pos past distance symbol copy copy (if symbol = 0 then past else ⟨distance, past.last, past.second, past.third⟩)
  /-- A word of the dictionary, which the distances behind the largest one name. The encoder writes none of these by the last ones. -/
  | word {code copy : Nat} (h16 : 16 ≤ symbol) (h : mostAt pos < distance) (found : Brotli.findWord code [{}] (distance - mostAt pos - 1) =
      some (input.extract pos (pos + copy)).data.toList) : Copied input pos past distance symbol code copy past

/-- A command at a place: its literals are there, and its copy gives the bytes behind them; or it is the last one, and has no copy. -/
structure Command.Right (c : Command) (p : DistanceParams) (input : ByteArray) (pos : Nat) (past past' : Past) : Prop where
  symbol : ∃ usesLast, c.symbol = combine (insertCode c.insert) (copyCode c.code) usesLast ∧ (usesLast = true → c.distance = 0)
  code : 2 ≤ c.code ∧ c.code < 2118 + 2 ^ 24
  insert : c.insert < 22594 + 2 ^ 24
  size : pos + c.insert + c.copy ≤ input.size
  /-- Behind a command without a copy nothing comes. -/
  last : c.copy = 0 → pos + c.insert = input.size ∧ 1 ≤ c.insert ∧ past' = past
  copied : c.copy ≠ 0 → ∃ distance, Copied input (pos + c.insert) past distance c.distance c.code c.copy past' ∧
    c.distance < p.alphabet ∧ c.extra < 2 ^ c.extraBits ∧
    (if c.distance < 16 then past.special c.distance = distance ∧ distance ≠ 0 ∧ c.extraBits = 0
      else if c.distance < 16 + p.ndirect then c.distance - 15 = distance ∧ c.extraBits = 0
      else Gen.Brotli.ndistbits p.npostfix p.ndirect c.distance = c.extraBits ∧ Gen.Brotli.distance p.npostfix p.ndirect c.distance c.extra = distance)

/-! ## The decoder through a command -/

variable {input : ByteArray} {rules : Rules}

theorem extract_push' {n : Nat} (h : n < input.size) : (input.extract 0 n).push input[n]! = input.extract 0 (n + 1) := Deflate.extract_push h

/-- The bytes of a string that came before, copied behind the ones so far. -/
theorem copyBack_extract {distance : Nat} : ∀ (copy pos : Nat), pos + copy ≤ input.size → 1 ≤ distance → distance ≤ pos →
    (∀ k < copy, input[pos + k]! = input[pos + k - distance]!) → copyBack distance copy (input.extract 0 pos) = input.extract 0 (pos + copy)
  | 0, _, _, _, _, _ => rfl
  | copy + 1, pos, hs, h1, hd, same => by
    have size : (input.extract 0 pos).size = pos := by rw [ByteArray.size_extract]; omega
    have get : (input.extract 0 pos)[pos - distance]! = input[pos]! := by
      have := same 0 (Nat.succ_pos _)
      rw [Nat.add_zero] at this
      rw [this, getElem!_pos (input.extract 0 pos) (pos - distance) (by rw [size]; omega), getElem!_pos input (pos - distance) (by omega), ByteArray.getElem_extract]
      congr 1; omega
    rw [copyBack, size, get, extract_push' (by omega), copyBack_extract copy (pos + 1) (by omega) h1 (by omega) fun k hk => by
      have := same (k + 1) (by omega)
      rwa [show pos + 1 + k = pos + (k + 1) by omega]]
    congr 1; omega

/-- What stays the same while the commands of a meta-block are read, and where the three categories are. -/
structure Running (isText : Bool) (p : DistanceParams) (plan : Plan) (e : Encoder) (m : MetaBlock) : Prop where
  window : m.header.window = .ofBits 22
  literals : Together e.literals m.header.codes.literalTypes m.literals
  commands : Together e.commands m.header.codes.commandTypes m.commands
  distances : Together e.distances m.header.codes.distanceTypes m.distances
  npostfix : m.header.codes.npostfix = p.npostfix
  ndirect : m.header.codes.ndirect = p.ndirect
  modes : m.header.codes.modes = Array.replicate plan.literals.types (if isText then 2 else 3)
  literalMap : m.header.codes.literalMap = plan.literalMap
  distanceMap : m.header.codes.distanceMap = plan.distanceMap
  ofLiterals : ∀ i < plan.ofLiterals.size, Carries plan.ofLiterals[i]! 256 e.literals.codes[i]! m.header.codes.literals[i]!
  ofCommands : ∀ i < plan.ofCommands.size, Carries plan.ofCommands[i]! 704 e.commands.codes[i]! m.header.codes.commands[i]!
  ofDistances : ∀ i < plan.ofDistances.size, Carries plan.ofDistances[i]! p.alphabet e.distances.codes[i]! m.header.codes.distances[i]!

/-- The context of a literal is the one that the decoder has at the same place. -/
theorem contextAt_eq {isText : Bool} {pos : Nat} (h : pos ≤ input.size) :
    contextAt input isText pos = Brotli.contextOf (if isText then 2 else 3) (input.extract 0 pos) := by
  have size : (input.extract 0 pos).size = pos := by rw [ByteArray.size_extract]; omega
  have get (i : Nat) (hi : i < pos) : (input.extract 0 pos)[i]! = input[i]! := by
    rw [getElem!_pos (input.extract 0 pos) i (by rw [size]; exact hi), getElem!_pos input i (by omega), ByteArray.getElem_extract]
    congr 1; omega
  unfold contextAt Brotli.contextOf
  rw [size]
  have p1 : (if 1 ≤ pos then (input.extract 0 pos)[pos - 1]! else 0) = if 1 ≤ pos then input[pos - 1]! else 0 := by
    split
    · exact get _ (by omega)
    · rfl
  have p2 : (if 2 ≤ pos then (input.extract 0 pos)[pos - 2]! else 0) = if 2 ≤ pos then input[pos - 2]! else 0 := by
    split
    · exact get _ (by omega)
    · rfl
  dsimp only
  rw [p1, p2]
  cases isText <;> rfl

/-! ## Literals -/

/-- Each literal of a stretch comes up in the plan where its type and context lead: what the histograms count, at the places of the encoder's own walk. -/
def LiteralsCounted (isText : Bool) (plan : Plan) (input : ByteArray) : (count pos : Nat) → Category → Prop
  | 0, _, _ => True
  | count + 1, pos, c =>
    let type := c.next.2.walk.type
    let number := plan.literalMap[64 * type + contextAt input isText pos]!
    type < plan.literals.types ∧ number < plan.ofLiterals.size ∧ plan.ofLiterals[number]![input[pos]!.toNat]! ≠ 0 ∧
      LiteralsCounted isText plan input count (pos + 1) c.next.2

theorem settle_same (rules : Rules) (shared : Shared) (s : State) : (Brotli.format rules shared).settle s = s := rfl

/-- The fields of one literal. -/
def literalFields (input : ByteArray) (isText : Bool) (map : Array Nat) (pos : Nat) (c : Category) : List Field :=
  c.next.1 ++ [(c.next.2.codes[map[64 * c.next.2.walk.type + contextAt input isText pos]!]!).codes[input[pos]!.toNat]!]

theorem storeLiterals_succ (isText : Bool) (map : Array Nat) (count pos : Nat) (c : Category) (b : Zlib.Bits) :
    storeLiterals input isText map (count + 1) pos c b = storeLiterals input isText map count (pos + 1) c.next.2 (sendAll b (literalFields input isText map pos c)) := rfl

/-- One literal: its fields are read as its byte. -/
theorem literal_element {isText : Bool} {p : DistanceParams} {plan : Plan} {e : Encoder} {m : MetaBlock} (hr : Running isText p plan e m) {pos : Nat} (hpos : pos < input.size)
    (hrem : 0 < e.literals.walk.remaining) (h1 : e.literals.next.2.walk.type < plan.literals.types)
    (h2 : plan.literalMap[64 * e.literals.next.2.walk.type + contextAt input isText pos]! < plan.ofLiterals.size)
    (h3 : plan.ofLiterals[plan.literalMap[64 * e.literals.next.2.walk.type + contextAt input isText pos]!]![input[pos]!.toNat]! ≠ 0) :
    Fit (literalFields input isText plan.literalMap pos e.literals) ∧ e.literals.next.2.walk.remaining + 1 = e.literals.walk.remaining ∧
      ∃ lb : Block, Running isText p plan { e with literals := e.literals.next.2 } { m with literals := lb, left := m.left - 1 } ∧
        ∀ (more length : Nat) (distance : Option Nat) (start : Nat), Finds (Brotli.literal rules m more length distance (input.extract 0 pos) : Reader Brotli.Error (Next State)) start
          (fieldsBits (literalFields input isText plan.literalMap pos e.literals))
          (.more (.byte input[pos]!) ({ m with literals := lb, left := m.left - 1 }.goOn ({ m with literals := lb, left := m.left - 1 }.inCommand more length distance))) := by
  have ⟨fit, rem, codesEq, lb, read, tog, type⟩ := hr.literals.next rules hrem
  have sends := hr.ofLiterals _ h2 input[pos]!.toNat (UInt8.toNat_lt _) h3
  unfold literalFields
  rw [codesEq]
  generalize hnumber : plan.literalMap[64 * e.literals.next.2.walk.type + contextAt input isText pos]! = number at *
  refine ⟨?_, rem, { lb with left := lb.left - 1 }, ?_, fun more length distance start => ?_⟩
  · rw [fit_append]
    refine ⟨fit, fun x hx => ?_⟩
    rw [List.mem_singleton] at hx
    subst hx
    exact sends.1
  · exact { window := hr.window, literals := tog, commands := hr.commands, distances := hr.distances, npostfix := hr.npostfix, ndirect := hr.ndirect, modes := hr.modes
            literalMap := hr.literalMap, distanceMap := hr.distanceMap, ofLiterals := by dsimp only; rw [codesEq]; exact hr.ofLiterals, ofCommands := hr.ofCommands
            ofDistances := hr.ofDistances }
  · unfold Brotli.literal
    rw [fieldsBits_append]
    refine finds_bind (read start) ?_
    have mode : m.header.codes.modes[lb.type]! = if isText then 2 else 3 := by
      rw [hr.modes, type, getElem!_pos (Array.replicate plan.literals.types _) e.literals.next.2.walk.type (by simpa using h1)]
      simp
    dsimp only
    rw [mode, ← contextAt_eq (by omega), type, hr.literalMap, show Gen.Brotli.literalContexts = 64 from rfl, hnumber, fieldsBits_cons, fieldsBits_nil, List.append_nil]
    refine finds_map (Full.finds_read sends.2 _) ?_
    have back : (input[pos]!.toNat).toUInt8 = input[pos]! := by simp
    rw [back]
    exact finds_pure _ _

/-- `storeLiterals` says the literals of a command, which the decoder reads one after the other, and then it is where the copy begins, or at the end. -/
theorem storeLiterals_goes {isText : Bool} {p : DistanceParams} {plan : Plan} {length : Nat} {distance : Option Nat} :
    ∀ (count pos : Nat) (e : Encoder) (m : MetaBlock) (b : Zlib.Bits), b.Right → Running isText p plan e m → count ≤ e.literals.walk.remaining →
      pos + count ≤ input.size → LiteralsCounted isText plan input count pos e.literals → count ≤ m.left →
      ∃ bits, (storeLiterals input isText plan.literalMap count pos e.literals b).2.Right ∧
        (storeLiterals input isText plan.literalMap count pos e.literals b).2.list = b.list ++ bits ∧
        (storeLiterals input isText plan.literalMap count pos e.literals b).1.walk.remaining + count = e.literals.walk.remaining ∧
        ∃ m', Running isText p plan { e with literals := (storeLiterals input isText plan.literalMap count pos e.literals b).1 } m' ∧
          m'.left = m.left - count ∧ m'.past = m.past ∧ m'.header = m.header ∧ (count = 0 → m' = m ∧ bits = []) ∧
          ∀ start, Format.Goes (Brotli.format rules .empty) start (input.extract 0 pos) (m.inCommand count length distance) bits (input.extract 0 (pos + count))
            (if count = 0 then m.inCommand 0 length distance else m'.goOn (m'.inCommand 0 length distance))
  | 0, pos, e, m, b, hb, hr, _, _, _, _ =>
    ⟨[], hb, by simp [storeLiterals], by simp [storeLiterals], m, hr, by omega, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun start => by rw [ite_eq_left rfl]; exact .here⟩
  | count + 1, pos, e, m, b, hb, hr, hrem, hsize, hcount, hleft => by
    unfold LiteralsCounted at hcount
    dsimp only at hcount
    obtain ⟨c1, c2, c3, c4⟩ := hcount
    have pos1 : pos < input.size := by omega
    have ⟨fit, rem, lb, run1, element⟩ := literal_element (rules := rules) hr pos1 (by omega) c1 c2 c3
    have step := sendAll_spec (b := b) _ hb fit
    rw [storeLiterals_succ]
    have ⟨bits, r1, r2, r3, m', r4, r5, r6, r7, ends, r8⟩ := storeLiterals_goes (length := length) (distance := distance) count (pos + 1)
      { e with literals := e.literals.next.2 } _ _ step.1 run1 (by dsimp only; omega) (by omega) c4 (by show count ≤ m.left - 1; omega)
    have m'left : m'.left = m.left - (count + 1) := by rw [r5]; show m.left - 1 - count = _; omega
    refine ⟨fieldsBits (literalFields input isText plan.literalMap pos e.literals) ++ bits, r1, by rw [r2, step.2, List.append_assoc], by dsimp only at r3; omega,
      m', r4, m'left, r6, r7, fun h => by omega, fun start => ?_⟩
    rw [ite_eq_right (Nat.succ_ne_zero _), show pos + (count + 1) = pos + 1 + count by omega]
    refine .step (element count length distance start) ?_
    rw [show (Piece.byte input[pos]!).add (input.extract 0 pos) = input.extract 0 (pos + 1) from extract_push' pos1, settle_same]
    have rest := r8 (start + (fieldsBits (literalFields input isText plan.literalMap pos e.literals)).length)
    cases count with
    | zero =>
      have ⟨n1, n2⟩ := ends rfl
      rw [n1, n2]
      exact .here
    | succ count =>
      rw [ite_eq_right (Nat.succ_ne_zero _)] at rest
      have more : MetaBlock.goOn { m with literals := lb, left := m.left - 1 } (MetaBlock.inCommand { m with literals := lb, left := m.left - 1 } (count + 1) length distance) =
          MetaBlock.inCommand { m with literals := lb, left := m.left - 1 } (count + 1) length distance := by
        unfold MetaBlock.goOn
        rw [ite_eq_right (by show ¬m.left - 1 = 0; omega)]
      rw [more]
      exact rest

/-! ## A whole command -/

/-- Everything that a command says comes up in the plan, where the types of the three categories and the contexts lead. -/
structure Counted (isText : Bool) (p : DistanceParams) (plan : Plan) (input : ByteArray) (c : Command) (pos : Nat) (e : Encoder) (b : Zlib.Bits) : Prop where
  command : e.commands.next.2.walk.type < plan.ofCommands.size ∧ plan.ofCommands[e.commands.next.2.walk.type]![c.symbol]! ≠ 0
  literals : LiteralsCounted isText plan input c.insert pos e.literals
  distance : c.hasDistance = true → plan.distanceMap[4 * e.distances.next.2.walk.type + c.distanceContext]! < plan.ofDistances.size ∧
    plan.ofDistances[plan.distanceMap[4 * e.distances.next.2.walk.type + c.distanceContext]!]![c.distance]! ≠ 0

/-- The fields with which a command begins. -/
def lengthFields (c : Command) (e : Encoder) : List Field :=
  e.commands.next.1 ++ [(e.commands.next.2.codes[e.commands.next.2.walk.type]!).codes[c.symbol]!,
    (c.insert - (Gen.Brotli.insertLengths[insertCode c.insert]!).1, (Gen.Brotli.insertLengths[insertCode c.insert]!).2),
    (c.code - (Gen.Brotli.copyLengths[copyCode c.code]!).1, (Gen.Brotli.copyLengths[copyCode c.code]!).2)]

/-- spec 062 FR17: the first element of a command: how many literals, and how long the copy is. -/
theorem command_element {isText : Bool} {p : DistanceParams} {plan : Plan} {e : Encoder} {m : MetaBlock} (hr : Running isText p plan e m) {c : Command} {pos : Nat} {past past' : Past}
    (hc : c.Right p input pos past past') (hm : m.past = past) (hrem : 0 < e.commands.walk.remaining) (hleft : c.insert ≤ m.left)
    (h1 : e.commands.next.2.walk.type < plan.ofCommands.size) (h2 : plan.ofCommands[e.commands.next.2.walk.type]![c.symbol]! ≠ 0) :
    Fit (lengthFields c e) ∧ e.commands.next.2.walk.remaining + 1 = e.commands.walk.remaining ∧
      ∃ cb : Block, Running isText p plan { e with commands := e.commands.next.2 } { m with commands := cb } ∧
        ∀ (out : ByteArray) (start : Nat), Finds ((Brotli.format rules .empty).next (.command m) out : Reader Brotli.Error (Next State)) start (fieldsBits (lengthFields c e))
          (.more .nothing ({ m with commands := cb }.inCommand c.insert c.code (if c.symbol < 128 then some past.last else none))) := by
  obtain ⟨usesLast, hsym, _⟩ := hc.symbol
  have ⟨i1, i2, i3⟩ := insertCode_spec hc.insert
  have ⟨k1, k2, k3⟩ := copyCode_spec hc.code.1 hc.code.2
  have ⟨s1, s2, s3⟩ := combine_spec i1 k1 usesLast
  have ⟨fit, rem, codesEq, cb, read, tog, type⟩ := hr.commands.next rules hrem
  have sends := hr.ofCommands _ h1 c.symbol (by rw [hsym]; exact s1) h2
  unfold lengthFields
  rw [codesEq]
  refine ⟨?_, rem, { cb with left := cb.left - 1 }, ?_, fun out start => ?_⟩
  · rw [fit_append]
    refine ⟨fit, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact sends.1
    · exact i3
    · exact k3
  · exact { window := hr.window, literals := hr.literals, commands := tog, distances := hr.distances, npostfix := hr.npostfix, ndirect := hr.ndirect, modes := hr.modes
            literalMap := hr.literalMap, distanceMap := hr.distanceMap, ofLiterals := hr.ofLiterals, ofCommands := by dsimp only; rw [codesEq]; exact hr.ofCommands
            ofDistances := hr.ofDistances }
  · show Finds (Brotli.command rules m) _ _ _
    unfold Brotli.command
    rw [fieldsBits_append, fieldsBits_cons, fieldsBits_cons, fieldsBits_cons, fieldsBits_nil, List.append_nil]
    refine finds_bind (read start) ?_
    rw [type]
    refine finds_bind (Full.finds_read sends.2 _) ?_
    rw [hsym, s2]
    dsimp only
    refine finds_bind (finds_number i3 _) ?_
    refine finds_map (finds_number k3 _) ?_
    rw [Nat.add_sub_cancel' i2, Nat.add_sub_cancel' k2, hm]
    unfold MetaBlock.insert
    rw [ite_eq_right (by show ¬m.left < c.insert; omega)]
    exact finds_pure _ _

/-- The fields of a distance. -/
def distanceFields (plan : Plan) (c : Command) (e : Encoder) : List Field :=
  e.distances.next.1 ++ [(e.distances.next.2.codes[plan.distanceMap[4 * e.distances.next.2.walk.type + c.distanceContext]!]!).codes[c.distance]!, (c.extra, c.extraBits)]

/-- spec 062 FR17: the distance of a command that has one. -/
theorem distance_element {isText : Bool} {p : DistanceParams} {plan : Plan} {e : Encoder} {m : MetaBlock} (hr : Running isText p plan e m) {c : Command} {pos : Nat} {past past' : Past}
    (hc : c.Right p input pos past past') (hm : m.past = past) (h0 : c.copy ≠ 0) (h128 : 128 ≤ c.symbol) (hrem : 0 < e.distances.walk.remaining)
    (h1 : plan.distanceMap[4 * e.distances.next.2.walk.type + c.distanceContext]! < plan.ofDistances.size)
    (h2 : plan.ofDistances[plan.distanceMap[4 * e.distances.next.2.walk.type + c.distanceContext]!]![c.distance]! ≠ 0) :
    Fit (distanceFields plan c e) ∧ e.distances.next.2.walk.remaining + 1 = e.distances.walk.remaining ∧
      ∃ distance, Copied input (pos + c.insert) past distance c.distance c.code c.copy past' ∧
        ∃ db : Block, Running isText p plan { e with distances := e.distances.next.2 } { m with distances := db } ∧
          ∀ (out : ByteArray) (start : Nat), Finds ((Brotli.format rules .empty).next (.distance m c.code) out : Reader Brotli.Error (Next State)) start (fieldsBits (distanceFields plan c e))
            (.more .nothing (.copy { m with distances := db } c.code distance (c.distance = 0))) := by
  obtain ⟨usesLast, hsym, _⟩ := hc.symbol
  obtain ⟨distance, copied, d1, d2, d3⟩ := hc.copied h0
  have ⟨fit, rem, codesEq, db, read, tog, type⟩ := hr.distances.next rules hrem
  have sends := hr.ofDistances _ h1 c.distance d1 h2
  have context := distanceContext_spec (c := c) (insertCode_spec hc.insert).1 hc.code.1 hc.code.2 hsym h128
  unfold distanceFields
  rw [codesEq]
  refine ⟨?_, rem, distance, copied, { db with left := db.left - 1 }, ?_, fun out start => ?_⟩
  · rw [fit_append]
    refine ⟨fit, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact sends.1
    · exact d2
  · exact { window := hr.window, literals := hr.literals, commands := hr.commands, distances := tog, npostfix := hr.npostfix, ndirect := hr.ndirect, modes := hr.modes
            literalMap := hr.literalMap, distanceMap := hr.distanceMap, ofLiterals := hr.ofLiterals, ofCommands := hr.ofCommands
            ofDistances := by dsimp only; rw [codesEq]; exact hr.ofDistances }
  · show Finds (Brotli.distance rules m c.code) _ _ _
    unfold Brotli.distance
    rw [fieldsBits_append, fieldsBits_cons, fieldsBits_cons, fieldsBits_nil, List.append_nil]
    refine finds_bind (read start) ?_
    rw [type, hr.distanceMap, show Gen.Brotli.distanceContexts = 4 from rfl, ← context]
    refine finds_bind (Full.finds_read sends.2 _) ?_
    dsimp only
    rw [hr.npostfix, hr.ndirect]
    by_cases h16 : c.distance < 16
    · rw [ite_eq_left h16] at d3 ⊢
      obtain ⟨e1, e2, e3⟩ := d3
      have noBits : numberBits c.extraBits c.extra = [] := by rw [e3]; rfl
      rw [hm, e1, noBits, ite_eq_right e2]
      exact finds_pure _ _
    · rw [ite_eq_right h16] at d3 ⊢
      have no0 : (decide (c.distance = 0)) = false := decide_eq_false (by omega)
      rw [no0]
      by_cases hn : c.distance < 16 + p.ndirect
      · rw [ite_eq_left hn] at d3 ⊢
        have noBits : numberBits c.extraBits c.extra = [] := by rw [d3.2]; rfl
        rw [d3.1, noBits]
        exact finds_pure _ _
      · rw [ite_eq_right hn] at d3 ⊢
        rw [d3.1]
        refine finds_map (finds_number d2 _) ?_
        rw [d3.2]
        exact finds_pure _ _

/-- What the copy of a command adds to the output, which has the bytes before it. -/
theorem copy_element {m : MetaBlock} (hw : m.header.window = .ofBits 22) {distance pos code copy symbol : Nat} {past' : Past} (h0 : copy ≠ 0)
    (hc : Copied input pos m.past distance symbol code copy past') (hsize : pos + copy ≤ input.size) (hleft : copy ≤ m.left) (start : Nat) :
    ∃ piece : Piece, piece.add (input.extract 0 pos) = input.extract 0 (pos + copy) ∧
      Finds ((Brotli.format rules .empty).next (.copy m code distance (symbol = 0)) (input.extract 0 pos) : Reader Brotli.Error (Next State)) start []
        (.more piece (MetaBlock.goOn { m with past := past', left := m.left - copy } (.command { m with past := past', left := m.left - copy }))) := by
  have size : (input.extract 0 pos).size = pos := by rw [ByteArray.size_extract]; omega
  have most : min m.header.window.size (input.extract 0 pos).size = mostAt pos := by rw [hw, size]; rfl
  have next (piece : Piece) : (Brotli.format rules .empty).next (.copy m code distance (symbol = 0)) (input.extract 0 pos) =
      Brotli.copy rules .empty m code distance (symbol = 0) (input.extract 0 pos) := rfl
  cases hc with
  | string h1 h same =>
    refine ⟨.copy code distance, copyBack_extract code pos hsize h1 (by unfold mostAt at h; omega) same, ?_⟩
    rw [next .nothing]
    unfold Brotli.copy
    dsimp only
    rw [most, ite_eq_left h]
    unfold MetaBlock.give MetaBlock.push
    have : (if (decide (symbol = 0)) = true then m else { m with past := ⟨distance, m.past.last, m.past.second, m.past.third⟩ } : MetaBlock) =
        { m with past := if symbol = 0 then m.past else ⟨distance, m.past.last, m.past.second, m.past.third⟩ } := by
      by_cases h : symbol = 0
      · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]
      · rw [ite_eq_right h, ite_eq_right (by rw [decide_eq_false h]; exact Bool.false_ne_true)]
    rw [this]
    dsimp only
    rw [ite_eq_right (show ¬m.left < (Piece.copy code distance).size from Nat.not_lt_of_le hleft)]
    exact finds_pure _ _
  | word _ h found =>
    refine ⟨.bytes (input.extract pos (pos + copy)), ?_, ?_⟩
    · show input.extract 0 pos ++ input.extract pos (pos + copy) = _
      rw [ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right (by omega)]
    · rw [next .nothing]
      unfold Brotli.copy
      dsimp only
      rw [most, ite_eq_right (by omega), show (Shared.empty).bytes.size = 0 from rfl, ite_eq_right (by omega), Nat.sub_zero]
      have order (context : Nat) : (Shared.empty).order context = [{}] := rfl
      rw [order, found]
      dsimp only
      have nonempty : ¬((input.extract pos (pos + copy)).data.toList = [] ∧ distance < rules.emptyFrom) := fun h => by
        have size : (input.extract pos (pos + copy)).data.toList.length = copy := by
          rw [Array.length_toList]; show (input.extract pos (pos + copy)).size = copy; rw [ByteArray.size_extract]; omega
        rw [h.1] at size; exact h0 size.symm
      have back : (input.extract pos (pos + copy)).data.toList.toByteArray = input.extract pos (pos + copy) := by
        apply ByteArray.ext; rw [List.data_toByteArray]
      have wordSize : (input.extract pos (pos + copy)).size = copy := by rw [ByteArray.size_extract]; omega
      rw [ite_eq_right nonempty, back]
      unfold MetaBlock.give
      rw [ite_eq_right (show ¬m.left < Piece.size (.bytes (input.extract pos (pos + copy))) by show ¬m.left < (input.extract pos (pos + copy)).size; rw [wordSize]; omega)]
      dsimp only [Piece.size]
      rw [wordSize]
      exact finds_pure _ _

/-- The three parts of `storeCommand`, one behind the other. -/
def afterLengths (c : Command) (e : Encoder) (b : Zlib.Bits) : Encoder × Zlib.Bits := ({ e with commands := e.commands.next.2 }, sendAll b (lengthFields c e))

def afterLiterals (input : ByteArray) (isText : Bool) (plan : Plan) (c : Command) (pos : Nat) (s : Encoder × Zlib.Bits) : Encoder × Zlib.Bits :=
  ({ s.1 with literals := (storeLiterals input isText plan.literalMap c.insert pos s.1.literals s.2).1 }, (storeLiterals input isText plan.literalMap c.insert pos s.1.literals s.2).2)

def afterDistance (plan : Plan) (c : Command) (s : Encoder × Zlib.Bits) : Encoder × Zlib.Bits :=
  if c.hasDistance then ({ s.1 with distances := s.1.distances.next.2 }, sendAll s.2 (distanceFields plan c s.1)) else s

theorem storeCommand_eq (isText : Bool) (plan : Plan) (pos : Nat) (e : Encoder) (b : Zlib.Bits) (c : Command) :
    storeCommand input isText plan pos e b c = afterDistance plan c (afterLiterals input isText plan c pos (afterLengths c e b)) := by
  unfold storeCommand afterDistance afterLiterals afterLengths lengthFields distanceFields
  rfl

/-- How many symbols of each category a command takes. -/
def Command.distances (c : Command) : Nat := if c.hasDistance then 1 else 0

/-- spec 062 FR17: what `storeCommand` sends for a command takes a decoder over its literals and its copy, and both are at the next command then, or at the end. -/
theorem storeCommand_goes {isText : Bool} {p : DistanceParams} {plan : Plan} {e : Encoder} {m : MetaBlock} {b : Zlib.Bits} {c : Command} {pos : Nat}
    {past past' : Past} (hb : b.Right) (hr : Running isText p plan e m) (hc : c.Right p input pos past past') (hm : m.past = past) (hleft : m.left = input.size - pos)
    (count : Counted isText p plan input c pos e b) (hC : 0 < e.commands.walk.remaining) (hL : c.insert ≤ e.literals.walk.remaining)
    (hD : c.hasDistance = true → 0 < e.distances.walk.remaining) :
    ∃ bits, (storeCommand input isText plan pos e b c).2.Right ∧ (storeCommand input isText plan pos e b c).2.list = b.list ++ bits ∧
      (storeCommand input isText plan pos e b c).1.commands.walk.remaining + 1 = e.commands.walk.remaining ∧
      (storeCommand input isText plan pos e b c).1.literals.walk.remaining + c.insert = e.literals.walk.remaining ∧
      (storeCommand input isText plan pos e b c).1.distances.walk.remaining + c.distances = e.distances.walk.remaining ∧
      ∃ m', Running isText p plan (storeCommand input isText plan pos e b c).1 m' ∧ m'.left = input.size - (pos + c.insert + c.copy) ∧ m'.header = m.header ∧
        m'.past = past' ∧
        ∀ start, Format.Goes (Brotli.format rules .empty) start (input.extract 0 pos) (.command m) bits (input.extract 0 (pos + c.insert + c.copy)) (m'.goOn (.command m')) := by
  have hsize := hc.size
  rw [storeCommand_eq]
  -- The lengths.
  have ⟨fit1, rem1, cb, run1, el1⟩ := command_element (rules := rules) hr hc hm hC (by omega) count.command.1 count.command.2
  have sent1 := sendAll_spec (b := b) _ hb fit1
  -- The literals.
  have ⟨bits2, r1, r2, r3, m2, run2, left2, past2, head2, ends2, goes2⟩ := storeLiterals_goes (rules := rules) (length := c.code) (distance := if c.symbol < 128 then some past.last else none)
    c.insert pos { e with commands := e.commands.next.2 } { m with commands := cb } (sendAll b (lengthFields c e)) sent1.1 run1 hL (by omega) count.literals (by show c.insert ≤ m.left; omega)
  have left2 : m2.left = input.size - (pos + c.insert) := by rw [left2]; show m.left - c.insert = _; omega
  have past2 : m2.past = past := past2.trans hm
  have a1 : afterLiterals input isText plan c pos (afterLengths c e b) = ({ e with commands := e.commands.next.2, literals := (storeLiterals input isText plan.literalMap c.insert pos e.literals (sendAll b (lengthFields c e))).1 },
      (storeLiterals input isText plan.literalMap c.insert pos e.literals (sendAll b (lengthFields c e))).2) := rfl
  rw [a1]
  dsimp only at r1 r2 r3 run2 goes2
  generalize storeLiterals input isText plan.literalMap c.insert pos e.literals (sendAll b (lengthFields c e)) = l at *
  have list2 : l.2.list = b.list ++ (fieldsBits (lengthFields c e) ++ bits2) := by rw [r2, sent1.2, List.append_assoc]
  -- Up to the copy.
  have toCopy (start : Nat) (hcopy : c.copy ≠ 0) : Format.Goes (Brotli.format rules .empty) start (input.extract 0 pos) (.command m) (fieldsBits (lengthFields c e) ++ bits2)
      (input.extract 0 (pos + c.insert)) (m2.inCommand 0 c.code (if c.symbol < 128 then some past.last else none)) := by
    refine .step (el1 _ start) ?_
    have := goes2 (start + (fieldsBits (lengthFields c e)).length)
    by_cases hi : c.insert = 0
    · rw [ite_eq_left hi] at this
      rw [(ends2 hi).1]; exact this
    · rw [ite_eq_right hi] at this
      have on : m2.goOn (m2.inCommand 0 c.code (if c.symbol < 128 then some past.last else none)) = m2.inCommand 0 c.code (if c.symbol < 128 then some past.last else none) := by
        unfold MetaBlock.goOn
        rw [ite_eq_right (by omega)]
      rwa [on] at this
  by_cases hcopy : c.copy = 0
  · -- Only literals: the meta-block ends with them.
    have ⟨atEnd, some1, samePast⟩ := hc.last hcopy
    have noDistance : c.hasDistance = false := by unfold Command.hasDistance; rw [hcopy]; rfl
    have same : afterDistance plan c ({ e with commands := e.commands.next.2, literals := l.1 }, l.2) = ({ e with commands := e.commands.next.2, literals := l.1 }, l.2) := by
      unfold afterDistance; rw [noDistance]; rfl
    rw [same]
    refine ⟨fieldsBits (lengthFields c e) ++ bits2, r1, list2, rem1, r3, by unfold Command.distances; rw [noDistance]; rfl, m2, run2, by rw [left2, hcopy]; omega, head2,
      past2.trans samePast.symm, fun start => ?_⟩
    refine .step (el1 _ start) ?_
    have := goes2 (start + (fieldsBits (lengthFields c e)).length)
    rw [ite_eq_right (show ¬c.insert = 0 by omega)] at this
    have on (s : State) : m2.goOn s = .whole m2 := by unfold MetaBlock.goOn; rw [ite_eq_left (by omega)]
    rw [on] at this ⊢
    rw [hcopy, Nat.add_zero]
    exact this
  · obtain ⟨usesLast, hsym, zero⟩ := hc.symbol
    have i1 := (insertCode_spec hc.insert).1
    have k1 := (copyCode_spec hc.code.1 hc.code.2).1
    have implicit := (combine_spec i1 k1 usesLast).2.2
    rw [← hsym] at implicit
    have implicit : c.symbol < 128 ↔ usesLast = true ∧ insertCode c.insert < 8 ∧ copyCode c.code < 16 := implicit
    have copyLeft : c.copy ≤ m2.left := by omega
    by_cases h128 : c.symbol < 128
    · -- The distance is the last one, which the symbol says.
      have noDistance : c.hasDistance = false := by unfold Command.hasDistance; simp; omega
      have same : afterDistance plan c ({ e with commands := e.commands.next.2, literals := l.1 }, l.2) = ({ e with commands := e.commands.next.2, literals := l.1 }, l.2) := by
        unfold afterDistance; rw [noDistance]; rfl
      rw [same]
      have dist0 := zero (implicit.1 h128).1
      obtain ⟨distance, copied, d1, d2, d3⟩ := hc.copied hcopy
      have distEq : distance = past.last := by
        rw [ite_eq_left (by omega), dist0] at d3
        have : past.special 0 = past.last := by unfold Past.special; simp [Gen.Brotli.specialDistances]
        rw [← d3.1, this]
      subst distEq
      have copied' : Copied input (pos + c.insert) m2.past past.last 0 c.code c.copy past' := by rw [past2, ← dist0]; exact copied
      refine ⟨fieldsBits (lengthFields c e) ++ bits2, r1, list2, rem1, r3, by unfold Command.distances; rw [noDistance]; rfl,
        { m2 with past := past', left := m2.left - c.copy }, ?_, by show m2.left - c.copy = _; omega, head2, rfl, fun start => ?_⟩
      · exact { window := run2.window, literals := run2.literals, commands := run2.commands, distances := run2.distances, npostfix := run2.npostfix, ndirect := run2.ndirect
                modes := run2.modes, literalMap := run2.literalMap, distanceMap := run2.distanceMap, ofLiterals := run2.ofLiterals, ofCommands := run2.ofCommands
                ofDistances := run2.ofDistances }
      · have a := toCopy start hcopy
        rw [ite_eq_left h128] at a
        obtain ⟨piece, added, el⟩ := copy_element (rules := rules) (m := m2) run2.window hcopy copied' (by omega) copyLeft
          (start + (fieldsBits (lengthFields c e) ++ bits2).length)
        have := a.trans (.one el)
        rw [List.append_nil, added] at this
        exact this
    · have hasDistance : c.hasDistance = true := by unfold Command.hasDistance; simp [hcopy]; omega
      have ⟨n1, n2⟩ := count.distance hasDistance
      have ⟨fit3, rem3, distance, copied, db, run3, el3⟩ := distance_element (rules := rules) (e := { e with commands := e.commands.next.2, literals := l.1 }) run2 hc past2 hcopy
        (by omega) (hD hasDistance) n1 n2
      have sent3 := sendAll_spec (b := l.2) _ r1 fit3
      have next : afterDistance plan c ({ e with commands := e.commands.next.2, literals := l.1 }, l.2) =
          ({ e with commands := e.commands.next.2, literals := l.1, distances := e.distances.next.2 }, sendAll l.2 (distanceFields plan c { e with commands := e.commands.next.2, literals := l.1 })) := by
        unfold afterDistance; rw [hasDistance]; rfl
      rw [next]
      have copied' : Copied input (pos + c.insert) ({ m2 with distances := db } : MetaBlock).past distance c.distance c.code c.copy past' := by
        show Copied input (pos + c.insert) m2.past distance c.distance c.code c.copy past'; rw [past2]; exact copied
      refine ⟨fieldsBits (lengthFields c e) ++ bits2 ++ fieldsBits (distanceFields plan c { e with commands := e.commands.next.2, literals := l.1 }), sent3.1,
        by rw [sent3.2, list2]; simp only [List.append_assoc], rem1, r3, by unfold Command.distances; rw [hasDistance]; exact rem3,
        { m2 with distances := db, past := past', left := m2.left - c.copy }, ?_, by show m2.left - c.copy = _; omega, head2, rfl, fun start => ?_⟩
      · exact { window := run3.window, literals := run3.literals, commands := run3.commands, distances := run3.distances, npostfix := run3.npostfix, ndirect := run3.ndirect
                modes := run3.modes, literalMap := run3.literalMap, distanceMap := run3.distanceMap, ofLiterals := run3.ofLiterals, ofCommands := run3.ofCommands
                ofDistances := run3.ofDistances }
      · have a := toCopy start hcopy
        rw [ite_eq_right h128] at a
        have b := a.trans (.one (el3 _ _))
        obtain ⟨piece, added, el⟩ := copy_element (rules := rules) (m := { m2 with distances := db }) run2.window hcopy copied' (by omega) copyLeft
          (start + (fieldsBits (lengthFields c e) ++ bits2 ++ fieldsBits (distanceFields plan c { e with commands := e.commands.next.2, literals := l.1 })).length)
        have := b.trans (.one el)
        rw [List.append_nil] at this
        have added : piece.add (Piece.nothing.add (input.extract 0 (pos + c.insert))) = input.extract 0 (pos + c.insert + c.copy) := added
        rw [added] at this
        exact this

/-! ## All commands -/

/-- Commands one behind the other, from a place to another one, each right where it stands, with the last distances that they leave. -/
inductive Commands (p : DistanceParams) (input : ByteArray) : (pos : Nat) → (past : Past) → List Command → (stop : Nat) → (past' : Past) → Prop where
  | none {pos stop : Nat} {past : Past} (h : pos = stop) : Commands p input pos past [] stop past
  | cons {pos stop : Nat} {past past₁ past' : Past} {c : Command} {rest : List Command} (h : c.Right p input pos past past₁)
      (hr : Commands p input (pos + c.insert + c.copy) past₁ rest stop past') : Commands p input pos past (c :: rest) stop past'

theorem Commands.le {p : DistanceParams} {stop : Nat} {past' : Past} : ∀ {commands : List Command} {pos : Nat} {past : Past}, Commands p input pos past commands stop past' → pos ≤ stop
  | [], _, _, .none h => Nat.le_of_eq h
  | _ :: _, _, _, .cons _ h => by have := h.le; omega

/-- Before a command there is something left, for each has a literal or a copy. -/
theorem Commands.lt {p : DistanceParams} {pos stop : Nat} {past past' : Past} {c : Command} {rest : List Command} (h : Commands p input pos past (c :: rest) stop past') : pos < stop := by
  cases h with
  | cons h h' =>
    have := h'.le
    by_cases h0 : c.copy = 0
    · have := h.last h0; omega
    · omega

/-- Commands behind others. -/
theorem Commands.append {p : DistanceParams} {mid stop : Nat} {past₁ past' : Past} {b : List Command} (h' : Commands p input mid past₁ b stop past') :
    ∀ {a : List Command} {pos : Nat} {past : Past}, Commands p input pos past a mid past₁ → Commands p input pos past (a ++ b) stop past'
  | [], _, _, .none h => by subst h; exact h'
  | _ :: _, _, _, .cons h hr => .cons h (h'.append hr)

/-- Everything that the commands say comes up in the plan, along the encoder's own walks. -/
def AllCounted (isText : Bool) (p : DistanceParams) (plan : Plan) (input : ByteArray) : List Command → (pos : Nat) → Encoder → Zlib.Bits → Prop
  | [], _, _, _ => True
  | c :: rest, pos, e, b => Counted isText p plan input c pos e b ∧
      AllCounted isText p plan input rest (pos + c.insert + c.copy) (storeCommand input isText plan pos e b c).1 (storeCommand input isText plan pos e b c).2

/-- spec 062 FR17: what `BrotliStoreMetaBlock` sends for its commands takes a decoder over all bytes of the meta-block. -/
theorem storeCommands_goes {isText : Bool} {p : DistanceParams} {plan : Plan} {past' : Past} (commands : List Command) : ∀ (pos : Nat) (past : Past)
    (e : Encoder) (m : MetaBlock) (b : Zlib.Bits), commands ≠ [] → Commands p input pos past commands input.size past' → b.Right → Running isText p plan e m → m.past = past →
    m.left = input.size - pos → AllCounted isText p plan input commands pos e b → e.commands.walk.remaining = commands.length →
    e.literals.walk.remaining = (commands.map (·.insert)).sum → e.distances.walk.remaining = (commands.map (·.distances)).sum →
    ∃ bits, (storeCommands input isText plan commands pos e b).Right ∧ (storeCommands input isText plan commands pos e b).list = b.list ++ bits ∧
      ∃ (e' : Encoder) (m' : MetaBlock), Running isText p plan e' m' ∧ m'.header = m.header ∧ m'.past = past' ∧ m'.left = 0 ∧ e'.commands.walk.remaining = 0 ∧
        e'.literals.walk.remaining = 0 ∧ e'.distances.walk.remaining = 0 ∧
        ∀ start, Format.Goes (Brotli.format rules .empty) start (input.extract 0 pos) (.command m) bits (input.extract 0 input.size) (.whole m') := by
  induction commands with
  | nil => intro _ _ _ _ _ h; exact absurd rfl h
  | cons c rest ih =>
    intro pos past e m b _ hc hb hr hm hleft count hC hL hD
    obtain ⟨past₁, right, more⟩ : ∃ past₁, c.Right p input pos past past₁ ∧ Commands p input (pos + c.insert + c.copy) past₁ rest input.size past' := by
      cases hc with
      | cons h hr => exact ⟨_, h, hr⟩
    obtain ⟨count1, count2⟩ := count
    rw [List.length_cons] at hC
    rw [List.map_cons, List.sum_cons] at hL hD
    have dist : c.hasDistance = true → 0 < e.distances.walk.remaining := fun h => by
      have : c.distances = 1 := by unfold Command.distances; rw [h]; rfl
      omega
    have ⟨bits, r1, r2, r3, r4, r5, m1, run1, left1, head1, past1, goes1⟩ := storeCommand_goes (rules := rules) hb hr right hm hleft count1 (by omega) (by omega) dist
    have step : storeCommands input isText plan (c :: rest) pos e b =
        storeCommands input isText plan rest (pos + c.insert + c.copy) (storeCommand input isText plan pos e b c).1 (storeCommand input isText plan pos e b c).2 := rfl
    rw [step]
    generalize storeCommand input isText plan pos e b c = s at *
    clear step
    cases rest with
    | nil =>
      obtain ⟨atEnd, rfl⟩ : pos + c.insert + c.copy = input.size ∧ past₁ = past' := by
        cases more with
        | none h => exact ⟨h, rfl⟩
      have left0 : m1.left = 0 := by omega
      refine ⟨bits, r1, r2, s.1, m1, run1, head1, past1, left0, ?_, ?_, ?_, fun start => ?_⟩
      · rw [List.length_nil] at hC; omega
      · rw [List.map_nil, List.sum_nil] at hL; omega
      · rw [List.map_nil, List.sum_nil] at hD; omega
      · have := goes1 start
        have on : m1.goOn (.command m1) = .whole m1 := by unfold MetaBlock.goOn; rw [ite_eq_left left0]
        rw [on, atEnd] at this
        exact this
    | cons c' rest =>
      have inside := more.lt
      have ⟨bits', t1, t2, e', m', t3, t4, t5, t6, t7, t8, t9, t10⟩ := ih (pos + c.insert + c.copy) past₁ s.1 m1 s.2 (List.cons_ne_nil _ _) more r1 run1 past1 left1 count2
        (by omega) (by omega) (by omega)
      refine ⟨bits ++ bits', t1, by rw [t2, r2, List.append_assoc], e', m', t3, t4.trans head1, t5, t6, t7, t8, t9, fun start => ?_⟩
      have a := goes1 start
      have on : m1.goOn (.command m1) = .command m1 := by unfold MetaBlock.goOn; rw [ite_eq_right (by omega)]
      rw [on] at a
      exact a.trans (t10 _)

end Compression.Encoders.Brotli
