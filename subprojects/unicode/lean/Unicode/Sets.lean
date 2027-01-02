import Unicode.Gen.Database

/-!
# Sets of classes

The class of a code point decides every property that is no mapping, in every version (`Database.classOf`), and there are 8,192
numbers for classes. So what holds for each of these numbers holds for each code point of each version. To look all of them up one
by one costs the kernel seconds and gigabytes. Here a set of classes is one number with a bit for each, which is made from the
parts of a property's tree, and what is said of the sets is a calculation with a few numbers.

What goes over a whole tree here is written as a recursor, for the kernel makes such a set in a quarter of the time that the same function takes it with equations (1,292 leaves of 32 code points: 0.08 s and 0.31 s). Each has a theorem with its
equations, which the proofs use, and the same function with equations beside it, which compiled code takes by a proof that both are one.
-/

namespace Unicode

/-- A bit for each number below the given one that has a property. -/
def mask (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => match p n with
    | true => Nat.lor (Nat.pow 2 n) (mask p n)
    | false => mask p n

/-- A bit for each of `count` digits of a number, the lowest one first: `bit` has 0 or 1 for a digit. -/
noncomputable def digitBits (width size : Nat) (bit : Nat → Nat) (count : Nat) : (number : Nat) → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ rest number => Nat.add (Nat.mul 2 (rest (Nat.shiftRight number width))) (bit (Nat.mod number size))) count

theorem digitBits_succ (width size : Nat) (bit : Nat → Nat) (count number : Nat) : digitBits width size bit (count + 1) number =
    Nat.add (Nat.mul 2 (digitBits width size bit count (Nat.shiftRight number width))) (bit (Nat.mod number size)) := rfl

/-- `digitBits` for compiled code. -/
def digitBitsByCases (width size : Nat) (bit : Nat → Nat) : (count number : Nat) → Nat
  | 0, _ => 0
  | count + 1, number => Nat.add (Nat.mul 2 (digitBitsByCases width size bit count (Nat.shiftRight number width))) (bit (Nat.mod number size))

@[csimp] theorem digitBits_eq_digitBitsByCases : @digitBits = @digitBitsByCases := by
  funext width size bit count number
  induction count generalizing number with
  | zero => rfl
  | succ count ih => rw [digitBits_succ, digitBitsByCases, ih]

/-- `digitBits` of four digits at once, as many as a number of the table of classes has: the kernel makes a set of code points in half the time by it. -/
def fourDigitBits (width size : Nat) (bit : Nat → Nat) (number : Nat) : Nat :=
  Nat.add (Nat.mul 2 (Nat.add (Nat.mul 2 (Nat.add (Nat.mul 2 (bit (Nat.mod (Nat.shiftRight number (Nat.mul width 3)) size))) (bit (Nat.mod (Nat.shiftRight number (Nat.mul width 2)) size))))
    (bit (Nat.mod (Nat.shiftRight number width) size)))) (bit (Nat.mod number size))

theorem fourDigitBits_eq (width size : Nat) (bit : Nat → Nat) : fourDigitBits width size bit = digitBits width size bit 4 := by
  funext number
  have h2 : number >>> (width * 2) = number >>> width >>> width := by rw [← Nat.shiftRight_add, Nat.mul_two]
  have h3 : number >>> (width * 3) = number >>> width >>> width >>> width := by rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, show width + (width + width) = width * 3 by omega]
  show Nat.add (Nat.mul 2 (Nat.add (Nat.mul 2 (Nat.add (Nat.mul 2 (bit (Nat.mod (number >>> (width * 3)) size))) (bit (Nat.mod (number >>> (width * 2)) size)))) _)) _ =
    Nat.add (Nat.mul 2 (Nat.add (Nat.mul 2 (Nat.add (Nat.mul 2 (Nat.add 0 (bit (Nat.mod (number >>> width >>> width >>> width) size)))) (bit (Nat.mod (number >>> width >>> width) size)))) _)) _
  rw [h3, h2, show ∀ n, Nat.add 0 n = n from Nat.zero_add]

/-- A bit for each place of a tree: `whole` says it of a number, and `of` of all the digits of one. -/
noncomputable def Trie.bits (digits : Nat) (whole : Nat → Bool) (of : Nat → Nat) (t : Trie) : (places : Nat) → Nat :=
  Trie.rec (motive := fun _ => Nat → Nat) (fun value places => Bool.rec 0 (Nat.sub (Nat.pow 2 places) 1) (whole value))
    (fun a b c d e f g h _ => Nat.lor (of a) (Nat.shiftLeft (Nat.lor (of b) (Nat.shiftLeft (Nat.lor (of c) (Nat.shiftLeft (Nat.lor (of d) (Nat.shiftLeft (Nat.lor (of e) (Nat.shiftLeft
      (Nat.lor (of f) (Nat.shiftLeft (Nat.lor (of g) (Nat.shiftLeft (of h) digits)) digits)) digits)) digits)) digits)) digits)) digits))
    (fun _ _ low high places => Nat.lor (low (Nat.div places 2)) (Nat.shiftLeft (high (Nat.div places 2)) (Nat.div places 2))) t

/-- Two numbers of a leaf, the one behind the other. -/
def nextDigits (digits low high : Nat) : Nat := Nat.lor low (Nat.shiftLeft high digits)

/-- `Trie.bits` for compiled code. -/
def Trie.bitsByCases (digits : Nat) (whole : Nat → Bool) (of : Nat → Nat) : Trie → (places : Nat) → Nat
  | all value, places => match whole value with
    | false => 0
    | true => Nat.sub (Nat.pow 2 places) 1
  | leaf a b c d e f g h, _ => nextDigits digits (of a) (nextDigits digits (of b) (nextDigits digits (of c) (nextDigits digits (of d) (nextDigits digits (of e) (nextDigits digits (of f) (nextDigits digits (of g) (of h)))))))
  | node low high, places => Nat.lor (low.bitsByCases digits whole of (Nat.div places 2)) (Nat.shiftLeft (high.bitsByCases digits whole of (Nat.div places 2)) (Nat.div places 2))

theorem Trie.bits_all (digits : Nat) (whole : Nat → Bool) (of : Nat → Nat) (value places : Nat) : (all value).bits digits whole of places = if whole value then 2 ^ places - 1 else 0 := by
  show (Bool.rec 0 (Nat.sub (Nat.pow 2 places) 1) (whole value) : Nat) = _
  cases whole value <;> rfl

theorem Trie.bits_leaf (digits : Nat) (whole : Nat → Bool) (of : Nat → Nat) (a b c d e f g h places : Nat) : (leaf a b c d e f g h).bits digits whole of places =
    nextDigits digits (of a) (nextDigits digits (of b) (nextDigits digits (of c) (nextDigits digits (of d) (nextDigits digits (of e) (nextDigits digits (of f) (nextDigits digits (of g) (of h))))))) := rfl

theorem Trie.bits_node (digits : Nat) (whole : Nat → Bool) (of : Nat → Nat) (low high : Trie) (places : Nat) : (node low high).bits digits whole of places =
    Nat.lor (low.bits digits whole of (Nat.div places 2)) (Nat.shiftLeft (high.bits digits whole of (Nat.div places 2)) (Nat.div places 2)) := rfl

@[csimp] theorem Trie.bits_eq_bitsByCases : @Trie.bits = @Trie.bitsByCases := by
  funext digits whole of t places
  induction t generalizing places with
  | all value => rw [bits_all, bitsByCases]; cases whole value <;> rfl
  | leaf a b c d e f g h => rw [bits_leaf, bitsByCases]
  | node low high ihl ihh => rw [bits_node, bitsByCases, ihl, ihh]

/-- Whether a set has a number. -/
def isIn (set n : Nat) : Bool := match Nat.land 1 (Nat.shiftRight set n) with
  | 0 => false
  | _ => true

/-- The places of a table whose number has a property, each as a bit. `whole` and `bit` both say which numbers have it, the one by `true` and the other by 1. -/
noncomputable def Table.places (t : Table) (whole : Nat → Bool) (bit : Nat → Nat) : Nat :=
  Bool.rec (t.root.bits t.digits whole (digitBits t.width t.size bit t.digits) (Nat.mul 2 t.half))
    (t.root.bits 4 whole (fourDigitBits t.width t.size bit) (Nat.mul 2 t.half)) (Nat.beq t.digits 4)

/-- `Table.places` for compiled code. -/
def Table.placesByCases (t : Table) (whole : Nat → Bool) (bit : Nat → Nat) : Nat := t.root.bits t.digits whole (digitBits t.width t.size bit t.digits) (Nat.mul 2 t.half)

@[csimp] theorem Table.places_eq_placesByCases : @Table.places = @Table.placesByCases := by
  funext t whole bit
  show (Bool.rec _ (t.root.bits 4 whole (fourDigitBits t.width t.size bit) (Nat.mul 2 t.half)) (Nat.beq t.digits 4) : Nat) = _
  cases h : Nat.beq t.digits 4 with
  | false => rfl
  | true => rw [placesByCases, Nat.eq_of_beq_eq_true h, fourDigitBits_eq]

/-- The numbers of a table whose own number is in a set, each as a bit: with the set of some classes and the table of the code
points, the code points that are in them. -/
def Table.within (t : Table) (set : Nat) : Nat := t.places (isIn set) fun digit => Nat.land 1 (Nat.shiftRight set digit)

/-- The numbers of a table whose own number has a property, each as a bit. -/
def Table.bits (t : Table) (p : Nat → Bool) : Nat := t.within (mask p t.size)

/-- The numbers for which a table has another number than 0, each as a bit. -/
def Table.used (t : Table) : Nat := t.places (fun n => !Nat.beq n 0) fun digit => Nat.sub 1 (Nat.sub 1 digit)

/-- What `Table.bits` gives, for a table whose numbers are too many to have a bit for each of them first: here each number of a place is asked. -/
def Table.filter (t : Table) (p : Nat → Bool) : Nat := t.places p fun digit => (p digit).toNat

/-- Whether each leaf has as many places as there are where it is, and each number is one that a digit can be. -/
def Trie.isShaped (size digits : Nat) : Trie → (places : Nat) → Bool
  | all value, _ => Nat.blt value size
  | leaf _ _ _ _ _ _ _ _, places => Nat.beq places (Nat.mul 8 digits)
  | node low high, places =>
    Nat.beq places (Nat.mul 2 (Nat.div places 2)) && low.isShaped size digits (Nat.div places 2) &&
      high.isShaped size digits (Nat.div places 2)

def Table.isShaped (t : Table) : Bool :=
  Nat.blt 0 t.digits && Nat.blt 0 t.size && t.root.isShaped t.size t.digits (Nat.mul 2 t.half)

theorem testBit_mask (p : Nat → Bool) (n i : Nat) : (mask p n).testBit i = (decide (i < n) && p i) := by
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    have hs : mask p (n + 1) = if p n then 2 ^ n ||| mask p n else mask p n := by
      rw [mask]; cases p n <;> rfl
    rw [hs]
    by_cases hi : i = n
    · subst hi
      cases hp : p i <;> simp [ih, hp]
    · have e : decide (i < n + 1) = decide (i < n) := decide_eq_decide.2 (by omega)
      split <;> simp [ih, e, Ne.symm hi]

theorem land_one_shiftRight (mask n : Nat) : Nat.land 1 (Nat.shiftRight mask n) = (mask.testBit n).toNat := by
  show 1 &&& mask >>> n = _
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.one_and_eq_mod_two, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (mask / 2 ^ n) with h | h <;> simp [h]

theorem isIn_eq (set n : Nat) : isIn set n = set.testBit n := by
  rw [isIn, land_one_shiftRight]; cases set.testBit n <;> rfl

theorem testBit_digitBits (width size : Nat) {bit : Nat → Nat} {whole : Nat → Bool} (h : ∀ digit, bit digit = (whole digit).toNat) (count number i : Nat) :
    (digitBits width size bit count number).testBit i = (decide (i < count) && whole (number >>> (width * i) % size)) := by
  induction count generalizing number i with
  | zero => simp [show digitBits width size bit 0 number = 0 from rfl]
  | succ count ih =>
    have hs : digitBits width size bit (count + 1) number = 2 * digitBits width size bit count (number >>> width) + (whole (number % size)).toNat := by rw [← h]; rfl
    rw [hs]
    cases i with
    | zero => cases h : whole (number % size) <;> simp [h, Nat.testBit_zero] <;> omega
    | succ i =>
      have hd : (2 * digitBits width size bit count (number >>> width) + (whole (number % size)).toNat) / 2 = digitBits width size bit count (number >>> width) := by
        cases whole (number % size) <;> simp <;> omega
      rw [Nat.testBit_succ, hd, ih, ← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm width]
      simp [Nat.succ_lt_succ_iff]

/-- Two numbers one after the other: the places below `digits` are those of the first one. -/
theorem testBit_next_zero (low high : Nat) {digits r : Nat} (hr : r < digits) :
    (Nat.lor low (Nat.shiftLeft high digits)).testBit (digits * 0 + r) = low.testBit r := by
  show (low ||| high <<< digits).testBit _ = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  simp [Nat.not_le.2 hr]

theorem testBit_next_succ {low digits : Nat} (h : ∀ j, digits ≤ j → low.testBit j = false) (high q r : Nat) :
    (Nat.lor low (Nat.shiftLeft high digits)).testBit (digits * (q + 1) + r) = high.testBit (digits * q + r) := by
  show (low ||| high <<< digits).testBit _ = _
  have hle : digits ≤ digits * (q + 1) + r := by rw [Nat.mul_succ]; omega
  have hsub : digits * (q + 1) + r - digits = digits * q + r := by rw [Nat.mul_succ]; omega
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, h _ hle, hsub]
  simp [hle]

/-- The bits of a tree say of each of its numbers what `whole` says of it. -/
theorem Trie.testBit_bits {width size digits : Nat} (hd : 0 < digits) {whole : Nat → Bool} {of : Nat → Nat}
    (hbit : ∀ n j, (of n).testBit j = (decide (j < digits) && whole (n >>> (width * j) % size))) (t : Trie) (places i : Nat)
    (ht : t.isShaped size digits places = true) : (t.bits digits whole of places).testBit i =
      (decide (i < places) && whole (t.get width size digits (places / 2) i)) := by
  induction t generalizing places i with
  | all value =>
    rw [bits_all, show (all value).get width size digits (places / 2) i = value from rfl]
    split <;> simp_all [Nat.testBit_two_pow_sub_one]
  | leaf a b c d e f g h =>
    have hp : places = 8 * digits := by simpa [isShaped, Nat.beq_eq] using ht
    have hlow (n j : Nat) (hj : digits ≤ j) : (of n).testBit j = false := by
      rw [hbit]; simp [Nat.not_lt.2 hj]
    -- Which of the eight numbers the place is in, and where in it.
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < digits ∧ i = digits * q + r :=
      ⟨i / digits, i % digits, Nat.mod_lt _ hd, (Nat.div_add_mod i digits).symm⟩
    have hget : (leaf a b c d e f g h).get width size digits (places / 2) (digits * q + r) =
        ofEight a b c d e f g h q >>> (width * r) % size := by
      show ofEight a b c d e f g h ((digits * q + r) / digits) >>> (width * ((digits * q + r) % digits)) % size = _
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hin (k : Nat) (hk : k ≤ 7) : decide (digits * k + r < 8 * digits) = true := by
      have : digits * k ≤ digits * 7 := Nat.mul_le_mul_left _ hk
      simp only [decide_eq_true_eq]; omega
    rw [hget, hp, bits_leaf]
    unfold nextDigits
    match q with
    | 0 => simp only [testBit_next_zero _ _ hr, hbit, hin 0 (by omega), hr, decide_true, Bool.true_and]; rfl
    | 1 => simp only [testBit_next_succ (hlow _), testBit_next_zero _ _ hr, hbit, hin 1 (by omega), hr, decide_true,
        Bool.true_and]; rfl
    | 2 => simp only [testBit_next_succ (hlow _), testBit_next_zero _ _ hr, hbit, hin 2 (by omega), hr, decide_true,
        Bool.true_and]; rfl
    | 3 => simp only [testBit_next_succ (hlow _), testBit_next_zero _ _ hr, hbit, hin 3 (by omega), hr, decide_true,
        Bool.true_and]; rfl
    | 4 => simp only [testBit_next_succ (hlow _), testBit_next_zero _ _ hr, hbit, hin 4 (by omega), hr, decide_true,
        Bool.true_and]; rfl
    | 5 => simp only [testBit_next_succ (hlow _), testBit_next_zero _ _ hr, hbit, hin 5 (by omega), hr, decide_true,
        Bool.true_and]; rfl
    | 6 => simp only [testBit_next_succ (hlow _), testBit_next_zero _ _ hr, hbit, hin 6 (by omega), hr, decide_true,
        Bool.true_and]; rfl
    | 7 =>
      simp only [testBit_next_succ (hlow _), hbit, hin 7 (by omega), Nat.mul_zero, Nat.zero_add, hr, decide_true,
        Bool.true_and]
      rfl
    | q + 8 =>
      have hq : digits ≤ digits * (q + 1) + r := by rw [Nat.mul_succ]; omega
      have hout : ¬ digits * (q + 8) + r < 8 * digits := by rw [Nat.mul_add]; omega
      simp only [testBit_next_succ (hlow _), hlow _ _ hq, hout, decide_false, Bool.false_and]
  | node low high ihl ihh =>
    simp only [isShaped, Bool.and_eq_true] at ht
    obtain ⟨⟨hp, hl⟩, hh⟩ := ht
    have hp : places = 2 * (places / 2) := Nat.eq_of_beq_eq_true hp
    have hl := fun i => ihl (places / 2) i hl
    have hh := fun i => ihh (places / 2) i hh
    have hget : (node low high).get width size digits (places / 2) i = if places / 2 ≤ i then
        high.get width size digits (places / 2 / 2) (i - places / 2) else low.get width size digits (places / 2 / 2) i := by
      cases h : Nat.ble (places / 2) i with
      | true =>
        simp only [Nat.le_of_ble_eq_true h, ite_true]
        rw [get_node, h]; rfl
      | false =>
        have hn : ¬ places / 2 ≤ i := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
        simp only [hn, ite_false]
        rw [get_node, h]; rfl
    show (low.bits digits whole of (places / 2) ||| high.bits digits whole of (places / 2) <<< (places / 2)).testBit i = _
    rw [hget, Nat.testBit_or, Nat.testBit_shiftLeft, hl, hh]
    generalize places / 2 = half at hp
    subst hp
    by_cases h : half ≤ i
    · have h1 : ¬ i < half := by omega
      have h2 : decide (i - half < half) = decide (i < 2 * half) := decide_eq_decide.2 (by omega)
      simp [h, h1, h2]
    · have h1 : i < half := by omega
      have h2 : i < 2 * half := by omega
      simp [h, h1, h2]

theorem Table.testBit_of {t : Table} (h : t.isShaped = true) {whole : Nat → Bool} {of : Nat → Nat}
    (hbit : ∀ n j, (of n).testBit j = (decide (j < t.digits) && whole (n >>> (t.width * j) % t.size))) (i : Nat) :
    (t.root.bits t.digits whole of (Nat.mul 2 t.half)).testBit i = (decide (i < 2 * t.half) && whole (t.get i)) := by
  simp only [isShaped, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hd, _⟩, h⟩ := h
  rw [Trie.testBit_bits hd hbit t.root _ i h, show Nat.mul 2 t.half = 2 * t.half from rfl,
    show 2 * t.half / 2 = t.half by omega]
  by_cases hi : i < 2 * t.half
  · have hb : Nat.blt i (Nat.add t.half t.half) = true := Nat.blt_eq.mpr (by show i < t.half + t.half; omega)
    rw [get, hb]
  · simp [hi]

theorem Table.testBit_places {t : Table} (h : t.isShaped = true) {whole : Nat → Bool} {bit : Nat → Nat} (hb : ∀ digit, bit digit = (whole digit).toNat) (i : Nat) :
    (t.places whole bit).testBit i = (decide (i < 2 * t.half) && whole (t.get i)) := by
  rw [places_eq_placesByCases, placesByCases, testBit_of h fun n j => testBit_digitBits _ _ hb ..]

theorem Table.testBit_within {t : Table} (h : t.isShaped = true) (set i : Nat) :
    (t.within set).testBit i = (decide (i < 2 * t.half) && set.testBit (t.get i)) := by
  rw [within, testBit_places h fun digit => by rw [land_one_shiftRight, isIn_eq], isIn_eq]

/-- A table has another number than 0 exactly for what is in its set. -/
theorem Table.testBit_used {t : Table} (h : t.isShaped = true) (i : Nat) : t.used.testBit i = !Nat.beq (t.get i) 0 := by
  rw [used, testBit_places h fun digit => by cases digit with | zero => rfl | succ n => show 1 - (1 - (n + 1)) = 1; omega]
  by_cases hi : i < 2 * t.half
  · simp [hi]
  · have hb : Nat.blt i (Nat.add t.half t.half) = false := by
      rw [Bool.eq_false_iff]; intro hb; have : i < t.half + t.half := Nat.blt_eq.mp hb; omega
    rw [get, hb]; simp [hi]

theorem Table.testBit_filter {t : Table} (h : t.isShaped = true) (p : Nat → Bool) (i : Nat) : (t.filter p).testBit i = (decide (i < 2 * t.half) && p (t.get i)) :=
  testBit_places h (fun _ => rfl) i

theorem Trie.get_lt {width size digits : Nat} (hs : 0 < size) (t : Trie) (places half i : Nat)
    (ht : t.isShaped size digits places = true) : t.get width size digits half i < size := by
  induction t generalizing places half i with
  | all value => exact Nat.blt_eq.mp ht
  | leaf a b c d e f g h => exact Nat.mod_lt _ hs
  | node low high ihl ihh =>
    simp only [isShaped, Bool.and_eq_true] at ht
    rw [get_node]
    split
    · exact ihl _ _ _ ht.1.2
    · exact ihh _ _ _ ht.2

/-- Every number of a table is one that a digit can be. -/
theorem Table.get_lt {t : Table} (h : t.isShaped = true) (i : Nat) : t.get i < t.size := by
  simp only [isShaped, Bool.and_eq_true, Nat.blt_eq] at h
  rw [get]
  split
  · exact Trie.get_lt h.1.2 _ _ _ _ h.2
  · exact h.1.2

/-- What the sets are for: the bit of each number says whether what the table has for it has the property. -/
theorem Table.testBit_bits {t : Table} (h : t.isShaped = true) (p : Nat → Bool) (i : Nat) :
    (t.bits p).testBit i = (decide (i < 2 * t.half) && p (t.get i)) := by
  rw [show t.bits p = t.within (mask p t.size) from rfl, testBit_within h, testBit_mask]
  simp [get_lt h i]

end Unicode
