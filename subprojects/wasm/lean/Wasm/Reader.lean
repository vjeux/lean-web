import Wasm.Base

/-!
# Reading bytes from a place on

A grammar of the binary format says of which bytes a value is the meaning. A reader takes such bytes from an input, from a place on, and
gives the value with the place after them. `Reads` is all that there is to say of one: it gives a value and a place exactly where the
grammar derives the bytes between the two places for that value (spec 016 FR2). So it accepts nothing else and refuses nothing that the
grammar has, and no input can be read in two ways.
-/

namespace Wasm

/-- Why bytes are no module: a constructor for each condition (spec 016 FR12). -/
inductive Malformed where
  | unexpectedEnd
  | sectionEnd
  | magicHeader
  | version
  | integerTooLong
  | integerTooLarge
  | utf8
  | sectionId
  | sectionSize
  | contentAfterLastSection
  | lengthOutOfBounds
  | endExpected
  | illegalOpcode (first : Byte) (number? : Option Nat)
  | functionAndCode
  | dataCountAndData
  | dataCountRequired
  | importKind
  | exportKind
  | limitsFlags
  | memoryFlags
  | mutability
  | numberType
  | storageType
  | referenceType
  | heapType
  | valueType
  | definitionType
  | blockType
  | castFlags
  | catchKind
  | tagAttribute
  | elementKind
  | elementFlags
  | dataFlags
  | tableInitializer
  | fenceByte
  | tooManyLocals
  /-- In a name section: a subsection that is none, or stands out of its order. -/
  | nameSubsection
  /-- In a name section: an index that is smaller than one before it. -/
  | nameOrder
  /-- In a name section: an index that has a name already. -/
  | nameTwice
  /-- In a name section, where names are grouped: a group whose index is smaller than that of one before it. -/
  | nameMapOrder
  /-- In a name section, where names are grouped: a second group for an index. -/
  | nameMapTwice
  /-- In a section of branch hints: its name is another one. -/
  | hintSection
  /-- In a section of branch hints: a byte that is no hint. -/
  | hintPayload
  /-- In a section of branch hints: functions or offsets that do not increase. -/
  | hintOrder
  deriving Repr, DecidableEq

/-- Two hexadecimal digits or more. -/
def hexadecimal (n : Nat) : String :=
  let digits := String.ofList (Nat.toDigits 16 n)
  if n < 16 then "0" ++ digits else digits

/-- spec 016 FR12: what is wrong, in words. What a suite calls it is for its runner to say. -/
def Malformed.text : Malformed → String
  | unexpectedEnd => "the bytes end before the module does"
  | sectionEnd => "a section or a function ends before its contents do"
  | magicHeader => "the first four bytes are not those of a module"
  | version => "the version is not 1"
  | integerTooLong => "an integer takes more bytes than its type allows"
  | integerTooLarge => "an integer does not fit its type"
  | utf8 => "a name is not in UTF-8"
  | sectionId => "no section has this number"
  | sectionSize => "a section has another size than it says"
  | contentAfterLastSection => "a section stands out of its order, or is there twice"
  | lengthOutOfBounds => "a length reaches beyond the end"
  | endExpected => "there is an else that no if has"
  | illegalOpcode first none => s!"no instruction has the opcode {hexadecimal first.toNat}"
  | illegalOpcode first (some number) => s!"no instruction has the opcode {hexadecimal first.toNat} {hexadecimal number}"
  | functionAndCode => "there are not as many functions as there is code for"
  | dataCountAndData => "there are not as many data segments as the data count section says"
  | dataCountRequired => "an instruction names a data segment, and there is no data count section"
  | importKind => "a byte that is no kind of import"
  | exportKind => "a byte that is no kind of export"
  | limitsFlags => "a byte that begins no limits"
  | memoryFlags => "a number that begins no memory argument"
  | mutability => "a byte that is no mutability"
  | numberType => "a byte that is no number type"
  | storageType => "a byte that is no storage type"
  | referenceType => "a byte that is no reference type"
  | heapType => "a byte that is no heap type"
  | valueType => "a byte that is no value type"
  | definitionType => "a byte that begins no definition of a type"
  | blockType => "a byte that is no block type"
  | castFlags => "a byte that says nothing of null in a cast"
  | catchKind => "a byte that is no kind of catch clause"
  | tagAttribute => "a byte that is no attribute of a tag"
  | elementKind => "a byte that is no kind of element"
  | elementFlags => "a number that is no kind of element segment"
  | dataFlags => "a number that is no kind of data segment"
  | tableInitializer => "the second byte of a table with an expression is not 0"
  | fenceByte => "the byte behind atomic.fence is not 0"
  | tooManyLocals => "a function has 2^32 locals or more"
  | nameSubsection => "a subsection of names has a number that is none, or stands out of its order"
  | nameOrder => "names are not in the order of their indices"
  | nameTwice => "an index has two names"
  | nameMapOrder => "groups of names are not in the order of their indices"
  | nameMapTwice => "an index has two groups of names"
  | hintSection => "the section has no branch hints"
  | hintPayload => "a byte that is no branch hint"
  | hintOrder => "branch hints are not in the order of their functions and offsets"

instance : ToString Malformed := ⟨Malformed.text⟩

/-- What a reader gives: a value and the place after it, or why there is none and where that is. -/
inductive Read (α : Type) where
  | ok (value : α) (next : Nat)
  | fail (why : Malformed) (place : Nat)
  deriving Repr, DecidableEq

abbrev Reader (α : Type) := ByteArray → Nat → Read α

/-- The bytes from one place to another. -/
def Span (a : ByteArray) (i : Nat) (bs : List Byte) (j : Nat) : Prop :=
  a.data.toList.drop i = bs ++ a.data.toList.drop j ∧ j = i + bs.length

/-- Where at most `n` bytes are left, the reader accepts exactly what the grammar derives, with its value. Most readers do for every `n`;
those that call themselves need to know it. -/
def Reads {α : Type} (n : Nat) (r : Reader α) (G : List Byte → α → Prop) : Prop :=
  ∀ a i, i ≤ a.size → a.size ≤ i + n → ∀ v j, r a i = .ok v j ↔ ∃ bs, Span a i bs j ∧ G bs v

namespace Reader

variable {α β γ δ ε : Type}

/-- One after the other. -/
@[inline] def bind (r : Reader α) (f : α → Reader β) : Reader β := fun a i =>
  match r a i with
  | .ok v j => f v a j
  | .fail why place => .fail why place

@[inline] def pure (v : α) : Reader α := fun _ i => .ok v i

instance : Monad Reader where
  pure := pure
  bind := bind

@[inline] def map (f : α → β) (r : Reader α) : Reader β := fun a i =>
  match r a i with
  | .ok v j => .ok (f v) j
  | .fail why place => .fail why place

/-- Several, one after the other. -/
@[inline] def map2 (f : α → β → γ) (r_1 : Reader α) (r_2 : Reader β) : Reader γ := bind r_1 fun x => map (f x) r_2
@[inline] def map3 (f : α → β → γ → δ) (r_1 : Reader α) (r_2 : Reader β) (r_3 : Reader γ) : Reader δ := bind r_1 fun x => map2 (f x) r_2 r_3
@[inline] def map4 (f : α → β → γ → δ → ε) (r_1 : Reader α) (r_2 : Reader β) (r_3 : Reader γ) (r_4 : Reader δ) : Reader ε :=
  bind r_1 fun x => map3 (f x) r_2 r_3 r_4

/-- Refuse, at this place. -/
@[inline] def refuse (why : Malformed) : Reader α := fun _ i => .fail why i

/-- What the value stands for, if it is something; if not, the place is where it begins. -/
@[inline] def check (r : Reader α) (f : α → Option β) (why : Malformed) : Reader β := fun a i =>
  match r a i with
  | .ok v j => match f v with
    | some w => .ok w j
    | none => .fail why i
  | .fail why place => .fail why place

/-- The next byte. -/
@[inline] def byte : Reader Byte := fun a i => if h : i < a.size then .ok a[i] (i + 1) else .fail .unexpectedEnd i

/-- Go by the next byte: the reader for it starts after it. -/
@[inline] def first (f : Byte → Reader α) : Reader α := fun a i =>
  if h : i < a.size then f a[i] a (i + 1) else .fail .unexpectedEnd i

/-- `n` values. -/
def times (r : Reader α) : (n : Nat) → (before : List α) → Reader (List α)
  | 0, before, _, i => .ok before.reverse i
  | n + 1, before, a, i => match r a i with
    | .ok v j => times r n (v :: before) a j
    | .fail why place => .fail why place

/-- What is as long as was said before it: a section, or a function. If the bytes end in it, that is what is wrong. -/
@[inline] def sized (n : Nat) (r : Reader α) : Reader α := fun a i =>
  if a.size < i + n then .fail .lengthOutOfBounds i
  else match r a i with
    | .ok v j => if j = i + n then .ok v j else .fail .sectionSize i
    | .fail why place => .fail (if why = .unexpectedEnd then .sectionEnd else why) place

/-- `n` bytes, as they are. -/
@[inline] def bytes (n : Nat) (why : Malformed) : Reader ByteArray := fun a i =>
  if i + n ≤ a.size then .ok (a.extract i (i + n)) (i + n) else .fail why i

end Reader

/-! ## Bytes between two places -/

theorem Span.nil {a : ByteArray} {i j : Nat} : Span a i [] j ↔ j = i := by
  unfold Span
  constructor
  · rintro ⟨_, h⟩; simpa using h
  · rintro rfl; simp

theorem Span.append {a : ByteArray} {i j : Nat} {bs bs' : List Byte} :
    Span a i (bs ++ bs') j ↔ ∃ m, Span a i bs m ∧ Span a m bs' j := by
  unfold Span
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨i + bs.length, ⟨?_, rfl⟩, ?_, by simp; omega⟩
    · rw [← List.drop_drop, h, List.append_assoc, List.drop_left]
    · rw [← List.drop_drop, h, List.append_assoc, List.drop_left]
  · rintro ⟨m, ⟨h, rfl⟩, h', rfl⟩
    exact ⟨by rw [h, h', List.append_assoc], by simp; omega⟩

theorem Span.le {a : ByteArray} {i j : Nat} {bs : List Byte} (h : Span a i bs j) : i ≤ j := by have := h.2; omega

theorem Span.cons {a : ByteArray} {i j : Nat} {b : Byte} {bs : List Byte} :
    Span a i (b :: bs) j ↔ ∃ h : i < a.size, a[i] = b ∧ Span a (i + 1) bs j := by
  unfold Span
  have size : a.data.toList.length = a.size := rfl
  constructor
  · rintro ⟨h, rfl⟩
    have small : i < a.size := by
      rw [← size]
      apply Nat.lt_of_not_le
      intro big
      rw [List.drop_eq_nil_of_le big] at h
      cases h
    rw [List.drop_eq_getElem_cons (by rw [size]; exact small)] at h
    obtain ⟨e, h⟩ := List.cons.inj h
    exact ⟨small, e, h, by simp; omega⟩
  · rintro ⟨small, e, h, rfl⟩
    refine ⟨?_, by simp; omega⟩
    rw [List.drop_eq_getElem_cons (by rw [size]; exact small), h]
    exact congrArg (· :: _) e

/-- There are no more bytes than there are. -/
theorem Span.le_size {a : ByteArray} {i j : Nat} {bs : List Byte} (h : Span a i bs j) (hi : i ≤ a.size) : j ≤ a.size := by
  have := congrArg List.length h.1
  have size : a.data.toList.length = a.size := rfl
  rw [List.length_append, List.length_drop, List.length_drop, size] at this
  have := h.2
  omega

theorem Span.unique {a : ByteArray} {i j : Nat} {bs bs' : List Byte} (h : Span a i bs j) (h' : Span a i bs' j) : bs = bs' :=
  List.append_cancel_right (h.1.symm.trans h'.1)

/-- The bytes between two places that are there. -/
theorem Span.extract {a : ByteArray} {i n : Nat} (h : i + n ≤ a.size) : Span a i (a.extract i (i + n)).data.toList (i + n) := by
  have size : a.data.toList.length = a.size := rfl
  have e : (a.extract i (i + n)).data.toList = (a.data.toList.drop i).take n := by
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
    congr 1
    omega
  rw [e]
  refine ⟨?_, by rw [List.length_take, List.length_drop, size]; omega⟩
  rw [← List.drop_drop, List.take_append_drop]

/-! ## What each way to put readers together accepts -/

section
variable {α β γ δ ε : Type} {n : Nat}

/-- The same grammar in other words. -/
theorem Reads.congr {r : Reader α} {G H : List Byte → α → Prop} (hr : Reads n r G) (same : ∀ bs v, G bs v ↔ H bs v) :
    Reads n r H :=
  fun a i hi low v j => (hr a i hi low v j).trans (exists_congr fun bs => and_congr_right fun _ => same bs v)

/-- Two grammars, the second of which can depend on the value of the first. -/
theorem Reads.bind {r : Reader α} {G : List Byte → α → Prop} {f : α → Reader β} {H : α → List Byte → β → Prop}
    (hr : Reads n r G) (hf : ∀ v, Reads n (f v) (H v)) :
    Reads n (Reader.bind r f) fun bs w => ∃ v bs_1 bs_2, bs = bs_1 ++ bs_2 ∧ G bs_1 v ∧ H v bs_2 w := by
  intro a i hi low w j
  unfold Reader.bind
  constructor
  · intro h
    split at h
    · next v m e =>
      obtain ⟨bs_1, s_1, g⟩ := (hr a i hi low _ _).mp e
      obtain ⟨bs_2, s_2, g'⟩ := (hf v a m (s_1.le_size hi) (by have := s_1.le; omega) _ _).mp h
      exact ⟨_, Span.append.mpr ⟨m, s_1, s_2⟩, v, bs_1, bs_2, rfl, g, g'⟩
    · cases h
  · rintro ⟨_, s, v, bs_1, bs_2, rfl, g, g'⟩
    obtain ⟨m, s_1, s_2⟩ := Span.append.mp s
    rw [(hr a i hi low v m).mpr ⟨bs_1, s_1, g⟩]
    exact (hf v a m (s_1.le_size hi) (by have := s_1.le; omega) w j).mpr ⟨bs_2, s_2, g'⟩

theorem Reads.pure (v : α) : Reads n (Reader.pure v) fun bs w => bs = [] ∧ w = v := by
  intro a i _ _ w j
  simp only [Reader.pure, Read.ok.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨[], Span.nil.mpr rfl, rfl, rfl⟩
  · rintro ⟨_, s, rfl, rfl⟩; exact ⟨rfl, (Span.nil.mp s).symm⟩

theorem Reads.map {r : Reader α} {G : List Byte → α → Prop} (hr : Reads n r G) (f : α → β) :
    Reads n (Reader.map f r) fun bs w => ∃ v, G bs v ∧ w = f v := by
  intro a i hi low w j
  unfold Reader.map
  constructor
  · intro h
    split at h
    · next v m e =>
      obtain ⟨rfl, rfl⟩ := Read.ok.inj h
      obtain ⟨bs, s, g⟩ := (hr a i hi low _ _).mp e
      exact ⟨bs, s, v, g, rfl⟩
    · cases h
  · rintro ⟨bs, s, v, g, rfl⟩
    rw [(hr a i hi low v j).mpr ⟨bs, s, g⟩]

/-! The bytes stand as the generated grammars have them, `bs_1 ++ bs_2 ++ bs_3`. -/

theorem Reads.map2 {r_1 : Reader α} {r_2 : Reader β} {G_1 : List Byte → α → Prop} {G_2 : List Byte → β → Prop} (h_1 : Reads n r_1 G_1)
    (h_2 : Reads n r_2 G_2) (f : α → β → γ) :
    Reads n (Reader.map2 f r_1 r_2) fun bs w => ∃ x y bs_1 bs_2, bs = bs_1 ++ bs_2 ∧ G_1 bs_1 x ∧ G_2 bs_2 y ∧ w = f x y :=
  (h_1.bind fun x => h_2.map (f x)).congr fun _ _ =>
    ⟨fun ⟨x, _, _, e, g_1, y, g_2, e'⟩ => ⟨x, y, _, _, e, g_1, g_2, e'⟩, fun ⟨x, y, _, _, e, g_1, g_2, e'⟩ => ⟨x, _, _, e, g_1, y, g_2, e'⟩⟩

theorem Reads.map3 {r_1 : Reader α} {r_2 : Reader β} {r_3 : Reader γ} {G_1 : List Byte → α → Prop} {G_2 : List Byte → β → Prop}
    {G_3 : List Byte → γ → Prop} (h_1 : Reads n r_1 G_1) (h_2 : Reads n r_2 G_2) (h_3 : Reads n r_3 G_3) (f : α → β → γ → δ) :
    Reads n (Reader.map3 f r_1 r_2 r_3) fun bs w => ∃ x y z bs_1 bs_2 bs_3, bs = bs_1 ++ bs_2 ++ bs_3 ∧ G_1 bs_1 x ∧ G_2 bs_2 y ∧ G_3 bs_3 z ∧ w = f x y z :=
  (h_1.bind fun x => h_2.map2 h_3 (f x)).congr fun _ _ =>
    ⟨fun ⟨x, _, _, e, g_1, y, z, _, _, e', g⟩ => ⟨x, y, z, _, _, _, by rw [e, e', List.append_assoc], g_1, g⟩,
      fun ⟨x, y, z, _, _, _, e, g_1, g⟩ => ⟨x, _, _, by rw [e, List.append_assoc], g_1, y, z, _, _, rfl, g⟩⟩

theorem Reads.map4 {r_1 : Reader α} {r_2 : Reader β} {r_3 : Reader γ} {r_4 : Reader δ} {G_1 : List Byte → α → Prop} {G_2 : List Byte → β → Prop}
    {G_3 : List Byte → γ → Prop} {G_4 : List Byte → δ → Prop} (h_1 : Reads n r_1 G_1) (h_2 : Reads n r_2 G_2) (h_3 : Reads n r_3 G_3)
    (h_4 : Reads n r_4 G_4) (f : α → β → γ → δ → ε) :
    Reads n (Reader.map4 f r_1 r_2 r_3 r_4) fun bs w =>
      ∃ x y z u bs_1 bs_2 bs_3 bs_4, bs = bs_1 ++ bs_2 ++ bs_3 ++ bs_4 ∧ G_1 bs_1 x ∧ G_2 bs_2 y ∧ G_3 bs_3 z ∧ G_4 bs_4 u ∧ w = f x y z u :=
  (h_1.bind fun x => h_2.map3 h_3 h_4 (f x)).congr fun _ _ =>
    ⟨fun ⟨x, _, _, e, g_1, y, z, u, _, _, _, e', g⟩ => ⟨x, y, z, u, _, _, _, _, by rw [e, e']; simp only [List.append_assoc], g_1, g⟩,
      fun ⟨x, y, z, u, _, _, _, _, e, g_1, g⟩ => ⟨x, _, _, by rw [e]; simp only [List.append_assoc], g_1, y, z, u, _, _, _, rfl, g⟩⟩

theorem Reads.refuse (why : Malformed) : Reads n (Reader.refuse why : Reader α) fun _ _ => False := by
  intro a i _ _ w j
  simp [Reader.refuse]

theorem Reads.check {r : Reader α} {G : List Byte → α → Prop} (hr : Reads n r G) (f : α → Option β) (why : Malformed) :
    Reads n (Reader.check r f why) fun bs w => ∃ v, G bs v ∧ f v = some w := by
  intro a i hi low w j
  unfold Reader.check
  constructor
  · intro h
    split at h
    · next v m e =>
      split at h
      · next w' e' =>
        obtain ⟨rfl, rfl⟩ := Read.ok.inj h
        obtain ⟨bs, s, g⟩ := (hr a i hi low _ _).mp e
        exact ⟨bs, s, v, g, e'⟩
      · cases h
    · cases h
  · rintro ⟨bs, s, v, g, e⟩
    simp only [(hr a i hi low v j).mpr ⟨bs, s, g⟩, e]

/-- Nothing but the number of bytes that are left. -/
theorem Reads.mono {r : Reader α} {G : List Byte → α → Prop} {m : Nat} (hr : Reads n r G) (h : m ≤ n) : Reads m r G :=
  fun a i hi low => hr a i hi (by omega)

theorem Reads.byte : Reads n Reader.byte fun bs b => bs = [b] := by
  intro a i _ _ v j
  unfold Reader.byte
  constructor
  · intro h
    split at h
    · next small =>
      obtain ⟨rfl, rfl⟩ := Read.ok.inj h
      exact ⟨_, Span.cons.mpr ⟨small, rfl, Span.nil.mpr rfl⟩, rfl⟩
    · cases h
  · rintro ⟨_, s, rfl⟩
    obtain ⟨small, rfl, s'⟩ := Span.cons.mp s
    rw [dite_eq_left small, Span.nil.mp s']

/-- After a byte there are fewer of them, so less has to be known of what reads the others. -/
theorem Reads.first {f : Byte → Reader α} {G : Byte → List Byte → α → Prop} (hf : ∀ b, Reads n (f b) (G b)) :
    Reads (n + 1) (Reader.first f) fun bs v => ∃ b rest, bs = b :: rest ∧ G b rest v := by
  intro a i hi low v j
  unfold Reader.first
  constructor
  · intro h
    split at h
    · next small =>
      obtain ⟨bs, s, g⟩ := (hf _ a (i + 1) (by omega) (by omega) _ _).mp h
      exact ⟨_, Span.cons.mpr ⟨small, rfl, s⟩, _, bs, rfl, g⟩
    · cases h
  · rintro ⟨_, s, b, bs, rfl, g⟩
    obtain ⟨small, rfl, s'⟩ := Span.cons.mp s
    rw [dite_eq_left small]
    exact (hf _ a (i + 1) (by omega) (by omega) _ _).mpr ⟨bs, s', g⟩

/-- A grammar for each value of a sequence, with the bytes of each. This is how the generated grammars say it. -/
def Each (G : List Byte → α → Prop) (bss : List (List Byte)) (vs : List α) : Prop :=
  vs.length = bss.length ∧ ∀ v bs, (v, bs) ∈ List.zip vs bss → G bs v

theorem Each.nil {G : List Byte → α → Prop} {bss : List (List Byte)} : Each G bss [] ↔ bss = [] := by
  unfold Each
  cases bss <;> simp

theorem Each.cons {G : List Byte → α → Prop} {bss : List (List Byte)} {v : α} {vs : List α} :
    Each G bss (v :: vs) ↔ ∃ bs rest, bss = bs :: rest ∧ G bs v ∧ Each G rest vs := by
  unfold Each
  cases bss with
  | nil => simp
  | cons bs rest =>
    simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, List.cons.injEq]
    constructor
    · rintro ⟨same, all⟩
      exact ⟨bs, rest, ⟨rfl, rfl⟩, all v bs (.inl ⟨rfl, rfl⟩), same, fun w b h => all w b (.inr h)⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, g, same, all⟩
      exact ⟨same, fun w b h => h.elim (fun ⟨x, y⟩ => x ▸ y ▸ g) (all w b)⟩

theorem Reader.times_ok {r : Reader α} {G : List Byte → α → Prop} (hr : Reads n r G) :
    ∀ (k : Nat) (before : List α) (a : ByteArray) (i j : Nat) (_ : i ≤ a.size) (_ : a.size ≤ i + n) (ws : List α),
      Reader.times r k before a i = .ok ws j ↔ ∃ vs bss, ws = before.reverse ++ vs ∧ vs.length = k ∧ Span a i bss.flatten j ∧ Each G bss vs
  | 0, before, a, i, j, hi, low, ws => by
    simp only [Reader.times, Read.ok.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨[], [], by simp, rfl, Span.nil.mpr rfl, Each.nil.mpr rfl⟩
    · rintro ⟨vs, bss, rfl, none, s, each⟩
      obtain rfl := List.length_eq_zero_iff.mp none
      obtain rfl := Each.nil.mp each
      exact ⟨by simp, (Span.nil.mp s).symm⟩
  | k + 1, before, a, i, j, hi, low, ws => by
    unfold Reader.times
    constructor
    · intro h
      split at h
      · next v m e =>
        obtain ⟨bs, s, g⟩ := (hr a i hi low _ _).mp e
        obtain ⟨vs, bss, rfl, rfl, s', each⟩ := (times_ok hr k _ _ _ _ (s.le_size hi) (by have := s.le; omega) _).mp h
        exact ⟨v :: vs, bs :: bss, by simp, rfl, Span.append.mpr ⟨m, s, s'⟩, Each.cons.mpr ⟨bs, bss, rfl, g, each⟩⟩
      · cases h
    · rintro ⟨vs, bss, rfl, many, s, each⟩
      cases vs with
      | nil => cases many
      | cons v vs =>
        obtain ⟨bs, bss, rfl, g, each⟩ := Each.cons.mp each
        obtain ⟨m, s, s'⟩ := Span.append.mp (show Span a i (bs ++ bss.flatten) j from s)
        simp only [(hr a i hi low v m).mpr ⟨bs, s, g⟩]
        exact (times_ok hr k _ _ _ _ (s.le_size hi) (by have := s.le; omega) _).mpr ⟨vs, bss, by simp, by simpa using many, s', each⟩

theorem Reads.times {r : Reader α} {G : List Byte → α → Prop} (hr : Reads n r G) (k : Nat) :
    Reads n (Reader.times r k []) fun bs vs => ∃ bss, vs.length = k ∧ bs = bss.flatten ∧ Each G bss vs := by
  intro a i hi low vs j
  rw [Reader.times_ok hr k [] a i j hi low]
  constructor
  · rintro ⟨vs, bss, rfl, h, s, each⟩; exact ⟨_, s, bss, by simpa using h, rfl, by simpa using each⟩
  · rintro ⟨_, s, bss, h, rfl, each⟩; exact ⟨vs, bss, by simp, h, s, each⟩

/-- Only the length is a condition: with that many bytes the input is long enough. -/
theorem Reads.sized {r : Reader α} {G : List Byte → α → Prop} (hr : Reads n r G) (k : Nat) :
    Reads n (Reader.sized k r) fun bs v => G bs v ∧ bs.length = k := by
  intro a i hi low v j
  unfold Reader.sized
  constructor
  · intro h
    split at h
    · cases h
    split at h
    · next v m e =>
      split at h
      · next size =>
        obtain ⟨rfl, rfl⟩ := Read.ok.inj h
        obtain ⟨bs, s, g⟩ := (hr a i hi low _ _).mp e
        exact ⟨bs, s, g, by have := s.2; omega⟩
      · cases h
    · cases h
  · rintro ⟨bs, s, g, rfl⟩
    have small := s.le_size hi
    rw [s.2] at small
    rw [ite_eq_right (by omega), (hr a i hi low v j).mpr ⟨bs, s, g⟩]
    simp only [s.2, ite_true]

theorem Reads.bytes (k : Nat) (why : Malformed) :
    Reads n (Reader.bytes k why) fun bs v => v.data.toList = bs ∧ bs.length = k := by
  intro a i hi low v j
  unfold Reader.bytes
  constructor
  · intro h
    split at h
    · next small =>
      obtain ⟨rfl, rfl⟩ := Read.ok.inj h
      have s := Span.extract small
      exact ⟨_, s, rfl, by have := s.2; omega⟩
    · cases h
  · rintro ⟨_, s, rfl, rfl⟩
    have small := s.le_size hi
    have place := s.2
    rw [place] at small s
    have same : a.extract i (i + v.data.toList.length) = v :=
      ByteArray.ext (Array.toList_inj.mp ((Span.extract small).unique s))
    rw [ite_eq_left small, same, place]

/-- What a reader accepts ends by itself: of two strings of its grammar none begins with the other one, and a string has one value. -/
theorem reads_unique {r : Reader α} {G : List Byte → α → Prop} (hr : ∀ n, Reads n r G) {bs bs' more more' : List Byte} {v v' : α} (g : G bs v) (g' : G bs' v')
    (e : bs ++ more = bs' ++ more') : bs = bs' ∧ v = v' := by
  have at_start : ∀ {bs more : List Byte}, Span ⟨(bs ++ more).toArray⟩ 0 bs bs.length := fun {bs more} => ⟨by simp, by omega⟩
  have read := (hr _ ⟨(bs ++ more).toArray⟩ 0 (Nat.zero_le _) (Nat.le_add_left ..) v bs.length).mpr ⟨bs, at_start, g⟩
  have read' := (hr _ ⟨(bs' ++ more').toArray⟩ 0 (Nat.zero_le _) (Nat.le_add_left ..) v' bs'.length).mpr ⟨bs', at_start, g'⟩
  rw [← e] at read'
  obtain ⟨rfl, same⟩ := Read.ok.inj (read.symm.trans read')
  exact ⟨(List.append_inj e same).1, rfl⟩

/-- All of the input is what the grammar derives. -/
theorem Reads.whole {r : Reader α} {G : List Byte → α → Prop} {a : ByteArray} (hr : Reads a.size r G) {v : α} :
    r a 0 = .ok v a.size ↔ G a.data.toList v := by
  rw [hr a 0 (Nat.zero_le _) (by omega)]
  have all : Span a 0 a.data.toList a.size := by
    have size : a.data.toList.length = a.size := rfl
    refine ⟨?_, by rw [size]; omega⟩
    rw [← size, List.drop_length, List.append_nil, List.drop_zero]
  constructor
  · rintro ⟨bs, s, g⟩; exact s.unique all ▸ g
  · exact fun g => ⟨_, all, g⟩

end

end Wasm
