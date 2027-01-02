import Net.Wire.Codec

/-!
# Bytes that come in pieces

A stream of QUIC is cut into frames, and these come in any order and more than once (RFC 9000, 2.2). `Pieces` has what has come and
what was read, for the streams of an application and for those of the handshake. `Pieces.run_eq` says what whoever reads can rely on: it
gets the bytes that were sent, in their order and each once, whatever comes when.
-/

namespace Net.Quic

/-- Bytes that came, each piece with the place of its first byte. [RFC 9000: 21.7/8] -/
structure Pieces where
  /-- How many bytes were read, which is the place of the next one. -/
  start : Nat := 0
  /-- What nobody has read yet, in the order of the places. No byte is there twice, and none that was read. -/
  waiting : List (Nat × Bytes) := []
deriving DecidableEq, Repr

namespace Pieces

/-- Put a piece among others. Of bytes that are there already nothing is taken: "An endpoint could receive data for a stream at the same
stream offset multiple times. Data that has already been received can be discarded" (RFC 9000, 2.2). -/
def insert : List (Nat × Bytes) → (place : Nat) → (bytes : Bytes) → List (Nat × Bytes)
  | [], place, bytes => if bytes.size = 0 then [] else [(place, bytes)]
  | (first, own) :: rest, place, bytes =>
    let before := bytes.extract 0 (first - place)
    let behind := bytes.extract (first + own.size - place) bytes.size
    let rest := (first, own) :: if behind.size = 0 then rest else insert rest (max place (first + own.size)) behind
    if before.size = 0 then rest else (place, before) :: rest

/-- A piece has come: "An endpoint uses the Stream ID and Offset fields in STREAM frames to place data in order" (RFC 9000, 2.2). What of it
was read already counts for nothing. -/
def add (own : Pieces) (place : Nat) (bytes : Bytes) : Pieces :=
  { own with waiting := insert own.waiting (max place own.start) (bytes.extract (own.start - place) bytes.size) }

/-- The bytes that follow each other without a gap from a place on, at most this many, the place behind them, and the pieces from there. -/
def follow : List (Nat × Bytes) → (start most : Nat) → (out : Bytes) → Bytes × Nat × List (Nat × Bytes)
  | [], start, _, out => (out, start, [])
  | (first, own) :: rest, start, most, out =>
    if first = start then
      if own.size ≤ most then follow rest (start + own.size) (most - own.size) (out ++ own)
      else (out ++ own.extract 0 most, start + most, (start + most, own.extract most own.size) :: rest)
    else (out, start, (first, own) :: rest)

/-- Read what can be read, in its order, and at most this much: "Endpoints MUST be able to deliver stream data to an application as an
ordered byte stream" (RFC 9000, 2.2). -/
def read (own : Pieces) (most : Nat) : Bytes × Pieces :=
  let (bytes, start, waiting) := follow own.waiting own.start most .empty
  (bytes, { start, waiting })

/-- Up to which place the pieces follow each other without a gap. -/
def reach : List (Nat × Bytes) → (start : Nat) → Nat
  | [], start => start
  | (first, own) :: rest, start => if first = start then reach rest (start + own.size) else start

/-- How many bytes could be read. -/
def ready (own : Pieces) : Nat :=
  reach own.waiting own.start - own.start

/-- How many bytes wait, and so how much room they take: "Delivering an ordered byte stream requires that an endpoint buffer any data that is
received out of order, up to the advertised flow control limit" (RFC 9000, 2.2). -/
def size (own : Pieces) : Nat :=
  (own.waiting.map (·.2.size)).sum

/-- What has come, each piece with its place, also behind a gap: "implementations MAY choose to offer the ability to deliver data out of
order to a receiving application" (RFC 9000, 2.2). Who looks at it has not read it. -/
def outOfOrder (own : Pieces) : List (Nat × Bytes) :=
  own.waiting

/-- Whether a piece has other bytes than those that came before at the same places and that nobody has read yet: "The data at a given offset
MUST NOT change if it is sent multiple times; an endpoint MAY treat receipt of different data at the same offset within a stream as a
connection error of type PROTOCOL_VIOLATION" (RFC 9000, 2.2). -/
def differs (own : Pieces) (place : Nat) (bytes : Bytes) : Bool :=
  own.waiting.any fun (first, other) =>
    let (start, stop) := (max place first, min (place + bytes.size) (first + other.size))
    start < stop && bytes.extract (start - place) (stop - place) != other.extract (start - first) (stop - first)

/-! ## What is read is what was sent -/

/-- The pieces are in order from a place on, and none is empty. -/
def InOrder : Nat → List (Nat × Bytes) → Prop
  | _, [] => True
  | start, (first, own) :: rest => start ≤ first ∧ 0 < own.size ∧ InOrder (first + own.size) rest

/-- A piece of some bytes is what they have at its place. -/
def Of (data : Bytes) (piece : Nat × Bytes) : Prop :=
  piece.1 + piece.2.size ≤ data.size ∧ piece.2 = data.extract piece.1 (piece.1 + piece.2.size)

/-- Whether a byte is in one of the pieces. -/
def Has (pieces : List (Nat × Bytes)) (i : Nat) : Prop :=
  ∃ piece ∈ pieces, piece.1 ≤ i ∧ i < piece.1 + piece.2.size

/-- A part of some bytes ends with them. -/
theorem extract_end {data : Bytes} {i j k : Nat} (h : min j data.size = min k data.size) : data.extract i j = data.extract i k := by
  have cut (j : Nat) : data.extract i j = data.extract i (min j data.size) := by
    have := @ByteArray.extract_extract data 0 data.size i j
    rwa [ByteArray.extract_zero_size, Nat.zero_add, Nat.zero_add] at this
  rw [cut j, cut k, h]

/-- Nothing is there of bytes that are none. -/
theorem insert_empty (pieces : List (Nat × Bytes)) (place : Nat) : insert pieces place .empty = pieces := by
  cases pieces <;> simp [insert]



/-- A part of a piece is a piece. -/
theorem Of.extract {data : Bytes} {place : Nat} {bytes : Bytes} (h : Of data (place, bytes)) (i j : Nat) (le : i ≤ j)
    (size : j ≤ bytes.size) : Of data (place + i, bytes.extract i j) := by
  obtain ⟨room, same⟩ := h
  simp only at room same
  have count : (bytes.extract i j).size = j - i := by rw [ByteArray.size_extract]; omega
  refine ⟨by simp only [count]; omega, ?_⟩
  simp only [count]
  conv => lhs; rw [same]
  rw [ByteArray.extract_extract]
  congr 1 <;> omega

theorem insert_inOrder {start place : Nat} {bytes : Bytes} {pieces : List (Nat × Bytes)} (h : InOrder start pieces)
    (le : start ≤ place) : InOrder start (insert pieces place bytes) := by
  induction pieces generalizing start place bytes with
  | nil =>
    unfold insert
    split
    · trivial
    · exact ⟨le, by omega, trivial⟩
  | cons piece rest ih =>
    obtain ⟨first, own⟩ := piece
    obtain ⟨before, some, ordered⟩ := h
    have tail : InOrder (first + own.size)
        (if (bytes.extract (first + own.size - place) bytes.size).size = 0 then rest
          else insert rest (max place (first + own.size)) (bytes.extract (first + own.size - place) bytes.size)) := by
      split
      · exact ordered
      · exact ih ordered (Nat.le_max_right _ _)
    simp only [insert]
    split
    · exact ⟨before, some, tail⟩
    · rename_i full
      refine ⟨le, by omega, ?_, some, tail⟩
      rw [ByteArray.size_extract] at full ⊢
      omega

theorem insert_of {data : Bytes} {place : Nat} {bytes : Bytes} {pieces : List (Nat × Bytes)}
    (h : ∀ piece ∈ pieces, Of data piece) (own : Of data (place, bytes)) : ∀ piece ∈ insert pieces place bytes, Of data piece := by
  induction pieces generalizing place bytes with
  | nil =>
    unfold insert
    split
    · intro _ mem; cases mem
    · intro piece mem; rw [List.mem_singleton] at mem; exact mem ▸ own
  | cons piece rest ih =>
    obtain ⟨first, other⟩ := piece
    have tail : ∀ piece ∈ (if (bytes.extract (first + other.size - place) bytes.size).size = 0 then rest
        else insert rest (max place (first + other.size)) (bytes.extract (first + other.size - place) bytes.size)),
        Of data piece := by
      split
      · exact fun piece mem => h piece (List.mem_cons_of_mem _ mem)
      · rename_i full
        refine ih (fun piece mem => h piece (List.mem_cons_of_mem _ mem)) ?_
        rw [ByteArray.size_extract] at full
        have := own.extract (first + other.size - place) bytes.size (by omega) (Nat.le_refl _)
        rwa [show place + (first + other.size - place) = max place (first + other.size) by omega] at this
    have rest' : ∀ piece ∈ (first, other) :: (if (bytes.extract (first + other.size - place) bytes.size).size = 0 then rest
        else insert rest (max place (first + other.size)) (bytes.extract (first + other.size - place) bytes.size)),
        Of data piece := by
      intro piece mem
      rcases List.mem_cons.mp mem with same | mem
      · exact same ▸ h _ List.mem_cons_self
      · exact tail piece mem
    simp only [insert]
    split
    · exact rest'
    · intro piece mem
      rcases List.mem_cons.mp mem with same | mem
      · have part := own.extract 0 (min (first - place) bytes.size) (Nat.zero_le _) (Nat.min_le_right _ _)
        have same' : bytes.extract 0 (first - place) = bytes.extract 0 (min (first - place) bytes.size) :=
          extract_end (by omega)
        rw [Nat.add_zero, ← same'] at part
        exact same ▸ part
      · exact rest' piece mem

/-- What is in the pieces behind another one is what was in them before, and what is in that one. -/
theorem has_insert {place : Nat} {bytes : Bytes} {pieces : List (Nat × Bytes)} (i : Nat) :
    Has (insert pieces place bytes) i ↔ Has pieces i ∨ place ≤ i ∧ i < place + bytes.size := by
  induction pieces generalizing place bytes with
  | nil =>
    unfold insert
    split
    · constructor
      · rintro ⟨_, mem, _⟩; cases mem
      · rintro (⟨_, mem, _⟩ | inside)
        · cases mem
        · omega
    · simp [Has]
  | cons piece rest ih =>
    obtain ⟨first, own⟩ := piece
    have cons (head : Nat × Bytes) (tail : List (Nat × Bytes)) :
        Has (head :: tail) i ↔ (head.1 ≤ i ∧ i < head.1 + head.2.size) ∨ Has tail i := by
      simp [Has]
    have tail : Has (if (bytes.extract (first + own.size - place) bytes.size).size = 0 then rest
        else insert rest (max place (first + own.size)) (bytes.extract (first + own.size - place) bytes.size)) i ↔
        Has rest i ∨ max place (first + own.size) ≤ i ∧ i < place + bytes.size := by
      split
      · rename_i none
        rw [ByteArray.size_extract] at none
        constructor
        · exact Or.inl
        · rintro (has | inside)
          · exact has
          · omega
      · rename_i full
        rw [ByteArray.size_extract] at full
        rw [ih, ByteArray.size_extract]
        constructor <;> rintro (has | inside) <;> first | exact Or.inl has | (right; omega)
    simp only [insert]
    split
    · rename_i none
      rw [ByteArray.size_extract] at none
      rw [cons, tail, cons]
      constructor
      · rintro (inside | has | inside)
        · exact Or.inl (Or.inl inside)
        · exact Or.inl (Or.inr has)
        · right; omega
      · rintro ((inside | has) | inside)
        · exact Or.inl inside
        · exact Or.inr (Or.inl has)
        · simp only at *
          by_cases here : i < first + own.size
          · left; omega
          · right; right; omega
    · rename_i full
      rw [ByteArray.size_extract] at full
      rw [cons, cons, tail, cons]
      simp only [ByteArray.size_extract]
      constructor
      · rintro (inside | inside | has | inside)
        · right; omega
        · exact Or.inl (Or.inl inside)
        · exact Or.inl (Or.inr has)
        · right; omega
      · rintro ((inside | has) | inside)
        · exact Or.inr (Or.inl inside)
        · exact Or.inr (Or.inr (Or.inl has))
        · by_cases early : i < first
          · left; omega
          · by_cases here : i < first + own.size
            · right; left; omega
            · right; right; right; omega

theorem later {start : Nat} {pieces : List (Nat × Bytes)} (h : InOrder start pieces) : ∀ piece ∈ pieces, start ≤ piece.1 := by
  intro piece mem
  induction pieces generalizing start with
  | nil => cases mem
  | cons head tail ih =>
    rcases List.mem_cons.mp mem with same | mem
    · exact same ▸ h.1
    · have := ih h.2.2 mem; have := h.1; omega

/-- What follows from a place on is what the bytes have there, and when less than asked comes, the byte behind it is not there. -/
theorem follow_spec {data : Bytes} {pieces : List (Nat × Bytes)} {start most : Nat} {out : Bytes} (ordered : InOrder start pieces)
    (own : ∀ piece ∈ pieces, Of data piece) (room : start ≤ data.size) {all : Bytes × Nat × List (Nat × Bytes)}
    (is : follow pieces start most out = all) :
    start ≤ all.2.1 ∧ all.2.1 ≤ data.size ∧ all.1 = out ++ data.extract start all.2.1 ∧ InOrder all.2.1 all.2.2 ∧
      (∀ piece ∈ all.2.2, Of data piece) ∧
      ∀ n ≤ data.size, n ≤ start + most → (∀ i, start ≤ i → i < n → Has pieces i) → n ≤ all.2.1 := by
  induction pieces generalizing start most out with
  | nil =>
    subst is
    refine ⟨Nat.le_refl _, room, by simp [follow], trivial, by simp [follow], fun n _ _ all => ?_⟩
    apply Nat.le_of_not_lt
    intro less
    obtain ⟨_, mem, _⟩ := all start (Nat.le_refl _) less
    cases mem
  | cons piece rest ih =>
    obtain ⟨first, other⟩ := piece
    obtain ⟨before, some, ordered⟩ := ordered
    have here := own _ List.mem_cons_self
    have others := fun piece mem => own piece (List.mem_cons_of_mem _ mem)
    have whole : other = data.extract first (first + other.size) := here.2
    have inside : first + other.size ≤ data.size := here.1
    unfold follow at is
    split at is
    · rename_i same
      subst same
      split at is
      · rename_i fits
        obtain ⟨le, top, eq, order, of, all⟩ := ih ordered others inside is
        refine ⟨by omega, top, ?_, order, of, fun n less under has => all n less (by omega) fun i after behind => ?_⟩
        · rw [eq, ByteArray.append_assoc, ByteArray.append_right_inj]
          conv => lhs; lhs; rw [whole]
          rw [ByteArray.extract_append_extract]
          congr 1 <;> omega
        · obtain ⟨piece, mem, inside⟩ := has i (by omega) behind
          rcases List.mem_cons.mp mem with same | mem
          · subst same; simp only at inside; omega
          · exact ⟨piece, mem, inside⟩
      · rename_i less
        subst is
        have part := here.extract most other.size (by omega) (Nat.le_refl _)
        have count : (other.extract most other.size).size = other.size - most := by rw [ByteArray.size_extract]; omega
        refine ⟨by simp only; omega, by simp only; omega, ?_, ⟨Nat.le_refl _, by rw [count]; omega, ?_⟩, ?_, fun n _ under _ => under⟩
        · rw [ByteArray.append_right_inj]
          conv => lhs; rw [whole]
          rw [ByteArray.extract_extract, Nat.add_zero, Nat.min_eq_left (by omega)]
        · rwa [count, show first + most + (other.size - most) = first + other.size by omega]
        · intro piece mem
          rcases List.mem_cons.mp mem with same | mem
          · exact same ▸ part
          · exact others piece mem
    · subst is
      refine ⟨Nat.le_refl _, room, by simp, ⟨before, some, ordered⟩, own, fun n _ _ all => ?_⟩
      apply Nat.le_of_not_lt
      intro less
      obtain ⟨piece, mem, inside⟩ := all start (Nat.le_refl _) less
      rcases List.mem_cons.mp mem with same | mem
      · subst same; simp only at inside; omega
      · have := later ordered piece mem; omega

theorem le_reach (pieces : List (Nat × Bytes)) (start : Nat) : start ≤ reach pieces start := by
  induction pieces generalizing start with
  | nil => exact Nat.le_refl _
  | cons piece rest ih =>
    unfold reach
    split
    · exact Nat.le_trans (Nat.le_add_right _ _) (ih _)
    · exact Nat.le_refl _

theorem follow_stop (pieces : List (Nat × Bytes)) (start most : Nat) (out : Bytes) :
    (follow pieces start most out).2.1 = min (start + most) (reach pieces start) := by
  induction pieces generalizing start most out with
  | nil => simp [follow, reach]
  | cons piece rest ih =>
    obtain ⟨first, own⟩ := piece
    unfold follow reach
    split
    · split
      · rw [ih, show start + own.size + (most - own.size) = start + most by omega]
      · have := le_reach rest (start + own.size); simp only; omega
    · simp only; omega

/-- That these pieces are of some bytes, of which as many as it says were read. -/
def Good (data : Bytes) (own : Pieces) : Prop :=
  own.start ≤ data.size ∧ InOrder own.start own.waiting ∧ ∀ piece ∈ own.waiting, Of data piece

theorem add_good {data : Bytes} {own : Pieces} {place : Nat} {bytes : Bytes} (h : Good data own) (piece : Of data (place, bytes)) :
    Good data (own.add place bytes) := by
  refine ⟨h.1, insert_inOrder h.2.1 (Nat.le_max_right _ _), ?_⟩
  by_cases full : own.start - place ≤ bytes.size
  · have part := piece.extract (own.start - place) bytes.size full (Nat.le_refl _)
    rw [show place + (own.start - place) = max place own.start by omega] at part
    exact insert_of h.2.2 part
  · have none : (bytes.extract (own.start - place) bytes.size) = .empty := ByteArray.extract_eq_empty_iff.mpr (by omega)
    intro other mem
    simp only [add, none, insert_empty] at mem
    exact h.2.2 other mem

theorem read_good {data : Bytes} {own : Pieces} (most : Nat) (h : Good data own) :
    Good data (own.read most).2 ∧ (own.read most).1 = data.extract own.start (own.read most).2.start ∧
      own.start ≤ (own.read most).2.start := by
  obtain ⟨le, room, eq, order, of, _⟩ := follow_spec (most := most) (out := .empty) h.2.1 h.2.2 h.1 rfl
  exact ⟨⟨room, order, of⟩, by rw [ByteArray.empty_append] at eq; exact eq, le⟩

/-- spec 069 FR9: as many bytes are read as are ready, and no more than asked. -/
theorem size_read {data : Bytes} {own : Pieces} (most : Nat) (h : Good data own) : (own.read most).1.size = min most own.ready := by
  have stop : (own.read most).2.start = min (own.start + most) (reach own.waiting own.start) := follow_stop _ _ _ _
  obtain ⟨good, eq, le⟩ := read_good most h
  have := good.1
  have := le_reach own.waiting own.start
  rw [eq, ByteArray.size_extract, ready]
  omega

/-- What happens to a stream at its receiver: a piece of the data comes, or somebody reads. -/
inductive Step where
  | comes (place size : Nat)
  | reads (most : Nat)

/-- All that was read behind some steps, when what comes are pieces of these bytes. -/
def run (data : Bytes) : List Step → Pieces → Bytes → Pieces × Bytes
  | [], own, out => (own, out)
  | .comes place size :: rest, own, out => run data rest (own.add place (data.extract place (place + size))) out
  | .reads most :: rest, own, out => run data rest (own.read most).2 (out ++ (own.read most).1)

/-- spec 069 FR9: whatever pieces of some bytes come, in any order and however often, and whenever somebody reads, what was read are the
first of these bytes, each once and in their order. -/
theorem run_eq (data : Bytes) (steps : List Step) :
    (run data steps {} .empty).2 = data.extract 0 (run data steps {} .empty).1.start := by
  have all : ∀ (steps : List Step) (own : Pieces) (out : Bytes), Good data own → out = data.extract 0 own.start →
      (run data steps own out).2 = data.extract 0 (run data steps own out).1.start := by
    intro steps
    induction steps with
    | nil => exact fun _ _ _ h => h
    | cons step rest ih =>
      intro own out good eq
      cases step with
      | comes place size =>
        by_cases inside : place ≤ data.size
        · refine ih _ _ (add_good good ?_) eq
          have count : (data.extract place (place + size)).size = min (place + size) data.size - place := by
            rw [ByteArray.size_extract]
          refine ⟨by simp only [count]; omega, ?_⟩
          simp only [count]
          exact extract_end (by omega)
        · have none : data.extract place (place + size) = .empty := ByteArray.extract_eq_empty_iff.mpr (by omega)
          have unchanged : own.add place (data.extract place (place + size)) = own := by
            rw [none, add, ByteArray.extract_eq_empty_iff.mpr (by simp), insert_empty]
          simp only [run, unchanged]
          exact ih own out good eq
      | reads most =>
        obtain ⟨good', read, le⟩ := read_good most good
        refine ih _ _ good' ?_
        rw [eq, read, ByteArray.extract_append_extract]
        congr 1 <;> omega
  exact all steps {} .empty ⟨Nat.zero_le _, trivial, by simp⟩ (by simp)

/-- spec 069 FR9: and once every byte has come, whoever reads has all of them. -/
theorem read_whole {data : Bytes} {own : Pieces} (good : Good data own)
    (all : ∀ i, own.start ≤ i → i < data.size → Has own.waiting i) :
    (own.read data.size).1 = data.extract own.start data.size := by
  obtain ⟨_, room, eq, _, _, has⟩ := follow_spec (most := data.size) (out := .empty) good.2.1 good.2.2 good.1 rfl
  have same := Nat.le_antisymm room (has data.size (Nat.le_refl _) (Nat.le_add_left _ _) all)
  rw [ByteArray.empty_append, same] at eq
  exact eq

end Pieces

end Net.Quic
