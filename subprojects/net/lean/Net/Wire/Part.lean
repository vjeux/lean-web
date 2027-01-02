import Net.Wire.Codec

/-!
# Values of which some go to the end of the bytes

A packet of QUIC has frames one after the other. Most of them say where they end, but the last one need not: "If this bit is set to
0, the Length field is absent and the Stream Data field extends to the end of the packet" (RFC 9000, 19.8). A datagram has packets
in the same way. Such a type is written by a `Part`: a value of it is open when it takes all the bytes that are left. A list of values that
all say where they end is the same without an open one.
-/

namespace Net

/-- How the values of a type are written where some of them, the open ones, go to the end of the bytes. -/
structure Part (α : Type) where
  /-- The bytes of a value, or what is wrong with it. -/
  write : α → Except Fault Bytes
  /-- Whether nothing can stand behind a value. -/
  isOpen : α → Bool
  /-- The value that begins at a position and ends before `stop` or there, and the position behind it. -/
  read : Bytes → (pos stop : Nat) → Except Fault (α × Nat)
  /-- What is written is read back, wherever it stands, and an open value at the end. -/
  read_part {a : α} {bytes : Bytes} {pos next stop : Nat} (le : pos ≤ next) (room : next ≤ stop) (size : stop ≤ bytes.size)
    (h : write a = .ok (bytes.extract pos next)) (last : isOpen a = true → next = stop) : read bytes pos stop = .ok (a, next)
  /-- What is read is what would be written. -/
  write_read {bytes : Bytes} {pos next stop : Nat} {a : α} (le : pos ≤ stop) (size : stop ≤ bytes.size)
    (h : read bytes pos stop = .ok (a, next)) :
    pos ≤ next ∧ next ≤ stop ∧ write a = .ok (bytes.extract pos next) ∧ (isOpen a = true → next = stop)

namespace Part

variable {α β : Type}

/-- The same values in another form: `to` gives it, and `from?` goes back where there is a way. -/
def map (p : Part α) (to : α → β) (from? : β → Option α)
    (h : ∀ a b, from? b = some a → to a = b := by intro _ b h; cases b <;> cases h <;> rfl)
    (h' : ∀ a own, p.write a = .ok own → from? (to a) = some a := by intros; rfl) : Part β where
  write b := match from? b with
    | some a => p.write a
    | none => .error { wrong := .value }
  isOpen b := match from? b with
    | some a => p.isOpen a
    | none => false
  read bytes pos stop := do
    let (a, next) ← p.read bytes pos stop
    return (to a, next)
  read_part {b _ _ next _} le room size hb last := by
    cases ha : from? b with
    | none => simp [ha] at hb
    | some a =>
      simp only [ha] at hb last
      exact bind_ok.mpr ⟨_, p.read_part le room size hb last, congrArg (fun b => Except.ok (b, next)) (h a b ha)⟩
  write_read le size hb := by
    obtain ⟨⟨a, _⟩, read, own⟩ := bind_ok.mp hb
    cases own
    obtain ⟨le', room, write, last⟩ := p.write_read le size read
    simp only [h' a _ write]
    exact ⟨le', room, write, last⟩

/-- The same values in another form, for each of which there is one. -/
def as (p : Part α) (to : α → β) (from' : β → α) (h : ∀ b, to (from' b) = b := by intro; rfl)
    (h' : ∀ a, from' (to a) = a := by intro; rfl) : Part β :=
  p.map to (some ∘ from') (fun _ b own => by cases own; exact h b) (fun a _ _ => congrArg some (h' a))

/-- The values without the fields that the others determine, as `Codec.without` has them. -/
def without {δ : Type} [DecidableEq δ] (p : Part α) (to : α → β) (all : β → α) (determined : α → δ)
    (h' : ∀ a, determined (all (to a)) = determined a → all (to a) = a) (h : ∀ b, to (all b) = b := by intro; rfl) : Part β where
  write := p.write ∘ all
  isOpen := p.isOpen ∘ all
  read bytes pos stop := do
    let (a, next) ← p.read bytes pos stop
    Fault.demand (determined (all (to a)) = determined a) .length (.ok (to a, next)) pos
  read_part le room size hb last := by
    refine bind_ok.mpr ⟨_, p.read_part le room size hb last, Fault.demand_ok.mpr ⟨decide_eq_true ?_, ?_⟩⟩
    · rw [h]
    · rw [h]
  write_read le size hb := by
    obtain ⟨⟨a, _⟩, read, hb⟩ := bind_ok.mp hb
    obtain ⟨same, hb⟩ := Fault.demand_ok.mp hb
    cases hb
    simp only [Function.comp_apply, h' a (of_decide_eq_true same)]
    exact p.write_read le size read

/-- Nothing can stand here. -/
def never (wrong : Wrong) : Part α where
  write _ := .error { wrong }
  isOpen _ := false
  read _ pos _ := .error { wrong, pos }
  read_part _ _ _ h := nomatch h
  write_read _ _ h := nomatch h

/-- What is wrong in it is said to be in this field. -/
def called (name : String) (p : Part α) : Part α where
  write a := Fault.within name (p.write a)
  isOpen := p.isOpen
  read bytes pos stop := Fault.within name (p.read bytes pos stop)
  read_part le room size h last := Fault.within_ok.mpr (p.read_part le room size (Fault.within_ok.mp h) last)
  write_read le size h := by rw [Fault.within_ok]; exact p.write_read le size (Fault.within_ok.mp h)

/-- Values of several kinds, which their first bytes tell apart: `look` reads what stands there, `kindOf` says which kind that is, and
`form` how one of that kind is written, those first bytes included. -/
def among {η κ : Type} [DecidableEq κ] (look : Codec η) (kindOf : η → κ) (kind : α → κ) (form : κ → Part α) : Part α where
  write a := do
    let own ← (form (kind a)).write a
    let (head, _) ← look.read own 0
    Fault.demand (kindOf head = kind a) .variant (.ok own)
  isOpen a := (form (kind a)).isOpen a
  read bytes pos stop := do
    let (head, middle) ← look.read bytes pos
    let (a, next) ← (form (kindOf head)).read bytes pos stop
    Fault.demand (kind a = kindOf head ∧ middle ≤ next) .variant (.ok (a, next)) pos
  read_part {a bytes pos next stop} le room size h last := by
    obtain ⟨own, write, h⟩ := bind_ok.mp h
    obtain ⟨⟨head, middle⟩, first, h⟩ := bind_ok.mp h
    obtain ⟨same, h⟩ := Fault.demand_ok.mp h
    cases h
    have same : kindOf head = kind a := of_decide_eq_true same
    have here := look.read_there first (bytes.extract 0 pos) (bytes.extract next bytes.size)
    rw [← extract_around le (Nat.le_trans room size), ByteArray.size_extract] at here
    have short := (look.write_read first).2.1
    rw [ByteArray.size_extract] at short
    rw [show min pos bytes.size - 0 = pos by omega] at here
    refine bind_ok.mpr ⟨_, here, bind_ok.mpr ⟨(a, next), ?_, Fault.demand_ok.mpr ⟨decide_eq_true ⟨same.symm, by omega⟩, rfl⟩⟩⟩
    rw [same]
    exact (form (kind a)).read_part le room size write last
  write_read {bytes pos next stop a} le size h := by
    obtain ⟨⟨head, middle⟩, first, h⟩ := bind_ok.mp h
    obtain ⟨⟨a, next⟩, read, h⟩ := bind_ok.mp h
    obtain ⟨same, h⟩ := Fault.demand_ok.mp h
    cases h
    obtain ⟨same, here⟩ : kind a = kindOf head ∧ middle ≤ next := of_decide_eq_true same
    obtain ⟨le', room, write, last⟩ := (form (kindOf head)).write_read le size read
    rw [← same] at write last
    refine ⟨le', room, bind_ok.mpr ⟨_, write, bind_ok.mpr ⟨_, look.read_here first here (Nat.le_trans room size), ?_⟩⟩, last⟩
    exact Fault.demand_ok.mpr ⟨decide_eq_true same.symm, rfl⟩

/-- A type of which no value is open can stand anywhere. -/
def closed (p : Part α) (h : ∀ a, p.isOpen a = false) : Codec α where
  write := p.write
  read bytes pos := Fault.demand (pos ≤ bytes.size) .short (p.read bytes pos bytes.size) pos
  read_write {a own} hw before after := by
    have room : before.size + own.size ≤ (before ++ own ++ after).size := by simp only [ByteArray.size_append]; omega
    refine Fault.demand_ok.mpr ⟨decide_eq_true (Nat.le_trans (Nat.le_add_right ..) room), ?_⟩
    exact p.read_part (Nat.le_add_right ..) room (Nat.le_refl _) (by rw [extract_middle]; exact hw)
      (fun isOpen => absurd isOpen (by rw [h]; decide))
  write_read hr := by
    obtain ⟨le, read⟩ := Fault.demand_ok.mp hr
    obtain ⟨le', room, write, _⟩ := p.write_read (of_decide_eq_true le) (Nat.le_refl _) read
    exact ⟨le', room, write⟩

/-- The bytes of values one after the other, behind those that are there already. Only the last one can be open. -/
def writeMany (p : Part α) (out : Bytes) : List α → Except Fault Bytes
  | [] => .ok out
  | a :: more => do
    let own ← p.write a
    Fault.demand (own.size ≠ 0) .empty <| Fault.demand (!p.isOpen a || more.isEmpty) .excess <| writeMany p (out ++ own) more

/-- The values from a position up to `stop`, at most as many as `fuel`. -/
def readMany (p : Part α) (bytes : Bytes) (stop : Nat) : (fuel pos : Nat) → Except Fault (List α)
  | 0, pos => Fault.demand (pos = stop) .empty (.ok []) pos
  | fuel + 1, pos => if pos = stop then .ok [] else do
    let (a, next) ← p.read bytes pos stop
    Fault.demand (pos := pos) (next ≠ pos) .empty do
      let more ← readMany p bytes stop fuel next
      return a :: more

/-- The same behind values that are there already. No call waits for the one after it, however many values there are. -/
def readManyOnto (p : Part α) (bytes : Bytes) (stop : Nat) (out : Array α) : (fuel pos : Nat) → Except Fault (List α)
  | 0, pos => Fault.demand (pos = stop) .empty (.ok out.toList) pos
  | fuel + 1, pos => if pos = stop then .ok out.toList else match p.read bytes pos stop with
    | .error fault => .error fault
    | .ok (a, next) => Fault.demand (pos := pos) (next ≠ pos) .empty <| readManyOnto p bytes stop (out.push a) fuel next

theorem readManyOnto_eq (p : Part α) (bytes : Bytes) (stop : Nat) (out : Array α) (fuel pos : Nat) :
    readManyOnto p bytes stop out fuel pos = (readMany p bytes stop fuel pos).map (out.toList ++ ·) := by
  induction fuel generalizing out pos with
  | zero =>
    rw [readManyOnto, readMany, Fault.demand, Fault.demand]
    split <;> simp [Except.map]
  | succ fuel ih =>
    rw [readManyOnto, readMany]
    split
    · simp [Except.map]
    · cases p.read bytes pos stop with
      | error fault => rfl
      | ok read =>
        obtain ⟨a, next⟩ := read
        simp only [ih, Fault.demand, bind, Except.bind, pure, Except.pure]
        split
        · cases readMany p bytes stop fuel next <;> simp [Except.map]
        · rfl

/-- What runs in the place of `readMany`. -/
def readManyInOne (p : Part α) (bytes : Bytes) (stop fuel pos : Nat) : Except Fault (List α) :=
  readManyOnto p bytes stop #[] fuel pos

@[csimp] theorem readMany_eq_readManyInOne : @readMany = @readManyInOne := by
  funext α p bytes stop fuel pos
  rw [readManyInOne, readManyOnto_eq]
  cases readMany p bytes stop fuel pos <;> simp [Except.map]

theorem readMany_end (p : Part α) (bytes : Bytes) (stop fuel : Nat) : readMany p bytes stop fuel stop = .ok [] := by
  cases fuel <;> simp [readMany, Fault.demand]

/-- What is written stands behind what was there. -/
theorem writeMany_behind (p : Part α) {out bytes : Bytes} {all : List α} (h : writeMany p out all = .ok bytes) :
    ∃ own, bytes = out ++ own := by
  induction all generalizing out with
  | nil => cases h; exact ⟨.empty, ByteArray.append_empty.symm⟩
  | cons a more ih =>
    obtain ⟨own, _, h⟩ := bind_ok.mp h
    obtain ⟨rest, h⟩ := ih (Fault.demand_ok.mp (Fault.demand_ok.mp h).2).2
    exact ⟨own ++ rest, by rw [h, ByteArray.append_assoc]⟩

theorem writeMany_readMany (p : Part α) {bytes : Bytes} {stop : Nat} (size : stop ≤ bytes.size) {all : List α} (out : Bytes)
    (fuel pos : Nat) (h : readMany p bytes stop fuel pos = .ok all) (le : pos ≤ stop) :
    writeMany p out all = .ok (out ++ bytes.extract pos stop) := by
  induction fuel generalizing pos out all with
  | zero =>
    obtain ⟨here, h⟩ := Fault.demand_ok.mp h
    cases h
    rw [show pos = stop from of_decide_eq_true here, ByteArray.extract_same, ByteArray.append_empty]
    rfl
  | succ fuel ih =>
    rw [readMany] at h
    split at h
    · cases h
      rw [‹pos = _›, ByteArray.extract_same, ByteArray.append_empty]
      rfl
    · obtain ⟨⟨a, next⟩, one, h⟩ := bind_ok.mp h
      obtain ⟨ne, h⟩ := Fault.demand_ok.mp h
      obtain ⟨more, two, h⟩ := bind_ok.mp h
      cases h
      have ne : next ≠ pos := of_decide_eq_true ne
      obtain ⟨le', room, first, last⟩ := p.write_read le size one
      refine bind_ok.mpr ⟨_, first, Fault.demand_ok.mpr ⟨decide_eq_true ?_, Fault.demand_ok.mpr ⟨?_, ?_⟩⟩⟩
      · rw [ByteArray.size_extract]
        omega
      · cases isOpen : p.isOpen a with
        | false => rfl
        | true =>
          rw [last isOpen, readMany_end] at two
          cases two
          rfl
      · rw [ih _ next two room, ByteArray.append_assoc, extract_join le' room]

theorem readMany_writeMany (p : Part α) {bytes : Bytes} {stop : Nat} (size : stop ≤ bytes.size) (all : List α) (out : Bytes)
    (fuel pos : Nat) (h : writeMany p out all = .ok (out ++ bytes.extract pos stop)) (le : pos ≤ stop)
    (enough : stop - pos ≤ fuel) : readMany p bytes stop fuel pos = .ok all := by
  induction all generalizing fuel pos out with
  | nil =>
    have := congrArg ByteArray.size (Except.ok.inj h)
    rw [ByteArray.size_append, ByteArray.size_extract] at this
    rw [show pos = stop by omega, readMany_end]
  | cons a more ih =>
    obtain ⟨first, one, h⟩ := bind_ok.mp h
    obtain ⟨some', h⟩ := Fault.demand_ok.mp h
    obtain ⟨last, h⟩ := Fault.demand_ok.mp h
    have some' : first.size ≠ 0 := of_decide_eq_true some'
    obtain ⟨second, all⟩ := writeMany_behind p h
    rw [ByteArray.append_assoc] at all
    have joined := append_cancel all.symm
    obtain ⟨room, own, rest⟩ := extract_of_append le size joined
    obtain ⟨fuel, rfl⟩ : ∃ less, fuel = less + 1 := ⟨fuel - 1, by omega⟩
    have h : writeMany p (out ++ first) more = .ok (out ++ first ++ bytes.extract (pos + first.size) stop) := by
      rw [h, ← rest, all, ByteArray.append_assoc]
    have closed : p.isOpen a = true → pos + first.size = stop := by
      intro isOpen
      rw [isOpen] at last
      cases more with
      | cons => simp at last
      | nil =>
        have := congrArg ByteArray.size (Except.ok.inj h)
        rw [ByteArray.size_append (a := out ++ first), ByteArray.size_extract] at this
        omega
    have here := p.read_part (Nat.le_add_right pos first.size) room size (by rw [← own]; exact one) closed
    have there := ih (out ++ first) fuel (pos + first.size) h room (by omega)
    rw [readMany, ite_eq_right (by omega)]
    exact bind_ok.mpr ⟨_, here, Fault.demand_ok.mpr ⟨decide_eq_true (by omega), bind_ok.mpr ⟨_, there, rfl⟩⟩⟩

/-- Values one after the other, as many as the bytes have. -/
def many (p : Part α) : Whole (List α) where
  write := writeMany p .empty
  read bytes pos stop := readMany p bytes stop (stop - pos) pos
  read_iff le size :=
    ⟨fun h => by rw [writeMany_readMany p size _ _ _ h le, ByteArray.empty_append],
      fun h => readMany_writeMany p size _ .empty _ _ (by rw [h, ByteArray.empty_append]) le (Nat.le_refl _)⟩

/-- A value and nothing behind it. -/
def whole (p : Part α) : Whole α where
  write := p.write
  read bytes pos stop := do
    let (a, next) ← p.read bytes pos stop
    Fault.demand (next = stop) .excess (.ok a) next
  read_iff {a bytes pos stop} le size := by
    constructor
    · intro h
      obtain ⟨⟨a, next⟩, read, h⟩ := bind_ok.mp h
      obtain ⟨same, h⟩ := Fault.demand_ok.mp h
      cases h
      cases of_decide_eq_true same
      exact (p.write_read le size read).2.2.1
    · intro h
      exact bind_ok.mpr ⟨_, p.read_part le (Nat.le_refl _) size h (fun _ => rfl), Fault.demand_ok.mpr ⟨decide_eq_true rfl, rfl⟩⟩

end Part

namespace Codec

variable {α β : Type}

/-- A type of which no value is open. -/
def part (c : Codec α) : Part α where
  write := c.write
  isOpen _ := false
  read bytes pos stop := do
    let (a, next) ← c.read bytes pos
    Fault.demand (next ≤ stop) .short (.ok (a, next)) pos
  read_part le room size h _ :=
    bind_ok.mpr ⟨_, c.read_part le (Nat.le_trans room size) h, Fault.demand_ok.mpr ⟨decide_eq_true room, rfl⟩⟩
  write_read _ _ h := by
    obtain ⟨⟨a, next⟩, read, h⟩ := bind_ok.mp h
    obtain ⟨room, h⟩ := Fault.demand_ok.mp h
    cases h
    obtain ⟨le, _, write⟩ := c.write_read read
    exact ⟨le, of_decide_eq_true room, write, nofun⟩

/-- Values of several kinds, which their first bytes tell apart, as `Part.among` has them. -/
def among {η κ : Type} [DecidableEq κ] (look : Codec η) (kindOf : η → κ) (kind : α → κ) (form : κ → Codec α) : Codec α :=
  (Part.among look kindOf kind fun k => (form k).part).closed fun _ => rfl

/-- One value and then another one, which can be open. -/
def andPart (c : Codec α) (d : α → Part β) : Part (α × β) where
  write p := do
    let first ← c.write p.1
    let second ← (d p.1).write p.2
    return first ++ second
  isOpen p := (d p.1).isOpen p.2
  read bytes pos stop := do
    let (a, middle) ← c.read bytes pos
    Fault.demand (pos := pos) (middle ≤ stop) .short do
      let (b, next) ← (d a).read bytes middle stop
      return ((a, b), next)
  read_part {p bytes pos next stop} le room size h last := by
    obtain ⟨first, hc, h⟩ := bind_ok.mp h
    obtain ⟨second, hd, h⟩ := bind_ok.mp h
    obtain ⟨here, one, two⟩ := extract_of_append le (Nat.le_trans room size) (Except.ok.inj h)
    have within : pos + first.size ≤ bytes.size := Nat.le_trans here (Nat.le_trans room size)
    have read := c.read_part (Nat.le_add_right pos first.size) within (by rw [← one]; exact hc)
    refine bind_ok.mpr ⟨_, read, Fault.demand_ok.mpr ⟨decide_eq_true (Nat.le_trans here room), ?_⟩⟩
    refine bind_ok.mpr ⟨(p.2, next), ?_, rfl⟩
    exact (d p.1).read_part here room size (by rw [← two]; exact hd) last
  write_read {bytes pos next stop p} le size h := by
    obtain ⟨⟨a, middle⟩, one, h⟩ := bind_ok.mp h
    obtain ⟨here, h⟩ := Fault.demand_ok.mp h
    obtain ⟨⟨b, last⟩, two, h⟩ := bind_ok.mp h
    cases h
    obtain ⟨le', _, first⟩ := c.write_read one
    obtain ⟨le'', room, second, isLast⟩ := (d a).write_read (of_decide_eq_true here) size two
    refine ⟨Nat.le_trans le' le'', room, bind_ok.mpr ⟨_, first, bind_ok.mpr ⟨_, second, ?_⟩⟩, isLast⟩
    exact congrArg Except.ok (extract_join le' le'')

end Codec

namespace Whole

variable {α : Type}

/-- Values one after the other, as many as the bytes have: "The length of an encoded vector must be an exact multiple of the
length of a single element (e.g., a 17-byte vector of uint16 would be illegal)" (RFC 9846, 3.4). What RFC 5246, 4.3 says of it
is meant so too, by erratum 4750. -/
def many (c : Codec α) : Whole (List α) := c.part.many

/-- A type of which every value is open. -/
def part (w : Whole α) : Part α where
  write := w.write
  isOpen _ := true
  read bytes pos stop := do
    let a ← w.read bytes pos stop
    return (a, stop)
  read_part le room size h last := by
    cases last rfl
    exact bind_ok.mpr ⟨_, (w.read_iff le size).mpr h, rfl⟩
  write_read le size h := by
    obtain ⟨a, read, h⟩ := bind_ok.mp h
    cases h
    exact ⟨le, Nat.le_refl _, (w.read_iff le size).mp read, fun _ => rfl⟩

end Whole

/-- How many bytes are missing behind so many up to a multiple of `to`. -/
def paddingOf (to size : Nat) : Nat :=
  (to - size % to) % to

/-- Bytes behind something that has `size` of them, up to a multiple of `to`. Whoever reads ignores what they are, so a value
has them. Where they `canMiss`, they can be missing at the end, and then nothing can stand behind them: the length of a chunk of
SCTP counts "any padding of variable-length parameters other than the last parameter in the chunk" (RFC 9260, 3.2). -/
def Part.padding (to size : Nat) (canMiss : Bool) : Part Bytes where
  write own := Fault.demand (own.size = paddingOf to size ∨ canMiss ∧ own.size = 0) .length (.ok own)
  isOpen own := own.size ≠ paddingOf to size
  read bytes pos stop := if canMiss ∧ pos = stop then .ok (.empty, pos) else
    Fault.demand (pos := pos) (pos + paddingOf to size ≤ stop) .short
      (.ok (bytes.extract pos (pos + paddingOf to size), pos + paddingOf to size))
  read_part {own bytes pos next stop} le room whole h last := by
    obtain ⟨right, h⟩ := Fault.demand_ok.mp h
    cases h
    have right := of_decide_eq_true right
    have here : (bytes.extract pos next).size = next - pos := by rw [ByteArray.size_extract]; omega
    rw [here] at right last
    by_cases same : canMiss = true ∧ pos = stop
    · obtain ⟨_, same⟩ := same
      subst same
      rw [ite_eq_left ⟨‹_›, rfl⟩, show next = pos by omega, ByteArray.extract_same]
    · rw [ite_eq_right same]
      by_cases all : next - pos = paddingOf to size
      · rw [show pos + paddingOf to size = next by omega]
        exact Fault.demand_ok.mpr ⟨decide_eq_true room, rfl⟩
      · have := last (decide_eq_true all)
        rcases right with right | ⟨can, right⟩
        · exact absurd right all
        · exact absurd ⟨can, by omega⟩ same
  write_read {bytes pos next stop own} le whole h := by
    split at h
    · rename_i same
      cases h
      refine ⟨Nat.le_refl _, le, ?_, fun _ => same.2⟩
      rw [ByteArray.extract_same]
      exact Fault.demand_ok.mpr ⟨decide_eq_true (Or.inr ⟨same.1, rfl⟩), rfl⟩
    · obtain ⟨room, h⟩ := Fault.demand_ok.mp h
      cases h
      have room := of_decide_eq_true room
      have here {n : Nat} (h : pos + n ≤ stop) : (bytes.extract pos (pos + n)).size = n := by
        rw [ByteArray.size_extract]; omega
      refine ⟨Nat.le_add_right .., room, Fault.demand_ok.mpr ⟨decide_eq_true (Or.inl (here room)), rfl⟩, fun isOpen => ?_⟩
      exact absurd (here room) (of_decide_eq_true isOpen)

/-- A value, and the bytes behind it up to a multiple of a number, which nobody has to look at. -/
structure Padded (α : Type) where
  value : α
  padding : Bytes := .empty
deriving DecidableEq, Repr

/-- A value with bytes behind it up to a multiple of `to`, as `Part.padding` has them. -/
def Codec.padded {α : Type} (c : Codec α) (to : Nat) (canMiss : Bool) : Part (Padded α) where
  write p := do
    let own ← c.write p.value
    let behind ← (Part.padding to own.size canMiss).write p.padding
    return own ++ behind
  isOpen p := match c.write p.value with
    | .ok own => (Part.padding to own.size canMiss).isOpen p.padding
    | .error _ => false
  read bytes pos stop := do
    let (value, middle) ← c.read bytes pos
    Fault.demand (pos := pos) (middle ≤ stop) .short do
      let (padding, next) ← (Part.padding to (middle - pos) canMiss).read bytes middle stop
      return ({ value, padding }, next)
  read_part {p bytes pos next stop} le room size h last := by
    obtain ⟨first, hc, h⟩ := bind_ok.mp h
    obtain ⟨second, hd, h⟩ := bind_ok.mp h
    obtain ⟨here, one, two⟩ := extract_of_append le (Nat.le_trans room size) (Except.ok.inj h)
    have within : pos + first.size ≤ bytes.size := Nat.le_trans here (Nat.le_trans room size)
    have read := c.read_part (Nat.le_add_right pos first.size) within (by rw [← one]; exact hc)
    simp only [hc] at last
    refine bind_ok.mpr ⟨_, read, Fault.demand_ok.mpr ⟨decide_eq_true (Nat.le_trans here room), ?_⟩⟩
    refine bind_ok.mpr ⟨(p.padding, next), ?_, rfl⟩
    rw [Nat.add_sub_cancel_left]
    exact (Part.padding to first.size canMiss).read_part here room size (by rw [← two]; exact hd) last
  write_read {bytes pos next stop p} le size h := by
    obtain ⟨⟨a, middle⟩, one, h⟩ := bind_ok.mp h
    obtain ⟨here, h⟩ := Fault.demand_ok.mp h
    obtain ⟨⟨b, last⟩, two, h⟩ := bind_ok.mp h
    cases h
    obtain ⟨le', _, first⟩ := c.write_read one
    have here := of_decide_eq_true here
    have count : (bytes.extract pos middle).size = middle - pos := by rw [ByteArray.size_extract]; omega
    obtain ⟨le'', room, second, isLast⟩ := (Part.padding to (middle - pos) canMiss).write_read here size two
    rw [← count] at second isLast
    refine ⟨Nat.le_trans le' le'', room, bind_ok.mpr ⟨_, first, bind_ok.mpr ⟨_, second, ?_⟩⟩, fun isOpen => ?_⟩
    · exact congrArg Except.ok (extract_join le' le'')
    · simp only [first] at isOpen
      exact isLast isOpen

/-- A value behind a number of `n` bytes that says how many bytes the value has, and `before` more: this number and what stands
before it are counted too. Chunks and parameters of SCTP have such a length (see RFC 9260, 3.2; see RFC 9260, 3.2.1). -/
def Whole.counting {α : Type} (w : Whole α) (name : String) (n before : Nat) : Codec α where
  write a := do
    let own ← w.write a
    let count ← ((Codec.number n).called name).write (before + own.size)
    return count ++ own
  read bytes pos := do
    let (count, start) ← ((Codec.number n).called name).read bytes pos
    Fault.within name (Fault.demand (before ≤ count) .length (.ok ()) pos)
    (w.sized (count - before)).read bytes start
  read_write {a own} h around after := by
    obtain ⟨own, write, h⟩ := bind_ok.mp h
    obtain ⟨count, hn, h⟩ := bind_ok.mp h
    cases h
    have one := ((Codec.number n).called name).read_write hn around (own ++ after)
    have sized : (w.sized own.size).write a = .ok own :=
      bind_ok.mpr ⟨own, write, Fault.demand_ok.mpr ⟨decide_eq_true rfl, rfl⟩⟩
    have two := (w.sized own.size).read_write sized (around ++ count) after
    simp only [ByteArray.size_append, ByteArray.append_assoc] at one two ⊢
    have right : before ≤ before + own.size := Nat.le_add_right ..
    refine bind_ok.mpr ⟨_, one, bind_ok.mpr ⟨(), ?_, ?_⟩⟩
    · exact Fault.within_ok.mpr (Fault.demand_ok.mpr ⟨decide_eq_true right, rfl⟩)
    rw [Nat.add_sub_cancel_left, two, Nat.add_assoc]
  write_read {bytes pos next a} h := by
    obtain ⟨⟨count, start⟩, one, h⟩ := bind_ok.mp h
    obtain ⟨_, right, h⟩ := bind_ok.mp h
    obtain ⟨right, _⟩ := Fault.demand_ok.mp (Fault.within_ok.mp right)
    have right := of_decide_eq_true right
    obtain ⟨le, _, first⟩ := ((Codec.number n).called name).write_read one
    obtain ⟨le', size, second⟩ := (w.sized (count - before)).write_read h
    obtain ⟨own, write, second⟩ := bind_ok.mp second
    obtain ⟨here, second⟩ := Fault.demand_ok.mp second
    cases second
    have here := of_decide_eq_true here
    refine ⟨Nat.le_trans le le', size, bind_ok.mpr ⟨_, write, bind_ok.mpr ⟨bytes.extract pos start, ?_, ?_⟩⟩⟩
    · rw [here, Nat.add_sub_cancel' right]
      exact first
    · exact congrArg Except.ok (extract_join le le')

/-- As many bytes as this, or all of them when nobody says how many. -/
def Part.upTo : Option Nat → Part Bytes
  | some n => (Codec.bytes n).part
  | none => Whole.rest.part

end Net
