import Crypto.Basic.Lemmas

/-!
# How values are written as bytes, and read from them

The notations of the protocols' texts say how a value is written: TLS's presentation language (RFC 9846, 3), QUIC's notation for
packets and frames (RFC 9000, 1.3), and fields that are drawn below a ruler of bits (RFC 1035, 4.1.1). What such a text says of
one message is put together from the pieces here, and each piece has the proofs for all messages: what is written is read back,
and what is read is what would be written.

So a value has one string of bytes. Where a text leaves a choice, as QUIC does with how many bytes a number has, the value says
which.

The comments say which sentences of TLS's language each piece is from: its version of today (RFC 9846, 3), and the one of TLS
1.2 (RFC 5246, 4) where that says something else.
-/

namespace Net

/-- A string of bytes. -/
abbrev Bytes := ByteArray

/-- How bytes are shown: `hex "0303 0a0b"`, as `Compression.hex` reads it. -/
def shownBytes (bytes : Bytes) : String :=
  let digits := bytes.toList.map fun b => String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)]
  "hex \"" ++ pairs digits ++ "\""
where
  pairs : List String → String
    | a :: b :: more => a ++ b ++ (if more.isEmpty then "" else " ") ++ pairs more
    | [a] => a
    | [] => ""

scoped instance : Repr Bytes := ⟨fun bytes _ => shownBytes bytes⟩

/-- How a code is shown: by its name, where the texts have one.

A code is a number, with a name for each value that a text gives one, and no type with one case for each of them: "Future
extensions or additions to the protocol may define new values. Implementations need to be able to parse and ignore unknown
values unless the definition of the field states otherwise" (RFC 9846, 3.5). Its bytes are as many as its largest number needs:
"An enumerated occupies as much space in the byte stream as would its maximal defined ordinal value." That "[e]very element of
an enumerated must be assigned a value" (RFC 5246, 4.5) is what the reader of the texts asks for, but for those "that are never
converted to external representation": these have a case for each element. -/
def shownCode (names : List (Nat × String)) (value : Nat) : Std.Format :=
  match names.lookup value with
  | some name => "." ++ name
  | none => "⟨" ++ repr value ++ "⟩"

/-- What is wrong with bytes that are no value, or with a value that has no bytes. -/
inductive Wrong where
  /-- The bytes end before the value does. -/
  | short
  /-- Bytes stand behind the value, where nothing may. -/
  | excess
  /-- A string or a list is shorter or longer than it may be. -/
  | length
  /-- A number has no room in its bytes, or is another one than the only one that may stand there. -/
  | value
  /-- Nothing says what stands here for this value of the field that decides it. -/
  | variant
  /-- An element of a list has no bytes, so nobody would know how many of them there are. -/
  | empty
deriving Repr, DecidableEq

/-- What is wrong, and where: the names of the structures and fields that it is in, the outermost first, and at which byte what is
wrong begins, when it is in bytes that are read. -/
structure Fault where
  wrong : Wrong
  path : List String := []
  pos : Option Nat := none
deriving Repr, DecidableEq

/-- What is wrong in a field is wrong in that field. -/
def Fault.within {α : Type} (name : String) : Except Fault α → Except Fault α
  | .ok a => .ok a
  | .error fault => .error { fault with path := name :: fault.path }

/-- What comes out where something has to hold. Nobody looks at that when it does not. -/
@[macro_inline] def Fault.demand {α : Type} (holds : Bool) (wrong : Wrong) (r : Except Fault α) (pos : Option Nat := none) :
    Except Fault α :=
  if holds then r else .error { wrong, pos }

theorem Fault.within_ok {α : Type} {name : String} {r : Except Fault α} {a : α} : within name r = .ok a ↔ r = .ok a := by
  cases r <;> simp [within]

/-- Where something wrong begins that does not say it itself. -/
def Fault.at {α : Type} (pos : Nat) : Except Fault α → Except Fault α
  | .ok a => .ok a
  | .error fault => .error { fault with pos := fault.pos.or pos }

theorem Fault.at_ok {α : Type} {pos : Nat} {r : Except Fault α} {a : α} : Fault.at pos r = .ok a ↔ r = .ok a := by
  cases r <;> simp [Fault.at]

theorem Fault.demand_ok {α : Type} {holds : Bool} {wrong : Wrong} {pos : Option Nat} {r : Except Fault α} {a : α} :
    demand holds wrong r pos = .ok a ↔ holds = true ∧ r = .ok a := by
  cases holds <;> simp [demand]

theorem bind_ok {α β : Type} {r : Except Fault α} {f : α → Except Fault β} {b : β} :
    (r >>= f) = .ok b ↔ ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r <;> simp [bind, Except.bind]

/-- How the values of a type are written, each so that a reader knows where it ends. -/
structure Codec (α : Type) where
  /-- The bytes of a value, or what is wrong with it. -/
  write : α → Except Fault Bytes
  /-- The value that begins at a position, and the position behind it. -/
  read : Bytes → (pos : Nat) → Except Fault (α × Nat)
  /-- What is written is read back, wherever it stands. -/
  read_write {a : α} {own : Bytes} (h : write a = .ok own) (before after : Bytes) :
    read (before ++ own ++ after) before.size = .ok (a, before.size + own.size)
  /-- What is read is what would be written. -/
  write_read {bytes : Bytes} {pos next : Nat} {a : α} (h : read bytes pos = .ok (a, next)) :
    pos ≤ next ∧ next ≤ bytes.size ∧ write a = .ok (bytes.extract pos next)

/-- How the values of a type are written where something else says where they end. -/
structure Whole (α : Type) where
  /-- The bytes of a value, or what is wrong with it. -/
  write : α → Except Fault Bytes
  /-- The value that all the bytes from `pos` up to `stop` are. -/
  read : Bytes → (pos stop : Nat) → Except Fault α
  /-- What is written is read back, and what is read is what would be written. -/
  read_iff {a : α} {bytes : Bytes} {pos stop : Nat} (le : pos ≤ stop) (size : stop ≤ bytes.size) :
    read bytes pos stop = .ok a ↔ write a = .ok (bytes.extract pos stop)

/-! ## Strings of bytes that are put together -/

theorem extract_middle (before own after : Bytes) :
    (before ++ own ++ after).extract before.size (before.size + own.size) = own := by
  rw [ByteArray.append_assoc]
  exact (ByteArray.extract_append_size_add (a := before) (i := 0)).trans (ByteArray.extract_append_eq_left rfl)

theorem extract_join {bytes : Bytes} {i j k : Nat} (h : i ≤ j) (h' : j ≤ k) :
    bytes.extract i j ++ bytes.extract j k = bytes.extract i k := by
  rw [ByteArray.extract_append_extract, Nat.min_eq_left h, Nat.max_eq_right h']

/-- Bytes are what is before a part of them, that part, and what is behind it. -/
theorem extract_around {bytes : Bytes} {i j : Nat} (h : i ≤ j) (h' : j ≤ bytes.size) :
    bytes = bytes.extract 0 i ++ bytes.extract i j ++ bytes.extract j bytes.size := by
  rw [extract_join (Nat.zero_le _) h, extract_join (Nat.zero_le _) h', ByteArray.extract_zero_size]

/-- When two strings of bytes are together a part of others, each of them is one. -/
theorem extract_of_append {bytes first second : Bytes} {pos stop : Nat} (le : pos ≤ stop) (size : stop ≤ bytes.size)
    (h : first ++ second = bytes.extract pos stop) :
    pos + first.size ≤ stop ∧ first = bytes.extract pos (pos + first.size) ∧
      second = bytes.extract (pos + first.size) stop := by
  have sizes := congrArg ByteArray.size h
  rw [ByteArray.size_append, ByteArray.size_extract, Nat.min_eq_left size] at sizes
  have room : pos + first.size ≤ stop := by omega
  have one := congrArg (·.extract 0 first.size) h
  have two := congrArg (·.extract first.size (first.size + second.size)) h
  simp only [ByteArray.extract_append_eq_left, ByteArray.extract_append_eq_right, ByteArray.extract_extract,
    Nat.add_zero] at one two
  rw [Nat.min_eq_left room] at one
  rw [Nat.min_eq_right (by omega)] at two
  exact ⟨room, one, two⟩

/-- What stands behind the same bytes is the same. -/
theorem append_cancel {out a b : Bytes} (h : out ++ a = out ++ b) : a = b := by
  have sizes := congrArg ByteArray.size h
  rw [ByteArray.size_append, ByteArray.size_append] at sizes
  have := congrArg (·.extract out.size (out.size + a.size)) h
  simp only [ByteArray.extract_append_eq_right] at this
  rw [this, show a.size = b.size by omega, ByteArray.extract_append_eq_right rfl rfl]

namespace Codec

variable {α β : Type}

/-! ## Bytes and numbers -/

/-- Nothing. -/
def nothing : Codec Unit where
  write _ := .ok .empty
  read bytes pos := Fault.demand (pos ≤ bytes.size) .short (.ok ((), pos)) pos
  read_write h before after := by cases h; exact Fault.demand_ok.mpr ⟨by simp [ByteArray.size_append], rfl⟩
  write_read h := by
    obtain ⟨room, h⟩ := Fault.demand_ok.mp h
    cases h
    exact ⟨Nat.le_refl _, of_decide_eq_true room, by rw [ByteArray.extract_same]⟩

/-- As many bytes as this: "Single-byte entities containing uninterpreted data are of type opaque" (RFC 9846, 3.2). -/
def bytes (n : Nat) : Codec Bytes where
  write a := Fault.demand (a.size = n) .length (.ok a)
  read bytes pos := Fault.demand (pos + n ≤ bytes.size) .short (.ok (bytes.extract pos (pos + n), pos + n)) pos
  read_write {a own} h before after := by
    obtain ⟨size, h⟩ := Fault.demand_ok.mp h
    cases h
    cases of_decide_eq_true size
    exact Fault.demand_ok.mpr ⟨decide_eq_true (by simp only [ByteArray.size_append]; omega), by rw [extract_middle]⟩
  write_read {bytes pos next a} h := by
    obtain ⟨room, h⟩ := Fault.demand_ok.mp h
    cases h
    have room : pos + n ≤ bytes.size := of_decide_eq_true room
    exact ⟨Nat.le_add_right .., room, Fault.demand_ok.mpr ⟨decide_eq_true (by rw [ByteArray.size_extract]; omega), rfl⟩⟩

/-- The same values in another form: `to` gives it, and `from?` goes back where there is a way. The proofs are those for one of the
constructors of a type and what is behind it. -/
def map (c : Codec α) (to : α → β) (from? : β → Option α)
    (h : ∀ a b, from? b = some a → to a = b := by intro _ b h; cases b <;> cases h <;> rfl)
    (h' : ∀ a own, c.write a = .ok own → from? (to a) = some a := by intros; rfl) : Codec β where
  write b := match from? b with
    | some a => c.write a
    | none => .error { wrong := .value }
  read bytes pos := do
    let (a, next) ← c.read bytes pos
    return (to a, next)
  read_write {b own} hb before after := by
    cases ha : from? b with
    | none => simp [ha] at hb
    | some a =>
      simp only [ha] at hb
      rw [c.read_write hb before after]
      exact congrArg (fun b => Except.ok (b, before.size + own.size)) (h a b ha)
  write_read {bytes pos next b} hb := by
    obtain ⟨⟨a, _⟩, read, own⟩ := bind_ok.mp hb
    cases own
    obtain ⟨le, size, write⟩ := c.write_read read
    exact ⟨le, size, by simp only [h' a _ write, write]⟩

/-- The same values in another form, for each of which there is one: a structure for its fields, or "[a] type alias T' for an
existing type T" (RFC 9846, 3.2), which has another name and the same bytes. -/
def as (c : Codec α) (to : α → β) (from' : β → α) (h : ∀ b, to (from' b) = b := by intro; rfl)
    (h' : ∀ a, from' (to a) = a := by intro; rfl) : Codec β :=
  c.map to (some ∘ from') (fun _ b own => by cases own; exact h b) (fun a _ _ => congrArg some (h' a))

/-- A number in as many bytes as this, the most significant one first: "a multi-byte item (a numeric in the following example)
is formed (using C notation) by: value = (byte[0] << 8*(n-1)) | (byte[1] << 8*(n-2)) | ... | byte[n-1]" (RFC 9846, 3.1), and
"[a]ll values, here and elsewhere in the specification, are transmitted in network byte (big-endian) order" (RFC 9846, 3.3).
RFC 5246, 4.1 and RFC 5246, 4.4 say the same. [RFC 9000: 1.3/15; 17/1] -/
def number (n : Nat) : Codec Nat :=
  (bytes n).map Crypto.toNatBE (fun a => if a < 256 ^ n then some (Crypto.ofNatBE n a) else none)
    (fun a b h => by
      split at h <;> cases h
      exact Crypto.toNatBE_ofNatBE ‹_›)
    (fun a own h => by
      obtain ⟨size, _⟩ := Fault.demand_ok.mp h
      have size : a.size = n := of_decide_eq_true size
      have := Crypto.toNatBE_lt a
      rw [size] at this
      rw [ite_eq_left this, ← size, Crypto.ofNatBE_toNatBE])

/-- Only the values that are right. -/
def only (c : Codec α) (isRight : α → Bool) (wrong : Wrong) : Codec α where
  write a := Fault.demand (isRight a) wrong (c.write a)
  read bytes pos := do
    let (a, next) ← c.read bytes pos
    Fault.demand (isRight a) wrong (.ok (a, next)) pos
  read_write {a own} h before after := by
    obtain ⟨right, write⟩ := Fault.demand_ok.mp h
    exact bind_ok.mpr ⟨_, c.read_write write before after, Fault.demand_ok.mpr ⟨right, rfl⟩⟩
  write_read {bytes pos next a} h := by
    obtain ⟨⟨a, _⟩, read, own⟩ := bind_ok.mp h
    obtain ⟨right, own⟩ := Fault.demand_ok.mp own
    cases own
    obtain ⟨le, size, write⟩ := c.write_read read
    exact ⟨le, size, Fault.demand_ok.mpr ⟨right, write⟩⟩

/-- A field that always has this value: "Fields and variables may be assigned a fixed value using "="" (RFC 9846, 3.7). Who
reads what somebody else wrote can take another one there too: then `isFixed` is false. -/
def fixed [BEq α] (c : Codec α) (isFixed : Bool) (value : α) : Codec α := c.only (fun a => !isFixed || a == value) .value

/-- A field that always has this value, and so says nothing: "x (L) = C: Indicates that x has a fixed value of C" (RFC 9000, 1.3). [RFC 8999: 4/9; RFC 9000: 1.3/11] -/
def constant [BEq α] [LawfulBEq α] (c : Codec α) (value : α) : Codec Unit :=
  (c.only (· == value) .value).map (fun _ => ()) (fun _ => some value) (fun _ _ _ => rfl)
    (fun a own h => by rw [eq_of_beq (Fault.demand_ok.mp h).1])

/-- Nothing can stand here. This is what is left of a variant for a value of its selector that has no case, and where no number
of bytes stands before it: "There must be a case arm for every element of the enumeration declared in the select" (RFC 5246,
4.6.1), and what the bytes of another one would be, nobody says. -/
def never (wrong : Wrong) : Codec α where
  write _ := .error { wrong }
  read _ pos := .error { wrong, pos }
  read_write h := nomatch h
  write_read h := nomatch h

/-- The values without the fields that the others determine, as the number of the bytes that follow it: `to` leaves these fields out,
`all` says what they are, and `determined` is what has to be that when they are read. -/
def without {δ : Type} [DecidableEq δ] (c : Codec α) (to : α → β) (all : β → α) (determined : α → δ)
    (h' : ∀ a, determined (all (to a)) = determined a → all (to a) = a) (h : ∀ b, to (all b) = b := by intro; rfl) : Codec β where
  write := c.write ∘ all
  read bytes pos := do
    let (a, next) ← c.read bytes pos
    Fault.demand (determined (all (to a)) = determined a) .length (.ok (to a, next)) pos
  read_write {b own} hb before after := by
    refine bind_ok.mpr ⟨_, c.read_write hb before after, Fault.demand_ok.mpr ⟨decide_eq_true ?_, ?_⟩⟩
    · rw [h]
    · rw [h]
  write_read {bytes pos next b} hb := by
    obtain ⟨⟨a, _⟩, read, hb⟩ := bind_ok.mp hb
    obtain ⟨same, hb⟩ := Fault.demand_ok.mp hb
    cases hb
    obtain ⟨le, size, write⟩ := c.write_read read
    exact ⟨le, size, by rw [Function.comp_apply, h' a (of_decide_eq_true same)]; exact write⟩

/-- What is wrong in it is said to be in this field. -/
def called (name : String) (c : Codec α) : Codec α where
  write a := Fault.within name (c.write a)
  read bytes pos := Fault.within name (c.read bytes pos)
  read_write h before after := Fault.within_ok.mpr (c.read_write (Fault.within_ok.mp h) before after)
  write_read h := by rw [Fault.within_ok]; exact c.write_read (Fault.within_ok.mp h)

/-! ## One after the other -/

/-- One value and then another one, whose form can depend on the first. This is what structures are put together with (RFC 9846,
3.6; RFC 5246, 4.6), and their variants: "Defined structures may have variants based on some knowledge that is available within
the environment. The selector must be an enumerated type that defines the possible variants the structure defines" (RFC 9846,
3.8; RFC 5246, 4.6.1). A selector is a field that was read before, or else an argument. -/
def and (c : Codec α) (d : α → Codec β) : Codec (α × β) where
  write p := do
    let first ← c.write p.1
    let second ← (d p.1).write p.2
    return first ++ second
  read bytes pos := do
    let (a, middle) ← c.read bytes pos
    let (b, next) ← (d a).read bytes middle
    return ((a, b), next)
  read_write {p own} h before after := by
    obtain ⟨first, hc, h⟩ := bind_ok.mp h
    obtain ⟨second, hd, h⟩ := bind_ok.mp h
    cases h
    have one := c.read_write hc before (second ++ after)
    have two := (d p.1).read_write hd (before ++ first) after
    simp only [ByteArray.size_append, ByteArray.append_assoc] at one two ⊢
    refine bind_ok.mpr ⟨_, one, bind_ok.mpr ⟨_, two, ?_⟩⟩
    simp [Nat.add_assoc, pure, Except.pure]
  write_read {bytes pos next p} h := by
    obtain ⟨⟨a, middle⟩, one, h⟩ := bind_ok.mp h
    obtain ⟨⟨b, last⟩, two, h⟩ := bind_ok.mp h
    cases h
    obtain ⟨le, _, first⟩ := c.write_read one
    obtain ⟨le', size, second⟩ := (d a).write_read two
    refine ⟨Nat.le_trans le le', size, bind_ok.mpr ⟨_, first, bind_ok.mpr ⟨_, second, ?_⟩⟩⟩
    exact congrArg Except.ok (extract_join le le')

/-- As many values as this, one after the other. -/
def times (c : Codec α) : (n : Nat) → Codec (List α)
  | 0 => nothing.map (fun _ => []) (fun | [] => some () | _ => none)
      (fun _ b h => by cases b <;> simp at h ⊢) (fun _ _ _ => rfl)
  | n + 1 => (c.and fun _ => times c n).map (fun (a, more) => a :: more) (fun | a :: more => some (a, more) | [] => none)
      (fun _ b h => by cases b <;> simp at h; subst h; rfl) (fun _ _ _ => rfl)

/-- A value that is there when this holds: "[x (L)]: Indicates that x is optional and has a length of L" (RFC 9000, 1.3). -/
def when (is : Bool) (c : Codec α) : Codec (Option α) :=
  if is then c.map some id (fun _ _ h => h.symm) (fun _ _ _ => rfl)
  else nothing.map (fun _ => none) (fun | none => some () | some _ => none)
    (fun _ b h => by cases b <;> simp at h ⊢) (fun _ _ _ => rfl)

/-- Two fields that are there or not together. -/
def apart (c : Codec (Option (α × β))) : Codec (Option α × Option β) :=
  c.map (fun both => (both.map (·.1), both.map (·.2)))
    (fun | (some a, some b) => some (some (a, b)) | (none, none) => some none | _ => none)
    (fun _ (a, b) h => by cases a <;> cases b <;> simp at h <;> subst h <;> rfl)
    (fun a _ _ => by cases a <;> rfl)

/-- What stands at the beginning of some bytes stands there too when these are a part of others. -/
theorem read_there (c : Codec α) {own : Bytes} {a : α} {next : Nat} (h : c.read own 0 = .ok (a, next))
    (before after : Bytes) : c.read (before ++ own ++ after) before.size = .ok (a, before.size + next) := by
  obtain ⟨_, size, write⟩ := c.write_read h
  have := c.read_write write before (own.extract next own.size ++ after)
  rw [ByteArray.size_extract, Nat.min_eq_left size, Nat.sub_zero, ← ByteArray.append_assoc,
    ByteArray.append_assoc (a := before), extract_join (Nat.zero_le _) size, ByteArray.extract_zero_size] at this
  exact this

/-- And what stands at a place of some bytes stands at the beginning of a part that begins there. -/
theorem read_here (c : Codec α) {bytes : Bytes} {pos middle next : Nat} {a : α}
    (h : c.read bytes pos = .ok (a, middle)) (room : middle ≤ next) (size : next ≤ bytes.size) :
    c.read (bytes.extract pos next) 0 = .ok (a, middle - pos) := by
  obtain ⟨le, _, write⟩ := c.write_read h
  have := c.read_write write .empty (bytes.extract middle next)
  rw [ByteArray.empty_append, extract_join le room, ByteArray.size_empty, Nat.zero_add, ByteArray.size_extract,
    Nat.min_eq_left (Nat.le_trans room size)] at this
  exact this

/-- What is written is read wherever its bytes are. -/
theorem read_part (c : Codec α) {bytes : Bytes} {pos stop : Nat} {a : α} (le : pos ≤ stop) (size : stop ≤ bytes.size)
    (h : c.write a = .ok (bytes.extract pos stop)) : c.read bytes pos = .ok (a, stop) := by
  have := c.read_write h (bytes.extract 0 pos) (bytes.extract stop bytes.size)
  rw [← extract_around le size, ByteArray.size_extract, ByteArray.size_extract] at this
  rw [show min pos bytes.size - 0 = pos by omega, show pos + (min stop bytes.size - pos) = stop by omega] at this
  exact this

/-! ## All the bytes there are -/

/-- A value and nothing behind it. -/
def whole (c : Codec α) : Whole α where
  write := c.write
  read bytes pos stop := do
    let (a, next) ← c.read bytes pos
    Fault.demand (next ≤ stop) .short (Fault.demand (next = stop) .excess (.ok a) next) pos
  read_iff {a bytes pos stop} le size := by
    constructor
    · intro h
      obtain ⟨⟨a, next⟩, read, h⟩ := bind_ok.mp h
      obtain ⟨_, h⟩ := Fault.demand_ok.mp h
      obtain ⟨same, h⟩ := Fault.demand_ok.mp h
      cases h
      cases of_decide_eq_true same
      exact (c.write_read read).2.2
    · intro h
      exact bind_ok.mpr ⟨_, c.read_part le size h,
        Fault.demand_ok.mpr ⟨decide_eq_true (Nat.le_refl _), Fault.demand_ok.mpr ⟨decide_eq_true rfl, rfl⟩⟩⟩

/-- A value when there are bytes, and none when there are not. -/
def orNothing (c : Codec α) : Whole (Option α) where
  write
    | none => .ok .empty
    | some a => do
      let own ← c.write a
      Fault.demand (own.size ≠ 0) .empty (.ok own)
  read bytes pos stop := if pos = stop then .ok none else some <$> c.whole.read bytes pos stop
  read_iff {a bytes pos stop} le size := by
    have here : (bytes.extract pos stop).size = stop - pos := by rw [ByteArray.size_extract]; omega
    cases a with
    | none =>
      constructor
      · intro h
        split at h
        · rename_i same
          rw [same, ByteArray.extract_same]
        · cases read : c.whole.read bytes pos stop <;> rw [read] at h <;> cases h
      · intro h
        have := congrArg ByteArray.size (Except.ok.inj h)
        rw [here, ByteArray.size_empty] at this
        exact ite_eq_left (by omega)
    | some a =>
      constructor
      · intro h
        split at h
        · cases h
        · cases read : c.whole.read bytes pos stop with
          | error => rw [read] at h; cases h
          | ok =>
            rw [read] at h
            cases h
            exact bind_ok.mpr ⟨_, (c.whole.read_iff le size).mp read, Fault.demand_ok.mpr ⟨decide_eq_true (by omega), rfl⟩⟩
      · intro h
        obtain ⟨_, write, h⟩ := bind_ok.mp h
        obtain ⟨some', h⟩ := Fault.demand_ok.mp h
        cases h
        have some' : (bytes.extract pos stop).size ≠ 0 := of_decide_eq_true some'
        rw [ite_eq_right (by omega), (c.whole.read_iff le size).mpr write]
        rfl

/-- One value and then another one in all the bytes behind it, whose form can depend on the first. -/
def andAll (c : Codec α) (d : α → Whole β) : Whole (α × β) where
  write p := do
    let first ← c.write p.1
    let second ← (d p.1).write p.2
    return first ++ second
  read bytes pos stop := do
    let (a, middle) ← c.read bytes pos
    Fault.demand (pos := pos) (middle ≤ stop) .short do
      let b ← (d a).read bytes middle stop
      return (a, b)
  read_iff {p bytes pos stop} le size := by
    constructor
    · intro h
      obtain ⟨⟨a, middle⟩, one, h⟩ := bind_ok.mp h
      obtain ⟨room, h⟩ := Fault.demand_ok.mp h
      obtain ⟨b, two, h⟩ := bind_ok.mp h
      cases h
      have room : middle ≤ stop := of_decide_eq_true room
      obtain ⟨le', _, first⟩ := c.write_read one
      refine bind_ok.mpr ⟨_, first, bind_ok.mpr ⟨_, ((d a).read_iff room size).mp two, congrArg Except.ok ?_⟩⟩
      exact extract_join le' room
    · intro h
      obtain ⟨first, hc, h⟩ := bind_ok.mp h
      obtain ⟨second, hd, h⟩ := bind_ok.mp h
      obtain ⟨room, one, two⟩ := extract_of_append le size (Except.ok.inj h)
      refine bind_ok.mpr ⟨_, c.read_part (Nat.le_add_right ..) (Nat.le_trans room size) (by rw [← one]; exact hc), ?_⟩
      refine Fault.demand_ok.mpr ⟨decide_eq_true room, bind_ok.mpr ⟨p.2, ((d p.1).read_iff room size).mpr ?_, rfl⟩⟩
      rw [← two]
      exact hd

/-- What all of some bytes are. -/
def parse (c : Codec α) (bytes : Bytes) : Except Fault α := c.whole.read bytes 0 bytes.size

end Codec

namespace Whole

variable {α β : Type}

/-- What all of some bytes are. -/
def parse (w : Whole α) (bytes : Bytes) : Except Fault α := w.read bytes 0 bytes.size

theorem parse_iff (w : Whole α) {a : α} {bytes : Bytes} : w.parse bytes = .ok a ↔ w.write a = .ok bytes := by
  rw [parse, w.read_iff (Nat.zero_le _) (Nat.le_refl _), ByteArray.extract_zero_size]

/-- All the bytes, whatever they are. -/
def rest : Whole Bytes where
  write := .ok
  read bytes pos stop := .ok (bytes.extract pos stop)
  read_iff _ _ := by simp [eq_comm]

/-- What is wrong in it is said to be in this field. -/
def called (name : String) (w : Whole α) : Whole α where
  write a := Fault.within name (w.write a)
  read bytes pos stop := Fault.within name (w.read bytes pos stop)
  read_iff le size := by rw [Fault.within_ok, Fault.within_ok, w.read_iff le size]

/-- The same values in another form: `to` gives it, and `from?` goes back where there is a way. -/
def map (w : Whole α) (to : α → β) (from? : β → Option α)
    (h : ∀ a b, from? b = some a → to a = b := by intro _ b h; cases b <;> cases h <;> rfl)
    (h' : ∀ a own, w.write a = .ok own → from? (to a) = some a := by intros; rfl) : Whole β where
  write b := match from? b with
    | some a => w.write a
    | none => .error { wrong := .value }
  read bytes pos stop := to <$> w.read bytes pos stop
  read_iff {b bytes pos stop} le size := by
    constructor
    · intro hb
      cases read : w.read bytes pos stop with
      | error => rw [read] at hb; cases hb
      | ok a =>
        rw [read] at hb
        cases hb
        have write := (w.read_iff le size).mp read
        simp only [h' a _ write, write]
    · intro hb
      cases ha : from? b with
      | none => simp [ha] at hb
      | some a =>
        simp only [ha] at hb
        rw [(w.read_iff le size).mpr hb]
        exact congrArg Except.ok (h a b ha)

/-- The same values in another form, for each of which there is one. -/
def as (w : Whole α) (to : α → β) (from' : β → α) (h : ∀ b, to (from' b) = b := by intro; rfl)
    (h' : ∀ a, from' (to a) = a := by intro; rfl) : Whole β :=
  w.map to (some ∘ from') (fun _ b own => by cases own; exact h b) (fun a _ _ => congrArg some (h' a))

/-- Only the values that are right. -/
def only (w : Whole α) (isRight : α → Bool) (wrong : Wrong) : Whole α where
  write a := Fault.demand (isRight a) wrong (w.write a)
  read bytes pos stop := do
    let a ← w.read bytes pos stop
    Fault.demand (isRight a) wrong (.ok a) pos
  read_iff {a bytes pos stop} le size := by
    constructor
    · intro h
      obtain ⟨a, read, h⟩ := bind_ok.mp h
      obtain ⟨right, h⟩ := Fault.demand_ok.mp h
      cases h
      exact Fault.demand_ok.mpr ⟨right, (w.read_iff le size).mp read⟩
    · intro h
      obtain ⟨right, write⟩ := Fault.demand_ok.mp h
      exact bind_ok.mpr ⟨a, (w.read_iff le size).mpr write, Fault.demand_ok.mpr ⟨right, rfl⟩⟩

/-- The values without the fields that the others determine, as `Codec.without` has them. -/
def without {δ : Type} [DecidableEq δ] (w : Whole α) (to : α → β) (all : β → α) (determined : α → δ)
    (h' : ∀ a, determined (all (to a)) = determined a → all (to a) = a) (h : ∀ b, to (all b) = b := by intro; rfl) : Whole β where
  write := w.write ∘ all
  read bytes pos stop := do
    let a ← w.read bytes pos stop
    Fault.demand (determined (all (to a)) = determined a) .length (.ok (to a)) pos
  read_iff {b bytes pos stop} le size := by
    constructor
    · intro hb
      obtain ⟨a, read, hb⟩ := bind_ok.mp hb
      obtain ⟨same, hb⟩ := Fault.demand_ok.mp hb
      cases hb
      rw [Function.comp_apply, h' a (of_decide_eq_true same)]
      exact (w.read_iff le size).mp read
    · intro hb
      refine bind_ok.mpr ⟨_, (w.read_iff le size).mpr hb, Fault.demand_ok.mpr ⟨decide_eq_true ?_, ?_⟩⟩
      · rw [h]
      · rw [h]

/-- Nothing can stand here. -/
def never (wrong : Wrong) : Whole α where
  write _ := .error { wrong }
  read _ pos _ := .error { wrong, pos }
  read_iff _ _ := by simp

/-- What stands before the last bytes, and these, `n` of them. -/
def ending (w : Whole α) (n : Nat) (last : Whole β) : Whole (α × β) where
  write p := do
    let first ← w.write p.1
    let second ← last.write p.2
    Fault.demand (second.size = n) .length (.ok (first ++ second))
  read bytes pos stop := Fault.demand (pos := pos) (pos + n ≤ stop) .short do
    let a ← w.read bytes pos (stop - n)
    let b ← last.read bytes (stop - n) stop
    return (a, b)
  read_iff {p bytes pos stop} le size := by
    constructor
    · intro h
      obtain ⟨room, h⟩ := Fault.demand_ok.mp h
      obtain ⟨a, one, h⟩ := bind_ok.mp h
      obtain ⟨b, two, h⟩ := bind_ok.mp h
      cases h
      have room : pos + n ≤ stop := of_decide_eq_true room
      refine bind_ok.mpr ⟨_, (w.read_iff (by omega) (by omega)).mp one,
        bind_ok.mpr ⟨_, (last.read_iff (Nat.sub_le ..) size).mp two, Fault.demand_ok.mpr ⟨decide_eq_true ?_, ?_⟩⟩⟩
      · rw [ByteArray.size_extract]
        omega
      · rw [extract_join (by omega) (Nat.sub_le ..)]
    · intro h
      obtain ⟨first, one, h⟩ := bind_ok.mp h
      obtain ⟨second, two, h⟩ := bind_ok.mp h
      obtain ⟨same, h⟩ := Fault.demand_ok.mp h
      have same : second.size = n := of_decide_eq_true same
      have h : first ++ second = bytes.extract pos stop := Except.ok.inj h
      have sizes := congrArg ByteArray.size h
      rw [ByteArray.size_append, ByteArray.size_extract, Nat.min_eq_left size] at sizes
      obtain ⟨room, own, rest⟩ := extract_of_append le size h
      have here : pos + first.size = stop - n := by omega
      rw [here] at own rest
      refine Fault.demand_ok.mpr ⟨decide_eq_true (by omega), bind_ok.mpr ⟨p.1, (w.read_iff (by omega) (by omega)).mpr ?_,
        bind_ok.mpr ⟨p.2, (last.read_iff (Nat.sub_le ..) size).mpr ?_, rfl⟩⟩⟩
      · rw [← own]
        exact one
      · rw [← rest]
        exact two

/-- A value in as many bytes as this: "T' occupies n bytes in the data stream, where n is a multiple of the size of T. The
length of the vector is not included in the encoded stream" (RFC 9846, 3.4). -/
def sized (w : Whole α) (n : Nat) : Codec α where
  write a := do
    let own ← w.write a
    Fault.demand (own.size = n) .length (.ok own)
  read bytes pos := Fault.demand (pos := pos) (pos + n ≤ bytes.size) .short do
    let a ← w.read bytes pos (pos + n)
    return (a, pos + n)
  read_write {a own} h before after := by
    obtain ⟨own, write, h⟩ := bind_ok.mp h
    obtain ⟨size, h⟩ := Fault.demand_ok.mp h
    cases h
    cases of_decide_eq_true size
    have room : before.size + own.size ≤ (before ++ own ++ after).size := by simp only [ByteArray.size_append]; omega
    refine Fault.demand_ok.mpr ⟨decide_eq_true room, bind_ok.mpr ⟨a, (w.read_iff (Nat.le_add_right ..) room).mpr ?_, rfl⟩⟩
    rw [extract_middle]
    exact write
  write_read {bytes pos next a} h := by
    obtain ⟨room, h⟩ := Fault.demand_ok.mp h
    obtain ⟨a, read, h⟩ := bind_ok.mp h
    cases h
    have room : pos + n ≤ bytes.size := of_decide_eq_true room
    refine ⟨Nat.le_add_right .., room, bind_ok.mpr ⟨_, (w.read_iff (Nat.le_add_right ..) room).mp read, ?_⟩⟩
    refine Fault.demand_ok.mpr ⟨decide_eq_true ?_, rfl⟩
    rw [ByteArray.size_extract]
    omega

/-- A value behind the number of its bytes, which itself has `n` bytes, and which is at least `least` and at most `most`: "the
actual length precedes the vector's contents in the byte stream. The length will be in the form of a number consuming as many
bytes as required to hold the vector's specified maximum (ceiling) length" (RFC 9846, 3.4). -/
def counted (w : Whole α) (n least most : Nat) : Codec α where
  write a := do
    let own ← w.write a
    Fault.demand (least ≤ own.size ∧ own.size ≤ most) .length do
      let count ← (Codec.number n).write own.size
      return count ++ own
  read bytes pos := do
    let (count, start) ← (Codec.number n).read bytes pos
    Fault.demand (least ≤ count ∧ count ≤ most) .length ((w.sized count).read bytes start) pos
  read_write {a own} h before after := by
    obtain ⟨own, write, h⟩ := bind_ok.mp h
    obtain ⟨right, h⟩ := Fault.demand_ok.mp h
    obtain ⟨count, hn, h⟩ := bind_ok.mp h
    cases h
    have one := (Codec.number n).read_write hn before (own ++ after)
    have sized : (w.sized own.size).write a = .ok own :=
      bind_ok.mpr ⟨own, write, Fault.demand_ok.mpr ⟨decide_eq_true rfl, rfl⟩⟩
    have two := (w.sized own.size).read_write sized (before ++ count) after
    simp only [ByteArray.size_append, ByteArray.append_assoc] at one two ⊢
    refine bind_ok.mpr ⟨_, one, Fault.demand_ok.mpr ⟨right, ?_⟩⟩
    rw [two, Nat.add_assoc]
  write_read {bytes pos next a} h := by
    obtain ⟨⟨count, start⟩, one, h⟩ := bind_ok.mp h
    obtain ⟨right, h⟩ := Fault.demand_ok.mp h
    obtain ⟨le, _, first⟩ := (Codec.number n).write_read one
    obtain ⟨le', size, second⟩ := (w.sized count).write_read h
    obtain ⟨own, write, second⟩ := bind_ok.mp second
    obtain ⟨here, second⟩ := Fault.demand_ok.mp second
    cases second
    cases of_decide_eq_true here
    refine ⟨Nat.le_trans le le', size, bind_ok.mpr ⟨_, write, Fault.demand_ok.mpr ⟨right, bind_ok.mpr ⟨_, first, ?_⟩⟩⟩⟩
    exact congrArg Except.ok (extract_join le le')

end Whole

/-- spec 069 FR2, spec 069 FR23: what is written is read back, and only what would be written is read. This is so for everything
that is written by one of the notations here, for each of their pieces brings its proof. -/
theorem codecs_round_trip {α : Type} (c : Codec α) (a : α) (bytes : Bytes) :
    c.write a = .ok bytes ↔ c.parse bytes = .ok a :=
  c.whole.parse_iff.symm

/-- spec 069 FR2, spec 069 FR23: the same for what goes to the end of its bytes, as many packets do. -/
theorem wholes_round_trip {α : Type} (w : Whole α) (a : α) (bytes : Bytes) :
    w.write a = .ok bytes ↔ w.parse bytes = .ok a :=
  w.parse_iff.symm

/-- spec 069 FR2: two values are never written as the same bytes. -/
theorem Codec.write_injective {α : Type} (c : Codec α) {a b : α} {bytes : Bytes} (ha : c.write a = .ok bytes)
    (hb : c.write b = .ok bytes) : a = b := by
  have ha := (codecs_round_trip c a bytes).mp ha
  rw [(codecs_round_trip c b bytes).mp hb] at ha
  cases ha
  rfl

end Net
