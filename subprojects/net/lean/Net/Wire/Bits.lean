import Net.Wire.Codec

/-!
# Fields that are parts of a byte

Many headers have fields of a few bits, which together fill one or more bytes: the first byte of a packet of QUIC, the flags of a
frame of HTTP/2, the second line of a message of DNS. They are read as one number and taken apart, the field with the most
significant bits first: "Fields are placed starting from the high-order bits of each byte" (RFC 9000, 1.3; RFC 8999, 4).
-/

namespace Net

/-- How the values of a type are written as `n` bits, which are a number below 2^n, with the proofs that what is written is read back
and that nothing else is read. -/
structure Bits (n : Nat) (α : Type) where
  /-- The bits of a value, or what is wrong with it. -/
  write : α → Except Fault Nat
  /-- The value that has these bits. -/
  read : Nat → Except Fault α
  write_lt {a : α} {bits : Nat} (h : write a = .ok bits) : bits < 2 ^ n
  read_iff {a : α} {bits : Nat} (h : bits < 2 ^ n) : read bits = .ok a ↔ write a = .ok bits

namespace Bits

variable {α β : Type} {m n : Nat}

/-- A number. -/
def number (n : Nat) : Bits n Nat where
  write a := Fault.demand (a < 2 ^ n) .value (.ok a)
  read := .ok
  write_lt h := by
    obtain ⟨lt, h⟩ := Fault.demand_ok.mp h
    cases h
    exact of_decide_eq_true lt
  read_iff {a bits} lt := by
    constructor
    · intro h
      cases h
      exact Fault.demand_ok.mpr ⟨decide_eq_true lt, rfl⟩
    · exact fun h => (Fault.demand_ok.mp h).2.symm

/-- One bit. -/
def flag : Bits 1 Bool where
  write a := .ok a.toNat
  read bits := .ok (bits == 1)
  write_lt {a _} h := by cases h; cases a <;> decide
  read_iff {a bits} lt := by
    match bits, lt with
    | 0, _ => cases a <;> simp
    | 1, _ => cases a <;> simp

/-- The same bits as another type, where there is one value for each. -/
def as (b : Bits n α) (to : α → β) (from' : β → α) (h : ∀ b, to (from' b) = b := by intro; rfl)
    (h' : ∀ a, from' (to a) = a := by intro; rfl) : Bits n β where
  write := b.write ∘ from'
  read bits := to <$> b.read bits
  write_lt h := b.write_lt h
  read_iff {a bits} lt := by
    constructor
    · intro own
      cases read : b.read bits with
      | error => rw [read] at own; cases own
      | ok =>
        rw [read] at own
        cases own
        rw [Function.comp_apply, h']
        exact (b.read_iff lt).mp read
    · intro own
      rw [(b.read_iff lt).mpr own]
      exact congrArg Except.ok (h a)

/-- Only the values that are right. -/
def only (b : Bits n α) (isRight : α → Bool) (wrong : Wrong) : Bits n α where
  write a := Fault.demand (isRight a) wrong (b.write a)
  read bits := do
    let a ← b.read bits
    Fault.demand (isRight a) wrong (.ok a)
  write_lt h := b.write_lt (Fault.demand_ok.mp h).2
  read_iff {a bits} lt := by
    constructor
    · intro h
      obtain ⟨a, read, h⟩ := bind_ok.mp h
      obtain ⟨right, h⟩ := Fault.demand_ok.mp h
      cases h
      exact Fault.demand_ok.mpr ⟨right, (b.read_iff lt).mp read⟩
    · intro h
      obtain ⟨right, write⟩ := Fault.demand_ok.mp h
      exact bind_ok.mpr ⟨a, (b.read_iff lt).mpr write, Fault.demand_ok.mpr ⟨right, rfl⟩⟩

/-- A field that always has this value, and so says nothing. [RFC 8999: 4/9; RFC 9000: 1.3/11] -/
def constant [BEq α] [LawfulBEq α] (b : Bits n α) (value : α) : Bits n Unit where
  write _ := b.write value
  read bits := do
    let a ← b.read bits
    Fault.demand (a == value) .value (.ok ())
  write_lt h := b.write_lt h
  read_iff {_ bits} lt := by
    constructor
    · intro h
      obtain ⟨a, read, h⟩ := bind_ok.mp h
      obtain ⟨same, _⟩ := Fault.demand_ok.mp h
      cases eq_of_beq same
      exact (b.read_iff lt).mp read
    · intro h
      exact bind_ok.mpr ⟨value, (b.read_iff lt).mpr h, Fault.demand_ok.mpr ⟨beq_self_eq_true value, rfl⟩⟩

/-- What is wrong in it is said to be in this field. -/
def called (name : String) (b : Bits n α) : Bits n α where
  write a := Fault.within name (b.write a)
  read bits := Fault.within name (b.read bits)
  write_lt h := b.write_lt (Fault.within_ok.mp h)
  read_iff lt := by rw [Fault.within_ok, Fault.within_ok]; exact b.read_iff lt

/-- A field and the one behind it. -/
def and (x : Bits m α) (y : Bits n β) : Bits (m + n) (α × β) where
  write p := do
    let high ← x.write p.1
    let low ← y.write p.2
    return high * 2 ^ n + low
  read bits := do
    let a ← x.read (bits / 2 ^ n)
    let b ← y.read (bits % 2 ^ n)
    return (a, b)
  write_lt h := by
    obtain ⟨high, hx, h⟩ := bind_ok.mp h
    obtain ⟨low, hy, h⟩ := bind_ok.mp h
    cases h
    have := x.write_lt hx
    have := y.write_lt hy
    calc high * 2 ^ n + low < high * 2 ^ n + 2 ^ n := by omega
      _ = (high + 1) * 2 ^ n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (m + n) := (Nat.pow_add ..).symm
  read_iff {p bits} lt := by
    have pos : 0 < 2 ^ n := Nat.two_pow_pos n
    have high : bits / 2 ^ n < 2 ^ m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, ← Nat.pow_add])
    have low : bits % 2 ^ n < 2 ^ n := Nat.mod_lt _ pos
    constructor
    · intro h
      obtain ⟨a, hx, h⟩ := bind_ok.mp h
      obtain ⟨b, hy, h⟩ := bind_ok.mp h
      cases h
      refine bind_ok.mpr ⟨_, (x.read_iff high).mp hx, bind_ok.mpr ⟨_, (y.read_iff low).mp hy, congrArg Except.ok ?_⟩⟩
      rw [Nat.mul_comm]
      exact Nat.div_add_mod ..
    · intro h
      obtain ⟨a, hx, h⟩ := bind_ok.mp h
      obtain ⟨b, hy, h⟩ := bind_ok.mp h
      cases h
      have := y.write_lt hy
      have div : (a * 2 ^ n + b) / 2 ^ n = a := by
        rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt this, Nat.add_zero]
      have mod : (a * 2 ^ n + b) % 2 ^ n = b := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt this]
      refine bind_ok.mpr ⟨p.1, (x.read_iff high).mpr (by rw [div]; exact hx), ?_⟩
      exact bind_ok.mpr ⟨p.2, (y.read_iff low).mpr (by rw [mod]; exact hy), rfl⟩

/-- The bits of a number that `c` writes. -/
def on (b : Bits n α) (c : Codec Nat) : Codec α where
  write a := do
    let bits ← b.write a
    c.write bits
  read bytes pos := do
    let (bits, next) ← c.read bytes pos
    Fault.demand (pos := pos) (bits < 2 ^ n) .value do
      let a ← Fault.at pos (b.read bits)
      return (a, next)
  read_write {a own} hw before after := by
    obtain ⟨bits, one, two⟩ := bind_ok.mp hw
    have lt := b.write_lt one
    exact bind_ok.mpr ⟨_, c.read_write two before after,
      Fault.demand_ok.mpr ⟨decide_eq_true lt, bind_ok.mpr ⟨a, Fault.at_ok.mpr ((b.read_iff lt).mpr one), rfl⟩⟩⟩
  write_read {bytes pos next a} hr := by
    obtain ⟨⟨bits, _⟩, one, hr⟩ := bind_ok.mp hr
    obtain ⟨lt, hr⟩ := Fault.demand_ok.mp hr
    obtain ⟨a, two, hr⟩ := bind_ok.mp hr
    cases hr
    obtain ⟨le, size, write⟩ := c.write_read one
    exact ⟨le, size, bind_ok.mpr ⟨_, (b.read_iff (of_decide_eq_true lt)).mp (Fault.at_ok.mp two), write⟩⟩

end Bits

end Net
