import Net.Http.Message
import Net.Wire.Codec

/-!
# Names of domains

A name is "a sequence of labels" (RFC 1035, 3.1), each of them bytes. This has how one is written where nothing else of a message is around
it, without the pointers that take the place of labels said before (see RFC 1035, 4.1.4), and how a person writes it, with dots.
-/

namespace Net.Dns

open Net.Http (lower)

/-- The labels of a name: "The domain name of a node is the list of the labels on the path from the node to the root of the tree", "from
the most specific (lowest, farthest from the root) to the least specific (highest, closest to the root)" (RFC 1034, 3.1). The one of the
root, which has no bytes, is not written down here. -/
abbrev Name := List Bytes

/-- The root of all domains: "One label is reserved, and that is the null (i.e., zero length) label used for the root" (RFC 1034, 3.1). -/
def root : Name := []

/-- How many bytes a name has where it is written: "the total number of octets that represent a domain name (i.e., the sum of all label
octets and label lengths)" (RFC 1034, 3.1), with the zero at its end. -/
def Name.size (own : Name) : Nat :=
  own.foldl (fun n label => n + label.size + 1) 1

/-- Whether they are a name: "The length of any one label is limited to between 1 and 63 octets. A full domain name is limited to 255 octets
(including the separators)", and "[t]hose restrictions aside, any binary string whatever can be used as the label of any resource record"
(RFC 2181, 11). -/
def Name.isValid (own : Name) : Bool :=
  own.all (fun label => 0 < label.size && label.size < 64) && own.size ≤ 255

/-- Whether two names are the same: "all comparisons between character strings (e.g., labels, domain names, etc.) are done in a
case-insensitive manner" (RFC 1035, 2.3.3), "assuming ASCII with zero parity. Non-alphabetic codes must match exactly" (RFC 1035, 3.1), those
of letters in other character sets among them (RFC 4343, 3). Each name keeps the case that it came with (RFC 1034, 3.1; RFC 4343, 4). -/
def Name.isSame (a b : Name) : Bool :=
  a.map lower == b.map lower

/-- Whether a name is in a domain, or is its name: "This relationship can be tested by seeing if the subdomain's name ends with the
containing domain's name" (RFC 1034, 3.1). -/
def Name.isIn (own domain : Name) : Bool :=
  (domain.map lower).isSuffixOf (own.map lower)

/-! ## As bytes -/

/-- No label behind the one that ends a name. -/
def noLabel : Codec Name :=
  Codec.nothing.map (fun _ => []) (fun | [] => some () | _ => none) (fun _ b h => by cases b <;> simp at h ⊢) (fun _ _ _ => rfl)

/-- A label and those behind it, `more`, up to the one that ends them: "Each label is represented as a one octet length field followed by
that number of octets. Since every domain name ends with the null label of the root, a domain name is terminated by a length byte of zero.
The high order two bits of every length octet must be zero, and the remaining six bits of the length field limit the label to 63 octets or
less" (RFC 1035, 3.1). -/
def nextLabel (more : Codec Name) : Codec Name :=
  ((Whole.rest.counted 1 0 63).and fun label => if label.size = 0 then noLabel else more).map
    (fun (label, more) => if label.size = 0 then [] else label :: more)
    (fun | [] => some (.empty, []) | label :: more => if label.size = 0 then none else some (label, more))
    (fun a b h => by
      cases b with
      | nil => cases h; rfl
      | cons label more =>
        by_cases isNone : label.size = 0
        · simp [isNone] at h
        · simp only [isNone, ite_false, Option.some.injEq] at h
          subst h
          simp [isNone])
    (fun (label, more) own h => by
      obtain ⟨_, _, h⟩ := bind_ok.mp h
      obtain ⟨_, behind, _⟩ := bind_ok.mp h
      by_cases isNone : label.size = 0
      · cases more with
        | nil => simp [ByteArray.size_eq_zero_iff.mp isNone]
        | cons => simp [isNone, noLabel, Codec.map] at behind
      · simp [isNone])

/-- As many labels as this at most, with the one that ends them. -/
def labels : Nat → Codec Name
  | 0 => .never .length
  | n + 1 => nextLabel (labels n)

/-- A name without a pointer in it, and no longer than one may be: 255 bytes have room for 127 labels and the zero behind them. -/
def Name.codec : Codec Name :=
  (labels 128).only Name.isValid .length

/-! ## As text -/

/-- Characters that are something else than a part of a label in a file of a zone, the dot first (see RFC 1035, 5.1). -/
def special : List UInt8 := [0x2e, 0x22, 0x24, 0x28, 0x29, 0x3b, 0x40, 0x5c]

/-- A byte of a label as a person reads it: "an escape is needed for the byte value for period (0x2E, ".") and all octet values outside of
the inclusive range from 0x21 ("!") to 0x7E ("~")", and "[o]ne typographic convention for octets that do not correspond to an ASCII printing
graphic is to use a back-slash followed by the value of the octet as an unsigned integer represented by exactly three decimal digits"
(RFC 4343, 2.1). One of those that are `special` has a back-slash before it. -/
def writeByte (b : UInt8) : List UInt8 :=
  if b ≤ 0x20 || 0x7f ≤ b then [0x5c, 0x30 + b / 100, 0x30 + b / 10 % 10, 0x30 + b % 10]
  else if special.contains b then [0x5c, b]
  else [b]

/-- A name as a person reads it: "the length of each label is omitted and the labels are separated by dots ("."). Since a complete domain
name ends with the root label, this leads to a printed form which ends in a dot" (RFC 1034, 3.1). "The zero length full name is defined as
representing the root of the DNS tree, and is typically written and displayed as "."" (RFC 2181, 11). -/
def Name.write (own : Name) : Bytes :=
  if own.isEmpty then ⟨#[0x2e]⟩ else ⟨(own.flatMap fun label => label.data.toList.flatMap writeByte ++ [0x2e]).toArray⟩

/-- What a reader of such a text has: the labels that have ended, and the bytes of the one that it is in. -/
structure Reading where
  labels : Name := []
  label : List UInt8 := []
  /-- Behind a back-slash, the number that its digits are so far, and how many there were. -/
  escape : Option (Nat × Nat) := none

def isDigit (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x39

/-- One more byte of the text. Behind a back-slash stands another character than a digit, or a number of three digits: one "followed by only
one or two decimal digits is undefined", and one "followed by four decimal digits produces two octets, the first octet having the value of
the first three digits considered as a decimal number, and the second octet being the character code for the fourth decimal digit"
(RFC 4343, 2.1). -/
def Reading.step (own : Reading) (b : UInt8) : Option Reading :=
  match own.escape with
  | some (value, digits) =>
    if isDigit b then
      let value := 10 * value + (b.toNat - 0x30)
      if digits < 2 then some { own with escape := some (value, digits + 1) }
      else if value < 256 then some { own with label := own.label ++ [UInt8.ofNat value], escape := none }
      else none
    else if digits = 0 then some { own with label := own.label ++ [b], escape := none }
    else none
  | none =>
    if b = 0x5c then some { own with escape := some (0, 0) }
    else if b = 0x2e then some { labels := own.labels ++ [⟨own.label.toArray⟩] }
    else if 0x20 < b && b < 0x7f then some { own with label := own.label ++ [b] }
    else none

/-- The name that a text is. One without a dot at its end is completed with the root: "The most common interpretation uses the root "." as
either the single origin or as one of the members of the search list, so a multi-label relative name is often one where the trailing dot has
been omitted to save typing" (RFC 1034, 3.1). -/
def Name.read? (own : Bytes) : Option Name := do
  let read ← own.data.toList.foldlM Reading.step {}
  let name : Name :=
    if !read.label.isEmpty then read.labels ++ [⟨read.label.toArray⟩] else if read.labels == [.empty] then root else read.labels
  if read.escape.isNone && name.isValid then some name else none

/-! ### Every name is read back -/

/-- The digit of a number below 10, and what a reader makes of it. -/
private theorem digit_of (n : UInt8) (h : n.toNat < 10) : isDigit (0x30 + n) = true ∧ (0x30 + n).toNat - 0x30 = n.toNat := by
  have : (0x30 + n).toNat = 0x30 + n.toNat := by
    rw [UInt8.toNat_add]
    exact Nat.mod_eq_of_lt (by simp; omega)
  refine ⟨?_, by omega⟩
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, this]
  exact ⟨by simp, by simp; omega⟩

private theorem read_number (labels : Name) (label : List UInt8) (b : UInt8) :
    [0x5c, 0x30 + b / 100, 0x30 + b / 10 % 10, 0x30 + b % 10].foldlM Reading.step { labels, label } =
      some { labels, label := label ++ [b] } := by
  have isByte := b.toNat_lt
  have hundreds : (b / 100).toNat = b.toNat / 100 := by simp
  have tens : (b / 10 % 10).toNat = b.toNat / 10 % 10 := by simp
  have ones : (b % 10).toNat = b.toNat % 10 := by simp
  obtain ⟨one, isOne⟩ := digit_of (b / 100) (by omega)
  obtain ⟨two, isTwo⟩ := digit_of (b / 10 % 10) (by omega)
  obtain ⟨three, isThree⟩ := digit_of (b % 10) (by omega)
  rw [hundreds] at isOne
  rw [tens] at isTwo
  rw [ones] at isThree
  have whole : 10 * (10 * (10 * 0 + b.toNat / 100) + b.toNat / 10 % 10) + b.toNat % 10 = b.toNat := by omega
  have first : Reading.step { labels, label } 0x5c = some { labels, label, escape := some (0, 0) } := by simp [Reading.step]
  have second : Reading.step { labels, label, escape := some (0, 0) } (0x30 + b / 100) =
      some { labels, label, escape := some (10 * 0 + b.toNat / 100, 1) } := by simp only [Reading.step, one, isOne]; rfl
  have third (n : Nat) : Reading.step { labels, label, escape := some (n, 1) } (0x30 + b / 10 % 10) =
      some { labels, label, escape := some (10 * n + b.toNat / 10 % 10, 2) } := by simp only [Reading.step, two, isTwo]; rfl
  have last : Reading.step { labels, label, escape := some (10 * (10 * 0 + b.toNat / 100) + b.toNat / 10 % 10, 2) } (0x30 + b % 10) =
      some { labels, label := label ++ [b] } := by
    simp only [Reading.step, three, isThree, whole, UInt8.ofNat_toNat]
    simp [isByte]
  simp only [List.foldlM_cons, List.foldlM_nil, first, second, third, last, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

private theorem read_byte (own : Reading) (h : own.escape = none) (b : UInt8) :
    (writeByte b).foldlM Reading.step own = some { own with label := own.label ++ [b] } := by
  obtain ⟨labels, label, escape⟩ := own
  subst h
  rw [writeByte]
  split
  · exact read_number labels label b
  · split
    · rename_i isSpecial
      have : isDigit b = false := by
        have : ∀ b ∈ special, isDigit b = false := by decide
        exact this b (by simpa using isSpecial)
      simp [Reading.step, this]
    · rename_i isPlain isOther
      have isNot (c : UInt8) (h : c ∈ special) : b ≠ c := fun isSame => isOther (by simpa [isSame] using h)
      have : 0x20 < b ∧ b < 0x7f := by simpa using isPlain
      simp [Reading.step, isNot 0x5c (by decide), isNot 0x2e (by decide), this]

private theorem read_label (own : Reading) (h : own.escape = none) (label : List UInt8) :
    (label.flatMap writeByte).foldlM Reading.step own = some { own with label := own.label ++ label } := by
  induction label generalizing own with
  | nil => simp
  | cons b more step =>
    rw [List.flatMap_cons, List.foldlM_append, read_byte own h]
    simpa using step { own with label := own.label ++ [b] } h

private theorem read_labels (before own : Name) :
    (own.flatMap fun label => label.data.toList.flatMap writeByte ++ [0x2e]).foldlM Reading.step { labels := before } =
      some { labels := before ++ own } := by
  induction own generalizing before with
  | nil => simp
  | cons label more step =>
    rw [List.flatMap_cons, List.foldlM_append, List.foldlM_append, read_label _ rfl]
    simpa [Reading.step] using step (before ++ [label])

/-- spec 069 FR2, FR23: every name is read back from its text, whatever bytes its labels have. -/
theorem Name.read_write (own : Name) (h : own.isValid) : Name.read? own.write = some own := by
  cases own with
  | nil => rfl
  | cons label more =>
    have isSome : label.size ≠ 0 := by
      simp [Name.isValid] at h
      omega
    have isOther : (label :: more == [ByteArray.empty]) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, List.cons.injEq, not_and]
      exact fun isNone => absurd (by simp [isNone]) isSome
    have isRead := read_labels [] (label :: more)
    simp only [List.nil_append] at isRead
    simp only [Name.read?, Name.write, List.isEmpty_cons, Bool.false_eq_true, ite_false, isRead, Option.bind_eq_bind, Option.bind_some,
      List.isEmpty_nil, Bool.not_true, isOther, h, Option.isNone_none, Bool.true_and, ite_true]

end Net.Dns
