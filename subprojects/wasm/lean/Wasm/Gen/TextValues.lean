import Wasm.Gen.TextLexical

/-!
Generated from `specification/wasm-latest/6.1-text.values.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `idctxt` -/
structure IdCtxt : Type where
  TYPES : List (Option Name)
  TAGS : List (Option Name)
  GLOBALS : List (Option Name)
  MEMS : List (Option Name)
  TABLES : List (Option Name)
  FUNCS : List (Option Name)
  DATAS : List (Option Name)
  ELEMS : List (Option Name)
  LOCALS : List (Option Name)
  LABELS : List (Option Name)
  FIELDS : List (List (Option Name))
  TYPEDEFS : List (Option DefType)
deriving DecidableEq

/-- `+++` of two `idctxt`: field by field. -/
instance : Append IdCtxt where
  append a b := { TYPES := a.TYPES ++ b.TYPES, TAGS := a.TAGS ++ b.TAGS, GLOBALS := a.GLOBALS ++ b.GLOBALS, MEMS := a.MEMS ++ b.MEMS, TABLES := a.TABLES ++ b.TABLES, FUNCS := a.FUNCS ++ b.FUNCS, DATAS := a.DATAS ++ b.DATAS, ELEMS := a.ELEMS ++ b.ELEMS, LOCALS := a.LOCALS ++ b.LOCALS, LABELS := a.LABELS ++ b.LABELS, FIELDS := a.FIELDS ++ b.FIELDS, TYPEDEFS := a.TYPEDEFS ++ b.TYPEDEFS }

def Spec.concat_idctxt : List IdCtxt → IdCtxt
  | [] => { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt }
  | I :: I's => I ++ Spec.concat_idctxt I's
termination_by structural x => x

/-- `|-%:OK` -/
inductive Spec.Idctxt_ok : IdCtxt → Prop where
  | mk {I : IdCtxt} {fieldss : List (List (Option Name))} :
      Spec.disjoint_ (Spec.concatopt_ I.TYPES) = true →
      Spec.disjoint_ (Spec.concatopt_ I.TAGS) = true →
      Spec.disjoint_ (Spec.concatopt_ I.GLOBALS) = true →
      Spec.disjoint_ (Spec.concatopt_ I.MEMS) = true →
      Spec.disjoint_ (Spec.concatopt_ I.TABLES) = true →
      Spec.disjoint_ (Spec.concatopt_ I.FUNCS) = true →
      Spec.disjoint_ (Spec.concatopt_ I.DATAS) = true →
      Spec.disjoint_ (Spec.concatopt_ I.ELEMS) = true →
      Spec.disjoint_ (Spec.concatopt_ I.LOCALS) = true →
      Spec.disjoint_ (Spec.concatopt_ I.LABELS) = true →
      (∀ fields ∈ fieldss, Spec.disjoint_ (Spec.concatopt_ fields) = true) →
      fieldss = I.FIELDS →
      Spec.Idctxt_ok I

/-- `Tidchar` -/
inductive Spec.Tidchar : List Char → Char → Prop where
  | mk {v : Char} :
      0x30 ≤ v.toNat →
      v.toNat ≤ 0x39 →
      Spec.Tidchar [v] v
  | mk_2 {v : Char} :
      0x41 ≤ v.toNat →
      v.toNat ≤ 0x5A →
      Spec.Tidchar [v] v
  | mk_3 {v : Char} :
      0x61 ≤ v.toNat →
      v.toNat ≤ 0x7A →
      Spec.Tidchar [v] v
  | mk_4 {v : Nat} {c : Char} :
      v = 33 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x21] c
  | mk_5 {v : Nat} {c : Char} :
      v = 35 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x23] c
  | mk_6 {v : Nat} {c : Char} :
      v = 36 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x24] c
  | mk_7 {v : Nat} {c : Char} :
      v = 37 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x25] c
  | mk_8 {v : Nat} {c : Char} :
      v = 38 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x26] c
  | mk_9 {v : Nat} {c : Char} :
      v = 39 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x27] c
  | mk_10 {v : Nat} {c : Char} :
      v = 42 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x2A] c
  | mk_11 {v : Nat} {c : Char} :
      v = 43 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x2B] c
  | mk_12 {v : Nat} {c : Char} :
      v = 45 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x2D] c
  | mk_13 {v : Nat} {c : Char} :
      v = 46 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x2E] c
  | mk_14 {v : Nat} {c : Char} :
      v = 47 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x2F] c
  | mk_15 {v : Nat} {c : Char} :
      v = 58 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x3A] c
  | mk_16 {v : Nat} {c : Char} :
      v = 60 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x3C] c
  | mk_17 {v : Nat} {c : Char} :
      v = 61 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x3D] c
  | mk_18 {v : Nat} {c : Char} :
      v = 62 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x3E] c
  | mk_19 {v : Nat} {c : Char} :
      v = 63 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x3F] c
  | mk_20 {v : Nat} {c : Char} :
      v = 64 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x40] c
  | mk_21 {v : Nat} {c : Char} :
      v = 92 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x5C] c
  | mk_22 {v : Nat} {c : Char} :
      v = 94 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x5E] c
  | mk_23 {v : Nat} {c : Char} :
      v = 95 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x5F] c
  | mk_24 {v : Nat} {c : Char} :
      v = 96 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x60] c
  | mk_25 {v : Nat} {c : Char} :
      v = 124 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x7C] c
  | mk_26 {v : Nat} {c : Char} :
      v = 126 →
      Char.mk? v = some c →
      Spec.Tidchar [Char.ofNat 0x7E] c

/-- `Tdigit` -/
inductive Spec.Tdigit : List Char → Nat → Prop where
  | mk :
      Spec.Tdigit [Char.ofNat 0x30] 0
  | mk_2 :
      Spec.Tdigit [Char.ofNat 0x31] 1
  | mk_3 :
      Spec.Tdigit [Char.ofNat 0x32] 2
  | mk_4 :
      Spec.Tdigit [Char.ofNat 0x33] 3
  | mk_5 :
      Spec.Tdigit [Char.ofNat 0x34] 4
  | mk_6 :
      Spec.Tdigit [Char.ofNat 0x35] 5
  | mk_7 :
      Spec.Tdigit [Char.ofNat 0x36] 6
  | mk_8 :
      Spec.Tdigit [Char.ofNat 0x37] 7
  | mk_9 :
      Spec.Tdigit [Char.ofNat 0x38] 8
  | mk_10 :
      Spec.Tdigit [Char.ofNat 0x39] 9

/-- `Thexdigit` -/
inductive Spec.Thexdigit : List Char → Nat → Prop where
  | digit {d : Nat} {bs : List Char} :
      Spec.Tdigit bs d →
      Spec.Thexdigit bs d
  | mk :
      Spec.Thexdigit [Char.ofNat 0x41] 10
  | mk_2 :
      Spec.Thexdigit [Char.ofNat 0x42] 11
  | mk_3 :
      Spec.Thexdigit [Char.ofNat 0x43] 12
  | mk_4 :
      Spec.Thexdigit [Char.ofNat 0x44] 13
  | mk_5 :
      Spec.Thexdigit [Char.ofNat 0x45] 14
  | mk_6 :
      Spec.Thexdigit [Char.ofNat 0x46] 15
  | mk_7 :
      Spec.Thexdigit [Char.ofNat 0x61] 10
  | mk_8 :
      Spec.Thexdigit [Char.ofNat 0x62] 11
  | mk_9 :
      Spec.Thexdigit [Char.ofNat 0x63] 12
  | mk_10 :
      Spec.Thexdigit [Char.ofNat 0x64] 13
  | mk_11 :
      Spec.Thexdigit [Char.ofNat 0x65] 14
  | mk_12 :
      Spec.Thexdigit [Char.ofNat 0x66] 15

/-- `Thexnum` -/
inductive Spec.Thexnum : List Char → Nat → Prop where
  | hexdigit {h : Nat} {bs : List Char} :
      Spec.Thexdigit bs h →
      Spec.Thexnum bs h
  | hexdigit_2 {n h : Nat} {bs : List Char} {k : Nat} {bs_1 : List Char} :
      Spec.Thexnum bs n →
      k ≤ 1 →
      Spec.Thexdigit bs_1 h →
      Spec.Thexnum (bs ++ (List.replicate k "_".toList).flatten ++ bs_1) (16 * n + h)

/-- `Tstringchar` -/
inductive Spec.Tstringchar : List Char → Char → Prop where
  | char {c : Char} {bs : List Char} :
      Spec.Tchar bs c →
      c.toNat ≥ 32 →
      c.toNat ≠ 127 →
      c ≠ Char.ofNat 0x22 →
      c ≠ Char.ofNat 0x5C →
      Spec.Tstringchar bs c
  | mk :
      Spec.Tstringchar "\\t".toList (Char.ofNat 0x09)
  | mk_2 :
      Spec.Tstringchar "\\n".toList (Char.ofNat 0x0A)
  | mk_3 :
      Spec.Tstringchar "\\r".toList (Char.ofNat 0x0D)
  | mk_4 :
      Spec.Tstringchar "\\\"".toList (Char.ofNat 0x22)
  | mk_5 :
      Spec.Tstringchar "\\'".toList (Char.ofNat 0x27)
  | mk_6 :
      Spec.Tstringchar "\\\\".toList (Char.ofNat 0x5C)
  | hexnum {n : Nat} {bs : List Char} {c : Char} :
      Spec.Thexnum bs n →
      n < 55296 ∨ 57344 ≤ n ∧ n < 1114112 →
      Char.mk? n = some c →
      Spec.Tstringchar ("\\u{".toList ++ bs ++ "}".toList) c

/-- `Tstringelem` -/
inductive Spec.Tstringelem : List Char → List Byte → Prop where
  | stringchar {c : Char} {bs : List Char} :
      Spec.Tstringchar bs c →
      Spec.Tstringelem bs (Spec.utf8 [c])
  | hexdigit {h_1 h_2 : Nat} {bs bs_1 : List Char} {c : Byte} :
      Spec.Thexdigit bs h_1 →
      Spec.Thexdigit bs_1 h_2 →
      Byte.mk? (16 * h_1 + h_2) = some c →
      Spec.Tstringelem ("\\".toList ++ bs ++ bs_1) [c]

/-- `Tstring` -/
inductive Spec.Tstring : List Char → List Byte → Prop where
  | mk {bss : List (List Byte)} {bs_1s : List (List Char)} :
      bss.length = bs_1s.length →
      (∀ bs bs_1, (bs, bs_1) ∈ List.zip bss bs_1s → Spec.Tstringelem bs_1 bs) →
      (Spec.concat_ bss).length < 2 ^ 32 →
      Spec.Tstring ("\"".toList ++ bs_1s.flatten ++ "\"".toList) (Spec.concat_ bss)

/-- `Tname` -/
inductive Spec.Tname : List Char → Name → Prop where
  | mk {cs : List Char} {bs : List Byte} {bs_1 : List Char} :
      Spec.Tstring bs_1 bs →
      bs = Spec.utf8 cs →
      Spec.Tname bs_1 cs

/-- `Tid` -/
inductive Spec.Tid : List Char → Name → Prop where
  | idchar {cs : List Char} {bss : List (List Char)} :
      cs ≠ [] →
      cs.length = bss.length →
      (∀ char bs, (char, bs) ∈ List.zip cs bss → Spec.Tidchar bs char) →
      Spec.Tid ("$".toList ++ bss.flatten) cs
  | name {cs bs : List Char} :
      Spec.Tname bs cs →
      cs.length > 0 →
      Spec.Tid ("$".toList ++ bs) cs

/-- `Tkeyword` -/
inductive Spec.Tkeyword : List Char → Prop where
  | mk {b : Char} {bss : List (List Char)} {chars : List Char} :
      0x61 ≤ b.toNat →
      b.toNat ≤ 0x7A →
      bss.length = chars.length →
      (∀ bs char, (bs, char) ∈ List.zip bss chars → Spec.Tidchar bs char) →
      Spec.Tkeyword ([b] ++ bss.flatten)

mutual
/-- `Treserved` -/
inductive Spec.Treserved : List Char → Prop where
  | mk {bss : List (List Char)} :
      bss ≠ [] →
      (∀ bs ∈ bss, Spec.Treserved.or1 bs) →
      Spec.Treserved bss.flatten

/-- Alternatives in `Spec.Treserved` -/
inductive Spec.Treserved.or1 : List Char → Prop where
  | case_1 {bs : List Char} {char : Char} :
      Spec.Tidchar bs char →
      Spec.Treserved.or1 bs
  | case_2 {bs : List Char} {bytes : List Byte} :
      Spec.Tstring bs bytes →
      Spec.Treserved.or1 bs
  | case_3 :
      Spec.Treserved.or1 ",".toList
  | case_4 :
      Spec.Treserved.or1 ";".toList
  | case_5 :
      Spec.Treserved.or1 "[".toList
  | case_6 :
      Spec.Treserved.or1 "]".toList
  | case_7 :
      Spec.Treserved.or1 "{".toList
  | case_8 :
      Spec.Treserved.or1 "}".toList
end

/-- `Ttoken` -/
inductive Spec.Ttoken : List Char → Prop where
  | keyword {bs : List Char} :
      Spec.Tkeyword bs →
      Spec.Ttoken bs
  | uNplain {bs : List Char} :
      Spec.TuNplain bs →
      Spec.Ttoken bs
  | sNplain {bs : List Char} :
      Spec.TsNplain bs →
      Spec.Ttoken bs
  | fNplain {bs : List Char} :
      Spec.TfNplain bs →
      Spec.Ttoken bs
  | string {bs : List Char} {bytes : List Byte} :
      Spec.Tstring bs bytes →
      Spec.Ttoken bs
  | id {bs : List Char} {name : Name} :
      Spec.Tid bs name →
      Spec.Ttoken bs
  | mk :
      Spec.Ttoken [Char.ofNat 0x28]
  | mk_2 :
      Spec.Ttoken [Char.ofNat 0x29]
  | reserved {bs : List Char} :
      Spec.Treserved bs →
      Spec.Ttoken bs

/-- `Tannotid` -/
inductive Spec.Tannotid : List Char → Prop where
  | idchar {bss : List (List Char)} {chars : List Char} :
      bss ≠ [] →
      bss.length = chars.length →
      (∀ bs char, (bs, char) ∈ List.zip bss chars → Spec.Tidchar bs char) →
      Spec.Tannotid bss.flatten
  | name {cs bs : List Char} :
      Spec.Tname bs cs →
      cs.length > 0 →
      Spec.Tannotid bs

mutual
/-- `Tspace` -/
inductive Spec.Tspace : List Char → Prop where
  | mk {bss : List (List Char)} :
      (∀ bs ∈ bss, Spec.Tspace.or1 bs) →
      Spec.Tspace bss.flatten

/-- Alternatives in `Spec.Tspace` -/
inductive Spec.Tspace.or1 : List Char → Prop where
  | case_1 :
      Spec.Tspace.or1 " ".toList
  | case_2 {bs : List Char} :
      Spec.Tformat bs →
      Spec.Tspace.or1 bs
  | case_3 {bs : List Char} :
      Spec.Tcomment bs →
      Spec.Tspace.or1 bs
  | case_4 {bs : List Char} :
      Spec.Tannot bs →
      Spec.Tspace.or1 bs

/-- `Tannot` -/
inductive Spec.Tannot : List Char → Prop where
  | mk {bs : List Char} {bs_1s : List (List Char)} :
      Spec.Tannotid bs →
      (∀ bs_1 ∈ bs_1s, Spec.Tannotitem bs_1) →
      Spec.Tannot ("(@".toList ++ bs ++ bs_1s.flatten ++ ")".toList)

/-- `Tannotitem` -/
inductive Spec.Tannotitem : List Char → Prop where
  | space {bs : List Char} :
      Spec.Tspace bs →
      Spec.Tannotitem bs
  | keyword {bs : List Char} :
      Spec.Tkeyword bs →
      Spec.Tannotitem bs
  | uNplain {bs : List Char} :
      Spec.TuNplain bs →
      Spec.Tannotitem bs
  | sNplain {bs : List Char} :
      Spec.TsNplain bs →
      Spec.Tannotitem bs
  | fNplain {bs : List Char} :
      Spec.TfNplain bs →
      Spec.Tannotitem bs
  | string {bs : List Char} {bytes : List Byte} :
      Spec.Tstring bs bytes →
      Spec.Tannotitem bs
  | id {bs : List Char} {name : Name} :
      Spec.Tid bs name →
      Spec.Tannotitem bs
  | reserved {bs : List Char} :
      Spec.Treserved bs →
      Spec.Tannotitem bs
  | annotitem {bss : List (List Char)} :
      (∀ bs ∈ bss, Spec.Tannotitem bs) →
      Spec.Tannotitem ("(".toList ++ bss.flatten ++ ")".toList)
end

/-- `Tsign` -/
inductive Spec.Tsign : List Char → Int → Prop where
  | mk :
      Spec.Tsign [] (1 : Int)
  | mk_2 :
      Spec.Tsign "+".toList (1 : Int)
  | mk_3 :
      Spec.Tsign "-".toList (-1)

/-- `Tnum` -/
inductive Spec.Tnum : List Char → Nat → Prop where
  | digit {d : Nat} {bs : List Char} :
      Spec.Tdigit bs d →
      Spec.Tnum bs d
  | digit_2 {n d : Nat} {bs : List Char} {k : Nat} {bs_1 : List Char} :
      Spec.Tnum bs n →
      k ≤ 1 →
      Spec.Tdigit bs_1 d →
      Spec.Tnum (bs ++ (List.replicate k "_".toList).flatten ++ bs_1) (10 * n + d)

/-- `TuN` -/
inductive Spec.TuN : (N : Nat) → List Char → uN N → Prop where
  | num {N n : Nat} {bs : List Char} {c : uN N} :
      Spec.Tnum bs n →
      n < 2 ^ N →
      uN.mk? N n = some c →
      Spec.TuN N bs c
  | hexnum {N n : Nat} {bs : List Char} {c : uN N} :
      Spec.Thexnum bs n →
      n < 2 ^ N →
      uN.mk? N n = some c →
      Spec.TuN N ("0x".toList ++ bs) c

/-- `TsN` -/
inductive Spec.TsN : (N : Nat) → List Char → sN N → Prop where
  | mk {N : Nat} {s : Int} {n : uN N} {bs bs_1 : List Char} {c : sN N} :
      Spec.Tsign bs s →
      Spec.TuN N bs_1 n →
      1 ≤ N →
      -((2 ^ (N - 1) : Nat) : Int) ≤ s * (n.toNat : Int) →
      s * (n.toNat : Int) < ((2 ^ (N - 1) : Nat) : Int) →
      sN.mk? N (s * (n.toNat : Int)) = some c →
      Spec.TsN N (bs ++ bs_1) c

/-- `TiN` -/
inductive Spec.TiN : (N : Nat) → List Char → iN N → Prop where
  | uN {N : Nat} {n : uN N} {bs : List Char} :
      Spec.TuN N bs n →
      Spec.TiN N bs n
  | uN_2 {N : Nat} {n : uN N} {bs : List Char} :
      Spec.TuN N bs n →
      Spec.TiN N ("+".toList ++ bs) n
  | sN {N : Nat} {i : sN N} {bs : List Char} {n : Nat} {c : uN N} :
      Spec.TsN N bs i →
      Spec.inv_signed_ N i.toInt = some n →
      uN.mk? N n = some c →
      Spec.TiN N bs c

/-- `Tfrac` -/
inductive Spec.Tfrac : List Char → Rat → Prop where
  | digit {d : Nat} {bs : List Char} :
      Spec.Tdigit bs d →
      Spec.Tfrac bs ((d : Rat) / (10 : Rat))
  | frac {d : Nat} {p : Rat} {bs : List Char} {k : Nat} {bs_1 : List Char} :
      Spec.Tdigit bs d →
      k ≤ 1 →
      Spec.Tfrac bs_1 p →
      Spec.Tfrac (bs ++ (List.replicate k "_".toList).flatten ++ bs_1) (((d : Rat) + p) / (10 : Rat))

/-- `Thexfrac` -/
inductive Spec.Thexfrac : List Char → Rat → Prop where
  | hexdigit {h : Nat} {bs : List Char} :
      Spec.Thexdigit bs h →
      Spec.Thexfrac bs ((h : Rat) / (16 : Rat))
  | hexfrac {h : Nat} {p : Rat} {bs : List Char} {k : Nat} {bs_1 : List Char} :
      Spec.Thexdigit bs h →
      k ≤ 1 →
      Spec.Thexfrac bs_1 p →
      Spec.Thexfrac (bs ++ (List.replicate k "_".toList).flatten ++ bs_1) (((h : Rat) + p) / (16 : Rat))

/-- `Tmant` -/
inductive Spec.Tmant : List Char → Rat → Prop where
  | num {p : Nat} {bs : List Char} {k : Nat} :
      Spec.Tnum bs p →
      k ≤ 1 →
      Spec.Tmant (bs ++ (List.replicate k ".".toList).flatten) (p : Rat)
  | frac {p : Nat} {q : Rat} {bs bs_1 : List Char} :
      Spec.Tnum bs p →
      Spec.Tfrac bs_1 q →
      Spec.Tmant (bs ++ ".".toList ++ bs_1) ((p : Rat) + q)

/-- `Thexmant` -/
inductive Spec.Thexmant : List Char → Rat → Prop where
  | hexnum {p : Nat} {bs : List Char} {k : Nat} :
      Spec.Thexnum bs p →
      k ≤ 1 →
      Spec.Thexmant (bs ++ (List.replicate k ".".toList).flatten) (p : Rat)
  | hexfrac {p : Nat} {q : Rat} {bs bs_1 : List Char} :
      Spec.Thexnum bs p →
      Spec.Thexfrac bs_1 q →
      Spec.Thexmant (bs ++ ".".toList ++ bs_1) ((p : Rat) + q)

mutual
/-- `Tfloat` -/
inductive Spec.Tfloat : List Char → Rat → Prop where
  | mant {p : Rat} {bs : List Char} :
      Spec.Tmant bs p →
      Spec.Tfloat bs p
  | num {p : Rat} {ee : Nat} {bs bs_1 bs_2 bs_3 : List Char} :
      Spec.Tmant bs p →
      Spec.Tfloat.or1 bs_1 →
      Spec.Tsign bs_2 (1 : Int) →
      Spec.Tnum bs_3 ee →
      Spec.Tfloat (bs ++ bs_1 ++ bs_2 ++ bs_3) (p * ((10 ^ ee : Nat) : Rat))
  | num_2 {p : Rat} {ee : Nat} {bs bs_1 bs_2 bs_3 : List Char} :
      Spec.Tmant bs p →
      Spec.Tfloat.or2 bs_1 →
      Spec.Tsign bs_2 (-1) →
      Spec.Tnum bs_3 ee →
      10 ^ ee ≠ 0 →
      Spec.Tfloat (bs ++ bs_1 ++ bs_2 ++ bs_3) (p / ((10 ^ ee : Nat) : Rat))

/-- Alternatives in `Spec.Tfloat` -/
inductive Spec.Tfloat.or1 : List Char → Prop where
  | case_1 :
      Spec.Tfloat.or1 "E".toList
  | case_2 :
      Spec.Tfloat.or1 "e".toList

/-- Alternatives in `Spec.Tfloat` -/
inductive Spec.Tfloat.or2 : List Char → Prop where
  | case_1 :
      Spec.Tfloat.or2 "E".toList
  | case_2 :
      Spec.Tfloat.or2 "e".toList
end

mutual
/-- `Thexfloat` -/
inductive Spec.Thexfloat : List Char → Rat → Prop where
  | hexmant {p : Rat} {bs : List Char} :
      Spec.Thexmant bs p →
      Spec.Thexfloat ("0x".toList ++ bs) p
  | num {p : Rat} {ee : Nat} {bs bs_1 bs_2 bs_3 : List Char} :
      Spec.Thexmant bs p →
      Spec.Thexfloat.or1 bs_1 →
      Spec.Tsign bs_2 (1 : Int) →
      Spec.Tnum bs_3 ee →
      Spec.Thexfloat ("0x".toList ++ bs ++ bs_1 ++ bs_2 ++ bs_3) (p * ((2 ^ ee : Nat) : Rat))
  | num_2 {p : Rat} {ee : Nat} {bs bs_1 bs_2 bs_3 : List Char} :
      Spec.Thexmant bs p →
      Spec.Thexfloat.or2 bs_1 →
      Spec.Tsign bs_2 (-1) →
      Spec.Tnum bs_3 ee →
      2 ^ ee ≠ 0 →
      Spec.Thexfloat ("0x".toList ++ bs ++ bs_1 ++ bs_2 ++ bs_3) (p / ((2 ^ ee : Nat) : Rat))

/-- Alternatives in `Spec.Thexfloat` -/
inductive Spec.Thexfloat.or1 : List Char → Prop where
  | case_1 :
      Spec.Thexfloat.or1 "P".toList
  | case_2 :
      Spec.Thexfloat.or1 "p".toList

/-- Alternatives in `Spec.Thexfloat` -/
inductive Spec.Thexfloat.or2 : List Char → Prop where
  | case_1 :
      Spec.Thexfloat.or2 "P".toList
  | case_2 :
      Spec.Thexfloat.or2 "p".toList
end

/-- `TfNmag` -/
inductive Spec.TfNmag : (N : Nat) → List Char → FNMag N → Prop where
  | float {N : Nat} {q : Rat} {bs : List Char} {fNmag : FNMag N} :
      Spec.Tfloat bs q →
      Spec.ieee_ N q = some fNmag →
      fNmag ≠ FNMag.INF →
      Spec.TfNmag N bs fNmag
  | hexfloat {N : Nat} {q : Rat} {bs : List Char} {fNmag : FNMag N} :
      Spec.Thexfloat bs q →
      Spec.ieee_ N q = some fNmag →
      fNmag ≠ FNMag.INF →
      Spec.TfNmag N bs fNmag
  | INF {N : Nat} :
      Spec.TfNmag N "inf".toList FNMag.INF
  | NAN {N n : Nat} (h : FNMag.NAN_ok N n) :
      Spec.canon_ N = some n →
      Spec.TfNmag N "nan".toList (FNMag.NAN n h)
  | NAN_2 {N n : Nat} {bs : List Char} {n_1 : Nat} (h : FNMag.NAN_ok N n) :
      Spec.Thexnum bs n →
      1 ≤ n →
      Spec.signif N = some n_1 →
      n < 2 ^ n_1 →
      Spec.TfNmag N ("nan:0x".toList ++ bs) (FNMag.NAN n h)

/-- `TfN` -/
inductive Spec.TfN : (N : Nat) → List Char → fN N → Prop where
  | POS {N : Nat} {q : FNMag N} {bs bs_1 : List Char} :
      Spec.Tsign bs (1 : Int) →
      Spec.TfNmag N bs_1 q →
      Spec.TfN N (bs ++ bs_1) (fN.POS q)
  | NEG {N : Nat} {q : FNMag N} {bs bs_1 : List Char} :
      Spec.Tsign bs (-1) →
      Spec.TfNmag N bs_1 q →
      Spec.TfN N (bs ++ bs_1) (fN.NEG q)

/-- `Tu8` -/
inductive Spec.Tu8 : List Char → U8 → Prop where
  | mk {v : uN 8} {bs : List Char} :
      Spec.TuN 8 bs v →
      Spec.Tu8 bs v

/-- `Tu32` -/
inductive Spec.Tu32 : List Char → U32 → Prop where
  | mk {v : uN 32} {bs : List Char} :
      Spec.TuN 32 bs v →
      Spec.Tu32 bs v

/-- `Tu64` -/
inductive Spec.Tu64 : List Char → U64 → Prop where
  | mk {v : uN 64} {bs : List Char} :
      Spec.TuN 64 bs v →
      Spec.Tu64 bs v

/-- `Ti8` -/
inductive Spec.Ti8 : List Char → U8 → Prop where
  | mk {v : iN 8} {bs : List Char} :
      Spec.TiN 8 bs v →
      Spec.Ti8 bs v

/-- `Ti16` -/
inductive Spec.Ti16 : List Char → U16 → Prop where
  | mk {v : iN 16} {bs : List Char} :
      Spec.TiN 16 bs v →
      Spec.Ti16 bs v

/-- `Ti32` -/
inductive Spec.Ti32 : List Char → U32 → Prop where
  | mk {v : iN 32} {bs : List Char} :
      Spec.TiN 32 bs v →
      Spec.Ti32 bs v

/-- `Ti64` -/
inductive Spec.Ti64 : List Char → U64 → Prop where
  | mk {v : iN 64} {bs : List Char} :
      Spec.TiN 64 bs v →
      Spec.Ti64 bs v

/-- `Tf32` -/
inductive Spec.Tf32 : List Char → F32 → Prop where
  | mk {v : fN 32} {bs : List Char} :
      Spec.TfN 32 bs v →
      Spec.Tf32 bs v

/-- `Tf64` -/
inductive Spec.Tf64 : List Char → F64 → Prop where
  | mk {v : fN 64} {bs : List Char} :
      Spec.TfN 64 bs v →
      Spec.Tf64 bs v

/-- `Tlist` -/
inductive Spec.Tlist {el : Type} (TX : List String → el → Prop) : List String → List el → Prop where
  | mk {els : List el} {bss : List (List String)} :
      els.length = bss.length →
      (∀ el bs, (el, bs) ∈ List.zip els bss → TX bs el) →
      els.length < 2 ^ 32 →
      Spec.Tlist TX bss.flatten els

/-- `Tidx_` -/
inductive Spec.Tidx_ : (ids : List (Option Name)) → List String → Idx → Prop where
  | u32 {ids : List (Option Name)} {x : Idx} {bs : List String} :
      Lexeme Spec.Tu32 bs x →
      Spec.Tidx_ ids bs x
  | id {ids : List (Option Name)} {x : Idx} {id : Name} {bs : List String} :
      Lexeme Spec.Tid bs id →
      ids[x.toNat]? = some (some id) →
      Spec.Tidx_ ids bs x

/-- `Ttypeidx_` -/
inductive Spec.Ttypeidx_ : (I : IdCtxt) → List String → TypeIdx → Prop where
  | mk {I : IdCtxt} {v : Idx} {bs : List String} :
      Spec.Tidx_ I.TYPES bs v →
      Spec.Ttypeidx_ I bs v

/-- `Ttagidx_` -/
inductive Spec.Ttagidx_ : (I : IdCtxt) → List String → TagIdx → Prop where
  | mk {I : IdCtxt} {v : Idx} {bs : List String} :
      Spec.Tidx_ I.TAGS bs v →
      Spec.Ttagidx_ I bs v

/-- `Tglobalidx_` -/
inductive Spec.Tglobalidx_ : (I : IdCtxt) → List String → GlobalIdx → Prop where
  | mk {I : IdCtxt} {v : Idx} {bs : List String} :
      Spec.Tidx_ I.GLOBALS bs v →
      Spec.Tglobalidx_ I bs v

/-- `Tmemidx_` -/
inductive Spec.Tmemidx_ : (I : IdCtxt) → List String → MemIdx → Prop where
  | mk {I : IdCtxt} {v : Idx} {bs : List String} :
      Spec.Tidx_ I.MEMS bs v →
      Spec.Tmemidx_ I bs v

/-- `Ttableidx_` -/
inductive Spec.Ttableidx_ : (I : IdCtxt) → List String → TableIdx → Prop where
  | mk {I : IdCtxt} {v : Idx} {bs : List String} :
      Spec.Tidx_ I.TABLES bs v →
      Spec.Ttableidx_ I bs v

/-- `Tfuncidx_` -/
inductive Spec.Tfuncidx_ : (I : IdCtxt) → List String → FuncIdx → Prop where
  | mk {I : IdCtxt} {v : Idx} {bs : List String} :
      Spec.Tidx_ I.FUNCS bs v →
      Spec.Tfuncidx_ I bs v

/-- `Tdataidx_` -/
inductive Spec.Tdataidx_ : (I : IdCtxt) → List String → DataIdx → Prop where
  | mk {I : IdCtxt} {v : Idx} {bs : List String} :
      Spec.Tidx_ I.DATAS bs v →
      Spec.Tdataidx_ I bs v

/-- `Telemidx_` -/
inductive Spec.Telemidx_ : (I : IdCtxt) → List String → ElemIdx → Prop where
  | mk {I : IdCtxt} {v : Idx} {bs : List String} :
      Spec.Tidx_ I.ELEMS bs v →
      Spec.Telemidx_ I bs v

/-- `Tlocalidx_` -/
inductive Spec.Tlocalidx_ : (I : IdCtxt) → List String → LocalIdx → Prop where
  | mk {I : IdCtxt} {v : Idx} {bs : List String} :
      Spec.Tidx_ I.LOCALS bs v →
      Spec.Tlocalidx_ I bs v

/-- `Tlabelidx_` -/
inductive Spec.Tlabelidx_ : (I : IdCtxt) → List String → LabelIdx → Prop where
  | mk {I : IdCtxt} {v : Idx} {bs : List String} :
      Spec.Tidx_ I.LABELS bs v →
      Spec.Tlabelidx_ I bs v

/-- `Tfieldidx__` -/
inductive Spec.Tfieldidx__ : (I : IdCtxt) → (x : Idx) → List String → FieldIdx → Prop where
  | idx {I : IdCtxt} {x i : Idx} {name?s : List (Option Name)} {bs : List String} :
      I.FIELDS[x.toNat]? = some name?s →
      Spec.Tidx_ name?s bs i →
      Spec.Tfieldidx__ I x bs i
  | u32 {I : IdCtxt} {x : Idx} {i : U32} {bs : List String} :
      Lexeme Spec.Tu32 bs i →
      x.toNat ≥ I.FIELDS.length →
      Spec.Tfieldidx__ I x bs i

/-- `Texternidx_` -/
inductive Spec.Texternidx_ : (I : IdCtxt) → List String → ExternIdx → Prop where
  | TAG {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttagidx_ I bs x →
      Spec.Texternidx_ I (["(", "tag"] ++ bs ++ [")"]) (ExternIdx.TAG x)
  | GLOBAL {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tglobalidx_ I bs x →
      Spec.Texternidx_ I (["(", "global"] ++ bs ++ [")"]) (ExternIdx.GLOBAL x)
  | MEM {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Texternidx_ I (["(", "memory"] ++ bs ++ [")"]) (ExternIdx.MEM x)
  | TABLE {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttableidx_ I bs x →
      Spec.Texternidx_ I (["(", "table"] ++ bs ++ [")"]) (ExternIdx.TABLE x)
  | FUNC {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tfuncidx_ I bs x →
      Spec.Texternidx_ I (["(", "func"] ++ bs ++ [")"]) (ExternIdx.FUNC x)

end Wasm
