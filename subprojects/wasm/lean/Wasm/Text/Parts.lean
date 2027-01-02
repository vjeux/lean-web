import Wasm.Text.Converse
import Wasm.Text.Declarations
import Wasm.Text.Recursive

/-!
# The parts of declarations

What each part of a declaration is read as is what the grammar derives from its words (spec 016 FR2).
-/

namespace Wasm.Text

variable {I : Around} {J : IdCtxt} {s : Scope} {ns ms rest : List Node} {us vs : List String} {w : String}

/-! ## Names, and strings -/

theorem string_kind {t : Token} (ok : t.Ok) {bs : List Byte} (g : Spec.Tstring t.text.toList bs) : t.kind = .string bs := by
  obtain ⟨u, e, _⟩ := string_cut g
  cases hk : t.kind with
  | word => simp only [Token.Ok, hk] at ok; exact absurd g (ok.2.2.2 bs)
  | opening => simp only [Token.Ok, hk] at ok; rw [ok] at e; cases e
  | closing => simp only [Token.Ok, hk] at ok; rw [ok] at e; cases e
  | annotation => simp [Token.Ok, hk] at ok
  | id nm => simp only [Token.Ok, hk] at ok; obtain ⟨_, ⟨e', _⟩ | ⟨u', e', _⟩⟩ := id_iff.mp ok <;> rw [e] at e' <;> cases e'
  | string bs' =>
    simp only [Token.Ok, hk] at ok
    have := (string_iff.mpr ⟨_, (List.append_nil _).symm, g⟩).symm.trans (string_iff.mpr ⟨_, (List.append_nil _).symm, ok⟩)
    rw [(Prod.mk.inj (Option.some.inj this)).1]

theorem string_word {bs : List Byte} (g : Spec.Tstring w.toList bs) : w ≠ "(" ∧ w ≠ ")" := by
  obtain ⟨u, e, _⟩ := string_cut g
  constructor <;> (rintro rfl; cases e)

theorem name_lexeme {nm : Name} : Lexeme Spec.Tname us nm ↔ ∃ w, us = [w] ∧ Spec.Tname w.toList nm := by
  constructor
  · intro g
    cases g with
    | nothing g => obtain ⟨u, e, _⟩ := string_cut (name_iff.mp g); cases e
    | token _ g => exact ⟨_, rfl, g⟩
  · rintro ⟨w, rfl, g⟩
    refine .token ?_ g
    rintro rfl
    obtain ⟨u, e, _⟩ := string_cut (name_iff.mp g); cases e

/-- What only says that something else should stand here reads nothing. -/
theorem no_reading {α : Type} {p : P α} {a : α} {nodes : List Node} (h : Reads p a) (e : p = unexpected nodes) {c : Prop} : c := absurd (e ▸ h) reads_unexpected

/-- A name is a string of UTF-8. -/
theorem name_reads (ok : OkAll ns) {nm : Name} : Reads (name ns) (nm, rest) ↔ ∃ t, ns = .atom t :: rest ∧ Spec.Tname t.text.toList nm := by
  constructor
  · intro h
    cases ns with
    | nil => exact no_reading (nodes := []) h rfl
    | cons n more =>
      cases n with
      | list source inside => exact no_reading (nodes := .list source inside :: more) h rfl
      | atom t =>
        obtain ⟨text, kind, source⟩ := t
        cases kind with
        | string bytes =>
          have step : name (.atom ⟨text, .string bytes, source⟩ :: more) = match nameOf bytes with | some name => pure (name, more) | none => fail .utf8 source := rfl
          rw [step] at h
          cases hb : nameOf bytes with
          | none => rw [hb] at h; exact absurd h reads_fail
          | some nm' =>
            rw [hb] at h
            cases reads_pure.mp h
            have g : Spec.Tstring text.toList bytes := ok.1.1
            exact ⟨_, rfl, name_iff.mpr (by rw [← nameOf_iff.mp hb]; exact g)⟩
        | opening => exact no_reading (nodes := .atom ⟨text, .opening, source⟩ :: more) h rfl
        | closing => exact no_reading (nodes := .atom ⟨text, .closing, source⟩ :: more) h rfl
        | word => exact no_reading (nodes := .atom ⟨text, .word, source⟩ :: more) h rfl
        | id nm' => exact no_reading (nodes := .atom ⟨text, .id nm', source⟩ :: more) h rfl
        | annotation i => exact no_reading (nodes := .atom ⟨text, .annotation i, source⟩ :: more) h rfl
  · rintro ⟨t, rfl, g⟩
    have hk := string_kind ok.1.1 (name_iff.mp g)
    obtain ⟨text, kind, source⟩ := t
    obtain rfl : kind = _ := hk
    have step : name (.atom ⟨text, .string (Spec.utf8 nm), source⟩ :: rest) = match nameOf (Spec.utf8 nm) with | some name => pure (name, rest) | none => fail .utf8 source := rfl
    rw [step, nameOf_iff.mpr rfl]; exact reads_pure.mpr rfl

theorem name_word {nm : Name} (g : Spec.Tname w.toList nm) : w ≠ "(" ∧ w ≠ ")" := string_word (name_iff.mp g)

/-- Strings one behind the other. -/
inductive Strings : List String → List Byte → Prop where
  | nil : Strings [] []
  | cons {w : String} {us : List String} {b bs : List Byte} : Spec.Tstring w.toList b → Strings us bs → Strings (w :: us) (b ++ bs)

theorem datastring_words {bytes : List Byte} : Spec.Tdatastring us bytes ↔ Strings us bytes := by
  constructor
  · intro g
    cases g with
    | @mk bss uss same each =>
      rw [Numbers.concat_eq]
      induction bss generalizing uss with
      | nil => obtain rfl := List.length_eq_zero_iff.mp same.symm; exact .nil
      | cons b bss ih =>
        cases uss with
        | nil => cases same
        | cons u uss =>
          have g := each b u (List.mem_cons_self ..)
          have rest := ih (Nat.succ.inj same) fun b' u' hm => each b' u' (List.mem_cons_of_mem _ hm)
          cases g with
          | nothing g => obtain ⟨_, e, _⟩ := string_cut g; cases e
          | token _ g => simpa using Strings.cons g rest
  · intro g
    have all : ∃ (bss : List (List Byte)) (uss : List (List String)), bss.length = uss.length ∧ (∀ b u, (b, u) ∈ List.zip bss uss → Lexeme Spec.Tstring u b) ∧ us = uss.flatten ∧ bytes = bss.flatten := by
      induction g with
      | nil => exact ⟨[], [], rfl, nofun, rfl, rfl⟩
      | @cons w us b bs g _ ih =>
        obtain ⟨bss, uss, same, each, rfl, rfl⟩ := ih
        refine ⟨b :: bss, [w] :: uss, by simp [same], ?_, by simp, by simp⟩
        intro b' u' hm
        rcases List.mem_cons.mp hm with e | hm
        · cases e
          refine .token ?_ g
          rintro rfl; obtain ⟨_, e, _⟩ := string_cut g; cases e
        · exact each b' u' hm
    obtain ⟨bss, uss, same, each, rfl, rfl⟩ := all
    have g := Spec.Tdatastring.mk same each
    rwa [Numbers.concat_eq] at g

/-- The contents of a data segment. -/
theorem strings_iff (ok : OkAll ns) {bytes : List Byte} : Reads (strings ns) bytes ↔ Spec.Tdatastring (wordsOf ns) bytes := by
  rw [datastring_words]
  constructor
  · intro h
    induction ns generalizing bytes with
    | nil => cases reads_pure.mp h; exact .nil
    | cons n more ih =>
      cases n with
      | list source inside => exact no_reading (nodes := .list source inside :: more) h rfl
      | atom t =>
        obtain ⟨text, kind, source⟩ := t
        cases kind with
        | string b =>
          have step : strings (.atom ⟨text, .string b, source⟩ :: more) = strings more >>= fun bs => pure (b ++ bs) := rfl
          rw [step] at h
          obtain ⟨bs, hs, h'⟩ := reads_bind.mp h
          cases reads_pure.mp h'
          exact .cons (show Spec.Tstring text.toList b from ok.1.1) (ih ok.2 hs)
        | opening => exact no_reading (nodes := .atom ⟨text, .opening, source⟩ :: more) h rfl
        | closing => exact no_reading (nodes := .atom ⟨text, .closing, source⟩ :: more) h rfl
        | word => exact no_reading (nodes := .atom ⟨text, .word, source⟩ :: more) h rfl
        | id nm' => exact no_reading (nodes := .atom ⟨text, .id nm', source⟩ :: more) h rfl
        | annotation i => exact no_reading (nodes := .atom ⟨text, .annotation i, source⟩ :: more) h rfl
  · intro g
    generalize e : wordsOf ns = us at g
    induction g generalizing ns with
    | nil => obtain rfl := no_words e; rfl
    | @cons w us b bs g _ ih =>
      obtain ⟨t, m, rfl, okt, okm, rfl, e'⟩ := cut_token ok (string_word g) e
      have hk := string_kind okt.1 g
      obtain ⟨text, kind, source⟩ := t
      obtain rfl : kind = _ := hk
      have step : strings (.atom ⟨text, .string b, source⟩ :: m) = strings m >>= fun bs => pure (b ++ bs) := rfl
      rw [step]; exact reads_bind.mpr ⟨bs, ih okm e', reads_pure.mpr rfl⟩

theorem strings_balanced {bytes : List Byte} (g : Spec.Tdatastring us bytes) : Balanced us := by
  have words := datastring_words.mp g
  clear g
  induction words with
  | nil => exact balanced_nil
  | cons g _ ih => exact (balanced_word (string_word g)).append ih

/-! ## An identifier in front of something else -/

/-- No identifier stands here. -/
def NoId (us : List String) : Prop := ∀ w more nm, us = w :: more → ¬Spec.Tid w.toList nm

theorem id_before (ok : OkAll ns) {id? : Option Name} {bs? : Option (List String)} {more : List String} (same : id?.isSome = bs?.isSome) (each : ∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name)
    (e : wordsOf ns = bs?.getD [] ++ more) (no : NoId more) : id? = (Text.id? ns).1 ∧ wordsOf (Text.id? ns).2 = more ∧ OkAll (Text.id? ns).2 := by
  rcases id_cases same each with ⟨rfl, hb⟩ | ⟨nm, t, rfl, hb, hid⟩
  · rw [hb, List.nil_append] at e
    have : Text.id? ns = (none, ns) := by
      refine id_rest ?_
      cases h : (Text.id? ns).1 with
      | none => rfl
      | some nm =>
        obtain ⟨t, e', g⟩ := (id_first (rest := (Text.id? ns).2) (nm := nm) ok).mp (by rw [← h])
        rw [e'] at e
        exact absurd g (no t.text (wordsOf (Text.id? ns).2) nm e.symm)
    rw [this]; exact ⟨rfl, e, ok⟩
  · rw [hb] at e
    obtain ⟨t', m, rfl, okt, okm, rfl, e'⟩ := cut_token ok (id_word hid) e
    have := (id_first (rest := m) ok).mpr ⟨t', rfl, hid⟩
    rw [this]; exact ⟨rfl, e', okm⟩

theorem noId_nil : NoId [] := fun _ _ _ e => by cases e
theorem noId_bracket : NoId ("(" :: us) := fun w more nm e g => by cases e; exact (id_word g).1 rfl
theorem letter_no_id {nm : Name} (h : (w.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) : ¬Spec.Tid w.toList nm := fun g => by
  obtain ⟨_, ⟨e, _⟩ | ⟨_, e, _⟩⟩ := id_iff.mp g <;> (rw [e] at h; exact absurd h (by simp))
theorem noId_letter (h : (w.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) : NoId (w :: us) := fun _ _ _ e => by cases e; exact letter_no_id h
theorem noId_append (h : NoId us) (some_ : us ≠ []) : NoId (us ++ vs) := by
  cases us with
  | nil => exact absurd rfl some_
  | cons w us => intro w' more nm e; cases e; exact h w us nm rfl
theorem noId_both (h : NoId us) (h' : NoId vs) : NoId (us ++ vs) := by
  cases us with
  | nil => exact h'
  | cons w us => exact noId_append h (by simp)

theorem number_no_id {N : Nat} {c : uN N} {nm : Name} (g : Spec.TuN N w.toList c) : ¬Spec.Tid w.toList nm := fun h => by
  obtain ⟨d, cs, e, hd⟩ := uN_head g
  have := (digit_plain hd).1
  obtain ⟨_, ⟨e', _⟩ | ⟨_, e', _⟩⟩ := id_iff.mp h <;> (rw [e] at e'; cases e'; exact this rfl)

theorem noId_strings {bytes : List Byte} (g : Spec.Tdatastring us bytes) : NoId us := by
  cases datastring_words.mp g with
  | nil => exact noId_nil
  | cons first _ =>
    intro w more nm e h; cases e
    obtain ⟨u, e, _⟩ := string_cut first
    obtain ⟨_, ⟨e', _⟩ | ⟨_, e', _⟩⟩ := id_iff.mp h <;> (rw [e] at e'; cases e')

theorem noId_value {t : ValType} (g : Spec.Tvaltype_ J us t) : NoId us := by
  rcases value_whole g with ⟨w, rfl, _⟩ | ⟨inner, rfl, _⟩
  · intro w' more nm e h; cases e; exact value_no_id h g
  · exact noId_bracket

theorem noId_reference {rt : RefType} (g : Spec.Treftype_ J us rt) : NoId us := noId_value (.reftype g)

theorem noId_address {a : AddrType} (g : Spec.Taddrtype us a) : NoId us := by
  rcases addrtype_words.mp g with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact noId_letter (by decide)
  · exact noId_letter (by decide)
  · exact noId_nil

/-! ## What can be imported -/

def Extern.word : Extern → String
  | .tag => "tag" | .global => "global" | .memory => "memory" | .table => "table" | .func => "func"

theorem extern_word {k : Extern} : externOf? w = some k ↔ w = k.word := by
  constructor
  · intro h
    unfold externOf? at h
    repeat' split at h
    all_goals first | (cases h; assumption) | cases h
  · rintro rfl; cases k <;> rfl

theorem Extern.letter (k : Extern) : (k.word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true := by cases k <;> decide

/-- The context that has one name in one list. -/
def Slot.with : Slot → List (Option Name) → IdCtxt
  | .type, names => { TYPES := names, TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] }
  | .tag, names => { TYPES := [], TAGS := names, GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] }
  | .global, names => { TYPES := [], TAGS := [], GLOBALS := names, MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] }
  | .memory, names => { TYPES := [], TAGS := [], GLOBALS := [], MEMS := names, TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] }
  | .table, names => { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := names, FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] }
  | .func, names => { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := names, DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] }
  | .data, names => { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := names, ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] }
  | .elem, names => { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := names, LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] }

/-- What stands behind the keyword and the name of something that is imported. -/
def External (J : IdCtxt) : Extern → List String → ExternType → Prop
  | .tag, us, xt => ∃ jt, Spec.Ttagtype_ J us jt ∧ xt = .TAG jt
  | .global, us, xt => ∃ gt, Spec.Tglobaltype_ J us gt ∧ xt = .GLOBAL gt
  | .memory, us, xt => ∃ mt, Spec.Tmemtype_ J us mt ∧ xt = .MEM mt
  | .table, us, xt => ∃ tt, Spec.Ttabletype_ J us tt ∧ xt = .TABLE tt
  | .func, us, xt => ∃ x I', Spec.Ttypeuse_ J us (x, I') ∧ xt = .FUNC (.IDX x)

/-- A type use with nothing behind it. -/
theorem use_all (k : Knows s J) (ok : OkAll ns) {x : Idx} : (∃ names, Reads (typeuse s ns) (x, names, [])) ↔ ∃ I', Spec.Ttypeuse_ J (wordsOf ns) (x, I') := by
  constructor
  · rintro ⟨names, h⟩
    obtain ⟨ms, e, g, _⟩ := (typeuse_spec k ok).mp h
    rw [List.append_nil] at e; subst e; exact ⟨_, g⟩
  · rintro ⟨I', g⟩
    obtain ⟨names, _, rfl⟩ := (typeuse_words k).mp g
    exact ⟨names, (typeuse_spec k ok).mpr ⟨ns, (List.append_nil _).symm, g, rfl, rfl, fun _ => rfl⟩⟩

theorem externtype_iff (f : (⟨s, [], []⟩ : Around).Fits J) (ok : OkAll ns) {k : Extern} {xt : ExternType} : Reads (externtype s k ns) xt ↔ External J k (wordsOf ns) xt := by
  have types : s.types = J.TYPES := f.types
  have once : Once J.TYPES := f.once .typeidx
  have use {c : Idx → ExternType} : Reads (typeuse s ns >>= fun p => done p.2.2 >>= fun _ => pure (c p.1)) xt ↔ ∃ x, (∃ I', Spec.Ttypeuse_ J (wordsOf ns) (x, I')) ∧ xt = c x := by
    constructor
    · intro h
      obtain ⟨⟨x, names, more⟩, h, h'⟩ := reads_bind.mp h
      obtain ⟨_, hd, h'⟩ := reads_bind.mp h'
      obtain rfl : more = [] := reads_done.mp hd
      exact ⟨x, (use_all f.knows ok).mp ⟨names, h⟩, (reads_pure.mp h').symm⟩
    · rintro ⟨x, g, rfl⟩
      obtain ⟨names, h⟩ := (use_all f.knows ok).mpr g
      exact reads_bind.mpr ⟨_, h, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩⟩
  cases k with
  | tag =>
    refine (use (c := fun x => .TAG (.IDX x))).trans ⟨?_, ?_⟩
    · rintro ⟨x, ⟨I', g⟩, rfl⟩; exact ⟨_, .mk g, rfl⟩
    · rintro ⟨jt, g, rfl⟩; cases g with | mk g => exact ⟨_, ⟨_, g⟩, rfl⟩
  | func =>
    refine (use (c := fun x => .FUNC (.IDX x))).trans ⟨?_, ?_⟩
    · rintro ⟨x, ⟨I', g⟩, rfl⟩; exact ⟨x, I', g, rfl⟩
    · rintro ⟨x, I', g, rfl⟩; exact ⟨x, ⟨I', g⟩, rfl⟩
  | global =>
    have step : externtype s .global ns = globaltype s ns >>= fun p => done p.2 >>= fun _ => pure (.GLOBAL p.1) := rfl
    rw [step]
    constructor
    · intro h
      obtain ⟨⟨gt, more⟩, h, h'⟩ := reads_bind.mp h
      obtain ⟨_, hd, h'⟩ := reads_bind.mp h'
      obtain rfl : more = [] := reads_done.mp hd
      obtain ⟨n, rfl, g⟩ := (globaltype_iff types once ok).mp h
      exact ⟨gt, by simpa [wordsOf] using g, (reads_pure.mp h').symm⟩
    · rintro ⟨gt, g, rfl⟩
      have one : ∃ n, ns = [n] := by
        generalize e : wordsOf ns = us at g
        cases g with
        | valtype g => exact (value_one g).2.2 _ ok e
        | MUT g => obtain ⟨source, src, r, e, _⟩ := group_node (w := "mut") ok (by decide) (value_whole g).balanced (by simpa using e); exact ⟨_, e⟩
      obtain ⟨n, rfl⟩ := one
      exact reads_bind.mpr ⟨(gt, []), (globaltype_iff types once ok).mpr ⟨n, rfl, by simpa [wordsOf] using g⟩, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩⟩
  | memory =>
    have step : externtype s .memory ns = memtype ns >>= fun p => done p.2 >>= fun _ => pure (.MEM p.1) := rfl
    rw [step]
    constructor
    · intro h
      obtain ⟨⟨mt, more⟩, h, h'⟩ := reads_bind.mp h
      obtain ⟨_, hd, h'⟩ := reads_bind.mp h'
      obtain rfl : more = [] := reads_done.mp hd
      exact ⟨mt, (memtype_iff ok).mp h, (reads_pure.mp h').symm⟩
    · rintro ⟨mt, g, rfl⟩
      exact reads_bind.mpr ⟨(mt, []), (memtype_iff ok).mpr g, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩⟩
  | table =>
    have step : externtype s .table ns = tabletype s ns >>= fun p => done p.2 >>= fun _ => pure (.TABLE p.1) := rfl
    rw [step]
    constructor
    · intro h
      obtain ⟨⟨tt, more⟩, h, h'⟩ := reads_bind.mp h
      obtain ⟨_, hd, h'⟩ := reads_bind.mp h'
      obtain rfl : more = [] := reads_done.mp hd
      obtain ⟨ms, e, g⟩ := (tabletype_iff types once ok).mp h
      rw [List.append_nil] at e; subst e
      exact ⟨tt, g, (reads_pure.mp h').symm⟩
    · rintro ⟨tt, g, rfl⟩
      exact reads_bind.mpr ⟨(tt, []), (tabletype_iff types once ok).mpr ⟨ns, (List.append_nil _).symm, g⟩, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩⟩

end Wasm.Text
