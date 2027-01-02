import Wasm.Text.Segments

/-!
# The definitions of a text

What a tag, a global, a memory, a table and a function say behind their names is read as what the grammar derives from the words (spec 016 FR2).
-/

namespace Wasm.Text

variable {I : Around} {J : IdCtxt} {s : Scope} {c : Counts} {source : List Char} {name : Option Name} {ns ms rest : List Node} {us vs : List String} {es : List Entry}

/-- Something with a name, or without one. -/
def Entry.one (d : Decl) (name : Option Name) : Entry := { decl := d, names := [name] }

theorem reads_same {α : Type} {p : P α} {a b : α} (h : Reads p a) (h' : Reads p b) : a = b := by unfold Reads at h h'; rw [h] at h'; exact Except.ok.inj h'

theorem numbered_iff {N n : Nat} {x : uN N} : Reads (numbered N n source) x ↔ x.toNat = n := by
  unfold numbered
  split
  · next h =>
    rw [reads_pure]
    constructor
    · rintro rfl; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    · intro e; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, e]
  · next h => exact ⟨fun r => absurd r reads_fail, fun e => absurd (e ▸ x.isLt) h⟩

/-! ## Tags and globals -/

theorem tag_iff (f : (⟨s, [], []⟩ : Around).Fits J) (ok : OkAll ns) : Reads (defined s c source name .tag ns) es ↔ ∃ jt, Spec.Ttagtype_ J (wordsOf ns) jt ∧ es = [Entry.one (.TAG jt) name] := by
  have step : defined s c source name .tag ns = typeuse s ns >>= fun p => done p.2.2 >>= fun _ => pure [Entry.one (.TAG (.IDX p.1)) name] := rfl
  rw [step, reads_bind]
  constructor
  · rintro ⟨⟨x, names, more⟩, h, h'⟩
    obtain ⟨_, hd, h'⟩ := reads_bind.mp h'
    obtain rfl : more = [] := reads_done.mp hd
    obtain ⟨I', g⟩ := (use_all f.knows ok).mp ⟨names, h⟩
    exact ⟨_, .mk g, (reads_pure.mp h').symm⟩
  · rintro ⟨jt, g, rfl⟩
    cases g with
    | mk g =>
      obtain ⟨names, h⟩ := (use_all f.knows ok).mpr ⟨_, g⟩
      exact ⟨_, h, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩⟩

theorem globaltype_whole {gt : GlobalType} (g : Spec.Tglobaltype_ J us gt) : Whole us := by
  cases g with
  | valtype g => exact value_whole g
  | MUT g => exact .inr ⟨_, by simp; rfl, (balanced_word (by decide)).append (value_whole g).balanced⟩

theorem global_iff (f : (⟨s, [], []⟩ : Around).Fits J) (ok : OkAll ns) : Reads (defined s c source name .global ns) es ↔
    ∃ us vs gt e, wordsOf ns = us ++ vs ∧ Spec.Tglobaltype_ J us gt ∧ Spec.Texpr_ J vs e ∧ es = [Entry.one (.GLOBAL gt e) name] := by
  have step : defined s c source name .global ns = globaltype s ns >>= fun p => expr ⟨s, [], []⟩ p.2 >>= fun e => pure [Entry.one (.GLOBAL p.1 e) name] := rfl
  rw [step, reads_bind]
  constructor
  · rintro ⟨⟨gt, more⟩, h, h'⟩
    obtain ⟨e, he, h'⟩ := reads_bind.mp h'
    obtain ⟨n, rfl, g⟩ := (globaltype_iff f.types (f.once .typeidx) ok).mp h
    exact ⟨n.words, wordsOf more, gt, e, rfl, g, (expr_iff f ok.2).mp he, (reads_pure.mp h').symm⟩
  · rintro ⟨us, vs, gt, e, ew, g, g', rfl⟩
    obtain ⟨m₁, m₂, rfl, ok₁, ok₂, e₁, rfl⟩ := cut_list ok (globaltype_whole g).balanced ew
    obtain ⟨n, rfl, rfl⟩ := one_node ok₁ (globaltype_whole g) e₁
    exact ⟨(gt, m₂), (globaltype_iff f.types (f.once .typeidx) ok).mpr ⟨n, rfl, g⟩, reads_bind.mpr ⟨e, (expr_iff f ok₂).mpr g', reads_pure.mpr rfl⟩⟩

/-! ## Memories -/

theorem addrtype_taken (ok : OkAll ns) : ∃ ms, ns = ms ++ (addrtype ns).2 ∧ Spec.Taddrtype (wordsOf ms) (addrtype ns).1 := by
  obtain ⟨ms, e, g, _⟩ := (addrtype_iff (rest := (addrtype ns).2) (a := (addrtype ns).1) ok).mp rfl
  exact ⟨ms, e, g⟩

/-- What stands behind an address type that is there or not. -/
theorem addrtype_cut (ok : OkAll ns) {a : AddrType} (g : Spec.Taddrtype us a) (e : wordsOf ns = us ++ vs) (no : ∀ more, vs ≠ "i32" :: more ∧ vs ≠ "i64" :: more) : ∃ m₁ m₂, ns = m₁ ++ m₂ ∧ OkAll m₂ ∧ wordsOf m₂ = vs ∧ addrtype ns = (a, m₂) := by
  obtain ⟨m₁, m₂, rfl, ok₁, ok₂, rfl, rfl⟩ := cut_list ok (address_balanced g) e
  refine ⟨m₁, m₂, rfl, ok₂, rfl, (addrtype_iff ok).mpr ⟨m₁, rfl, g, fun _ => ?_⟩⟩
  cases m₂ with
  | nil => rfl
  | cons n m =>
    cases n with
    | list _ _ => rfl
    | atom t =>
      obtain ⟨text, kind, source⟩ := t
      cases kind <;> first | rfl | skip
      have := no (wordsOf m)
      show (text == "i32" || text == "i64") = false
      have h₁ : text ≠ "i32" := by rintro rfl; exact this.1 rfl
      have h₂ : text ≠ "i64" := by rintro rfl; exact this.2 rfl
      simp [h₁, h₂]

theorem number_no_letter {N : Nat} {w : String} {n : uN N} (g : Spec.TuN N w.toList n) : (w.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = false := by
  cases h : (w.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨d, cs, e, hd⟩ := uN_head g
    rw [e] at h
    have h : ('a' ≤ d && d ≤ 'z') = true := by simpa using h
    have hd' : digit? d ≠ none := by intro e; rw [e] at hd; cases hd
    simp only [digit?] at hd'
    split at hd'
    · next r =>
      have l : 'a'.toNat ≤ d.toNat := (Bool.and_eq_true_iff.mp h).1 |> of_decide_eq_true
      have : ('a' : Char).toNat = 0x61 := rfl
      omega
    · exact hd' rfl

theorem limits_first {lim : Limits} (g : Spec.Tlimits us lim) : ∃ w more, us = w :: more ∧ ∃ n : U64, Spec.TuN 64 w.toList n := by
  obtain ⟨w, h, e⟩ := limits_least g
  cases us with
  | nil => cases e
  | cons _ us => cases e; exact ⟨w, us, rfl, h⟩

theorem limits_no_address {lim : Limits} (g : Spec.Tlimits us lim) (more : List String) : us ++ vs ≠ "i32" :: more ∧ us ++ vs ≠ "i64" :: more := by
  obtain ⟨w, m, rfl, n, h⟩ := limits_first g
  have := number_no_letter h
  constructor <;> (intro e; cases e; exact absurd this (by decide))

/-- What a memory with its contents in it says: the pages that these fill, and a segment for the next memory. -/
def dataEntries (a : AddrType) (bytes : List Byte) (n : U64) (x : Idx) (name : Option Name) : List Entry :=
  [Entry.one (.MEMORY (.PAGE a ⟨n, some n⟩ none)) name, Entry.one (.DATA bytes (.ACTIVE x (zero a))) none]

theorem memory_iff (ok : OkAll ns) : Reads (defined s c source name .memory ns) es ↔ (∃ mt, Spec.Tmemtype_ J (wordsOf ns) mt ∧ es = [Entry.one (.MEMORY mt) name]) ∨
    ∃ us vs a bytes n x, wordsOf ns = us ++ "(" :: "data" :: (vs ++ [")"]) ∧ Spec.Taddrtype us a ∧ Spec.Tdatastring vs bytes ∧ n.toNat = (bytes.length + 65535) / 65536 ∧ x.toNat = c.mems ∧ es = dataEntries a bytes n x name := by
  have step : defined s c source name .memory ns = match group? "data" (addrtype ns).2 with
      | some (inside, more) => done more >>= fun _ => strings inside >>= fun bytes => numbered 64 ((bytes.length + 65535) / 65536) source >>= fun n => numbered 32 c.mems source >>= fun x => pure (dataEntries (addrtype ns).1 bytes n x name)
      | none => memtype ns >>= fun p => done p.2 >>= fun _ => pure [Entry.one (.MEMORY p.1) name] := by
    unfold defined; dsimp only; split <;> rename_i h <;> simp only [h] <;> rfl
  rw [step]
  have whole {mt : MemType} (g : Spec.Tmemtype_ J (wordsOf ns) mt) : group? "data" (addrtype ns).2 = none := by
    have shape : ∃ us vs ws a lim, wordsOf ns = us ++ (vs ++ ws) ∧ Spec.Taddrtype us a ∧ Spec.Tlimits vs lim := by
      generalize wordsOf ns = us at g
      cases g with
      | PAGE g g' => exact ⟨_, _, [], _, _, by simp, g, g'⟩
      | PAGE_SHARED g g' => exact ⟨_, _, ["shared"], _, _, by simp, g, g'⟩
    obtain ⟨us, vs, ws, a, lim, e, g, g'⟩ := shape
    obtain ⟨_, m₂, _, ok₂, e₂, h⟩ := addrtype_cut ok g e (limits_no_address g')
    rw [h]
    refine group_not ok₂ (by decide) fun more e' => ?_
    obtain ⟨w, m, rfl, n, h⟩ := limits_first g'
    rw [e₂] at e'
    obtain ⟨d, cs, ed, hd⟩ := uN_head h
    have := (digit_plain hd).2.2.1
    obtain ⟨rfl, _⟩ := List.cons.inj (show w :: (m ++ ws) = "(" :: "data" :: more from e')
    cases ed; exact this rfl
  cases hg : group? "data" (addrtype ns).2 with
  | some p =>
    obtain ⟨inside, more⟩ := p
    obtain ⟨ms, e, g⟩ := addrtype_taken ok
    have ok₂ : OkAll (addrtype ns).2 := by rw [e] at ok; exact (okAll_append.mp ok).2
    obtain ⟨n', e', _, words, oki, _⟩ := group_words ok₂ hg
    show Reads (done more >>= fun _ => strings inside >>= fun bytes => numbered 64 ((bytes.length + 65535) / 65536) source >>= fun n => numbered 32 c.mems source >>= fun x => pure (dataEntries (addrtype ns).1 bytes n x name)) es ↔ _
    rw [reads_bind]
    constructor
    · rintro ⟨_, hd, h⟩
      obtain rfl : more = [] := reads_done.mp hd
      obtain ⟨bytes, h₁, h⟩ := reads_bind.mp h
      obtain ⟨n, h₂, h⟩ := reads_bind.mp h
      obtain ⟨x, h₃, h⟩ := reads_bind.mp h
      have ew : wordsOf ns = wordsOf ms ++ "(" :: "data" :: (wordsOf inside ++ [")"]) := by conv => lhs; rw [e, wordsOf_append, words, words_nil]
      exact .inr ⟨wordsOf ms, wordsOf inside, (addrtype ns).1, bytes, n, x, ew, g, (strings_iff oki).mp h₁, numbered_iff.mp h₂, numbered_iff.mp h₃, (reads_pure.mp h).symm⟩
    · rintro (⟨mt, g, _⟩ | ⟨us, vs, a, bytes, n, x, ew, g, g', hn, hx, rfl⟩)
      · rw [whole g] at hg; cases hg
      · obtain ⟨_, m₂, _, okm, e₂, h⟩ := addrtype_cut ok g ew fun more => by simp
        rw [h] at hg words ⊢
        rw [e₂] at words
        have words := (List.cons.inj (List.cons.inj words).2).2
        obtain ⟨rfl, rest_⟩ := bracket_cut (strings_balanced g') (balanced_all _ oki) words
        obtain rfl := no_words rest_.symm
        exact ⟨(), reads_done.mpr rfl, reads_bind.mpr ⟨bytes, (strings_iff oki).mpr g', reads_bind.mpr ⟨n, numbered_iff.mpr hn, reads_bind.mpr ⟨x, numbered_iff.mpr hx, reads_pure.mpr rfl⟩⟩⟩⟩
  | none =>
    show Reads (memtype ns >>= fun p => done p.2 >>= fun _ => pure [Entry.one (.MEMORY p.1) name]) es ↔ _
    rw [reads_bind]
    constructor
    · rintro ⟨⟨mt, more⟩, h, h'⟩
      obtain ⟨_, hd, h'⟩ := reads_bind.mp h'
      obtain rfl : more = [] := reads_done.mp hd
      exact .inl ⟨mt, (memtype_iff ok).mp h, (reads_pure.mp h').symm⟩
    · rintro (⟨mt, g, rfl⟩ | ⟨us, vs, a, bytes, n, x, ew, g, g', _⟩)
      · exact ⟨(mt, []), (memtype_iff ok).mpr g, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩⟩
      · obtain ⟨_, m₂, _, okm, e₂, h⟩ := addrtype_cut ok g ew fun more => by simp
        rw [h] at hg
        exact absurd ⟨vs ++ [")"], e₂.symm⟩ ((group_none okm (by decide)).mp hg)

/-! ## Tables -/

/-- What a table with its elements in it says: as many as these are, and a segment for the next table. -/
def elemEntries (a : AddrType) (rt : RefType) (es : List Expr) (n : U64) (x : Idx) (name : Option Name) : List Entry :=
  [Entry.one (.TABLE (.mk a ⟨n, some n⟩ rt) [.REF_NULL rt.heaptype]) name, Entry.one (.ELEM rt es (.ACTIVE x (zero a))) none]

/-- The elements inside of a table: functions, or elements. -/
def InTable (J : IdCtxt) (us : List String) (es : List Expr) : Prop := Spec.Tlist (Spec.Telemexpr_ J) us es ∨ us ≠ [] ∧ ∃ xs, Spec.Tlist (Spec.Tfuncidx_ J) us xs ∧ es = xs.map fun x => [.REF_FUNC x]

theorem items_no_index (ok : OkAll ns) {es : List Expr} (g : Spec.Tlist (Spec.Telemexpr_ J) (wordsOf ns) es) : isIndex ns = false := by
  cases ns with
  | nil => rfl
  | cons n m =>
    obtain ⟨same, each, _⟩ := (list_nodes item_whole ok).mp g
    cases es with
    | nil => cases same
    | cons x xs =>
      have g := each n x (List.mem_cons_self ..)
      cases n with
      | list _ _ => rfl
      | atom t =>
        rcases within_item.mp g with ⟨bs, e, _⟩ | ⟨is, h, _⟩
        · exact absurd (List.cons.inj (show t.text :: [] = "(" :: _ from e)).1 ok.1.2.1
        · obtain ⟨v, more, e, _⟩ := fold_word h
          exact absurd (List.cons.inj (show t.text :: [] = "(" :: _ from e)).1 ok.1.2.1

theorem inside_iff (f : I.Fits J) (ok : OkAll ns) {es : List Expr} : Reads (inTable I ns) es ↔ InTable J (wordsOf ns) es := by
  have empty (h : ns = []) : Spec.Tlist (Spec.Telemexpr_ J) (wordsOf ns) [] := by subst h; exact .mk (els := []) (bss := []) rfl nofun (by decide)
  unfold inTable
  split
  · next c =>
    rw [functions_iff f ok]
    constructor
    · rintro ⟨xs, g, rfl⟩
      by_cases h : ns = []
      · subst h
        obtain ⟨same, _, _⟩ := (list_nodes funcidx_whole ok).mp g
        obtain rfl := List.length_eq_zero_iff.mp same.symm
        exact .inl (empty rfl)
      · exact .inr ⟨fun e => h (no_words e), xs, g, rfl⟩
    · rintro (g | ⟨_, xs, g, rfl⟩)
      · rcases c with c | c
        · have h : ns = [] := by simpa using c
          subst h
          obtain ⟨same, _, _⟩ := (list_nodes item_whole ok).mp g
          obtain rfl := List.length_eq_zero_iff.mp same.symm
          exact ⟨[], .mk (els := []) (bss := []) rfl nofun (by decide), rfl⟩
        · rw [items_no_index ok g] at c; cases c
      · exact ⟨xs, g, rfl⟩
  · next c =>
    rw [elements_iff' f ok]
    constructor
    · exact .inl
    · rintro (g | ⟨_, xs, g, rfl⟩)
      · exact g
      · rcases functions_first ok g with h | h
        · exact absurd (.inl (by simp [h])) c
        · exact absurd (.inr h) c

theorem isNumberAt_iff (ok : OkAll ns) {w : String} {more : List String} (hw : w ≠ "(" ∧ w ≠ ")") (e : wordsOf ns = w :: more) : isNumberAt ns = (nat? w.toList).isSome := by
  obtain ⟨t, m, rfl, _, _, rfl, _⟩ := cut_token ok hw e; rfl

theorem unsigned_word {N : Nat} {w : String} {n : uN N} (g : Spec.TuN N w.toList n) : w ≠ "(" ∧ w ≠ ")" := by
  obtain ⟨d, cs, e, hd⟩ := uN_head g
  have := digit_plain hd
  constructor
  · rintro rfl; cases e; exact this.2.2.1 rfl
  · rintro rfl; cases e; exact this.2.2.2 rfl

theorem number_first' {N : Nat} {w : String} {n : uN N} (g : Spec.TuN N w.toList n) : (nat? w.toList).isSome = true := by rw [uN_iff.mp g]; rfl

theorem letter_no_number {w : String} (h : (w.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) : (nat? w.toList).isSome = false := by
  cases hn : nat? w.toList with
  | none => rfl
  | some n =>
    have g : Spec.TuN (n + 1) w.toList (BitVec.ofNat (n + 1) n) := uN_iff.mpr (by rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self)])
    rw [number_no_letter g] at h; cases h

/-- What a table is, behind its name: a type with an expression for all its elements, a type alone, whose elements are then empty, or the elements themselves. -/
inductive TableIs (J : IdCtxt) (c : Counts) (name : Option Name) : List String → List Entry → Prop where
  | init {us vs : List String} {tt : TableType} {e : Expr} : Spec.Ttabletype_ J us tt → Spec.Texpr_ J vs e → e ≠ [] → TableIs J c name (us ++ vs) [Entry.one (.TABLE tt e) name]
  | alone {us : List String} {tt : TableType} : Spec.Ttabletype_ J us tt → TableIs J c name us [Entry.one (.TABLE tt [.REF_NULL tt.reftype.heaptype]) name]
  | elems {us vs ws : List String} {a : AddrType} {rt : RefType} {es : List Expr} {n : U64} {x : Idx} : Spec.Taddrtype us a → Spec.Treftype_ J vs rt → InTable J ws es → n.toNat = es.length → x.toNat = c.tables →
      TableIs J c name (us ++ (vs ++ "(" :: "elem" :: (ws ++ [")"]))) (elemEntries a rt es n x name)

theorem expr_empty (f : I.Fits J) (ok : OkAll ns) {e : Expr} (g : Spec.Texpr_ J (wordsOf ns) e) : e = [] ↔ ns = [] := by
  obtain ⟨g⟩ := g
  have s := derived_seq g _ _ f ok rfl
  constructor
  · intro h; exact seq_empty s h
  · intro h; exact nothing_behind s h

theorem table_iff (f : (⟨s, [], []⟩ : Around).Fits J) (ok : OkAll ns) : Reads (defined s c source name .table ns) es ↔ TableIs J c name (wordsOf ns) es := by
  have step : defined s c source name .table ns = if isNumberAt (addrtype ns).2 then tabletype s ns >>= fun p => initial ⟨s, [], []⟩ p.1.reftype p.2 >>= fun e => pure [Entry.one (.TABLE p.1 e) name]
      else reftype s (addrtype ns).2 >>= fun p => match group? "elem" p.2 with
        | some (inside, more) => done more >>= fun _ => inTable ⟨s, [], []⟩ inside >>= fun es => numbered 64 es.length source >>= fun n => numbered 32 c.tables source >>= fun x =>
            pure (elemEntries (addrtype ns).1 p.1 es n x name)
        | none => unexpected p.2 := by
    unfold defined; dsimp only; split <;> rfl
  rw [step]
  have types : s.types = J.TYPES := f.types
  have once : Once J.TYPES := f.once .typeidx
  have numbered_ {us vs : List String} {tt : TableType} (e : wordsOf ns = us ++ vs) (g : Spec.Ttabletype_ J us tt) : isNumberAt (addrtype ns).2 = true := by
    cases g with
    | @mk a lim rt as ls rs g g' g'' =>
      obtain ⟨_, m₂, _, ok₂, e₂, h⟩ := addrtype_cut (us := as) (vs := ls ++ (rs ++ vs)) ok g (by simpa using e) (limits_no_address g')
      rw [h]
      obtain ⟨w, m, rfl, n, hn⟩ := limits_first g'
      rw [isNumberAt_iff ok₂ (unsigned_word hn) e₂, number_first' hn]
  have unnumbered {us vs ws : List String} {a : AddrType} {rt : RefType} (e : wordsOf ns = us ++ (vs ++ ws)) (g : Spec.Taddrtype us a) (g' : Spec.Treftype_ J vs rt) :
      ∃ m₂, OkAll m₂ ∧ wordsOf m₂ = vs ++ ws ∧ addrtype ns = (a, m₂) ∧ isNumberAt m₂ = false := by
    have first := reference_first g'
    have no : ∀ more, vs ++ ws ≠ "i32" :: more ∧ vs ++ ws ≠ "i64" :: more := by
      intro more
      rcases first with ⟨t, rfl, _⟩ | ⟨m, rfl⟩
      · constructor <;> (intro e; cases e; have := short_iff.mpr g'; cases this)
      · simp
    obtain ⟨_, m₂, _, ok₂, e₂, h⟩ := addrtype_cut ok g e no
    refine ⟨m₂, ok₂, e₂, h, ?_⟩
    rcases first with ⟨t, rfl, letter⟩ | ⟨m, rfl⟩
    · rw [isNumberAt_iff ok₂ (by constructor <;> (rintro rfl; exact absurd letter (by decide))) e₂, letter_no_number letter]
    · cases m₂ with
      | nil => rfl
      | cons n m => cases n with
        | list _ _ => rfl
        | atom t => exact absurd (List.cons.inj (show t.text :: wordsOf m = "(" :: _ from e₂)).1 ok₂.1.2.1
  by_cases hn : isNumberAt (addrtype ns).2 = true
  · rw [ite_eq_left hn, reads_bind]
    constructor
    · rintro ⟨⟨tt, more⟩, h, h'⟩
      obtain ⟨e, he, h'⟩ := reads_bind.mp h'
      obtain ⟨ms, rfl, g⟩ := (tabletype_iff types once ok).mp h
      have okm := okAll_append.mp ok
      have e' := (reads_pure.mp h').symm
      subst e'
      unfold initial at he
      split at he
      · next c =>
        have c : more = [] := by simpa using c
        subst c
        have e' := (reads_pure.mp he).symm
        subst e'
        rw [List.append_nil]; exact .alone g
      · next c =>
        rw [wordsOf_append]
        have ge := (expr_iff f okm.2).mp he
        exact .init g ge fun h => c (by simp [(expr_empty f okm.2 ge).mp h])
    · intro g
      generalize eu : wordsOf ns = us at g
      cases g with
      | @init us vs tt e g g' no =>
        have bu : Balanced us := by
          cases g with | mk g g' g'' => exact ((address_balanced g).append (limits_balanced g')).append (ref_one g'').1
        obtain ⟨m₁, m₂, rfl, ok₁, ok₂, rfl, rfl⟩ := cut_list ok bu eu
        refine ⟨(tt, m₂), (tabletype_iff types once ok).mpr ⟨m₁, rfl, g⟩, reads_bind.mpr ⟨e, ?_, reads_pure.mpr rfl⟩⟩
        unfold initial
        rw [ite_eq_right (fun c => no ((expr_empty f ok₂ g').mpr (by simpa using c)))]
        exact (expr_iff f ok₂).mpr g'
      | alone g =>
        subst eu
        exact ⟨(_, []), (tabletype_iff types once ok).mpr ⟨ns, (List.append_nil _).symm, g⟩, reads_bind.mpr ⟨_, reads_pure.mpr rfl, reads_pure.mpr rfl⟩⟩
      | elems g g' _ _ _ =>
        obtain ⟨m₂, _, _, h, no⟩ := unnumbered eu g g'
        rw [h, no] at hn; cases hn
  · rw [ite_eq_right hn, reads_bind]
    constructor
    · rintro ⟨⟨rt, more⟩, h, h'⟩
      obtain ⟨ms, e, g⟩ := addrtype_taken ok
      have ok₂ : OkAll (addrtype ns).2 := by rw [e] at ok; exact (okAll_append.mp ok).2
      obtain ⟨n, e₂, g'⟩ := (reftype_iff types once ok₂).mp h
      have okm : OkAll more := by rw [e₂] at ok₂; exact ok₂.2
      dsimp only at h'
      split at h'
      · next inside left hg =>
        obtain ⟨_, _, _, words, oki, _⟩ := group_words okm hg
        obtain ⟨_, hd, l₁⟩ := reads_bind.mp h'
        obtain rfl : left = [] := reads_done.mp hd
        obtain ⟨es', h₁, l₂⟩ := reads_bind.mp l₁
        obtain ⟨k, h₂, l₃⟩ := reads_bind.mp l₂
        obtain ⟨x, h₃, l₄⟩ := reads_bind.mp l₃
        have ew : wordsOf ns = wordsOf ms ++ (n.words ++ "(" :: "elem" :: (wordsOf inside ++ [")"])) := by
          conv => lhs; rw [e, e₂, wordsOf_append]
          show wordsOf ms ++ (n.words ++ wordsOf more) = _; rw [words, words_nil]
        rw [ew, ← reads_pure.mp l₄]
        exact .elems g g' ((inside_iff f oki).mp h₁) (numbered_iff.mp h₂) (numbered_iff.mp h₃)
      · exact absurd h' reads_unexpected
    · intro g
      generalize eu : wordsOf ns = us at g
      cases g with
      | init g _ _ => exact absurd (numbered_ eu g) hn
      | alone g => exact absurd (numbered_ (vs := []) (by simpa using eu) g) hn
      | @elems us vs ws a rt es n x g g' g'' hn' hx =>
        obtain ⟨m₂, ok₂, e₂, h, _⟩ := unnumbered eu g g'
        rw [h]
        obtain ⟨m₃, m₄, rfl, ok₃, ok₄, e₃, e₄⟩ := cut_list ok₂ (ref_one g').1 e₂
        obtain ⟨n', rfl, rfl⟩ := one_node ok₃ (value_whole (.reftype g')) e₃
        have bw : Balanced ws := by
          rcases g'' with g'' | ⟨_, xs, g'', _⟩
          · exact list_whole item_whole g''
          · exact list_whole funcidx_whole g''
        obtain ⟨inside, left, hg, rfl, el, oki, _⟩ := group_here (word := "elem") (more := []) ok₄ (by decide) bw (by simpa using e₄)
        obtain rfl := no_words el
        refine ⟨(rt, m₄), (reftype_iff types once ok₂).mpr ⟨n', rfl, g'⟩, ?_⟩
        dsimp only; rw [hg]
        exact reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_bind.mpr ⟨es, (inside_iff f oki).mpr g'', reads_bind.mpr ⟨n, numbered_iff.mpr hn', reads_bind.mpr ⟨x, numbered_iff.mpr hx, reads_pure.mpr rfl⟩⟩⟩⟩

/-! ## Functions -/

/-- The context of a function's body: its parameters, and then its locals. -/
def bodyCtx (J : IdCtxt) (params locals : List (Option Name)) : IdCtxt := { J with LOCALS := params ++ locals }

/-- What a function is, behind its name: its type, its locals, and its body, whose locals have different names. -/
inductive FuncIs (J : IdCtxt) (s : Scope) (name : Option Name) : List String → List Entry → Prop where
  | mk {us vs ws : List String} {x : Idx} {params : List (Option Name)} {ps : List (ValType × Option Name)} {e : Expr} : Spec.Ttypeuse_ J us (x, withLocals params) → Grouped "local" (Spec.Tvaltype_ J) vs ps → Spec.Texpr_ (bodyCtx J params (ps.map (·.2))) ws e →
      Once (params ++ ps.map (·.2)) → ((ps.map (·.2)).any Option.isSome = true → (s.functionAt x).isSome = true) → FuncIs J s name (us ++ (vs ++ ws)) [Entry.one (.FUNC x (ps.map fun p => .LOCAL p.1) e) name]

theorem body_fits (f : (⟨s, [], []⟩ : Around).Fits J) {params locals : List (Option Name)} (once : Once (params ++ locals)) : Around.Fits ⟨s, params ++ locals, []⟩ (bodyCtx J params locals) where
  types := f.types
  tags := f.tags
  globals := f.globals
  mems := f.mems
  tables := f.tables
  funcs := f.funcs
  datas := f.datas
  elems := f.elems
  locals := rfl
  labels := f.labels
  fields := f.fields
  defs := f.defs
  whole := f.whole
  ok := by
    have g := f.ok
    cases g with
    | mk h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => exact .mk h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ (once_iff.mpr once) h₁₀ h₁₁ h₁₂

theorem reads_countable {x : Idx} {names : List (Option Name)} {u : Unit} : Reads (countable s x names source) u ↔ (names.any Option.isSome = true → (s.functionAt x).isSome = true) := by
  unfold countable
  split
  · next h =>
    constructor
    · intro r; split at r <;> exact absurd r reads_fail
    · intro h'
      have := h' h.1
      rw [Option.isNone_iff_eq_none.mp h.2] at this; cases this
  · next h =>
    constructor
    · intro _ a
      cases hf : s.functionAt x with
      | some _ => rfl
      | none => exact absurd ⟨a, by rw [hf]; rfl⟩ h
    · intro _; rfl

theorem use_balanced {u : TypeIdx × IdCtxt} (g : Spec.Ttypeuse_ J us u) : Balanced us := (use_fine g).balanced

/-- What ends the type use and the locals of a function: whatever its body begins with. -/
theorem group_seq (ok : OkAll ns) (h : IsSeq (wordsOf ns)) {word : String} (hw : word ∈ notStarts) (letter : (word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) : group? word ns = none := by
  refine group_not ok letter fun more e => ?_
  rcases h.begins with h | ⟨w, m, h, hs⟩ | ⟨w, m, h, hs⟩
  · rw [e] at h; cases h
  · rw [e] at h; obtain ⟨rfl, _⟩ := List.cons.inj h; rw [not_start_bracket.1] at hs; cases hs
  · rw [e] at h; obtain ⟨rfl, _⟩ := List.cons.inj (List.cons.inj h).2; rw [no_start hw] at hs; cases hs

theorem locals_first {vs : List String} {ps : List (ValType × Option Name)} (g : Grouped "local" (Spec.Tvaltype_ J) vs ps) : vs = [] ∨ ∃ more, vs = "(" :: "local" :: more := (grouped_first g).imp (·.1) id

theorem func_iff (f : (⟨s, [], []⟩ : Around).Fits J) (ok : OkAll ns) : Reads (defined s c source name .func ns) es ↔ FuncIs J s name (wordsOf ns) es := by
  have step : defined s c source name .func ns = typeuse s ns >>= fun p => locals s p.2.2 >>= fun q => countable s p.1 (q.1.map (·.2)) source >>= fun _ => unique "local" (p.2.1 ++ q.1.map (·.2)) source >>= fun _ =>
      expr ⟨s, p.2.1 ++ q.1.map (·.2), []⟩ q.2 >>= fun e => pure [Entry.one (.FUNC p.1 (q.1.map fun l => .LOCAL l.1) e) name] := rfl
  rw [step, reads_bind]
  have types : s.types = J.TYPES := f.types
  have once : Once J.TYPES := f.once .typeidx
  constructor
  · rintro ⟨⟨x, params, more⟩, h₁, l₁⟩
    obtain ⟨⟨ps, left⟩, h₂, l₂⟩ := reads_bind.mp l₁
    obtain ⟨_, h₃, l₃⟩ := reads_bind.mp l₂
    obtain ⟨_, h₄, l₄⟩ := reads_bind.mp l₃
    obtain ⟨e, h₅, l₅⟩ := reads_bind.mp l₄
    obtain ⟨m₁, rfl, g₁, _⟩ := (typeuse_spec f.knows ok).mp h₁
    have ok₁ := okAll_append.mp ok
    obtain ⟨m₂, rfl, g₂, _⟩ := (values_iff (by decide) types once ok₁.2).mp h₂
    have ok₂ := okAll_append.mp ok₁.2
    have once' : Once (params ++ ps.map (·.2)) := reads_unique.mp h₄
    rw [wordsOf_append, wordsOf_append, ← reads_pure.mp l₅]
    exact .mk g₁ g₂ ((expr_iff (body_fits f once') ok₂.2).mp h₅) once' (reads_countable.mp h₃)
  · intro g
    generalize eu : wordsOf ns = us at g
    cases g with
    | @mk us vs ws x params ps e g₁ g₂ g₃ once' some_ =>
      obtain ⟨m₁, m₂, rfl, ok₁, ok₂, rfl, e₂⟩ := cut_list ok (use_balanced g₁) eu
      obtain ⟨m₂, m₃, rfl, ok₂', ok₃, rfl, rfl⟩ := cut_list ok₂ (grouped_balanced (by decide) value_whole g₂) e₂
      have seq : IsSeq (wordsOf m₃) := by obtain ⟨g₃⟩ := g₃; exact all_closed g₃
      have no {word : String} (hw : word ∈ notStarts) (letter : (word.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true) (other : word ≠ "local") : group? word (m₂ ++ m₃) = none := by
        rcases locals_first g₂ with h | ⟨more, h⟩
        · obtain rfl := no_words h; exact group_seq ok₃ seq hw letter
        · refine group_not ok₂ letter fun more' e => ?_
          rw [wordsOf_append, h] at e
          exact other (List.cons.inj (List.cons.inj e).2).1.symm
      refine ⟨(x, params, m₂ ++ m₃), (typeuse_spec f.knows ok).mpr ⟨m₁, rfl, g₁, no (by decide) (by decide) (by decide), no (by decide) (by decide) (by decide), fun _ => no (by decide) (by decide) (by decide)⟩, ?_⟩
      refine reads_bind.mpr ⟨(ps, m₃), (values_iff (by decide) types once ok₂).mpr ⟨m₂, rfl, g₂, group_seq ok₃ seq (by decide) (by decide)⟩, ?_⟩
      exact reads_bind.mpr ⟨(), reads_countable.mpr some_, reads_bind.mpr ⟨(), reads_unique.mpr once', reads_bind.mpr ⟨e, (expr_iff (body_fits f once') ok₃).mpr g₃, reads_pure.mpr rfl⟩⟩⟩

end Wasm.Text
