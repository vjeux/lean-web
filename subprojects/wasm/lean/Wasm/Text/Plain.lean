import Std.Data.HashMap.Lemmas
import Wasm.Gen.TextInstructions
import Wasm.Text.Instructions
import Wasm.Text.Uses

/-!
# What the grammar has behind the keyword of a plain instruction

The reader goes by the rows of `Wasm.Gen.Keywords`, and for a few instructions by its own steps. `Row.Derives` and `ByHand` say what the grammar has there, with the indices that can be left out. That each instruction of the grammar is one
of these, and the other way round, is proved by cases in `Wasm.Gen.Plain` (spec 016 FR2).
-/

namespace Wasm.Text

/-- An index, as the grammar has it for what it counts. -/
def Indexed (I : IdCtxt) : Space → List String → Idx → Prop
  | .typeidx => Spec.Ttypeidx_ I
  | .tagidx => Spec.Ttagidx_ I
  | .globalidx => Spec.Tglobalidx_ I
  | .memidx => Spec.Tmemidx_ I
  | .tableidx => Spec.Ttableidx_ I
  | .funcidx => Spec.Tfuncidx_ I
  | .dataidx => Spec.Tdataidx_ I
  | .elemidx => Spec.Telemidx_ I
  | .localidx => Spec.Tlocalidx_ I
  | .labelidx => Spec.Tlabelidx_ I

/-- What stands behind a keyword with this row, and which instruction it is. -/
inductive Row.Derives (I : IdCtxt) : Row → List String → Instr → Prop where
  | alone {i : Instr} : Derives I (.alone i) [] i
  | index {s : Space} {f : Idx → Instr} {us : List String} {x : Idx} : Indexed I s us x → Derives I (.index s f) us (f x)
  | noIndex {s : Space} {f : Idx → Instr} : s.isOptional = true → Derives I (.index s f) [] (f 0)
  | indices {s_1 s_2 : Space} {f : Idx → Idx → Instr} {us vs : List String} {x y : Idx} : Indexed I s_1 us x → Indexed I s_2 vs y → Derives I (.indices s_1 s_2 f) (us ++ vs) (f x y)
  /-- `table.init` and `memory.init` with the index of their segment alone. -/
  | second {s_1 s_2 : Space} {f : Idx → Idx → Instr} {us : List String} {y : Idx} : s_1.isOptional = true → s_2 ≠ s_1 → Indexed I s_2 us y → Derives I (.indices s_1 s_2 f) us (f 0 y)
  /-- `table.copy` and `memory.copy` alone. -/
  | noIndices {s : Space} {f : Idx → Idx → Instr} : s.isOptional = true → Derives I (.indices s s f) [] (f 0 0)
  | field {f : Idx → Idx → Instr} {us vs : List String} {x i : Idx} : Spec.Ttypeidx_ I us x → Spec.Tfieldidx__ I x vs i → Derives I (.field f) (us ++ vs) (f x i)
  | lane {f : LaneIdx → Instr} {us : List String} {i : LaneIdx} : Spec.Tlaneidx us i → Derives I (.lane f) us (f i)
  | memory {k : Nat} {f : Idx → MemArg → Instr} {us vs : List String} {x : Idx} {ao : MemArg} : Spec.Tmemidx_ I us x → Spec.Tmemarg_ k vs ao → Derives I (.memory k f) (us ++ vs) (f x ao)
  | noMemory {k : Nat} {f : Idx → MemArg → Instr} {us : List String} {ao : MemArg} : Spec.Tmemarg_ k us ao → Derives I (.memory k f) us (f 0 ao)
  | memoryLane {k : Nat} {f : Idx → MemArg → LaneIdx → Instr} {us vs ws : List String} {x : Idx} {ao : MemArg} {i : LaneIdx} : Spec.Tmemidx_ I us x → Spec.Tmemarg_ k vs ao → Spec.Tlaneidx ws i →
      Derives I (.memoryLane k f) (us ++ vs ++ ws) (f x ao i)
  | noMemoryLane {k : Nat} {f : Idx → MemArg → LaneIdx → Instr} {us vs : List String} {ao : MemArg} {i : LaneIdx} : Spec.Tmemarg_ k us ao → Spec.Tlaneidx vs i → Derives I (.memoryLane k f) (us ++ vs) (f 0 ao i)

/-- Lanes one behind the other, with what one of them is. -/
def Lanes {α : Type} (G : List Char → α → Prop) (us : List String) (cs : List α) : Prop := ∃ uss, us = uss.flatten ∧ cs.length = uss.length ∧ ∀ c vs, (c, vs) ∈ List.zip cs uss → Lexeme G vs c

/-- The instructions whose operands no other has, by their keywords. -/
inductive ByHand (I : IdCtxt) : String → List String → Instr → Prop where
  | select : ByHand I "select" [] (.SELECT none)
  | selectTypes {us : List String} {ts : List ValType} : us ≠ [] → Spec.Tresult_.many I us ts → ByHand I "select" us (.SELECT (some ts))
  | br_table {uss : List (List String)} {ls : List LabelIdx} {us : List String} {l : LabelIdx} : ls.length = uss.length → (∀ l vs, (l, vs) ∈ List.zip ls uss → Spec.Tlabelidx_ I vs l) → Spec.Tlabelidx_ I us l → ByHand I "br_table" (uss.flatten ++ us) (.BR_TABLE ls l)
  | br_on_cast {us vs ws : List String} {l : LabelIdx} {rt_1 rt_2 : RefType} : Spec.Tlabelidx_ I us l → Spec.Treftype_ I vs rt_1 → Spec.Treftype_ I ws rt_2 → ByHand I "br_on_cast" (us ++ vs ++ ws) (.BR_ON_CAST l rt_1 rt_2)
  | br_on_cast_fail {us vs ws : List String} {l : LabelIdx} {rt_1 rt_2 : RefType} : Spec.Tlabelidx_ I us l → Spec.Treftype_ I vs rt_1 → Spec.Treftype_ I ws rt_2 → ByHand I "br_on_cast_fail" (us ++ vs ++ ws) (.BR_ON_CAST_FAIL l rt_1 rt_2)
  | call_indirect {us vs : List String} {x : TableIdx} {y : TypeIdx} {names : List (Option Name)} : Spec.Ttableidx_ I us x ∨ us = [] ∧ x = 0 → Spec.Ttypeuse_ I vs (y, withLocals names) → (∀ name ∈ names, name = none) →
      ByHand I "call_indirect" (us ++ vs) (.CALL_INDIRECT x (.IDX y))
  | return_call_indirect {us vs : List String} {x : TableIdx} {y : TypeIdx} {names : List (Option Name)} : Spec.Ttableidx_ I us x ∨ us = [] ∧ x = 0 → Spec.Ttypeuse_ I vs (y, withLocals names) → (∀ name ∈ names, name = none) →
      ByHand I "return_call_indirect" (us ++ vs) (.RETURN_CALL_INDIRECT x (.IDX y))
  | null {us : List String} {ht : HeapType} : Spec.Theaptype_ I us ht → ByHand I "ref.null" us (.REF_NULL ht)
  | test {us : List String} {rt : RefType} : Spec.Treftype_ I us rt → ByHand I "ref.test" us (.REF_TEST rt)
  | cast {us : List String} {rt : RefType} : Spec.Treftype_ I us rt → ByHand I "ref.cast" us (.REF_CAST rt)
  | new_fixed {us vs : List String} {x : TypeIdx} {n : U32} : Spec.Ttypeidx_ I us x → Lexeme Spec.Tu32 vs n → ByHand I "array.new_fixed" (us ++ vs) (.ARRAY_NEW_FIXED x n)
  | i32 {us : List String} {c : U32} : Lexeme Spec.Ti32 us c → ByHand I "i32.const" us (.CONST .I32 c)
  | i64 {us : List String} {c : U64} : Lexeme Spec.Ti64 us c → ByHand I "i64.const" us (.CONST .I64 c)
  | f32 {us : List String} {c : F32} : Lexeme Spec.Tf32 us c → ByHand I "f32.const" us (.CONST .F32 c)
  | f64 {us : List String} {c : F64} : Lexeme Spec.Tf64 us c → ByHand I "f64.const" us (.CONST .F64 c)
  | i8x16 {us : List String} {cs : List U8} {bytess : List (List Byte)} {i : iN 128} : cs.length = 16 → Lanes Spec.Ti8 us cs → (cs.mapM fun c => Spec.ibytes_ 8 c) = some bytess → Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i →
      ByHand I "v128.const" ("i8x16" :: us) (.VCONST .V128 i)
  | i16x8 {us : List String} {cs : List U16} {bytess : List (List Byte)} {i : iN 128} : cs.length = 8 → Lanes Spec.Ti16 us cs → (cs.mapM fun c => Spec.ibytes_ 16 c) = some bytess → Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i →
      ByHand I "v128.const" ("i16x8" :: us) (.VCONST .V128 i)
  | i32x4 {us : List String} {cs : List U32} {bytess : List (List Byte)} {i : iN 128} : cs.length = 4 → Lanes Spec.Ti32 us cs → (cs.mapM fun c => Spec.ibytes_ 32 c) = some bytess → Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i →
      ByHand I "v128.const" ("i32x4" :: us) (.VCONST .V128 i)
  | i64x2 {us : List String} {cs : List U64} {bytess : List (List Byte)} {i : iN 128} : cs.length = 2 → Lanes Spec.Ti64 us cs → (cs.mapM fun c => Spec.ibytes_ 64 c) = some bytess → Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i →
      ByHand I "v128.const" ("i64x2" :: us) (.VCONST .V128 i)
  | f32x4 {us : List String} {cs : List F32} {bytess : List (List Byte)} {i : iN 128} : cs.length = 4 → Lanes Spec.Tf32 us cs → (cs.mapM fun c => Spec.fbytes_ 32 c) = some bytess → Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i →
      ByHand I "v128.const" ("f32x4" :: us) (.VCONST .V128 i)
  | f64x2 {us : List String} {cs : List F64} {bytess : List (List Byte)} {i : iN 128} : cs.length = 2 → Lanes Spec.Tf64 us cs → (cs.mapM fun c => Spec.fbytes_ 64 c) = some bytess → Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i →
      ByHand I "v128.const" ("f64x2" :: us) (.VCONST .V128 i)
  | shuffle {uss : List (List String)} {is : List LaneIdx} (h : Instr.VSHUFFLE_ok ⟨.X .I8 ⟨16, by decide⟩ (by decide), by decide⟩ is) : is.length = 16 → is.length = uss.length → (∀ i us, (i, us) ∈ List.zip is uss → Spec.Tlaneidx us i) →
      ByHand I "i8x16.shuffle" uss.flatten (.VSHUFFLE _ is h)

/-- What the reader looks for: the row of the keyword, or what is read by hand. -/
inductive Found (I : IdCtxt) : List String → Instr → Prop where
  | row {w : String} {row : Row} {us : List String} {v : Instr} : rowOf[w]? = some row → row.Derives I us v → Found I (w :: us) v
  | hand {w : String} {us : List String} {v : Instr} : ByHand I w us v → Found I (w :: us) v

/-! ## Each keyword is there once -/

/-- A number for a word, by which the kernel can tell words apart. -/
def numberFrom (n : Nat) (cs : List Char) : Nat := cs.foldl (fun n c => n * 1114112 + c.toNat) n
def numberOf (w : String) : Nat := numberFrom 1 w.toList

theorem char_small (c : Char) : c.toNat < 1114112 := by
  have : c.toNat = c.val.toNat := rfl
  rcases c.valid with h | h <;> (rw [this]; simp only [UInt32.toNat] at *; omega)

theorem number_grows {n : Nat} (hn : 0 < n) (cs : List Char) : n ≤ numberFrom n cs := by
  induction cs generalizing n with
  | nil => exact Nat.le_refl n
  | cons c cs ih => exact Nat.le_trans (by omega) (ih (n := n * 1114112 + c.toNat) (by omega))

theorem number_back {cs : List Char} (n : Nat) (c : Char) : numberFrom n (cs ++ [c]) = numberFrom n cs * 1114112 + c.toNat := by
  unfold numberFrom; rw [List.foldl_append]; rfl

theorem chars_of_number {cs ds : List Char} (e : numberFrom 1 cs.reverse = numberFrom 1 ds.reverse) : cs = ds := by
  induction cs generalizing ds with
  | nil =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      rw [List.reverse_cons, number_back] at e
      have := number_grows (n := 1) (by omega) ds.reverse
      have : numberFrom 1 ([] : List Char).reverse = 1 := rfl
      omega
  | cons c cs ih =>
    cases ds with
    | nil =>
      rw [List.reverse_cons, number_back] at e
      have := number_grows (n := 1) (by omega) cs.reverse
      have : numberFrom 1 ([] : List Char).reverse = 1 := rfl
      omega
    | cons d ds =>
      rw [List.reverse_cons, List.reverse_cons, number_back, number_back] at e
      have hc := char_small c; have hd := char_small d
      obtain rfl := Char.toNat_inj.mp (show c.toNat = d.toNat by omega)
      have same : numberFrom 1 cs.reverse = numberFrom 1 ds.reverse := by omega
      rw [ih same]

theorem numberOf_inj {v w : String} (e : numberOf v = numberOf w) : v = w := by
  have := chars_of_number (cs := v.toList.reverse) (ds := w.toList.reverse) (by simpa [numberOf] using e)
  exact String.toList_inj.mp (List.reverse_inj.mp this)

/-- spec 016 FR2: no keyword has two rows. -/
theorem rows_once : plainRows.Pairwise fun a b => (a.1 == b.1) = false := by
  have : (plainRows.map fun p => numberOf p.1).Nodup := by decide +kernel
  exact (List.pairwise_map.mp this).imp fun h => by simpa using fun e => h (congrArg numberOf e)

theorem row_of {w : String} {row : Row} (h : (w, row) ∈ plainRows) : rowOf[w]? = some row := Std.HashMap.getElem?_ofList_of_mem (beq_self_eq_true w) rows_once h

/-- spec 016 FR2: and none of those that are read by hand has one. -/
theorem no_row {w : String} (h : w ∈ keywordsByHand) : rowOf[w]? = none := by
  refine Std.HashMap.getElem?_ofList_of_contains_eq_false ?_
  have all : ∀ n ∈ keywordsByHand.map numberOf, ¬n ∈ plainRows.map fun p => numberOf p.1 := by decide +kernel
  cases hc : (plainRows.map Prod.fst).contains w with
  | false => rfl
  | true =>
    obtain ⟨p, hp, e⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
    exact absurd (List.mem_map.mpr ⟨p, hp, by rw [e]⟩) (all _ (List.mem_map.mpr ⟨w, h, rfl⟩))

/-! ## From the grammar to the rows -/

variable {I : IdCtxt} {w : String} {us vs : List String} {v : Instr}

theorem ByHand.keyword (h : ByHand I w us v) : w ∈ keywordsByHand := by cases h <;> decide

theorem Found.of_row {row : Row} (h : Found I (w :: us) v) (r : rowOf[w]? = some row) : row.Derives I us v := by
  generalize e : w :: us = ws at h
  cases h with
  | row r' d => cases e; rw [r] at r'; cases r'; exact d
  | hand d => cases e; rw [no_row d.keyword] at r; cases r

theorem Found.of_hand (h : Found I (w :: us) v) (r : w ∈ keywordsByHand) : ByHand I w us v := by
  generalize e : w :: us = ws at h
  cases h with
  | row r' _ => cases e; rw [no_row r] at r'; cases r'
  | hand d => cases e; exact d

/-- An index is one word, whatever it counts. -/
theorem Indexed.names {s : Space} {x : Idx} (h : Indexed I s us x) : ∃ names, Spec.Tidx_ names us x := by
  cases s <;> (obtain ⟨g⟩ := h; exact ⟨_, g⟩)

theorem Indexed.word {s : Space} {x : Idx} (h : Indexed I s us x) : ∃ t, us = [t] ∧ t ≠ "(" ∧ t ≠ ")" := by
  obtain ⟨_, g⟩ := h.names; exact index_words g

theorem zero_is {names : List (Option Name)} {x : Idx} (g : Spec.Tidx_ names ["0"] x) : x = 0 := by
  have h : Spec.TuN 32 "0".toList x := by
    generalize e : ["0"] = us at g
    cases g with
    | u32 g => subst e; cases g with | token _ g => obtain ⟨g⟩ := g; exact g
    | id g _ =>
      subst e; cases g with
      | token _ g => obtain ⟨_, ⟨e, _⟩ | ⟨_, e, _⟩⟩ := id_iff.mp g <;> cases e
  have : nat? "0".toList = some x.toNat := uN_iff.mp h
  have : x.toNat = 0 := (Option.some.inj (this.symm.trans (by decide : nat? "0".toList = some 0)))
  exact BitVec.eq_of_toNat_eq this

/-- The first index of these words is the 0 in front. -/
theorem Indexed.zero {s : Space} {x : Idx} {a b : List String} (h : Indexed I s a x) (e : a ++ b = "0" :: us) : x = 0 ∧ b = us := by
  obtain ⟨t, rfl, _⟩ := h.word
  obtain ⟨rfl, rfl⟩ := List.cons.inj e
  obtain ⟨_, g⟩ := h.names
  exact ⟨zero_is g, rfl⟩

/-- No part of the place in a memory is the number 0. -/
theorem memarg_no_zero {k : Nat} {ao : MemArg} : ¬Spec.Tmemarg_ k ("0" :: us) ao := by
  intro h
  generalize e : "0" :: us = ws at h
  cases h with
  | mk o a =>
    cases o with
    | token _ g =>
      obtain ⟨rfl, _⟩ := List.cons.inj e
      generalize e' : "0".toList = t at g
      cases g <;> cases e'
    | nothing _ =>
      cases a with
      | token _ g =>
        obtain ⟨rfl, _⟩ := List.cons.inj e
        generalize e' : "0".toList = t at g
        cases g <;> cases e'
      | nothing _ => cases e

theorem without_index {s : Space} {f : Idx → Instr} (r : rowOf[w]? = some (.index s f)) (o : s.isOptional = true) (h : Found I [w, "0"] v) : Found I [w] v := by
  have d := h.of_row r
  generalize e : ["0"] = us at d
  cases d with
  | index g => obtain ⟨rfl, _⟩ := g.zero (b := []) (us := []) (by rw [List.append_nil, ← e]); exact .row r (.noIndex o)
  | noIndex _ => cases e

theorem without_indices {s : Space} {f : Idx → Idx → Instr} (r : rowOf[w]? = some (.indices s s f)) (o : s.isOptional = true) (h : Found I [w, "0", "0"] v) : Found I [w] v := by
  have d := h.of_row r
  generalize e : ["0", "0"] = us at d
  cases d with
  | indices g g' =>
    obtain ⟨rfl, rfl⟩ := g.zero (us := ["0"]) e.symm
    obtain ⟨rfl, _⟩ := g'.zero (b := []) (us := []) rfl
    exact .row r (.noIndices o)
  | second _ ne _ => exact absurd rfl ne
  | noIndices _ => cases e

theorem without_first {s_1 s_2 : Space} {f : Idx → Idx → Instr} {y : Idx} (r : rowOf[w]? = some (.indices s_1 s_2 f)) (o : s_1.isOptional = true) (ne : s_2 ≠ s_1) (g : Indexed I s_2 us y) (h : Found I ([w, "0"] ++ us) v) : Found I ([w] ++ us) v := by
  have d : Row.Derives I _ ("0" :: us) v := h.of_row r
  generalize e : "0" :: us = ws at d
  cases d with
  | indices g_1 g_2 => obtain ⟨rfl, rfl⟩ := g_1.zero e.symm; exact .row r (.second o ne g_2)
  | second _ _ g' =>
    obtain ⟨_, rfl, _⟩ := g.word; obtain ⟨_, rfl, _⟩ := g'.word
    cases e
  | noIndices _ => exact absurd rfl ne

theorem without_memory {k : Nat} {f : Idx → MemArg → Instr} (r : rowOf[w]? = some (.memory k f)) (h : Found I ([w, "0"] ++ us) v) : Found I ([w] ++ us) v := by
  have d : Row.Derives I _ ("0" :: us) v := h.of_row r
  generalize e : "0" :: us = ws at d
  cases d with
  | memory g g' => obtain ⟨rfl, rfl⟩ := Indexed.zero (s := .memidx) g e.symm; exact .row r (.noMemory g')
  | noMemory g => subst e; exact absurd g memarg_no_zero

theorem without_memory_lane {k : Nat} {f : Idx → MemArg → LaneIdx → Instr} {ao : MemArg} {i : LaneIdx} (r : rowOf[w]? = some (.memoryLane k f)) (_ : Spec.Tmemarg_ k us ao) (gi : Spec.Tlaneidx vs i) (h : Found I ([w, "0"] ++ us ++ vs) v) : Found I ([w] ++ us ++ vs) v := by
  have d : Row.Derives I _ ("0" :: (us ++ vs)) v := h.of_row r
  generalize e : "0" :: (us ++ vs) = ws at d
  have one {us : List String} {i : LaneIdx} (g : Spec.Tlaneidx us i) : us.length = 1 := by
    obtain ⟨g⟩ := g
    cases g with
    | token _ _ => rfl
    | nothing g => obtain ⟨g⟩ := g; obtain ⟨_, _, e, _⟩ := uN_head g; cases e
  cases d with
  | @memoryLane _ _ us₁ vs₁ ws₁ _ _ _ g g' g'' =>
    rw [List.append_assoc] at e
    obtain ⟨rfl, e'⟩ := Indexed.zero (s := .memidx) g e.symm
    have := Found.row (I := I) r (.noMemoryLane g' g'')
    rw [e'] at this
    simpa using this
  | @noMemoryLane _ _ us₁ vs₁ _ _ g g' =>
    have l := congrArg List.length e
    simp only [List.length_cons, List.length_append, one gi, one g'] at l
    cases us₁ with
    | nil => simp at l
    | cons u us₁ => obtain ⟨rfl, _⟩ := List.cons.inj e; exact absurd g memarg_no_zero

theorem hand_zero {x : TableIdx} {a b : List String} (h : Spec.Ttableidx_ I a x ∨ a = [] ∧ x = 0) (e : a ++ b = "0" :: us) (no : ∀ r, b ≠ "0" :: r) : x = 0 ∧ b = us := by
  rcases h with h | ⟨rfl, rfl⟩
  · exact Indexed.zero (s := .tableidx) h e
  · exact absurd e (no us)

/-! ## From the rows to the grammar -/

/-- What stands in a row, the grammar derives. -/
def Sound (I : IdCtxt) (p : String × Row) : Prop := ∀ us v, p.2.Derives I us v → Spec.Tplaininstr_ I (p.1 :: us) v

def AllSound (I : IdCtxt) (ps : List (String × Row)) : Prop := ∀ p ∈ ps, Sound I p

theorem AllSound.nil : AllSound I [] := nofun
theorem AllSound.cons {p : String × Row} {ps : List (String × Row)} (h : Sound I p) (hs : AllSound I ps) : AllSound I (p :: ps) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h
  · exact hs q hq

theorem Sound.alone {i : Instr} (h : Spec.Tplaininstr_ I [w] i) : Sound I (w, .alone i) := by rintro _ _ ⟨⟩; exact h

theorem zero_read (s : Space) : Indexed I s ["0"] 0 := by
  have z (names : List (Option Name)) : Spec.Tidx_ names ["0"] 0 := .u32 (.token (by decide) (.mk (uN_iff.mpr (by decide))))
  cases s <;> exact .mk (z _)

theorem Sound.index {s : Space} {f : Idx → Instr} (no : s.isOptional = false) (h : ∀ {us x}, Indexed I s us x → Spec.Tplaininstr_ I ([w] ++ us) (f x)) : Sound I (w, .index s f) := by
  intro us v d
  cases d with
  | index g => exact h g
  | noIndex o => rw [no] at o; cases o

theorem Sound.index_or_none {s : Space} {f : Idx → Instr} (h : ∀ {us x}, Indexed I s us x → Spec.Tplaininstr_ I ([w] ++ us) (f x)) (a : ∀ {v}, Spec.Tplaininstr_ I [w, "0"] v → Spec.Tplaininstr_ I [w] v) : Sound I (w, .index s f) := by
  intro us v d
  cases d with
  | index g => exact h g
  | noIndex o => exact a (h (zero_read s))

theorem Sound.indices {s_1 s_2 : Space} {f : Idx → Idx → Instr} (no : s_1.isOptional = false) (h : ∀ {us vs x y}, Indexed I s_1 us x → Indexed I s_2 vs y → Spec.Tplaininstr_ I ([w] ++ us ++ vs) (f x y)) : Sound I (w, .indices s_1 s_2 f) := by
  intro us v d
  cases d with
  | indices g g' => exact h g g'
  | second o _ _ => rw [no] at o; cases o
  | noIndices o => rw [no] at o; cases o

theorem Sound.copy {s : Space} {f : Idx → Idx → Instr} (h : ∀ {us vs x y}, Indexed I s us x → Indexed I s vs y → Spec.Tplaininstr_ I ([w] ++ us ++ vs) (f x y)) (a : ∀ {v}, Spec.Tplaininstr_ I [w, "0", "0"] v → Spec.Tplaininstr_ I [w] v) : Sound I (w, .indices s s f) := by
  intro us v d
  cases d with
  | indices g g' => exact h g g'
  | second _ ne _ => exact absurd rfl ne
  | noIndices o => exact a (h (zero_read s) (zero_read s))

theorem Sound.init {s_1 s_2 : Space} {f : Idx → Idx → Instr} (ne : s_2 ≠ s_1) (h : ∀ {us vs x y}, Indexed I s_1 us x → Indexed I s_2 vs y → Spec.Tplaininstr_ I ([w] ++ us ++ vs) (f x y))
    (a : ∀ {us y v}, Indexed I s_2 us y → Spec.Tplaininstr_ I ([w, "0"] ++ us) v → Spec.Tplaininstr_ I ([w] ++ us) v) : Sound I (w, .indices s_1 s_2 f) := by
  intro us v d
  cases d with
  | indices g g' => exact h g g'
  | second o _ g => exact a g (h (zero_read s_1) g)
  | noIndices o => exact absurd rfl ne

theorem Sound.field {f : Idx → Idx → Instr} (h : ∀ {us vs x i}, Spec.Ttypeidx_ I us x → Spec.Tfieldidx__ I x vs i → Spec.Tplaininstr_ I ([w] ++ us ++ vs) (f x i)) : Sound I (w, .field f) := by
  intro us v d; cases d with | field g g' => exact h g g'

theorem Sound.lane {f : LaneIdx → Instr} (h : ∀ {us i}, Spec.Tlaneidx us i → Spec.Tplaininstr_ I ([w] ++ us) (f i)) : Sound I (w, .lane f) := by
  intro us v d; cases d with | lane g => exact h g

theorem Sound.memory {k : Nat} {f : Idx → MemArg → Instr} (h : ∀ {us vs x ao}, Spec.Tmemidx_ I us x → Spec.Tmemarg_ k vs ao → Spec.Tplaininstr_ I ([w] ++ us ++ vs) (f x ao))
    (a : ∀ {us ao v}, Spec.Tmemarg_ k us ao → Spec.Tplaininstr_ I ([w, "0"] ++ us) v → Spec.Tplaininstr_ I ([w] ++ us) v) : Sound I (w, .memory k f) := by
  intro us v d
  cases d with
  | memory g g' => exact h g g'
  | noMemory g => exact a g (h (zero_read .memidx) g)

theorem Sound.memoryLane {k : Nat} {f : Idx → MemArg → LaneIdx → Instr} (h : ∀ {us vs ws x ao i}, Spec.Tmemidx_ I us x → Spec.Tmemarg_ k vs ao → Spec.Tlaneidx ws i → Spec.Tplaininstr_ I ([w] ++ us ++ vs ++ ws) (f x ao i))
    (a : ∀ {us ao vs i v}, Spec.Tmemarg_ k us ao → Spec.Tlaneidx vs i → Spec.Tplaininstr_ I ([w, "0"] ++ us ++ vs) v → Spec.Tplaininstr_ I ([w] ++ us ++ vs) v) : Sound I (w, .memoryLane k f) := by
  intro us v d
  cases d with
  | memoryLane g g' g'' => exact h g g' g''
  | noMemoryLane g g' => exact a g g' (h (zero_read .memidx) g g')

theorem AllSound.append {ps qs : List (String × Row)} (h : AllSound I ps) (h' : AllSound I qs) : AllSound I (ps ++ qs) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact h p hp
  · exact h' p hp

/-! ## What is read by hand -/

theorem hand_SELECT : ByHand I "select" [] (.SELECT none) := .select

theorem hand_SELECT_2 {ts : List ValType} {us : List String} (g : Spec.Tresult_.many I us ts) (no : ¬Spec.Tplaininstr_.before_SELECT_2 I (["select"] ++ us)) : ByHand I "select" us (.SELECT (some ts)) :=
  .selectTypes (by rintro rfl; exact no .SELECT) g

theorem hand_BR_TABLE {ls : List LabelIdx} {l : LabelIdx} {uss : List (List String)} (same : ls.length = uss.length) (each : ∀ l vs, (l, vs) ∈ List.zip ls uss → Spec.Tlabelidx_ I vs l) (g : Spec.Tlabelidx_ I us l) :
    ByHand I "br_table" (uss.flatten ++ us) (.BR_TABLE ls l) := .br_table same each g

theorem hand_BR_ON_CAST {ws : List String} {l : LabelIdx} {rt_1 rt_2 : RefType} (g : Spec.Tlabelidx_ I us l) (g_1 : Spec.Treftype_ I vs rt_1) (g_2 : Spec.Treftype_ I ws rt_2) : ByHand I "br_on_cast" (us ++ vs ++ ws) (.BR_ON_CAST l rt_1 rt_2) :=
  .br_on_cast g g_1 g_2
theorem hand_BR_ON_CAST_FAIL {ws : List String} {l : LabelIdx} {rt_1 rt_2 : RefType} (g : Spec.Tlabelidx_ I us l) (g_1 : Spec.Treftype_ I vs rt_1) (g_2 : Spec.Treftype_ I ws rt_2) : ByHand I "br_on_cast_fail" (us ++ vs ++ ws) (.BR_ON_CAST_FAIL l rt_1 rt_2) :=
  .br_on_cast_fail g g_1 g_2

theorem hand_CALL_INDIRECT_IDX {x y : Idx} {I' : IdCtxt} {names : List (Option Name)} (g : Spec.Ttableidx_ I us x) (g' : Spec.Ttypeuse_ I vs (y, I')) (e : I' = withLocals names) (no : ∀ name ∈ names, name = none) : ByHand I "call_indirect" (us ++ vs) (.CALL_INDIRECT x (.IDX y)) :=
  .call_indirect (.inl g) (e ▸ g') no
theorem hand_RETURN_CALL_INDIRECT_IDX {x y : Idx} {I' : IdCtxt} {names : List (Option Name)} (g : Spec.Ttableidx_ I us x) (g' : Spec.Ttypeuse_ I vs (y, I')) (e : I' = withLocals names) (no : ∀ name ∈ names, name = none) :
    ByHand I "return_call_indirect" (us ++ vs) (.RETURN_CALL_INDIRECT x (.IDX y)) := .return_call_indirect (.inl g) (e ▸ g') no

theorem params_first {ps : List (ValType × Option Name)} (g : Spec.Tparam_.many I us ps) : us = [] ∨ us.head? = some "(" := by
  induction g using Spec.Tparam_.many.rec (motive_1 := fun us _ _ => us.head? = some "(") with
  | mk => rfl
  | nil => exact .inl rfl
  | @cons first _ _ _ _ _ h _ => cases first with | nil => cases h | cons => exact .inr h
  | abbrev_param => exact .inr rfl

theorem results_first {ts : List ValType} (g : Spec.Tresult_.many I us ts) : us = [] ∨ us.head? = some "(" := by
  induction g using Spec.Tresult_.many.rec (motive_1 := fun us _ _ => us.head? = some "(") with
  | mk => rfl
  | nil => exact .inl rfl
  | @cons first _ _ _ _ _ h _ => cases first with | nil => cases h | cons => exact .inr h
  | abbrev_result => exact .inr rfl

/-- A type use begins with a bracket, if it has a word. -/
theorem use_first {u : TypeIdx × IdCtxt} (g : Spec.Ttypeuse_ I us u) : us = [] ∨ us.head? = some "(" := by
  cases g with
  | abbrev_param _ g g' _ _ _ _ =>
    rcases params_first g with rfl | h
    · exact results_first g'
    · refine .inr ?_
      rw [List.head?_append, h]; rfl
  | _ => exact .inr rfl

theorem use_no_zero {u : TypeIdx × IdCtxt} : ¬Spec.Ttypeuse_ I ("0" :: us) u := fun g => by
  rcases use_first g with h | h <;> simp at h

theorem hand_abbrev_call_indirect {u : TypeIdx × IdCtxt} (_ : Spec.Ttypeuse_ I us u) (h : Found I (["call_indirect", "0"] ++ us) v) : ByHand I "call_indirect" us v := by
  have d : ByHand I _ ("0" :: us) v := Found.of_hand (w := "call_indirect") h (by decide)
  generalize e : "0" :: us = ws at d
  generalize ew : "call_indirect" = w at d
  cases d with
  | call_indirect g g' no =>
    obtain ⟨rfl, rfl⟩ := hand_zero g e.symm (by rintro r rfl; exact use_no_zero g')
    exact .call_indirect (us := []) (.inr ⟨rfl, rfl⟩) g' no
  | _ => simp at ew
theorem hand_abbrev_return_call_indirect {u : TypeIdx × IdCtxt} (_ : Spec.Ttypeuse_ I us u) (h : Found I (["return_call_indirect", "0"] ++ us) v) : ByHand I "return_call_indirect" us v := by
  have d : ByHand I _ ("0" :: us) v := Found.of_hand (w := "return_call_indirect") h (by decide)
  generalize e : "0" :: us = ws at d
  generalize ew : "return_call_indirect" = w at d
  cases d with
  | return_call_indirect g g' no =>
    obtain ⟨rfl, rfl⟩ := hand_zero g e.symm (by rintro r rfl; exact use_no_zero g')
    exact .return_call_indirect (us := []) (.inr ⟨rfl, rfl⟩) g' no
  | _ => simp at ew

theorem hand_REF_NULL {ht : HeapType} (g : Spec.Theaptype_ I us ht) : ByHand I "ref.null" us (.REF_NULL ht) := .null g
theorem hand_REF_TEST {rt : RefType} (g : Spec.Treftype_ I us rt) : ByHand I "ref.test" us (.REF_TEST rt) := .test g
theorem hand_REF_CAST {rt : RefType} (g : Spec.Treftype_ I us rt) : ByHand I "ref.cast" us (.REF_CAST rt) := .cast g
theorem hand_ARRAY_NEW_FIXED {x : Idx} {n : U32} (g : Spec.Ttypeidx_ I us x) (g' : Lexeme Spec.Tu32 vs n) : ByHand I "array.new_fixed" (us ++ vs) (.ARRAY_NEW_FIXED x n) := .new_fixed g g'
theorem hand_CONST_I32 {c : U32} (g : Lexeme Spec.Ti32 us c) : ByHand I "i32.const" us (.CONST .I32 c) := .i32 g
theorem hand_CONST_I64 {c : U64} (g : Lexeme Spec.Ti64 us c) : ByHand I "i64.const" us (.CONST .I64 c) := .i64 g
theorem hand_CONST_F32 {c : F32} (g : Lexeme Spec.Tf32 us c) : ByHand I "f32.const" us (.CONST .F32 c) := .f32 g
theorem hand_CONST_F64 {c : F64} (g : Lexeme Spec.Tf64 us c) : ByHand I "f64.const" us (.CONST .F64 c) := .f64 g

section
variable {uss : List (List String)} {bytess : List (List Byte)} {i : iN 128}
theorem hand_VCONST_V128 {cs : List U8} (many : cs.length = 16) (same : cs.length = uss.length) (each : ∀ c us, (c, us) ∈ List.zip cs uss → Lexeme Spec.Ti8 us c) (b : (cs.mapM fun c => Spec.ibytes_ 8 c) = some bytess) (is : Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i) :
    ByHand I "v128.const" ("i8x16" :: uss.flatten) (.VCONST .V128 i) := .i8x16 many ⟨uss, rfl, same, each⟩ b is
theorem hand_VCONST_V128_2 {cs : List U16} (many : cs.length = 8) (same : cs.length = uss.length) (each : ∀ c us, (c, us) ∈ List.zip cs uss → Lexeme Spec.Ti16 us c) (b : (cs.mapM fun c => Spec.ibytes_ 16 c) = some bytess) (is : Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i) :
    ByHand I "v128.const" ("i16x8" :: uss.flatten) (.VCONST .V128 i) := .i16x8 many ⟨uss, rfl, same, each⟩ b is
theorem hand_VCONST_V128_3 {cs : List U32} (many : cs.length = 4) (same : cs.length = uss.length) (each : ∀ c us, (c, us) ∈ List.zip cs uss → Lexeme Spec.Ti32 us c) (b : (cs.mapM fun c => Spec.ibytes_ 32 c) = some bytess) (is : Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i) :
    ByHand I "v128.const" ("i32x4" :: uss.flatten) (.VCONST .V128 i) := .i32x4 many ⟨uss, rfl, same, each⟩ b is
theorem hand_VCONST_V128_4 {cs : List U64} (many : cs.length = 2) (same : cs.length = uss.length) (each : ∀ c us, (c, us) ∈ List.zip cs uss → Lexeme Spec.Ti64 us c) (b : (cs.mapM fun c => Spec.ibytes_ 64 c) = some bytess) (is : Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i) :
    ByHand I "v128.const" ("i64x2" :: uss.flatten) (.VCONST .V128 i) := .i64x2 many ⟨uss, rfl, same, each⟩ b is
theorem hand_VCONST_V128_5 {cs : List F32} (many : cs.length = 4) (same : cs.length = uss.length) (each : ∀ c us, (c, us) ∈ List.zip cs uss → Lexeme Spec.Tf32 us c) (b : (cs.mapM fun c => Spec.fbytes_ 32 c) = some bytess) (is : Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i) :
    ByHand I "v128.const" ("f32x4" :: uss.flatten) (.VCONST .V128 i) := .f32x4 many ⟨uss, rfl, same, each⟩ b is
theorem hand_VCONST_V128_6 {cs : List F64} (many : cs.length = 2) (same : cs.length = uss.length) (each : ∀ c us, (c, us) ∈ List.zip cs uss → Lexeme Spec.Tf64 us c) (b : (cs.mapM fun c => Spec.fbytes_ 64 c) = some bytess) (is : Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i) :
    ByHand I "v128.const" ("f64x2" :: uss.flatten) (.VCONST .V128 i) := .f64x2 many ⟨uss, rfl, same, each⟩ b is

theorem hand_VSHUFFLE_X_I8_16 {is : List LaneIdx} {h : Dim.mk_ok 16} {h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)} {h_2 : BShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)} {h_3 : Instr.VSHUFFLE_ok (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) is}
    (many : is.length = 16) (same : is.length = uss.length) (each : ∀ i us, (i, us) ∈ List.zip is uss → Spec.Tlaneidx us i) : ByHand I "i8x16.shuffle" uss.flatten (.VSHUFFLE (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) is h_3) := .shuffle h_3 many same each
end

end Wasm.Text
