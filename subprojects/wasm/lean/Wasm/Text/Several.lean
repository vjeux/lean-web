import Wasm.Text.Single

/-!
# Declarations that stand for several

An inline export, a memory or a table with its contents, and an import of several things are written out by the grammar (spec 016 FR2).
-/

namespace Wasm.Text

variable {I : Around} {J K : IdCtxt} {s : Scope} {c : Counts} {name : Option Name} {ns : List Node} {us vs ids : List String} {es fs : List Entry} {k : Extern}

/-- Declarations one behind the other, each with what is counted in front of it. -/
inductive DeclsAre (J : IdCtxt) (s : Scope) : Counts → List String → List Entry → Prop where
  | nil {c : Counts} : DeclsAre J s c [] []
  | cons {c : Counts} {us vs : List String} {es fs : List Entry} : DeclIs J s c us es → DeclsAre J s (es.foldl Counts.add c) vs fs → DeclsAre J s c (us ++ vs) (es ++ fs)

/-- The values of the grammar, as it has them: contexts beside declarations. -/
theorem values_zip (es : List Entry) : (List.zip (es.map (·.context)) (es.map (·.decl))).map (fun (I_1, decl_1) => (decl_1, I_1)) = es.map Entry.value := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, List.zip_cons_cons, ih]; rfl

/-- One declaration in front of others. -/
theorem chain_one {e : Entry} (g : Spec.Tdecl_ J us e.value) (h : Spec.Tdecldots_ J (K ++ e.context) vs (fs.map Entry.value)) : Spec.Tdecldots_ J K (us ++ vs) ((e :: fs).map Entry.value) := by
  have := Spec.Tdecldots_.decldots (J := K) (decl_1 := e.decl) (I_1 := e.context) (I_2s := fs.map (·.context)) (decl_2s := fs.map (·.decl)) g (by simp) (by rw [values_zip]; exact h)
  rw [values_zip] at this; exact this

theorem chain_alone {e : Entry} (g : Spec.Tdecl_ J us e.value) : Spec.Tdecldots_ J K us ([e].map Entry.value) := by simpa using chain_one (vs := []) (fs := []) g .mk

/-- Several in front of others: whatever they are written as, they are declarations themselves. -/
inductive Many (J K : IdCtxt) (us : List String) (vs : List (Decl × IdCtxt)) : Prop where
  | tag : Spec.Texporttag_ J K us vs → Many J K us vs
  | global : Spec.Texportglobal_ J K us vs → Many J K us vs
  | memory : Spec.Texportmem_ J K us vs → Many J K us vs
  | table : Spec.Texporttable_ J K us vs → Many J K us vs
  | func : Spec.Texportfunc_ J K us vs → Many J K us vs
  | data : Spec.Tdatamem_ J K us vs → Many J K us vs
  | elem : Spec.Telemtable_ J K us vs → Many J K us vs
  | imports : Spec.Timports_ J K us vs → Many J K us vs

theorem chain_many (g : Many J K us (es.map Entry.value)) (h : Spec.Tdecldots_ J (K ++ Spec.concat_idctxt (es.map (·.context))) vs (fs.map Entry.value)) : Spec.Tdecldots_ J K (us ++ vs) ((es ++ fs).map Entry.value) := by
  have l (es : List Entry) : (es.map (·.context)).length = (es.map (·.decl)).length := by simp
  rw [← values_zip es] at g
  rw [← values_zip fs] at h
  rw [List.map_append, ← values_zip es, ← values_zip fs]
  cases g with
  | tag g => exact .decldots_2 (l es) g (l fs) h
  | global g => exact .decldots_3 (l es) g (l fs) h
  | memory g => exact .decldots_4 (l es) g (l fs) h
  | table g => exact .decldots_5 (l es) g (l fs) h
  | func g => exact .decldots_6 (l es) g (l fs) h
  | data g => exact .decldots_7 (l es) g (l fs) h
  | elem g => exact .decldots_8 (l es) g (l fs) h
  | imports g => exact .decldots_9 (l es) g (l fs) h

theorem chain_all (g : Many J K us (es.map Entry.value)) : Spec.Tdecldots_ J K us (es.map Entry.value) := by simpa using chain_many (vs := []) (fs := []) g .mk

/-! ## Numbers that the grammar writes -/

theorem u32_written (x : U32) : ∃ w, Lexeme Spec.Tu32 [w] x ∧ ∀ s, Indexed J s [w] x := by
  obtain ⟨w, some_, g⟩ := number_written x
  have h : Lexeme Spec.Tu32 [w] x := .token some_ (.mk g)
  exact ⟨w, h, fun s => indexed_iff.mpr (.u32 h)⟩
theorem u64_written (x : U64) : ∃ w, Lexeme Spec.Tu64 [w] x := by obtain ⟨w, some_, g⟩ := number_written x; exact ⟨w, .token some_ (.mk g)⟩

/-- As many pages as some bytes fill. -/
theorem pages_iff {n : U64} {k : Nat} : (n.toNat : Int) = Spec.ceilz ((k : Rat) / ((64 * Spec.Ki : Nat) : Rat)) ↔ n.toNat = (k + 65535) / 65536 := by
  have ki : 64 * Spec.Ki = 65536 := rfl
  rw [ki]
  have floor_ : Spec.ceilz ((k : Rat) / ((65536 : Nat) : Rat)) = (((k + 65535) / 65536 : Nat) : Int) := by
    unfold Spec.ceilz
    have : Spec.floorz (-((k : Rat) / ((65536 : Nat) : Rat))) = -(((k + 65535) / 65536 : Nat) : Int) := by
      refine Spec.floorz_iff.mpr ?_
      have h₁ : 65536 * ((k + 65535) / 65536) ≤ k + 65535 := Nat.mul_div_le ..
      have h₂ : k + 65535 < 65536 * ((k + 65535) / 65536) + 65536 := by omega
      generalize (k + 65535) / 65536 = m at h₁ h₂
      have h₁' : (65536 : Rat) * (m : Rat) ≤ (k : Rat) + 65535 := by exact_mod_cast h₁
      have h₂ : k ≤ 65536 * m := by omega
      have h₂' : (k : Rat) ≤ (65536 : Rat) * (m : Rat) := by exact_mod_cast h₂
      constructor <;> grind
    rw [this]; omega
  rw [floor_]; omega

/-! ## Contents inside of a memory or a table -/

def constOf : AddrType → String
  | .I32 => "i32.const"
  | .I64 => "i64.const"

theorem zero_word (a : AddrType) : Spec.Toffsetexpr_ J ["(", constOf a, "0", ")"] (zero a) := by
  have digits {N : Nat} : Spec.TuN N "0".toList (0 : uN N) := uN_iff.mpr (by rw [show nat? "0".toList = some 0 from rfl]; simp)
  have fold {w : String} {i : Instr} (g : Spec.Tplaininstr_ J [w, "0"] i) : Spec.Tfoldedinstr_ J ["(", w, "0", ")"] [i] := by
    have := Spec.Tfoldedinstr_.abbrev_plaininstr (bs := [w, "0"]) (bs_1 := []) (instrs := []) (instrs_1 := [i]) g derived_nil (by simpa using derived_one (.plaininstr g))
    simpa using this
  cases a with
  | I32 => exact within_offset.fold' (by decide) (fold (.CONST_I32 (bs := ["0"]) (.token (by decide) (.mk (.uN digits)))))
  | I64 => exact within_offset.fold' (by decide) (fold (.CONST_I64 (bs := ["0"]) (.token (by decide) (.mk (.uN digits)))))

theorem data_many (hc : Counted c K) (h : IdIs ids name) {a : AddrType} {bytes : List Byte} {n : U64} {x : Idx} (g : Spec.Taddrtype us a) (g' : Spec.Tdatastring vs bytes) (hn : n.toNat = (bytes.length + 65535) / 65536) (hx : x.toNat = c.mems) :
    Many J K ("(" :: "memory" :: (ids ++ (us ++ "(" :: "data" :: (vs ++ [")"]) ++ [")"]))) ((dataEntries a bytes n x name).map Entry.value) := by
  obtain ⟨wn, hwn⟩ := u64_written n
  obtain ⟨wx, hwx, ix⟩ := u32_written (J := J) x
  have first : Spec.Tdecl_ J ("(" :: "memory" :: (ids ++ ((us ++ ([wn] ++ [wn])) ++ [")"]))) (Entry.one (.MEMORY (.PAGE a ⟨n, some n⟩ none)) name).value := memory_decl h (.PAGE g (.u64_2 hwn hwn))
  have second : Spec.Tdecl_ J ("(" :: "data" :: ([] ++ (["(", "memory", wx, ")"] ++ (["(", constOf a, "0", ")"] ++ (vs ++ [")"]))))) (Entry.one (.DATA bytes (.ACTIVE x (zero a))) none).value :=
    dataAt_decl (.inl ⟨rfl, rfl⟩) (.mk (bs := [wx]) (ix .memidx)) (zero_word a) g'
  have both := chain_one (K := K) first (chain_alone second)
  obtain ⟨bs?, same, each, rfl⟩ := h.parts'
  refine .data ?_
  cases a with
  | I32 => exact of_words (Spec.Tdatamem_.abbrev_memory same each g g' (hx.trans hc.mems.symm) rfl (by decide) (pages_iff.mpr hn) hwn hwx (of_words both (by simp [constOf]) rfl)) (by simp) rfl
  | I64 => exact of_words (Spec.Tdatamem_.abbrev_memory_2 same each g g' (hx.trans hc.mems.symm) rfl (by decide) (pages_iff.mpr hn) hwn hwx (of_words both (by simp [constOf]) rfl)) (by simp) rfl

theorem elem_many (f : I.Fits J) (hc : Counted c K) (h : IdIs ids name) {ws : List String} {a : AddrType} {rt : RefType} {es : List Expr} {n : U64} {x : Idx} (g : Spec.Taddrtype us a) (g' : Spec.Treftype_ J vs rt) (g'' : InTable J ws es) (hn : n.toNat = es.length) (hx : x.toNat = c.tables) :
    Many J K ("(" :: "table" :: (ids ++ (us ++ (vs ++ "(" :: "elem" :: (ws ++ [")"])) ++ [")"]))) ((elemEntries a rt es n x name).map Entry.value) := by
  obtain ⟨wn, hwn⟩ := u64_written n
  obtain ⟨wx, hwx, ix⟩ := u32_written (J := J) x
  have first : Spec.Tdecl_ J ("(" :: "table" :: (ids ++ ((us ++ ([wn] ++ [wn]) ++ vs) ++ [")"]))) (Entry.one (.TABLE (.mk a ⟨n, some n⟩ rt) [.REF_NULL rt.heaptype]) name).value := table_alone h (.mk g (.u64_2 hwn hwn) g')
  have second {ts : List String} (list : Spec.Telemlist_ J ts (rt, es)) : Spec.Tdecl_ J ("(" :: "elem" :: ([] ++ ((["(", "table", wx, ")"] ++ (["(", constOf a, "0", ")"] ++ ts)) ++ [")"]))) (Entry.one (.ELEM rt es (.ACTIVE x (zero a))) none).value :=
    elem_decl f (.inl ⟨rfl, rfl⟩) (.active (.mk (bs := [wx]) (ix .tableidx)) (zero_word a) list)
  have both {ts : List String} (list : Spec.Telemlist_ J ts (rt, es)) := chain_one (K := K) first (chain_alone (second list))
  obtain ⟨bs?, same, each, rfl⟩ := h.parts'
  refine .elem ?_
  rcases g'' with list | ⟨some_, xs, list, rfl⟩
  · have both := both (.mk g' list)
    cases a with
    | I32 => exact of_words (Spec.Telemtable_.abbrev_table same each g g' list (hx.trans hc.tables.symm) rfl hn hwn hwx (of_words both (by simp [constOf]) rfl)) (by simp) rfl
    | I64 => exact of_words (Spec.Telemtable_.abbrev_table_2 same each g g' list (hx.trans hc.tables.symm) rfl hn hwn hwx (of_words both (by simp [constOf]) rfl)) (by simp) rfl
  · obtain ⟨len, each', small⟩ := list
    rename_i bss
    have items : Spec.Tlist (Spec.Telemexpr_ J) (written_ bss) (xs.map fun x => [.REF_FUNC x]) := by
      refine .mk (bss := bss.map fun bs => "(" :: "ref.func" :: (bs ++ [")"])) (by simpa using len) ?_ (by simpa using small)
      intro e bs hm
      obtain ⟨i, hi, e'⟩ := List.mem_iff_getElem.mp hm
      have hi' : i < (List.zip (xs.map fun x => [Instr.REF_FUNC x]) (bss.map fun bs => "(" :: "ref.func" :: (bs ++ [")"]))).length := hi
      rw [List.length_zip, List.length_map, List.length_map] at hi'
      have e' : [Instr.REF_FUNC xs[i]] = e ∧ "(" :: "ref.func" :: (bss[i] ++ [")"]) = bs := by simpa using e'
      rw [← e'.1, ← e'.2]
      exact func_item (each' _ _ (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩))
    have both := both (.mk g' items)
    have no : xs ≠ [] := by rintro rfl; obtain rfl := List.length_eq_zero_iff.mp len.symm; exact some_ rfl
    cases a with
    | I32 => exact of_words (Spec.Telemtable_.abbrev_table_3 same each g g' no len each' (hx.trans hc.tables.symm) rfl (by simpa using hn) hwn hwx (of_words both (by simp [written_, constOf]) rfl)) (by simp) rfl
    | I64 => exact of_words (Spec.Telemtable_.abbrev_table_4 same each g g' no len each' (hx.trans hc.tables.symm) rfl (by simpa using hn) hwn hwx (of_words both (by simp [written_, constOf]) rfl)) (by simp) rfl

/-! ## Inline exports -/

theorem re_words {G : List String → Prop} {us vs : List String} (g : G us) (e : us = vs) : G vs := e ▸ g

/-- What stands behind the exports in front of it, by its words: the grammar's dots. -/
def Dots (J : IdCtxt) : Extern → List String → Prop
  | .tag => Spec.Texporttagdots_ J
  | .global => Spec.Texportglobaldots_ J
  | .memory => Spec.Texportmemdots_ J
  | .table => Spec.Texporttabledots_ J
  | .func => Spec.Texportfuncdots_ J

theorem address_option {a : AddrType} (g : Spec.Taddrtype us a) : ∃ (bs? : Option (List String)) (a? : Option AddrType), us = bs?.getD [] ∧ bs?.isSome = a?.isSome ∧ ∀ bs a, (bs, a) ∈ zip? bs? a? → Spec.Taddrtype bs a :=
  ⟨some us, some a, rfl, rfl, by rintro bs a' hm; simp only [zip?, Option.mem_some_iff, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm; exact g⟩

theorem behind_dots (f : (⟨s, [], []⟩ : Around).Fits J) (h : Behind J s c name k us es) : Dots J k us := by
  have all : ∃ (bss : List (List String)) (vs : List String), us = bss.flatten ++ vs ∧ (∀ bs ∈ bss, Spec.Texportdots bs) ∧ ((∃ es, DefinedAs J s c name k vs es) ∨ ∃ w_1 w_2 nm_1 nm_2 ws xt, vs = "(" :: "import" :: w_1 :: w_2 :: ")" :: ws ∧ Spec.Tname w_1.toList nm_1 ∧ Spec.Tname w_2.toList nm_2 ∧ External J k ws xt) := by
    induction h with
    | @export_ w nm us x es g _ _ ih =>
      obtain ⟨bss, vs, rfl, each, h⟩ := ih
      refine ⟨["(", "export", w, ")"] :: bss, vs, by simp, ?_, h⟩
      intro bs hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact .mk (name_read g)
      · exact each bs hb
    | @import_ w_1 w_2 nm_1 nm_2 ws xt g g' h => exact ⟨[], _, rfl, nofun, .inr ⟨w_1, w_2, nm_1, nm_2, ws, xt, rfl, g, g', h⟩⟩
    | define g => exact ⟨[], _, rfl, nofun, .inl ⟨_, g⟩⟩
  obtain ⟨bss, vs, rfl, each, h⟩ := all
  rcases h with ⟨es, g⟩ | ⟨w_1, w_2, nm_1, nm_2, ws, xt, rfl, g₁, g₂, g⟩
  · cases k with
    | tag => obtain ⟨_, g, _⟩ := g; exact .tagtype each g
    | global => obtain ⟨_, _, _, _, rfl, g, g', _⟩ := g; exact re_words (.expr each g g') (by simp)
    | memory =>
      rcases g with ⟨_, g, _⟩ | ⟨us, vs, _, _, _, _, rfl, g, g', _⟩
      · exact .memtype each g
      · obtain ⟨bs?, a?, rfl, same, h⟩ := address_option g
        exact re_words (.datastring each same h g') (by simp)
    | table =>
      cases g with
      | @init us vs tt e g g' _ => exact re_words (.expr (bs_2? := some vs) (expr? := some e) each g rfl (by rintro bs e' hm; simp only [zip?, Option.mem_some_iff, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm; exact g')) (by simp)
      | alone g => exact re_words (.expr (bs_2? := none) (expr? := none) each g rfl (by simp [zip?])) (by simp)
      | elems g g' g'' _ _ =>
        obtain ⟨bs?, a?, rfl, same, hb⟩ := address_option g
        rcases g'' with list | ⟨some_, xs, list, _⟩
        · exact re_words (.list each same hb g' list) (by simp)
        · cases list with
          | @mk xs bss' len each' _ =>
            refine re_words (.funcidx (bs_3s := bss') (funcidxs := xs) each same hb g' ?_ len.symm fun bs x hm => each' x bs (mem_zip_swap hm)) (by simp)
            rintro rfl; exact some_ rfl
    | func =>
      cases g with
      | mk g g' g'' _ _ => exact re_words (.expr each g ((local_grouped (f.once .typeidx)).mpr ⟨_, rfl, g'⟩) g'') (by simp)
  · have dots : Spec.Timportdots ["(", "import", w_1, w_2, ")"] := .mk (name_read g₁) (name_read g₂)
    cases k with
    | tag => obtain ⟨_, g, _⟩ := g; exact re_words (.tagtype_2 each dots g) (by simp)
    | global => obtain ⟨_, g, _⟩ := g; exact re_words (.globaltype each dots g) (by simp)
    | memory => obtain ⟨_, g, _⟩ := g; exact re_words (.memtype_2 each dots g) (by simp)
    | table => obtain ⟨_, g, _⟩ := g; exact re_words (.tabletype each dots g) (by simp)
    | func => obtain ⟨_, _, g, _⟩ := g; exact re_words (.typeuse each dots g) (by simp)

/-- One more export in front of a declaration is the export of the next index, and then the declaration without it. -/
theorem export_many (hc : Counted c K) (h : IdIs ids name) {w : String} {nm : Name} {x : Idx} (g : Spec.Tname w.toList nm) (hx : x.toNat = c.of k) (dots : Dots J k us) (rest : Spec.Tdecldots_ J K ("(" :: k.word :: (ids ++ (us ++ [")"]))) (es.map Entry.value)) :
    Many J K ("(" :: k.word :: (ids ++ ("(" :: "export" :: w :: ")" :: us ++ [")"]))) ((({ decl := .EXPORT nm (k.idx x) } : Entry) :: es).map Entry.value) := by
  obtain ⟨wx, hwx, ix⟩ := u32_written (J := J) x
  have first : Spec.Tdecl_ J ("(" :: "export" :: w :: (["(", k.word, wx, ")"] ++ [")"])) ({ decl := .EXPORT nm (k.idx x) } : Entry).value := export_decl g (externidx_words.mpr ⟨k, wx, x, rfl, ix k.space, rfl⟩)
  have both := chain_one (K := K) first (by rw [show Entry.context { decl := .EXPORT nm (k.idx x) } = noNames from rfl, ctx_none]; exact rest)
  obtain ⟨bs?, same, each, rfl⟩ := h.parts'
  cases k with
  | tag => exact .tag (of_words (Spec.Texporttag_.abbrev_tag same each (name_read g) dots (hx.trans hc.tags.symm) hwx (of_words both (by simp [Extern.word]) rfl)) (by simp [Extern.word]) rfl)
  | global => exact .global (of_words (Spec.Texportglobal_.abbrev_global same each (name_read g) dots (hx.trans hc.globals.symm) hwx (of_words both (by simp [Extern.word]) rfl)) (by simp [Extern.word]) rfl)
  | memory => exact .memory (of_words (Spec.Texportmem_.abbrev_memory same each (name_read g) dots (hx.trans hc.mems.symm) hwx (of_words both (by simp [Extern.word]) rfl)) (by simp [Extern.word]) rfl)
  | table => exact .table (of_words (Spec.Texporttable_.abbrev_table same each (name_read g) dots (hx.trans hc.tables.symm) hwx (of_words both (by simp [Extern.word]) rfl)) (by simp [Extern.word]) rfl)
  | func => exact .func (of_words (Spec.Texportfunc_.abbrev_func same each (name_read g) dots (hx.trans hc.funcs.symm) hwx (of_words both (by simp [Extern.word]) rfl)) (by simp [Extern.word]) rfl)

/-- What stands behind a name is one declaration or several. -/
theorem behind_many (f : (⟨s, [], []⟩ : Around).Fits J) (hc : Counted c K) (h : IdIs ids name) (b : Behind J s c name k us es) :
    (∃ e, es = [e] ∧ Spec.Tdecl_ J ("(" :: k.word :: (ids ++ (us ++ [")"]))) e.value) ∨ Many J K ("(" :: k.word :: (ids ++ (us ++ [")"]))) (es.map Entry.value) := by
  induction b with
  | export_ g hx b ih =>
    refine .inr (export_many hc h g hx (behind_dots f b) ?_)
    rcases ih with ⟨e, rfl, g⟩ | g
    · exact chain_alone g
    · exact chain_all g
  | import_ g g' g'' => exact .inl ⟨_, rfl, inline_decl h g g' g''⟩
  | define g =>
    cases k with
    | tag => obtain ⟨_, g, rfl⟩ := g; exact .inl ⟨_, rfl, tag_decl h g⟩
    | global => obtain ⟨_, _, _, _, rfl, g, g', rfl⟩ := g; exact .inl ⟨_, rfl, global_decl h g g'⟩
    | memory =>
      rcases g with ⟨_, g, rfl⟩ | ⟨_, _, _, _, _, _, rfl, g, g', hn, hx, rfl⟩
      · exact .inl ⟨_, rfl, memory_decl h g⟩
      · exact .inr (data_many hc h g g' hn hx)
    | table =>
      cases g with
      | init g g' some_ => exact .inl ⟨_, rfl, table_decl h g g' some_⟩
      | alone g => exact .inl ⟨_, rfl, table_alone h g⟩
      | elems g g' g'' hn hx => exact .inr (elem_many f hc h g g' g'' hn hx)
    | func => exact .inl (func_decl f h g)

/-! ## Imports of several things -/

/-- The items of an import, each written out as an import of its own. -/
theorem items_written {w : String} {nm_1 : Name} (g : Spec.Tname w.toList nm_1) (h : ItemsAre (ItemIs J nm_1) us es) :
    ∃ (nms : List Name) (as bs : List (List String)) (vs : List (ExternType × IdCtxt)), nms.length = as.length ∧ nms.length = bs.length ∧ nms.length = vs.length ∧ (∀ nm a, (nm, a) ∈ List.zip nms as → Lexeme Spec.Tname a nm) ∧
      (∀ b v, (b, v) ∈ List.zip bs vs → Spec.Texterntype_ J b v) ∧ us = ((List.zip as bs).map fun (a, b) => ["(", "item"] ++ a ++ b ++ [")"]).flatten ∧
      ∀ K, Spec.Tdecldots_ J K ((List.zip as bs).map fun (a, b) => ["(", "import"] ++ [w] ++ a ++ b ++ [")"]).flatten (es.map Entry.value) := by
  induction h with
  | nil => exact ⟨[], [], [], [], rfl, rfl, rfl, nofun, nofun, rfl, fun K => .mk⟩
  | cons i _ _ ih =>
    obtain ⟨nms, as, bs, vs, l₁, l₂, l₃, h₁, h₂, rfl, h₃⟩ := ih
    cases i with
    | @mk v us nm_2 name xt g' h =>
      refine ⟨nm_2 :: nms, [v] :: as, us :: bs, (xt, (externIn xt).slot.with [name]) :: vs, by simp [l₁], by simp [l₂], by simp [l₃], ?_, ?_, by simp, fun K => ?_⟩
      · intro nm a hm
        rcases List.mem_cons.mp (show _ ∈ _ :: _ from hm) with e | hm
        · cases e; exact name_read g'
        · exact h₁ nm a hm
      · intro b v hm
        rcases List.mem_cons.mp (show _ ∈ _ :: _ from hm) with e | hm
        · cases e; exact externtype_words.mpr ⟨name, h, rfl⟩
        · exact h₂ b v hm
      · exact of_words (chain_one (import_decl g g' h) (h₃ _)) (by simp) rfl

/-- And where one type stands behind all items, which then have no name of their own. -/
theorem names_written {w : String} {nm_1 : Name} {xt : ExternType} (g : Spec.Tname w.toList nm_1) (gx : ExternalIs J vs none xt) (h : ItemsAre (NamedIs nm_1 xt) us es) :
    ∃ (nms : List Name) (as : List (List String)), nms.length = as.length ∧ (∀ nm a, (nm, a) ∈ List.zip nms as → Lexeme Spec.Tname a nm) ∧ us = (as.map fun a => ["(", "item"] ++ a ++ [")"]).flatten ∧
      ∀ K, Spec.Tdecldots_ J K (as.map fun a => ["(", "import"] ++ [w] ++ a ++ vs ++ [")"]).flatten (es.map Entry.value) := by
  induction h with
  | nil => exact ⟨[], [], rfl, nofun, rfl, fun K => .mk⟩
  | cons i _ _ ih =>
    obtain ⟨nms, as, l₁, h₁, rfl, h₃⟩ := ih
    cases i with
    | @mk v nm_2 g' =>
      refine ⟨nm_2 :: nms, [v] :: as, by simp [l₁], ?_, by simp, fun K => ?_⟩
      · intro nm a hm
        rcases List.mem_cons.mp (show _ ∈ _ :: _ from hm) with e | hm
        · cases e; exact name_read g'
        · exact h₁ nm a hm
      · exact of_words (chain_one (import_decl g g' gx) (h₃ _)) (by simp) rfl

/-- An import is one declaration or several. -/
theorem import_many (h : ImportIs J us es) : (∃ e, es = [e] ∧ Spec.Tdecl_ J ("(" :: "import" :: (us ++ [")"])) e.value) ∨ Many J K ("(" :: "import" :: (us ++ [")"])) (es.map Entry.value) := by
  cases h with
  | one g i =>
    cases i with
    | mk g' h => exact .inl ⟨_, rfl, of_words (import_decl g g' h) (by simp) rfl⟩
  | items g h =>
    obtain ⟨nms, as, bs, vs, l₁, l₂, l₃, h₁, h₂, rfl, h₃⟩ := items_written g h
    exact .inr (.imports (of_words (Spec.Timports_.abbrev_import (name_read g) l₁ l₂ l₃ h₁ h₂ (h₃ K)) (by simp) rfl))
  | names g h gx =>
    obtain ⟨nms, as, l₁, h₁, rfl, h₃⟩ := names_written g gx h
    have none_ {xt : ExternType} : Spec.concatopt_ (((externIn xt).slot.with [none]).TAGS ++ ((externIn xt).slot.with [none]).GLOBALS ++ ((externIn xt).slot.with [none]).MEMS ++ ((externIn xt).slot.with [none]).TABLES ++ ((externIn xt).slot.with [none]).FUNCS) = [] := by
      cases xt <;> rfl
    have whole : Spec.Texterntype_ J _ (_, (externIn _).slot.with [none]) := externtype_words.mpr ⟨none, gx, rfl⟩
    exact .inr (.imports (of_words (Spec.Timports_.abbrev_import_2 (name_read g) l₁ h₁ whole none_ (h₃ K)) (by simp) rfl))

/-! ## All declarations -/

/-- Each declaration is a phrase of the grammar, whatever stands in front of it. -/
theorem decl_many (f : (⟨s, [], []⟩ : Around).Fits J) (hc : Counted c K) (h : DeclIs J s c us es) : (∃ e, es = [e] ∧ Spec.Tdecl_ J us e.value) ∨ Many J K us (es.map Entry.value) := by
  cases h with
  | behind hi b => exact behind_many f hc hi b
  | type g _ => exact .inl ⟨_, rfl, type_decl g⟩
  | import_ g => exact import_many g
  | export_ g g' => exact .inl ⟨_, rfl, export_decl g g'⟩
  | start g => exact .inl ⟨_, rfl, start_decl g⟩
  | data hi g => exact .inl ⟨_, rfl, data_decl hi g⟩
  | dataAt hi g g' g'' => exact .inl ⟨_, rfl, dataAt_decl hi g g' g''⟩
  | elem hi g => exact .inl ⟨_, rfl, elem_decl f hi g⟩

/-- spec 016 FR2: declarations as they are read are derived by the grammar. -/
theorem decls_derived (f : (⟨s, [], []⟩ : Around).Fits J) (hc : Counted c K) (h : DeclsAre J s c us es) : Spec.Tdecldots_ J K us (es.map Entry.value) := by
  induction h generalizing K with
  | nil => exact .mk
  | cons g _ ih =>
    rcases decl_many f hc g with ⟨e, rfl, one⟩ | many
    · exact chain_one one (ih (hc.add e))
    · exact chain_many many (ih (hc.adds _))

end Wasm.Text
