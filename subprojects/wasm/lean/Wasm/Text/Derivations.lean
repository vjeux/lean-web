import Wasm.Text.Names

/-!
# What every derivation of declarations has

Before a context is known to fit what the reader has: what the grammar derives adds no locals and no labels, its definitions of types are whole, and it begins with a keyword that is not `module` (spec 016 FR2).
-/

namespace Wasm.Text

variable {I J K : IdCtxt} {us : List String} {vs : List (Decl × IdCtxt)}

/-- A definition that is there, by its place in its recursive type. -/
def WholeDef (d : Option DefType) : Prop := ∃ sts i st, d = some (.DEF (.REC sts) i) ∧ sts[i]? = some st

/-- A context as declarations add it. -/
structure Calm' (K : IdCtxt) : Prop where
  locals : K.LOCALS = []
  labels : K.LABELS = []
  defs : ∀ d ∈ K.TYPEDEFS, WholeDef d

theorem Calm'.append {A B : IdCtxt} (a : Calm' A) (b : Calm' B) : Calm' (A ++ B) where
  locals := by rw [ctx_append]; show A.LOCALS ++ B.LOCALS = []; rw [a.locals, b.locals]; rfl
  labels := by rw [ctx_append]; show A.LABELS ++ B.LABELS = []; rw [a.labels, b.labels]; rfl
  defs := fun d hd => (List.mem_append.mp (show d ∈ A.TYPEDEFS ++ B.TYPEDEFS from hd)).elim (a.defs d) (b.defs d)

theorem Calm'.concat : (Ks : List IdCtxt) → (∀ K ∈ Ks, Calm' K) → Calm' (Spec.concat_idctxt Ks)
  | [], _ => ⟨rfl, rfl, nofun⟩
  | K :: Ks, h => (h K (List.mem_cons_self ..)).append (Calm'.concat Ks fun L hL => h L (List.mem_cons_of_mem _ hL))

theorem comp_calm {v : CompType × IdCtxt} (g : Spec.Tcomptype_ I us v) : Calm' v.2 ∧ v.2.TYPES = [] ∧ v.2.TYPEDEFS = [] := by
  cases g <;> exact ⟨⟨rfl, rfl, nofun⟩, rfl, rfl⟩

theorem sub_calm {v : SubType × IdCtxt} (g : Spec.Tsubtype_ I us v) : Calm' v.2 ∧ v.2.TYPEDEFS = [] := by
  induction g with
  | mk _ _ _ g => exact ⟨(comp_calm g).1, (comp_calm g).2.2⟩
  | abbrev_comptype _ _ ih => exact ih

theorem typedef_calm {v : SubType × IdCtxt} (g : Spec.Ttypedef_ I us v) : Calm' v.2 ∧ v.2.TYPEDEFS = [] := by
  cases g with | mk _ _ g => obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := sub_calm g; exact ⟨⟨h₁, h₂, h₃⟩, h₄⟩

theorem concat_no_defs : (Ks : List IdCtxt) → (∀ K ∈ Ks, K.TYPEDEFS = []) → (Spec.concat_idctxt Ks).TYPEDEFS = []
  | [], _ => rfl
  | K :: Ks, h => by rw [concat_cons, ctx_append]; show K.TYPEDEFS ++ _ = []; rw [h K (List.mem_cons_self ..), concat_no_defs Ks fun L hL => h L (List.mem_cons_of_mem _ hL)]; rfl

theorem rectype_calm {v : RecType × IdCtxt} (g : Spec.Trectype_ I us v) : Calm' v.2 ∧ v.2.TYPEDEFS = [] := by
  induction g with
  | @mk sts Is bs l h =>
    have each : ∀ K ∈ Is, Calm' K ∧ K.TYPEDEFS = [] := by
      intro K hK
      obtain ⟨st, hst⟩ := mem_zip_of (as := sts) l.symm hK
      cases h with
      | @mk _ bss same each _ =>
        have hm : (st, K) ∈ (List.zip Is sts).map fun (I', st) => (st, I') := List.mem_map.mpr ⟨(K, st), mem_zip_swap hst, rfl⟩
        obtain ⟨bs, hbs⟩ := mem_zip_of (as := bss) same.symm hm
        exact typedef_calm (each _ _ (mem_zip_swap hbs))
    exact ⟨Calm'.concat _ fun K hK => (each K hK).1, concat_no_defs _ fun K hK => (each K hK).2⟩
  | abbrev_typedef _ _ ih => exact ih

theorem type_calm {v : TypeDef × IdCtxt} (g : Spec.Ttype_ I us v) : Calm' v.2 := by
  cases g with
  | @mk qt I' I'' n sts bs g hn hq hI =>
    subst hn hq hI
    refine (rectype_calm g).1.append ⟨rfl, rfl, fun d hd => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    have hi := List.mem_range.mp hi
    exact ⟨sts, i, sts[i], rfl, List.getElem?_eq_getElem hi⟩

theorem externtype_calm {v : ExternType × IdCtxt} (g : Spec.Texterntype_ I us v) : Calm' v.2 := by
  cases g <;> exact ⟨rfl, rfl, nofun⟩

/-- The words that a declaration can begin with. -/
def declWords : List String := ["type", "rec", "import", "tag", "global", "memory", "table", "func", "data", "elem", "start", "export"]

/-- A phrase in brackets that begins with one of them. -/
def IsDecl (us : List String) : Prop := ∃ w more, us = "(" :: w :: more ∧ w ∈ declWords

theorem import_calm {v : Import × IdCtxt} (g : Spec.Timport_ I us v) : Calm' v.2 ∧ IsDecl us := by
  induction g with
  | mk _ _ g => exact ⟨externtype_calm g, "import", _, by simp; rfl, by decide⟩
  | abbrev_tag _ _ _ _ _ _ _ ih => exact ⟨ih.1, "tag", _, by simp; rfl, by decide⟩
  | abbrev_global _ _ _ _ _ _ _ ih => exact ⟨ih.1, "global", _, by simp; rfl, by decide⟩
  | abbrev_memory _ _ _ _ _ _ _ ih => exact ⟨ih.1, "memory", _, by simp; rfl, by decide⟩
  | abbrev_table _ _ _ _ _ _ _ ih => exact ⟨ih.1, "table", _, by simp; rfl, by decide⟩
  | abbrev_func _ _ _ _ _ _ _ ih => exact ⟨ih.1, "func", _, by simp; rfl, by decide⟩

theorem table_calm {v : Table × IdCtxt} (g : Spec.Ttable_ I us v) : Calm' v.2 ∧ IsDecl us := by
  induction g with
  | mk _ _ _ _ _ => exact ⟨⟨rfl, rfl, nofun⟩, "table", _, by simp; rfl, by decide⟩
  | abbrev_table _ _ _ _ _ _ ih => exact ⟨ih.1, "table", _, by simp; rfl, by decide⟩

theorem elem_calm {v : Elem × IdCtxt} (g : Spec.Telem_ I us v) : Calm' v.2 ∧ IsDecl us := by
  induction g with
  | abbrev_elem _ _ _ _ _ ih => exact ⟨ih.1, "elem", _, by simp; rfl, by decide⟩
  | _ => exact ⟨⟨rfl, rfl, nofun⟩, "elem", _, by simp; rfl, by decide⟩

theorem rectype_word {v : RecType × IdCtxt} (g : Spec.Trectype_ I us v) : IsDecl us := by
  cases g with
  | mk _ _ => exact ⟨"rec", _, by simp; rfl, by decide⟩
  | abbrev_typedef g _ => cases g with | mk _ _ _ => exact ⟨"type", _, by simp; rfl, by decide⟩

theorem decl_calm {v : Decl × IdCtxt} (g : Spec.Tdecl_ I us v) : Calm' v.2 ∧ IsDecl us := by
  cases g with
  | type g => exact ⟨type_calm g, by cases g with | mk g _ _ _ => exact rectype_word g⟩
  | import_ g => exact import_calm g
  | tag g => cases g; exact ⟨⟨rfl, rfl, nofun⟩, "tag", _, by simp; rfl, by decide⟩
  | global_ g => cases g; exact ⟨⟨rfl, rfl, nofun⟩, "global", _, by simp; rfl, by decide⟩
  | mem g => cases g; exact ⟨⟨rfl, rfl, nofun⟩, "memory", _, by simp; rfl, by decide⟩
  | table g => exact table_calm g
  | func g => cases g; exact ⟨⟨rfl, rfl, nofun⟩, "func", _, by simp; rfl, by decide⟩
  | data g => cases g <;> exact ⟨⟨rfl, rfl, nofun⟩, "data", _, by simp; rfl, by decide⟩
  | elem g => exact elem_calm g
  | start g => cases g; exact ⟨⟨rfl, rfl, nofun⟩, "start", _, by simp; rfl, by decide⟩
  | export_ g => cases g; exact ⟨⟨rfl, rfl, nofun⟩, "export", _, by simp; rfl, by decide⟩

/-- Of all declarations: their contexts are calm, and where there are words, the first two are a bracket and a keyword. -/
theorem decls_calm (g : Spec.Tdecldots_ I J us vs) : (∀ v ∈ vs, Calm' v.2) ∧ (us = [] ∨ IsDecl us) := by
  have behind {us us' : List String} {vs vs' : List (Decl × IdCtxt)} (h : (∀ v ∈ vs, Calm' v.2) ∧ IsDecl us) (h' : (∀ v ∈ vs', Calm' v.2) ∧ (us' = [] ∨ IsDecl us')) : (∀ v ∈ vs ++ vs', Calm' v.2) ∧ (us ++ us' = [] ∨ IsDecl (us ++ us')) := by
    refine ⟨fun v hv => (List.mem_append.mp hv).elim (h.1 v) (h'.1 v), .inr ?_⟩
    obtain ⟨w, more, rfl, hw⟩ := h.2
    exact ⟨w, more ++ us', rfl, hw⟩
  refine Spec.Tdecldots_.rec (motive_1 := fun _ us vs _ => (∀ v ∈ vs, Calm' v.2) ∧ IsDecl us) (motive_2 := fun _ us vs _ => (∀ v ∈ vs, Calm' v.2) ∧ IsDecl us) (motive_3 := fun _ us vs _ => (∀ v ∈ vs, Calm' v.2) ∧ IsDecl us)
    (motive_4 := fun _ us vs _ => (∀ v ∈ vs, Calm' v.2) ∧ IsDecl us) (motive_5 := fun _ us vs _ => (∀ v ∈ vs, Calm' v.2) ∧ IsDecl us) (motive_6 := fun _ us vs _ => (∀ v ∈ vs, Calm' v.2) ∧ IsDecl us) (motive_7 := fun _ us vs _ => (∀ v ∈ vs, Calm' v.2) ∧ IsDecl us)
    (motive_8 := fun _ us vs _ => (∀ v ∈ vs, Calm' v.2) ∧ IsDecl us) (motive_9 := fun _ us vs _ => (∀ v ∈ vs, Calm' v.2) ∧ (us = [] ∨ IsDecl us))
    ?e1 ?e2 ?e3 ?e4 ?e5 ?d1 ?d2 ?t1 ?t2 ?t3 ?t4 ?i1 ?i2 ?nil ?one ?m2 ?m3 ?m4 ?m5 ?m6 ?m7 ?m8 ?m9 g
  case nil => intros; exact ⟨nofun, .inl rfl⟩
  case one => intro K d D Ds ds bs bs_1 g l h ih; exact behind (vs := [(d, D)]) ⟨fun v hv => (List.mem_singleton.mp hv) ▸ (decl_calm g).1, (decl_calm g).2⟩ ih
  case m2 => intros; rename_i ih ih'; exact behind ih ih'
  case m3 => intros; rename_i ih ih'; exact behind ih ih'
  case m4 => intros; rename_i ih ih'; exact behind ih ih'
  case m5 => intros; rename_i ih ih'; exact behind ih ih'
  case m6 => intros; rename_i ih ih'; exact behind ih ih'
  case m7 => intros; rename_i ih ih'; exact behind ih ih'
  case m8 => intros; rename_i ih ih'; exact behind ih ih'
  case m9 => intros; rename_i ih ih'; exact behind ih ih'
  case e1 => intros; rename_i ih; exact ⟨ih.1, "tag", _, by simp; rfl, by decide⟩
  case e2 => intros; rename_i ih; exact ⟨ih.1, "global", _, by simp; rfl, by decide⟩
  case e3 => intros; rename_i ih; exact ⟨ih.1, "memory", _, by simp; rfl, by decide⟩
  case e4 => intros; rename_i ih; exact ⟨ih.1, "table", _, by simp; rfl, by decide⟩
  case e5 => intros; rename_i ih; exact ⟨ih.1, "func", _, by simp; rfl, by decide⟩
  case d1 => intros; rename_i ih; exact ⟨ih.1, "memory", _, by simp; rfl, by decide⟩
  case d2 => intros; rename_i ih; exact ⟨ih.1, "memory", _, by simp; rfl, by decide⟩
  case i1 => intros; rename_i ih; exact ⟨ih.1, "import", _, by simp; rfl, by decide⟩
  case i2 => intros; rename_i ih; exact ⟨ih.1, "import", _, by simp; rfl, by decide⟩
  all_goals intros; rename_i ih; exact ⟨ih.1, "table", _, by simp; rfl, by decide⟩

end Wasm.Text
