import Shaders.Syntax.Complete
import Shaders.Wgsl.Parse

/-!
# The table of WGSL's parser is right

All 524 states of `Shaders.Wgsl.Gen.states` are checked against `Shaders.Wgsl.grammar` by the kernel, forty at a time: the tokens that can follow are numbers with a bit for each token (`Nat`, 111 bits), which stand in a
balanced tree for every state and production. What is checked is what `Shaders.Syntax.Complete` asks of a table (`LRTableValid`), so the parser over a list of tokens finds every tree (`wgsl_listDriver_parse_complete`).
It is a module of its own since the kernel takes the longest here.
-/

namespace Shaders.Wgsl

open Shaders.Syntax

/-! ## 2. WGSL grammar metadata, comment removal, and table bridge lemmas -/

def eofBit : Nat := 110

def optTokenIdx : Option Token → Nat
  | none => eofBit
  | some t => t.ctorIdx

theorem Token.ctorIdx_lt (t : Token) : t.ctorIdx < Token.all.length := by
  cases t <;> decide

private theorem Token.all_getElem_ctorIdx (t : Token) : Token.all[t.ctorIdx]? = some t := by
  cases t <;> rfl

theorem Token.ctorIdx_inj {t u : Token} (h : t.ctorIdx = u.ctorIdx) : t = u := by
  have ht := Token.all_getElem_ctorIdx t
  have hu := Token.all_getElem_ctorIdx u
  rw [h] at ht
  rw [ht] at hu
  exact Option.some.inj hu

private def okPat : Pattern → Bool
  | .word s => match s.toList with | [] => false | _ :: _ => true
  | .like e => !e.canEnd

theorem Token.pattern_not_empty (t : Token) : ¬ t.pattern.Matches [] := by
  have pat_check : Token.all.all (fun t => okPat t.pattern) = Bool.true := rfl
  have mem_all : ∀ t : Token, t ∈ Token.all := fun t => List.mem_of_getElem? (Token.all_getElem_ctorIdx t)
  have hcheck : okPat t.pattern = Bool.true := (List.all_eq_true.1 pat_check) t (mem_all t)
  have aux : ∀ p : Pattern, okPat p = Bool.true → ¬ p.Matches [] := by
    intro p hc h
    cases p with
    | word s =>
      simp only [Pattern.Matches] at h
      simp [okPat, h] at hc
    | like e =>
      have he := (Expression.canEnd_iff e).2 h
      simp [okPat, he] at hc
  exact aux t.pattern hcheck

/-- Under `Profile.standard`, comment removal never fails. -/
theorem removeComments_standard_ok (text : List Char) :
    ∃ chars, removeComments .standard text = .ok chars := by
  suffices h : ∀ (passed : Bool) (done rest : List Char),
      ∃ out, withoutComments .standard passed done rest = .ok out from h false [] text
  intro passed done rest
  fun_induction withoutComments .standard passed done rest <;>
    first
    | exact ⟨_, rfl⟩
    | assumption
    | (rename_i h; cases h)

/-- `Array.foldl` with `setIfInBounds` leaves untouched indices unchanged. -/
theorem foldl_setIfInBounds_miss {α β : Type} (xs : List β) (arr : Array α)
    (f : β → Nat) (g : β → α) (i : Nat) (hmiss : ∀ x ∈ xs, f x ≠ i) :
    (xs.foldl (fun a x => a.setIfInBounds (f x) (g x)) arr)[i]? = arr[i]? := by
  induction xs generalizing arr with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun y hy => hmiss y (.tail _ hy))]
    rw [Array.getElem?_setIfInBounds]
    simp [hmiss x (.head _)]

/-- `Array.foldl` with `setIfInBounds` writes `g x` when `f x = i` uniquely. -/
private theorem foldl_setIfInBounds_hit {α β : Type} (xs : List β) (arr : Array α)
    (f : β → Nat) (g : β → α) (i : Nat) (v : α) (hlt : i < arr.size)
    (hhit : ∃ x ∈ xs, f x = i ∧ g x = v)
    (huniq : ∀ y ∈ xs, f y = i → g y = v) :
    (xs.foldl (fun a x => a.setIfInBounds (f x) (g x)) arr)[i]? = some v := by
  induction xs generalizing arr with
  | nil => obtain ⟨_, hm, _⟩ := hhit; cases hm
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases htail : ∃ y ∈ xs, f y = i
    · obtain ⟨y, hy, hfy⟩ := htail
      exact ih _ (by simpa [Array.size_setIfInBounds] using hlt)
        ⟨y, hy, hfy, huniq y (.tail _ hy) hfy⟩
        (fun z hz => huniq z (.tail _ hz))
    · rw [foldl_setIfInBounds_miss _ _ _ _ _ (fun y hy hfy => htail ⟨y, hy, hfy⟩)]
      obtain ⟨y, hy, hfy, hgy⟩ := hhit
      cases hy with
      | tail _ hy => exact absurd ⟨y, hy, hfy⟩ htail
      | head =>
        rw [Array.getElem?_setIfInBounds]
        simp [hfy, hgy, hlt]

theorem actionOf_eq_row {s : Nat} {st : State Token Nonterminal Production}
    (hs : Gen.states[s]? = some st) (la : Option Token) :
    actionOf s la = (actions.row st)[optTokenIdx la]?.getD .refuse := by
  unfold actionOf actions
  simp only [List.getElem?_toArray, List.getElem?_map, hs, Option.map_some, Option.bind_some]
  have hcnt : actions.count = eofBit := rfl
  rw [hcnt]
  cases la <;> simp [optTokenIdx]

private theorem afterOf_eq_lookup {s : Nat} {st : State Token Nonterminal Production}
    (hs : Gen.states[s]? = some st) (nt : Nonterminal) :
    afterOf s nt = st.after.lookup nt := by
  unfold afterOf afters
  simp [List.getElem?_toArray, List.getElem?_map, hs]

/-! ## 3. Bitmask helpers and balanced-tree LALR(1) certificate -/

private def maskSub (a b : Nat) : Bool := (a &&& b) == a

private theorem testBit_of_maskSub {a b i : Nat} (h : maskSub a b = true) (ha : a.testBit i = true) :
    b.testBit i = true := by
  simp only [maskSub, beq_iff_eq] at h
  have := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_and, ha, Bool.true_and] at this
  exact this

private theorem testBit_or_left {a b i : Nat} (ha : a.testBit i = true) :
    (a ||| b).testBit i = true := by
  simp [Nat.testBit_or, ha]

private theorem testBit_or_right {a b i : Nat} (hb : b.testBit i = true) :
    (a ||| b).testBit i = true := by
  simp [Nat.testBit_or, hb]

private theorem testBit_shiftLeft_self (i : Nat) : (1 <<< i).testBit i = true := by
  simp [Nat.testBit_shiftLeft]

private theorem testBit_and_eq_zero_of_testBit {a b i : Nat}
    (h : (a &&& b) == 0) (ha : a.testBit i = true) : b.testBit i = false := by
  simp only [beq_iff_eq] at h
  have := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_and, ha, Bool.true_and, Nat.zero_testBit] at this
  exact this

private theorem testBit_shiftLeft_eq {i j : Nat} (h : (1 <<< i).testBit j = true) : j = i := by
  rw [Nat.testBit_shiftLeft] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  cases hk : j - i with
  | zero => omega
  | succ k =>
    rw [hk, Nat.testBit_succ] at h
    simp at h

/-- Balanced binary tree indexed by least-significant bits (depth 10 holds states 0..523). -/
private inductive BTree (α : Type) where
  | empty
  | leaf (val : α)
  | node (left right : BTree α)

private def BTree.get {α : Type} : BTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)


-- Masks
private def lm0 : Nat := 0x1000000007fffcb0000000002
private def lm1 : Nat := 0x7fffca0000000003
private def lm2 : Nat := 0x80000000000000040000000
private def lm3 : Nat := 0x1
private def lm4 : Nat := 0x1080000007fffcf0142000003
private def lm5 : Nat := 0x108000000181f4f0142000003
private def lm6 : Nat := 0xc0e50000000006040008000
private def lm7 : Nat := 0x80000000000000000008000
private def lm8 : Nat := 0x1000000000000010000000000
private def lm9 : Nat := 0x80000007fffca0040000002
private def lm10 : Nat := 0x1000000001800010000000000
private def lm11 : Nat := 0x1000000007fffc90000000000
private def lm12 : Nat := 0x10000000000
private def lm13 : Nat := 0xbfe50008000c0b8c0008001
private def lm14 : Nat := 0x800000000000
private def lm15 : Nat := 0x800000000000000
private def lm16 : Nat := 0x1000000000000000
private def lm17 : Nat := 0x2000000000000000
private def lm18 : Nat := 0x4000000000000000
private def lm19 : Nat := 0x1800000000000001
private def lm20 : Nat := 0x7fffc80000000001
private def lm21 : Nat := 0xf8800000fffc
private def lm22 : Nat := 0x7fffcb0000000003
private def lm23 : Nat := 0x1000000007fffca0002000002
private def lm24 : Nat := 0x1080000001fe0070142000003
private def lm25 : Nat := 0x1080000001fe74f0142000003
private def lm26 : Nat := 0x1080000007fffca0140000002
private def lm27 : Nat := 0x1080000007fffcd0142000001
private def lm28 : Nat := 0x80e50000000000040000000
private def lm29 : Nat := 0xbbe50008000c0b8c0008001
private def lm30 : Nat := 0xc0000000000006000000000
private def lm31 : Nat := 0x108000000181f4d0142000001
private def lm32 : Nat := 0x40000e0000000000007220000001
private def lm33 : Nat := 0x1000000001fe0010000000000
private def lm34 : Nat := 0x1080000001800050142000001
private def lm35 : Nat := 0x10000000001
private def lm36 : Nat := 0x80000001800000040000000
private def lm37 : Nat := 0x80000007fffc80040000000
private def lm38 : Nat := 0x1fe0000000000001
private def lm39 : Nat := 0x7fffcb0000000002
private def lm40 : Nat := 0x7fffce0000000002
private def lm41 : Nat := 0x1080000000000000140000000
private def lm42 : Nat := 0x1080000000000870142000003
private def lm43 : Nat := 0x1080000000fff4f0142000003
private def lm44 : Nat := 0x10800000017ff4f0142000003
private def lm45 : Nat := 0x1080000002000070142000003
private def lm46 : Nat := 0x1080000004000070142000003
private def lm47 : Nat := 0x1000000001fe4090000000000
private def lm48 : Nat := 0x1000000001fe7490000000000
private def lm49 : Nat := 0x1000000007fffcb8001000002
private def lm50 : Nat := 0x108000fff7fffcd0542000001
private def lm51 : Nat := 0x180000000000080000000
private def lm52 : Nat := 0x1000000000000000000000001
private def lm53 : Nat := 0x1000000000000000002000000
private def lm54 : Nat := 0x8000
private def lm55 : Nat := 0x80000000
private def lm56 : Nat := 0x1080000001fe0050142000001
private def lm57 : Nat := 0x1080000001fe74d0142000001
private def lm58 : Nat := 0x40000e000000000000723c000001
private def lm59 : Nat := 0xfff0000020400000002
private def lm60 : Nat := 0x108000fff7fffcf0542000003
private def lm61 : Nat := 0x400000001
private def lm62 : Nat := 0x80000000000000000000000
private def lm63 : Nat := 0x8000000000
private def lm64 : Nat := 0x1fe4080000000001
private def lm65 : Nat := 0x1fe7480000000001
private def lm66 : Nat := 0x7fffca8001000003
private def lm67 : Nat := 0x1000000000000000000000000
private def lm68 : Nat := 0xfff0000010400000000
private def lm69 : Nat := 0x1080000000000050142000001
private def lm70 : Nat := 0xfff0000030400000002
private def lm71 : Nat := 0xfff0000000400000000
private def lm72 : Nat := 0xbfe70008000c0b8c0008001
private def lm73 : Nat := 0x1000000000000000080000000
private def lm74 : Nat := 0x1800010000000001
private def lm75 : Nat := 0x7fffc90000000001
private def lm76 : Nat := 0x1000000001800000002000000
private def lm77 : Nat := 0x1000000007fffc80002000000
private def lm78 : Nat := 0x1080000001800000140000000
private def lm79 : Nat := 0x1080000007fffc80140000000
private def lm80 : Nat := 0x1000000007fffcb8000000002
private def lm81 : Nat := 0x80000001fe0000040000000
private def lm82 : Nat := 0x10800000018040d0142000001
private def lm83 : Nat := 0x10800000018074d0142000001
private def lm84 : Nat := 0x108000000181f4f8143000003
private def lm85 : Nat := 0xfff0000028401000002
private def lm86 : Nat := 0x1080000007fffcf8143000003
private def lm87 : Nat := 0x7fffca8000000003
private def lm88 : Nat := 0x80000001fe4080040000000
private def lm89 : Nat := 0x80000001fe7480040000000
private def lm90 : Nat := 0x80000007fffca8041000002
private def lm91 : Nat := 0x2000000
private def lm92 : Nat := 0x100000000
private def lm93 : Nat := 0x400000000
private def lm94 : Nat := 0x40000000000
private def lm95 : Nat := 0x1800010000000000
private def lm96 : Nat := 0x1800040000000000
private def lm97 : Nat := 0x7fffc90000000000
private def lm98 : Nat := 0x7fffcc0000000000
private def lm99 : Nat := 0x80000000000000140000000
private def lm100 : Nat := 0x1080000000000850142000001
private def lm101 : Nat := 0x1080000000800050142000001
private def lm102 : Nat := 0x1080000000fff4d0142000001
private def lm103 : Nat := 0x1080000001000050142000001
private def lm104 : Nat := 0x10800000017ff4d0142000001
private def lm105 : Nat := 0x1080000002000050142000001
private def lm106 : Nat := 0x1080000004000050142000001
private def lm107 : Nat := 0x500000000
private def lm108 : Nat := 0x1fe0010000000001
private def lm109 : Nat := 0xc0e50000000006040008001
private def lm110 : Nat := 0x1000000001fe0000002000000
private def lm111 : Nat := 0x108000000181f4f8142000003
private def lm112 : Nat := 0x1080000001fe0000140000000
private def lm113 : Nat := 0x30000000002
private def lm114 : Nat := 0x1080000007fffcf8142000003
private def lm115 : Nat := 0x1080000007fffcf85c2000003
private def lm116 : Nat := 0x500000001
private def lm117 : Nat := 0x1fe4090000000001
private def lm118 : Nat := 0x1fe7490000000001
private def lm119 : Nat := 0x7fffcb8001000003
private def lm120 : Nat := 0x8000c08000008000
private def lm121 : Nat := 0xfff0000020400000003
private def lm122 : Nat := 0xfff0000038401000002
private def lm123 : Nat := 0x20000000000000000000
private def lm124 : Nat := 0x80000007fffca8040000002
private def lm125 : Nat := 0x1000000001fe4080002000000
private def lm126 : Nat := 0x1000000001fe7480002000000
private def lm127 : Nat := 0x1000000007fffca8003000002
private def lm128 : Nat := 0x1080000001fe0078143000003
private def lm129 : Nat := 0x1080000001fe4080140000000
private def lm130 : Nat := 0x1080000001fe40d0142000001
private def lm131 : Nat := 0x1080000001fe7480140000000
private def lm132 : Nat := 0x1080000001fe74f8143000003
private def lm133 : Nat := 0x1080000007fffca8141000002
private def lm134 : Nat := 0x1080000007fffcf85c2008003
private def lm135 : Nat := 0x40000ffff0008000c0fae0008001
private def lm136 : Nat := 0x40000000
private def lm137 : Nat := 0xc08000008000
private def lm138 : Nat := 0x1fe0010000000000
private def lm139 : Nat := 0x1fe0040000000000
private def lm140 : Nat := 0x1000000000000000000000
private def lm141 : Nat := 0x20000000000000000000000
private def lm142 : Nat := 0x1000000000000010000000002
private def lm143 : Nat := 0x1080000000fe0050142000001
private def lm144 : Nat := 0x10800000017e0050142000001
private def lm145 : Nat := 0x10c0e5fff7fffcf6542008003
private def lm146 : Nat := 0x4000000000000000000000000000

private def isNullable : Nonterminal → Bool
  | .abbreviation_1 => true
  | .abbreviation_10 => true
  | .abbreviation_11 => true
  | .abbreviation_12 => true
  | .abbreviation_13 => true
  | .abbreviation_14 => true
  | .abbreviation_15 => true
  | .abbreviation_17 => true
  | .abbreviation_18 => true
  | .abbreviation_2 => true
  | .abbreviation_20 => true
  | .abbreviation_21 => true
  | .abbreviation_22 => true
  | .abbreviation_23 => true
  | .abbreviation_24 => true
  | .abbreviation_25 => true
  | .abbreviation_26 => true
  | .abbreviation_27 => true
  | .abbreviation_28 => true
  | .abbreviation_29 => true
  | .abbreviation_3 => true
  | .abbreviation_30 => true
  | .abbreviation_4 => true
  | .abbreviation_5 => true
  | .abbreviation_6 => true
  | .abbreviation_7 => true
  | .abbreviation_8 => true
  | .abbreviation_9 => true
  | .translation_unit => true
  | _ => false

def nullMax : Nonterminal → Nat
  | .abbreviation_1 => 1
  | .abbreviation_10 => 1
  | .abbreviation_11 => 1
  | .abbreviation_12 => 1
  | .abbreviation_13 => 1
  | .abbreviation_14 => 1
  | .abbreviation_15 => 1
  | .abbreviation_17 => 1
  | .abbreviation_18 => 1
  | .abbreviation_2 => 1
  | .abbreviation_20 => 1
  | .abbreviation_21 => 1
  | .abbreviation_22 => 1
  | .abbreviation_23 => 1
  | .abbreviation_24 => 1
  | .abbreviation_25 => 1
  | .abbreviation_26 => 1
  | .abbreviation_27 => 1
  | .abbreviation_28 => 1
  | .abbreviation_29 => 1
  | .abbreviation_3 => 1
  | .abbreviation_30 => 1
  | .abbreviation_4 => 1
  | .abbreviation_5 => 1
  | .abbreviation_6 => 1
  | .abbreviation_7 => 1
  | .abbreviation_8 => 1
  | .abbreviation_9 => 1
  | .translation_unit => 3
  | _ => 0

def ntCost : Nonterminal → Nat
  | .translation_unit => 6
  | .global_decl => 1
  | .diagnostic_rule_name => 3
  | .literal => 3
  | .bool_literal => 1
  | .int_literal => 2
  | .decimal_int_literal => 1
  | .hex_int_literal => 1
  | .float_literal => 2
  | .decimal_float_literal => 1
  | .hex_float_literal => 1
  | .ident => 2
  | .member_ident => 2
  | .ident_pattern_token => 1
  | .builtin_value_name => 2
  | .diagnostic_name_token => 2
  | .severity_control_name => 2
  | .enable_extension_name => 2
  | .language_extension_name => 2
  | .interpolate_sampling_name => 2
  | .swizzle_name => 1
  | .template_arg_comma_list => 17
  | .template_arg_expression => 14
  | .global_directive => 1
  | .enable_extension_list => 5
  | .language_extension_list => 5
  | .type_specifier => 5
  | .template_elaborated_ident => 4
  | .variable_or_value_statement => 1
  | .optionally_typed_ident => 4
  | .global_variable_decl => 3
  | .primary_expression => 5
  | .call_expression => 1
  | .expression_comma_list => 16
  | .unary_expression => 8
  | .singular_expression => 7
  | .lhs_expression => 5
  | .core_lhs_expression => 3
  | .multiplicative_expression => 9
  | .multiplicative_operator => 1
  | .additive_expression => 10
  | .additive_operator => 1
  | .shift_expression => 11
  | .relational_expression => 12
  | .short_circuit_and_expression => 13
  | .short_circuit_or_expression => 13
  | .binary_or_expression => 9
  | .binary_and_expression => 9
  | .binary_xor_expression => 9
  | .expression => 13
  | .compound_assignment_operator => 1
  | .if_statement => 4
  | .switch_clause => 1
  | .case_selectors => 17
  | .case_selector => 14
  | .for_init => 2
  | .for_update => 2
  | .break_statement => 1
  | .continue_statement => 1
  | .return_statement => 2
  | .func_call_statement => 1
  | .statement => 5
  | .variable_updating_statement => 1
  | .assert_statement => 1
  | .param_list => 3
  | .«attribute» => 1
  | .depth_mode_name => 2
  | .interpolate_type_name => 2
  | .abbreviation_1 => 3
  | .abbreviation_2 => 4
  | .abbreviation_3 => 2
  | .abbreviation_4 => 1
  | .abbreviation_5 => 2
  | .abbreviation_6 => 2
  | .abbreviation_7 => 2
  | .abbreviation_8 => 3
  | .abbreviation_9 => 1
  | .abbreviation_10 => 1
  | .abbreviation_11 => 1
  | .abbreviation_12 => 17
  | .abbreviation_13 => 2
  | .abbreviation_14 => 1
  | .abbreviation_15 => 7
  | .abbreviation_16 => 2
  | .abbreviation_17 => 2
  | .abbreviation_18 => 1
  | .abbreviation_19 => 2
  | .abbreviation_20 => 1
  | .abbreviation_21 => 2
  | .abbreviation_22 => 1
  | .abbreviation_23 => 3
  | .abbreviation_24 => 14
  | .abbreviation_25 => 3
  | .abbreviation_26 => 1
  | .abbreviation_27 => 4
  | .abbreviation_28 => 1
  | .abbreviation_29 => 2
  | .abbreviation_30 => 1
  | .abbreviation_31 => 2
  | _ => 0

private def firstMask : Nonterminal → Nat
  | .translation_unit => 0xe000000000000723c000001
  | .global_decl => 0xc0000000000007220000000
  | .diagnostic_rule_name => lm54
  | .literal => 0x7ffc
  | .bool_literal => 0xc
  | .int_literal => 0x70
  | .decimal_int_literal => 0x30
  | .hex_int_literal => 0x40
  | .float_literal => 0x7f80
  | .decimal_float_literal => 0xf80
  | .hex_float_literal => 0x7000
  | .ident => lm54
  | .member_ident => lm54
  | .ident_pattern_token => lm54
  | .builtin_value_name => lm54
  | .diagnostic_name_token => lm54
  | .severity_control_name => lm54
  | .enable_extension_name => lm54
  | .language_extension_name => lm54
  | .interpolate_sampling_name => lm54
  | .swizzle_name => 0xff0000
  | .template_list => 0x1000000
  | .template_arg_comma_list => lm21
  | .template_arg_expression => lm21
  | .global_directive => 0x1c000000
  | .enable_directive => 0x4000000
  | .enable_extension_list => lm54
  | .requires_directive => 0x8000000
  | .language_extension_list => lm54
  | .diagnostic_directive => 0x10000000
  | .struct_decl => 0x20000000
  | .struct_body_decl => lm136
  | .struct_member => lm7
  | .type_alias_decl => 0x200000000
  | .type_specifier => lm54
  | .template_elaborated_ident => lm54
  | .variable_or_value_statement => 0x3800000000
  | .variable_decl => 0x2000000000
  | .optionally_typed_ident => lm54
  | .global_variable_decl => 0x80000000000002000000000
  | .global_value_decl => 0x80000000000005000000000
  | .primary_expression => 0x800000fffc
  | .call_expression => lm54
  | .call_phrase => lm54
  | .paren_expression => lm63
  | .argument_expression_list => lm63
  | .expression_comma_list => lm21
  | .component_or_swizzle_specifier => 0x20000000002
  | .unary_expression => lm21
  | .singular_expression => 0x800000fffc
  | .lhs_expression => lm137
  | .core_lhs_expression => 0x8000008000
  | .multiplicative_expression => lm21
  | .multiplicative_operator => 0x3400000000000
  | .additive_expression => lm21
  | .additive_operator => 0x4080000000000
  | .shift_expression => lm21
  | .relational_expression => lm21
  | .short_circuit_and_expression => lm21
  | .short_circuit_or_expression => lm21
  | .binary_or_expression => lm21
  | .binary_and_expression => lm21
  | .binary_xor_expression => lm21
  | .bitwise_expression => lm21
  | .expression => lm21
  | .compound_statement => lm2
  | .assignment_statement => lm120
  | .compound_assignment_operator => 0x3ff0000000000000000
  | .increment_statement => lm137
  | .decrement_statement => lm137
  | .if_statement => 0x80010000000000000000000
  | .if_clause => 0x10000000000000000000
  | .else_if_clause => lm123
  | .else_clause => lm123
  | .switch_statement => 0x80040000000000000000000
  | .switch_body => lm2
  | .switch_clause => 0x180000000000000000000
  | .case_clause => 0x80000000000000000000
  | .default_alone_clause => 0x100000000000000000000
  | .case_selectors => 0x100000000f8800000fffc
  | .case_selector => 0x100000000f8800000fffc
  | .loop_statement => 0x80200000000000000000000
  | .for_statement => 0x80400000000000000000000
  | .for_header => 0x8000c0b800008001
  | .for_init => 0x8000c0b800008000
  | .for_update => lm120
  | .while_statement => 0x80800000000000000000000
  | .break_statement => lm140
  | .break_if_statement => lm140
  | .continue_statement => 0x2000000000000000000000
  | .continuing_statement => 0x4000000000000000000000
  | .continuing_compound_statement => lm2
  | .return_statement => 0x8000000000000000000000
  | .func_call_statement => lm54
  | .statement => 0xbbe50008000c0b840008001
  | .variable_updating_statement => lm120
  | .global_assert => lm141
  | .const_assert => lm141
  | .assert_statement => lm141
  | .function_decl => 0xc0000000000000000000000
  | .function_header => 0x40000000000000000000000
  | .param_list => lm7
  | .param => lm7
  | .«attribute» => lm62
  | .align_attr => lm62
  | .binding_attr => lm62
  | .blend_src_attr => lm62
  | .builtin_attr => lm62
  | .depth_mode_name => lm54
  | .const_attr => lm62
  | .diagnostic_attr => lm62
  | .diagnostic_control => lm63
  | .group_attr => lm62
  | .id_attr => lm62
  | .interpolate_attr => lm62
  | .interpolate_type_name => lm54
  | .invariant_attr => lm62
  | .location_attr => lm62
  | .must_use_attr => lm62
  | .size_attr => lm62
  | .subgroup_size_attr => lm62
  | .workgroup_size_attr => lm62
  | .vertex_attr => lm62
  | .fragment_attr => lm62
  | .compute_attr => lm62
  | .abbreviation_1 => 0x1c000000
  | .abbreviation_2 => 0xe0000000000007220000001
  | .abbreviation_3 => lm67
  | .abbreviation_4 => lm67
  | .abbreviation_5 => lm67
  | .abbreviation_6 => lm67
  | .abbreviation_7 => lm67
  | .abbreviation_8 => lm62
  | .abbreviation_9 => 0x1000000
  | .abbreviation_10 => lm92
  | .abbreviation_11 => lm93
  | .abbreviation_12 => lm21
  | .abbreviation_13 => lm67
  | .abbreviation_14 => 0x20000000002
  | .abbreviation_15 => 0xbbe50008000c0b840008001
  | .abbreviation_16 => 0x3ff0000000400000000
  | .abbreviation_17 => lm123
  | .abbreviation_18 => lm123
  | .abbreviation_19 => 0x180000000000000000000
  | .abbreviation_20 => lm92
  | .abbreviation_21 => lm67
  | .abbreviation_22 => 0x4000000000000000000000
  | .abbreviation_23 => 0x8000c0b800008000
  | .abbreviation_24 => lm21
  | .abbreviation_25 => lm120
  | .abbreviation_26 => lm140
  | .abbreviation_27 => lm7
  | .abbreviation_28 => 0x2000000000000000000000000000
  | .abbreviation_29 => lm67
  | .abbreviation_30 => lm63
  | .abbreviation_31 => 0xe0000000000007220000001
  | .abbreviation_32 => lm67
  | .abbreviation_33 => lm67
  | .abbreviation_34 => lm67
  | .abbreviation_35 => lm67
  | .abbreviation_36 => lm92
  | .abbreviation_37 => lm93
  | .abbreviation_38 => lm67
  | .abbreviation_39 => lm67
  | .abbreviation_40 => 0x2000000000000000000000000000
  | .abbreviation_41 => lm67

private def prodsOf : Nonterminal → List Production
  | .translation_unit => [.translation_unit]
  | .global_decl => [.global_decl_1, .global_decl_2, .global_decl_3, .global_decl_4, .global_decl_5]
  | .diagnostic_rule_name => [.diagnostic_rule_name_1, .diagnostic_rule_name_2]
  | .literal => [.literal_1, .literal_2, .literal_3]
  | .bool_literal => [.bool_literal_1, .bool_literal_2]
  | .int_literal => [.int_literal_1, .int_literal_2]
  | .decimal_int_literal => [.decimal_int_literal_1, .decimal_int_literal_2]
  | .hex_int_literal => [.hex_int_literal]
  | .float_literal => [.float_literal_1, .float_literal_2]
  | .decimal_float_literal => [.decimal_float_literal_1, .decimal_float_literal_2, .decimal_float_literal_3, .decimal_float_literal_4, .decimal_float_literal_5]
  | .hex_float_literal => [.hex_float_literal_1, .hex_float_literal_2, .hex_float_literal_3]
  | .ident => [.ident]
  | .member_ident => [.member_ident]
  | .ident_pattern_token => [.ident_pattern_token]
  | .builtin_value_name => [.builtin_value_name]
  | .diagnostic_name_token => [.diagnostic_name_token]
  | .severity_control_name => [.severity_control_name]
  | .enable_extension_name => [.enable_extension_name]
  | .language_extension_name => [.language_extension_name]
  | .interpolate_sampling_name => [.interpolate_sampling_name]
  | .swizzle_name => [.swizzle_name_1, .swizzle_name_2, .swizzle_name_3, .swizzle_name_4, .swizzle_name_5, .swizzle_name_6, .swizzle_name_7, .swizzle_name_8]
  | .template_list => [.template_list]
  | .template_arg_comma_list => [.template_arg_comma_list]
  | .template_arg_expression => [.template_arg_expression]
  | .global_directive => [.global_directive_1, .global_directive_2, .global_directive_3]
  | .enable_directive => [.enable_directive]
  | .enable_extension_list => [.enable_extension_list]
  | .requires_directive => [.requires_directive]
  | .language_extension_list => [.language_extension_list]
  | .diagnostic_directive => [.diagnostic_directive]
  | .struct_decl => [.struct_decl]
  | .struct_body_decl => [.struct_body_decl]
  | .struct_member => [.struct_member]
  | .type_alias_decl => [.type_alias_decl]
  | .type_specifier => [.type_specifier]
  | .template_elaborated_ident => [.template_elaborated_ident]
  | .variable_or_value_statement => [.variable_or_value_statement_1, .variable_or_value_statement_2, .variable_or_value_statement_3, .variable_or_value_statement_4]
  | .variable_decl => [.variable_decl]
  | .optionally_typed_ident => [.optionally_typed_ident]
  | .global_variable_decl => [.global_variable_decl]
  | .global_value_decl => [.global_value_decl_1, .global_value_decl_2]
  | .primary_expression => [.primary_expression_1, .primary_expression_2, .primary_expression_3, .primary_expression_4]
  | .call_expression => [.call_expression]
  | .call_phrase => [.call_phrase]
  | .paren_expression => [.paren_expression]
  | .argument_expression_list => [.argument_expression_list]
  | .expression_comma_list => [.expression_comma_list]
  | .component_or_swizzle_specifier => [.component_or_swizzle_specifier_1, .component_or_swizzle_specifier_2, .component_or_swizzle_specifier_3]
  | .unary_expression => [.unary_expression_1, .unary_expression_2, .unary_expression_3, .unary_expression_4, .unary_expression_5, .unary_expression_6]
  | .singular_expression => [.singular_expression]
  | .lhs_expression => [.lhs_expression_1, .lhs_expression_2, .lhs_expression_3]
  | .core_lhs_expression => [.core_lhs_expression_1, .core_lhs_expression_2, .core_lhs_expression_3]
  | .multiplicative_expression => [.multiplicative_expression_1, .multiplicative_expression_2]
  | .multiplicative_operator => [.multiplicative_operator_1, .multiplicative_operator_2, .multiplicative_operator_3]
  | .additive_expression => [.additive_expression_1, .additive_expression_2]
  | .additive_operator => [.additive_operator_1, .additive_operator_2]
  | .shift_expression => [.shift_expression_1, .shift_expression_2, .shift_expression_3]
  | .relational_expression => [.relational_expression_1, .relational_expression_2, .relational_expression_3, .relational_expression_4, .relational_expression_5, .relational_expression_6, .relational_expression_7]
  | .short_circuit_and_expression => [.short_circuit_and_expression_1, .short_circuit_and_expression_2]
  | .short_circuit_or_expression => [.short_circuit_or_expression_1, .short_circuit_or_expression_2]
  | .binary_or_expression => [.binary_or_expression_1, .binary_or_expression_2]
  | .binary_and_expression => [.binary_and_expression_1, .binary_and_expression_2]
  | .binary_xor_expression => [.binary_xor_expression_1, .binary_xor_expression_2]
  | .bitwise_expression => [.bitwise_expression_1, .bitwise_expression_2, .bitwise_expression_3]
  | .expression => [.expression_1, .expression_2, .expression_3, .expression_4]
  | .compound_statement => [.compound_statement]
  | .assignment_statement => [.assignment_statement_1, .assignment_statement_2]
  | .compound_assignment_operator => [.compound_assignment_operator_1, .compound_assignment_operator_2, .compound_assignment_operator_3, .compound_assignment_operator_4, .compound_assignment_operator_5, .compound_assignment_operator_6, .compound_assignment_operator_7, .compound_assignment_operator_8, .compound_assignment_operator_9, .compound_assignment_operator_10]
  | .increment_statement => [.increment_statement]
  | .decrement_statement => [.decrement_statement]
  | .if_statement => [.if_statement]
  | .if_clause => [.if_clause]
  | .else_if_clause => [.else_if_clause]
  | .else_clause => [.else_clause]
  | .switch_statement => [.switch_statement]
  | .switch_body => [.switch_body]
  | .switch_clause => [.switch_clause_1, .switch_clause_2]
  | .case_clause => [.case_clause]
  | .default_alone_clause => [.default_alone_clause]
  | .case_selectors => [.case_selectors]
  | .case_selector => [.case_selector_1, .case_selector_2]
  | .loop_statement => [.loop_statement]
  | .for_statement => [.for_statement]
  | .for_header => [.for_header]
  | .for_init => [.for_init_1, .for_init_2, .for_init_3]
  | .for_update => [.for_update_1, .for_update_2]
  | .while_statement => [.while_statement]
  | .break_statement => [.break_statement]
  | .break_if_statement => [.break_if_statement]
  | .continue_statement => [.continue_statement]
  | .continuing_statement => [.continuing_statement]
  | .continuing_compound_statement => [.continuing_compound_statement]
  | .return_statement => [.return_statement]
  | .func_call_statement => [.func_call_statement]
  | .statement => [.statement_1, .statement_2, .statement_3, .statement_4, .statement_5, .statement_6, .statement_7, .statement_8, .statement_9, .statement_10, .statement_11, .statement_12, .statement_13, .statement_14, .statement_15]
  | .variable_updating_statement => [.variable_updating_statement_1, .variable_updating_statement_2, .variable_updating_statement_3]
  | .global_assert => [.global_assert]
  | .const_assert => [.const_assert]
  | .assert_statement => [.assert_statement]
  | .function_decl => [.function_decl]
  | .function_header => [.function_header]
  | .param_list => [.param_list]
  | .param => [.param]
  | .«attribute» => [.attribute_1, .attribute_2, .attribute_3, .attribute_4, .attribute_5, .attribute_6, .attribute_7, .attribute_8, .attribute_9, .attribute_10, .attribute_11, .attribute_12, .attribute_13, .attribute_14, .attribute_15, .attribute_16, .attribute_17, .attribute_18, .attribute_19]
  | .align_attr => [.align_attr]
  | .binding_attr => [.binding_attr]
  | .blend_src_attr => [.blend_src_attr]
  | .builtin_attr => [.builtin_attr_1, .builtin_attr_2]
  | .depth_mode_name => [.depth_mode_name]
  | .const_attr => [.const_attr]
  | .diagnostic_attr => [.diagnostic_attr]
  | .diagnostic_control => [.diagnostic_control]
  | .group_attr => [.group_attr]
  | .id_attr => [.id_attr]
  | .interpolate_attr => [.interpolate_attr_1, .interpolate_attr_2]
  | .interpolate_type_name => [.interpolate_type_name]
  | .invariant_attr => [.invariant_attr]
  | .location_attr => [.location_attr]
  | .must_use_attr => [.must_use_attr]
  | .size_attr => [.size_attr]
  | .subgroup_size_attr => [.subgroup_size_attr]
  | .workgroup_size_attr => [.workgroup_size_attr_1, .workgroup_size_attr_2, .workgroup_size_attr_3]
  | .vertex_attr => [.vertex_attr]
  | .fragment_attr => [.fragment_attr]
  | .compute_attr => [.compute_attr]
  | .abbreviation_1 => [.abbreviation_1_1, .abbreviation_1_2]
  | .abbreviation_2 => [.abbreviation_2_1, .abbreviation_2_2]
  | .abbreviation_3 => [.abbreviation_3_1, .abbreviation_3_2]
  | .abbreviation_4 => [.abbreviation_4_1, .abbreviation_4_2]
  | .abbreviation_5 => [.abbreviation_5_1, .abbreviation_5_2]
  | .abbreviation_6 => [.abbreviation_6_1, .abbreviation_6_2]
  | .abbreviation_7 => [.abbreviation_7_1, .abbreviation_7_2]
  | .abbreviation_8 => [.abbreviation_8_1, .abbreviation_8_2]
  | .abbreviation_9 => [.abbreviation_9_1, .abbreviation_9_2]
  | .abbreviation_10 => [.abbreviation_10_1, .abbreviation_10_2]
  | .abbreviation_11 => [.abbreviation_11_1, .abbreviation_11_2]
  | .abbreviation_12 => [.abbreviation_12_1, .abbreviation_12_2]
  | .abbreviation_13 => [.abbreviation_13_1, .abbreviation_13_2]
  | .abbreviation_14 => [.abbreviation_14_1, .abbreviation_14_2]
  | .abbreviation_15 => [.abbreviation_15_1, .abbreviation_15_2]
  | .abbreviation_16 => [.abbreviation_16_1, .abbreviation_16_2]
  | .abbreviation_17 => [.abbreviation_17_1, .abbreviation_17_2]
  | .abbreviation_18 => [.abbreviation_18_1, .abbreviation_18_2]
  | .abbreviation_19 => [.abbreviation_19_1, .abbreviation_19_2]
  | .abbreviation_20 => [.abbreviation_20_1, .abbreviation_20_2]
  | .abbreviation_21 => [.abbreviation_21_1, .abbreviation_21_2]
  | .abbreviation_22 => [.abbreviation_22_1, .abbreviation_22_2]
  | .abbreviation_23 => [.abbreviation_23_1, .abbreviation_23_2]
  | .abbreviation_24 => [.abbreviation_24_1, .abbreviation_24_2]
  | .abbreviation_25 => [.abbreviation_25_1, .abbreviation_25_2]
  | .abbreviation_26 => [.abbreviation_26_1, .abbreviation_26_2]
  | .abbreviation_27 => [.abbreviation_27_1, .abbreviation_27_2]
  | .abbreviation_28 => [.abbreviation_28_1, .abbreviation_28_2]
  | .abbreviation_29 => [.abbreviation_29_1, .abbreviation_29_2]
  | .abbreviation_30 => [.abbreviation_30_1, .abbreviation_30_2]
  | .abbreviation_31 => [.abbreviation_31_1, .abbreviation_31_2, .abbreviation_31_3]
  | .abbreviation_32 => [.abbreviation_32]
  | .abbreviation_33 => [.abbreviation_33]
  | .abbreviation_34 => [.abbreviation_34]
  | .abbreviation_35 => [.abbreviation_35]
  | .abbreviation_36 => [.abbreviation_36]
  | .abbreviation_37 => [.abbreviation_37]
  | .abbreviation_38 => [.abbreviation_38]
  | .abbreviation_39 => [.abbreviation_39]
  | .abbreviation_40 => [.abbreviation_40]
  | .abbreviation_41 => [.abbreviation_41]

def allProds : List Production := [
  .translation_unit, .global_decl_1, .global_decl_2, .global_decl_3, .global_decl_4, .global_decl_5, .diagnostic_rule_name_1, .diagnostic_rule_name_2,
  .literal_1, .literal_2, .literal_3, .bool_literal_1, .bool_literal_2, .int_literal_1, .int_literal_2, .decimal_int_literal_1,
  .decimal_int_literal_2, .hex_int_literal, .float_literal_1, .float_literal_2, .decimal_float_literal_1, .decimal_float_literal_2, .decimal_float_literal_3, .decimal_float_literal_4,
  .decimal_float_literal_5, .hex_float_literal_1, .hex_float_literal_2, .hex_float_literal_3, .ident, .member_ident, .ident_pattern_token, .builtin_value_name,
  .diagnostic_name_token, .severity_control_name, .enable_extension_name, .language_extension_name, .interpolate_sampling_name, .swizzle_name_1, .swizzle_name_2, .swizzle_name_3,
  .swizzle_name_4, .swizzle_name_5, .swizzle_name_6, .swizzle_name_7, .swizzle_name_8, .template_list, .template_arg_comma_list, .template_arg_expression,
  .global_directive_1, .global_directive_2, .global_directive_3, .enable_directive, .enable_extension_list, .requires_directive, .language_extension_list, .diagnostic_directive,
  .struct_decl, .struct_body_decl, .struct_member, .type_alias_decl, .type_specifier, .template_elaborated_ident, .variable_or_value_statement_1, .variable_or_value_statement_2,
  .variable_or_value_statement_3, .variable_or_value_statement_4, .variable_decl, .optionally_typed_ident, .global_variable_decl, .global_value_decl_1, .global_value_decl_2, .primary_expression_1,
  .primary_expression_2, .primary_expression_3, .primary_expression_4, .call_expression, .call_phrase, .paren_expression, .argument_expression_list, .expression_comma_list,
  .component_or_swizzle_specifier_1, .component_or_swizzle_specifier_2, .component_or_swizzle_specifier_3, .unary_expression_1, .unary_expression_2, .unary_expression_3, .unary_expression_4, .unary_expression_5,
  .unary_expression_6, .singular_expression, .lhs_expression_1, .lhs_expression_2, .lhs_expression_3, .core_lhs_expression_1, .core_lhs_expression_2, .core_lhs_expression_3,
  .multiplicative_expression_1, .multiplicative_expression_2, .multiplicative_operator_1, .multiplicative_operator_2, .multiplicative_operator_3, .additive_expression_1, .additive_expression_2, .additive_operator_1,
  .additive_operator_2, .shift_expression_1, .shift_expression_2, .shift_expression_3, .relational_expression_1, .relational_expression_2, .relational_expression_3, .relational_expression_4,
  .relational_expression_5, .relational_expression_6, .relational_expression_7, .short_circuit_and_expression_1, .short_circuit_and_expression_2, .short_circuit_or_expression_1, .short_circuit_or_expression_2, .binary_or_expression_1,
  .binary_or_expression_2, .binary_and_expression_1, .binary_and_expression_2, .binary_xor_expression_1, .binary_xor_expression_2, .bitwise_expression_1, .bitwise_expression_2, .bitwise_expression_3,
  .expression_1, .expression_2, .expression_3, .expression_4, .compound_statement, .assignment_statement_1, .assignment_statement_2, .compound_assignment_operator_1,
  .compound_assignment_operator_2, .compound_assignment_operator_3, .compound_assignment_operator_4, .compound_assignment_operator_5, .compound_assignment_operator_6, .compound_assignment_operator_7, .compound_assignment_operator_8, .compound_assignment_operator_9,
  .compound_assignment_operator_10, .increment_statement, .decrement_statement, .if_statement, .if_clause, .else_if_clause, .else_clause, .switch_statement,
  .switch_body, .switch_clause_1, .switch_clause_2, .case_clause, .default_alone_clause, .case_selectors, .case_selector_1, .case_selector_2,
  .loop_statement, .for_statement, .for_header, .for_init_1, .for_init_2, .for_init_3, .for_update_1, .for_update_2,
  .while_statement, .break_statement, .break_if_statement, .continue_statement, .continuing_statement, .continuing_compound_statement, .return_statement, .func_call_statement,
  .statement_1, .statement_2, .statement_3, .statement_4, .statement_5, .statement_6, .statement_7, .statement_8,
  .statement_9, .statement_10, .statement_11, .statement_12, .statement_13, .statement_14, .statement_15, .variable_updating_statement_1,
  .variable_updating_statement_2, .variable_updating_statement_3, .global_assert, .const_assert, .assert_statement, .function_decl, .function_header, .param_list,
  .param, .attribute_1, .attribute_2, .attribute_3, .attribute_4, .attribute_5, .attribute_6, .attribute_7,
  .attribute_8, .attribute_9, .attribute_10, .attribute_11, .attribute_12, .attribute_13, .attribute_14, .attribute_15,
  .attribute_16, .attribute_17, .attribute_18, .attribute_19, .align_attr, .binding_attr, .blend_src_attr, .builtin_attr_1,
  .builtin_attr_2, .depth_mode_name, .const_attr, .diagnostic_attr, .diagnostic_control, .group_attr, .id_attr, .interpolate_attr_1,
  .interpolate_attr_2, .interpolate_type_name, .invariant_attr, .location_attr, .must_use_attr, .size_attr, .subgroup_size_attr, .workgroup_size_attr_1,
  .workgroup_size_attr_2, .workgroup_size_attr_3, .vertex_attr, .fragment_attr, .compute_attr, .abbreviation_1_1, .abbreviation_1_2, .abbreviation_2_1,
  .abbreviation_2_2, .abbreviation_3_1, .abbreviation_3_2, .abbreviation_4_1, .abbreviation_4_2, .abbreviation_5_1, .abbreviation_5_2, .abbreviation_6_1,
  .abbreviation_6_2, .abbreviation_7_1, .abbreviation_7_2, .abbreviation_8_1, .abbreviation_8_2, .abbreviation_9_1, .abbreviation_9_2, .abbreviation_10_1,
  .abbreviation_10_2, .abbreviation_11_1, .abbreviation_11_2, .abbreviation_12_1, .abbreviation_12_2, .abbreviation_13_1, .abbreviation_13_2, .abbreviation_14_1,
  .abbreviation_14_2, .abbreviation_15_1, .abbreviation_15_2, .abbreviation_16_1, .abbreviation_16_2, .abbreviation_17_1, .abbreviation_17_2, .abbreviation_18_1,
  .abbreviation_18_2, .abbreviation_19_1, .abbreviation_19_2, .abbreviation_20_1, .abbreviation_20_2, .abbreviation_21_1, .abbreviation_21_2, .abbreviation_22_1,
  .abbreviation_22_2, .abbreviation_23_1, .abbreviation_23_2, .abbreviation_24_1, .abbreviation_24_2, .abbreviation_25_1, .abbreviation_25_2, .abbreviation_26_1,
  .abbreviation_26_2, .abbreviation_27_1, .abbreviation_27_2, .abbreviation_28_1, .abbreviation_28_2, .abbreviation_29_1, .abbreviation_29_2, .abbreviation_30_1,
  .abbreviation_30_2, .abbreviation_31_1, .abbreviation_31_2, .abbreviation_31_3, .abbreviation_32, .abbreviation_33, .abbreviation_34, .abbreviation_35,
  .abbreviation_36, .abbreviation_37, .abbreviation_38, .abbreviation_39, .abbreviation_40, .abbreviation_41
]

private def certSub0 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.translation_unit, 0, lm146), (.abbreviation_1_1, 0, lm58), (.abbreviation_1_2, 0, lm58)])
              (.leaf [(.literal_1, 0, lm26), (.literal_2, 0, lm26), (.literal_3, 0, lm26), (.bool_literal_1, 0, lm26), (.bool_literal_2, 0, lm26), (.int_literal_1, 0, lm26), (.int_literal_2, 0, lm26), (.decimal_int_literal_1, 0, lm26), (.decimal_int_literal_2, 0, lm26), (.hex_int_literal, 0, lm26), (.float_literal_1, 0, lm26), (.float_literal_2, 0, lm26), (.decimal_float_literal_1, 0, lm26), (.decimal_float_literal_2, 0, lm26), (.decimal_float_literal_3, 0, lm26), (.decimal_float_literal_4, 0, lm26), (.decimal_float_literal_5, 0, lm26), (.hex_float_literal_1, 0, lm26), (.hex_float_literal_2, 0, lm26), (.hex_float_literal_3, 0, lm26), (.ident, 0, lm133), (.ident_pattern_token, 0, lm133), (.template_elaborated_ident, 0, 0x1080000007fffca8140000002), (.primary_expression_1, 0, lm26), (.primary_expression_2, 0, lm26), (.primary_expression_3, 0, lm26), (.primary_expression_4, 0, lm26), (.call_expression, 0, lm26), (.call_phrase, 0, lm26), (.paren_expression, 0, lm26), (.unary_expression_1, 0, lm79), (.unary_expression_2, 0, lm79), (.unary_expression_3, 0, lm79), (.unary_expression_4, 0, lm79), (.unary_expression_5, 0, lm79), (.unary_expression_6, 0, lm79), (.singular_expression, 0, lm79), (.multiplicative_expression_1, 0, lm131), (.multiplicative_expression_2, 0, lm131), (.additive_expression_1, 0, lm129), (.additive_expression_2, 0, lm129), (.shift_expression_1, 0, lm112), (.shift_expression_2, 0, lm112), (.shift_expression_3, 0, lm112), (.relational_expression_1, 0, lm78), (.relational_expression_2, 0, lm78), (.relational_expression_3, 0, lm78), (.relational_expression_4, 0, lm78), (.relational_expression_5, 0, lm78), (.relational_expression_6, 0, lm78), (.relational_expression_7, 0, lm78), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm41), (.bitwise_expression_2, 0, lm41), (.bitwise_expression_3, 0, lm41), (.expression_1, 0, lm41), (.expression_2, 0, lm41), (.expression_3, 0, lm41), (.expression_4, 0, lm41), (.case_selector_1, 0, lm41), (.case_selector_2, 0, lm41), (.abbreviation_4_2, 1, lm99), (.abbreviation_39, 1, lm41)]))
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.location_attr, 3, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.diagnostic_rule_name_1, 0, lm8), (.diagnostic_rule_name_2, 0, lm8), (.ident_pattern_token, 0, lm142), (.diagnostic_name_token, 0, lm142), (.diagnostic_control, 3, lm109)])
              .empty)
            (.node
              (.leaf [(.interpolate_attr_1, 6, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm4), (.literal_2, 0, lm4), (.literal_3, 0, lm4), (.bool_literal_1, 0, lm4), (.bool_literal_2, 0, lm4), (.int_literal_1, 0, lm4), (.int_literal_2, 0, lm4), (.decimal_int_literal_1, 0, lm4), (.decimal_int_literal_2, 0, lm4), (.hex_int_literal, 0, lm4), (.float_literal_1, 0, lm4), (.float_literal_2, 0, lm4), (.decimal_float_literal_1, 0, lm4), (.decimal_float_literal_2, 0, lm4), (.decimal_float_literal_3, 0, lm4), (.decimal_float_literal_4, 0, lm4), (.decimal_float_literal_5, 0, lm4), (.hex_float_literal_1, 0, lm4), (.hex_float_literal_2, 0, lm4), (.hex_float_literal_3, 0, lm4), (.ident, 0, lm86), (.ident_pattern_token, 0, lm86), (.template_elaborated_ident, 0, lm114), (.primary_expression_1, 0, lm4), (.primary_expression_2, 0, lm4), (.primary_expression_3, 0, lm4), (.primary_expression_4, 0, lm4), (.call_expression, 0, lm4), (.call_phrase, 0, lm4), (.paren_expression, 0, lm4), (.unary_expression_1, 0, lm27), (.unary_expression_2, 0, lm27), (.unary_expression_3, 0, lm27), (.unary_expression_4, 0, lm27), (.unary_expression_5, 0, lm27), (.unary_expression_5, 1, lm27), (.unary_expression_6, 0, lm27), (.singular_expression, 0, lm27)])
              .empty)
            (.node
              (.leaf [(.size_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.argument_expression_list, 0, lm6), (.attribute_1, 2, lm6), (.abbreviation_30_1, 0, lm6), (.abbreviation_30_2, 0, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_40, 3, lm2)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_5, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.interpolate_attr_1, 4, lm6), (.interpolate_attr_2, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm5), (.literal_2, 0, lm5), (.literal_3, 0, lm5), (.bool_literal_1, 0, lm5), (.bool_literal_2, 0, lm5), (.int_literal_1, 0, lm5), (.int_literal_2, 0, lm5), (.decimal_int_literal_1, 0, lm5), (.decimal_int_literal_2, 0, lm5), (.hex_int_literal, 0, lm5), (.float_literal_1, 0, lm5), (.float_literal_2, 0, lm5), (.decimal_float_literal_1, 0, lm5), (.decimal_float_literal_2, 0, lm5), (.decimal_float_literal_3, 0, lm5), (.decimal_float_literal_4, 0, lm5), (.decimal_float_literal_5, 0, lm5), (.hex_float_literal_1, 0, lm5), (.hex_float_literal_2, 0, lm5), (.hex_float_literal_3, 0, lm5), (.ident, 0, lm84), (.ident_pattern_token, 0, lm84), (.template_elaborated_ident, 0, lm111), (.primary_expression_1, 0, lm5), (.primary_expression_2, 0, lm5), (.primary_expression_3, 0, lm5), (.primary_expression_4, 0, lm5), (.call_expression, 0, lm5), (.call_phrase, 0, lm5), (.paren_expression, 0, lm5), (.unary_expression_1, 0, lm31), (.unary_expression_2, 0, lm31), (.unary_expression_3, 0, lm31), (.unary_expression_4, 0, lm31), (.unary_expression_5, 0, lm31), (.unary_expression_6, 0, lm31), (.singular_expression, 0, lm31), (.multiplicative_expression_1, 0, lm83), (.multiplicative_expression_2, 0, lm83), (.additive_expression_1, 0, lm82), (.additive_expression_2, 0, lm82), (.shift_expression_1, 0, lm34), (.shift_expression_2, 0, lm34), (.shift_expression_3, 0, lm34), (.relational_expression_2, 2, lm34)])
              .empty)
            (.node
              (.leaf [(.lhs_expression_1, 2, lm68)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.global_assert, 2, lm32)])
              .empty)
            (.node
              (.leaf [(.statement_7, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.component_or_swizzle_specifier_1, 0, lm50), (.component_or_swizzle_specifier_2, 0, lm50), (.component_or_swizzle_specifier_2, 2, lm50), (.component_or_swizzle_specifier_3, 0, lm50), (.abbreviation_14_1, 0, lm50), (.abbreviation_14_2, 0, lm50)])
              .empty)
            (.node
              (.leaf [(.abbreviation_19_1, 1, lm51)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.language_extension_list, 1, lm3), (.abbreviation_6_1, 0, lm52), (.abbreviation_6_2, 0, lm52)])
              .empty)
            (.node
              (.leaf [(.argument_expression_list, 3, lm145)])
              .empty))
          (.node
            (.node
              (.leaf [(.template_elaborated_ident, 2, lm115)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.variable_or_value_statement_2, 2, lm3), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.multiplicative_expression_1, 1, lm57), (.shift_expression_2, 1, lm56), (.shift_expression_3, 1, lm56), (.binary_or_expression_1, 1, lm17), (.binary_and_expression_1, 1, lm14), (.binary_xor_expression_1, 1, lm18)])
              .empty)
            (.node
              (.leaf [(.template_list, 0, lm63), (.template_elaborated_ident, 1, lm63), (.core_lhs_expression_1, 1, lm70), (.abbreviation_9_1, 0, lm63), (.abbreviation_9_2, 0, lm63)])
              .empty))
          (.node
            (.node
              (.leaf [(.global_value_decl_1, 4, lm3)])
              .empty)
            (.node
              (.leaf [(.for_header, 1, lm12)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.bool_literal_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.expression_comma_list, 3, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.align_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.builtin_attr_2, 7, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_10, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.param_list, 3, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.short_circuit_and_expression_2, 3, lm15), (.expression_3, 3, lm69)])
              .empty)
            (.node
              (.leaf [(.switch_body, 4, lm13)])
              .empty))))))

private def certSub1 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [])
              (.leaf [(.case_selectors, 3, lm99)]))
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.size_attr, 3, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.struct_body_decl, 1, lm32), (.struct_member, 0, lm73), (.abbreviation_8_1, 0, lm7), (.abbreviation_8_2, 0, lm7)])
              .empty)
            (.node
              (.leaf [(.location_attr, 6, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm4), (.literal_2, 0, lm4), (.literal_3, 0, lm4), (.bool_literal_1, 0, lm4), (.bool_literal_2, 0, lm4), (.int_literal_1, 0, lm4), (.int_literal_2, 0, lm4), (.decimal_int_literal_1, 0, lm4), (.decimal_int_literal_2, 0, lm4), (.hex_int_literal, 0, lm4), (.float_literal_1, 0, lm4), (.float_literal_2, 0, lm4), (.decimal_float_literal_1, 0, lm4), (.decimal_float_literal_2, 0, lm4), (.decimal_float_literal_3, 0, lm4), (.decimal_float_literal_4, 0, lm4), (.decimal_float_literal_5, 0, lm4), (.hex_float_literal_1, 0, lm4), (.hex_float_literal_2, 0, lm4), (.hex_float_literal_3, 0, lm4), (.ident, 0, lm86), (.ident_pattern_token, 0, lm86), (.template_elaborated_ident, 0, lm114), (.primary_expression_1, 0, lm4), (.primary_expression_2, 0, lm4), (.primary_expression_3, 0, lm4), (.primary_expression_4, 0, lm4), (.call_expression, 0, lm4), (.call_phrase, 0, lm4), (.paren_expression, 0, lm4), (.unary_expression_1, 0, lm27), (.unary_expression_2, 0, lm27), (.unary_expression_3, 0, lm27), (.unary_expression_4, 0, lm27), (.unary_expression_5, 0, lm27), (.unary_expression_6, 0, lm27), (.unary_expression_6, 1, lm27), (.singular_expression, 0, lm27)])
              .empty)
            (.node
              (.leaf [(.subgroup_size_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3), (.abbreviation_37, 1, lm3)])
              .empty)
            (.node
              (.leaf [(.builtin_attr_2, 8, lm6)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.variable_decl, 0, lm61), (.global_variable_decl, 1, lm3), (.global_value_decl_2, 1, lm3), (.function_decl, 1, lm32), (.function_header, 0, lm2), (.attribute_1, 0, lm30), (.attribute_2, 0, lm30), (.attribute_3, 0, lm30), (.attribute_4, 0, lm30), (.attribute_5, 0, lm30), (.attribute_6, 0, lm30), (.attribute_7, 0, lm30), (.attribute_8, 0, lm30), (.attribute_9, 0, lm30), (.attribute_10, 0, lm30), (.attribute_11, 0, lm30), (.attribute_12, 0, lm30), (.attribute_13, 0, lm30), (.attribute_14, 0, lm30), (.attribute_15, 0, lm30), (.attribute_16, 0, lm30), (.attribute_17, 0, lm30), (.attribute_18, 0, lm30), (.attribute_19, 0, lm30), (.align_attr, 0, lm30), (.binding_attr, 0, lm30), (.blend_src_attr, 0, lm30), (.builtin_attr_1, 0, lm30), (.builtin_attr_2, 0, lm30), (.const_attr, 0, lm30), (.diagnostic_attr, 0, lm30), (.group_attr, 0, lm30), (.id_attr, 0, lm30), (.interpolate_attr_1, 0, lm30), (.interpolate_attr_2, 0, lm30), (.invariant_attr, 0, lm30), (.location_attr, 0, lm30), (.must_use_attr, 0, lm30), (.size_attr, 0, lm30), (.subgroup_size_attr, 0, lm30), (.workgroup_size_attr_1, 0, lm30), (.workgroup_size_attr_2, 0, lm30), (.workgroup_size_attr_3, 0, lm30), (.vertex_attr, 0, lm30), (.fragment_attr, 0, lm30), (.compute_attr, 0, lm30), (.abbreviation_8_2, 1, lm30)])
              .empty)
            (.node
              (.leaf [(.location_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm5), (.literal_2, 0, lm5), (.literal_3, 0, lm5), (.bool_literal_1, 0, lm5), (.bool_literal_2, 0, lm5), (.int_literal_1, 0, lm5), (.int_literal_2, 0, lm5), (.decimal_int_literal_1, 0, lm5), (.decimal_int_literal_2, 0, lm5), (.hex_int_literal, 0, lm5), (.float_literal_1, 0, lm5), (.float_literal_2, 0, lm5), (.decimal_float_literal_1, 0, lm5), (.decimal_float_literal_2, 0, lm5), (.decimal_float_literal_3, 0, lm5), (.decimal_float_literal_4, 0, lm5), (.decimal_float_literal_5, 0, lm5), (.hex_float_literal_1, 0, lm5), (.hex_float_literal_2, 0, lm5), (.hex_float_literal_3, 0, lm5), (.ident, 0, lm84), (.ident_pattern_token, 0, lm84), (.template_elaborated_ident, 0, lm111), (.primary_expression_1, 0, lm5), (.primary_expression_2, 0, lm5), (.primary_expression_3, 0, lm5), (.primary_expression_4, 0, lm5), (.call_expression, 0, lm5), (.call_phrase, 0, lm5), (.paren_expression, 0, lm5), (.unary_expression_1, 0, lm31), (.unary_expression_2, 0, lm31), (.unary_expression_3, 0, lm31), (.unary_expression_4, 0, lm31), (.unary_expression_5, 0, lm31), (.unary_expression_6, 0, lm31), (.singular_expression, 0, lm31), (.multiplicative_expression_1, 0, lm83), (.multiplicative_expression_2, 0, lm83), (.additive_expression_1, 0, lm82), (.additive_expression_2, 0, lm82), (.shift_expression_1, 0, lm34), (.shift_expression_2, 0, lm34), (.shift_expression_3, 0, lm34), (.relational_expression_3, 2, lm34)])
              .empty)
            (.node
              (.leaf [(.statement_10, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.template_list, 0, lm54), (.variable_decl, 1, lm61), (.abbreviation_9_1, 0, lm54), (.abbreviation_9_2, 0, lm54)])
              .empty)
            (.node
              (.leaf [(.statement_10, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.member_ident, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.switch_clause_1, 1, lm51)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.requires_directive, 2, lm58)])
              .empty)
            (.node
              (.leaf [(.component_or_swizzle_specifier_2, 3, lm50)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.argument_expression_list, 1, lm145), (.expression_comma_list, 0, lm12), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.abbreviation_12_1, 0, lm12), (.abbreviation_12_2, 0, lm12)])
              .empty)
            (.node
              (.leaf [(.abbreviation_16_1, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.unary_expression_1, 1, lm27)])
              .empty)
            (.node
              (.leaf [(.call_phrase, 1, 0xfff0000030400000003), (.argument_expression_list, 0, 0xfff0000030400000003)])
              .empty))
          (.node
            (.node
              (.leaf [(.paren_expression, 3, lm4)])
              .empty)
            (.node
              (.leaf [(.while_statement, 4, lm13)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.decimal_int_literal_1, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.abbreviation_13_2, 2, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.binding_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.interpolate_attr_2, 7, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_11, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_29_2, 2, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.short_circuit_or_expression_2, 3, lm16), (.expression_2, 3, lm69)])
              .empty)
            (.node
              (.leaf [(.abbreviation_19_2, 2, lm51)])
              .empty))))))

private def certSub2 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.translation_unit, 1, lm146), (.global_directive_1, 0, lm58), (.global_directive_2, 0, lm58), (.global_directive_3, 0, lm58), (.enable_directive, 0, lm58), (.requires_directive, 0, lm58), (.diagnostic_directive, 0, lm58), (.abbreviation_1_2, 1, lm58), (.abbreviation_2_1, 0, lm32), (.abbreviation_2_2, 0, lm32)])
              (.leaf [(.abbreviation_21_2, 2, lm41)]))
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.subgroup_size_attr, 3, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.struct_decl, 3, lm32)])
              .empty)
            (.node
              (.leaf [(.size_attr, 6, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.primary_expression_3, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.workgroup_size_attr_2, 5, lm6), (.workgroup_size_attr_3, 5, lm6), (.abbreviation_4_2, 1, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.global_variable_decl, 3, lm3)])
              .empty)
            (.node
              (.leaf [(.interpolate_attr_2, 8, lm6)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_2_2, 2, lm32)])
              .empty)
            (.node
              (.leaf [(.size_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm5), (.literal_2, 0, lm5), (.literal_3, 0, lm5), (.bool_literal_1, 0, lm5), (.bool_literal_2, 0, lm5), (.int_literal_1, 0, lm5), (.int_literal_2, 0, lm5), (.decimal_int_literal_1, 0, lm5), (.decimal_int_literal_2, 0, lm5), (.hex_int_literal, 0, lm5), (.float_literal_1, 0, lm5), (.float_literal_2, 0, lm5), (.decimal_float_literal_1, 0, lm5), (.decimal_float_literal_2, 0, lm5), (.decimal_float_literal_3, 0, lm5), (.decimal_float_literal_4, 0, lm5), (.decimal_float_literal_5, 0, lm5), (.hex_float_literal_1, 0, lm5), (.hex_float_literal_2, 0, lm5), (.hex_float_literal_3, 0, lm5), (.ident, 0, lm84), (.ident_pattern_token, 0, lm84), (.template_elaborated_ident, 0, lm111), (.primary_expression_1, 0, lm5), (.primary_expression_2, 0, lm5), (.primary_expression_3, 0, lm5), (.primary_expression_4, 0, lm5), (.call_expression, 0, lm5), (.call_phrase, 0, lm5), (.paren_expression, 0, lm5), (.unary_expression_1, 0, lm31), (.unary_expression_2, 0, lm31), (.unary_expression_3, 0, lm31), (.unary_expression_4, 0, lm31), (.unary_expression_5, 0, lm31), (.unary_expression_6, 0, lm31), (.singular_expression, 0, lm31), (.multiplicative_expression_1, 0, lm83), (.multiplicative_expression_2, 0, lm83), (.additive_expression_1, 0, lm82), (.additive_expression_2, 0, lm82), (.shift_expression_1, 0, lm34), (.shift_expression_2, 0, lm34), (.shift_expression_3, 0, lm34), (.relational_expression_4, 2, lm34)])
              .empty)
            (.node
              (.leaf [(.statement_11, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.ident, 0, lm116), (.ident_pattern_token, 0, lm116), (.optionally_typed_ident, 0, lm61), (.global_value_decl_2, 2, lm3)])
              .empty)
            (.node
              (.leaf [(.statement_11, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.component_or_swizzle_specifier_1, 0, lm50), (.component_or_swizzle_specifier_2, 0, lm50), (.component_or_swizzle_specifier_3, 0, lm50), (.component_or_swizzle_specifier_3, 2, lm50), (.abbreviation_14_1, 0, lm50), (.abbreviation_14_2, 0, lm50)])
              .empty)
            (.node
              (.leaf [(.switch_clause_2, 1, lm51)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, lm67), (.severity_control_name, 0, lm67), (.diagnostic_control, 1, lm109)])
              .empty)
            (.node
              (.leaf [(.component_or_swizzle_specifier_3, 3, lm50)])
              .empty))
          (.node
            (.node
              (.leaf [(.call_phrase, 2, lm60)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_1, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.multiplicative_expression_2, 1, lm57), (.multiplicative_operator_1, 0, lm21), (.multiplicative_operator_2, 0, lm21), (.multiplicative_operator_3, 0, lm21), (.additive_expression_1, 1, lm130)])
              .empty)
            (.node
              (.leaf [(.statement_9, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.template_list, 2, lm134)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 0, lm13), (.else_if_clause, 1, lm72), (.else_clause, 1, lm13), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.decimal_int_literal_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.component_or_swizzle_specifier_1, 4, lm50)])
              .empty))
          (.node
            (.node
              (.leaf [(.blend_src_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.workgroup_size_attr_3, 7, lm6), (.abbreviation_4_2, 1, lm12)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_12, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.ident, 0, 0x1000000000000010001000000), (.ident_pattern_token, 0, 0x1000000000000010001000000), (.type_specifier, 0, lm8), (.template_elaborated_ident, 0, lm8), (.param, 3, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.binary_or_expression_2, 3, lm17), (.bitwise_expression_2, 3, lm69)])
              .empty)
            (.node
              (.leaf [(.continuing_statement, 2, lm55)])
              .empty))))))

private def certSub3 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, lm52), (.enable_extension_name, 0, lm52), (.enable_directive, 1, lm58), (.enable_extension_list, 0, lm3)])
              (.leaf [(.ident, 0, lm85), (.ident_pattern_token, 0, lm85), (.template_elaborated_ident, 0, lm63), (.variable_or_value_statement_1, 0, lm3), (.variable_or_value_statement_2, 0, lm3), (.variable_or_value_statement_3, 0, lm3), (.variable_or_value_statement_4, 0, lm3), (.variable_decl, 0, lm61), (.call_expression, 0, lm59), (.call_phrase, 0, lm121), (.lhs_expression_1, 0, lm71), (.lhs_expression_2, 0, lm71), (.lhs_expression_3, 0, lm71), (.core_lhs_expression_1, 0, lm59), (.core_lhs_expression_2, 0, lm59), (.core_lhs_expression_3, 0, lm59), (.compound_statement, 0, lm29), (.assignment_statement_1, 0, lm3), (.assignment_statement_2, 0, lm3), (.increment_statement, 0, lm3), (.decrement_statement, 0, lm3), (.if_statement, 0, lm29), (.switch_statement, 0, lm29), (.loop_statement, 0, lm29), (.for_statement, 0, lm29), (.while_statement, 0, lm29), (.break_statement, 0, lm3), (.break_if_statement, 0, lm55), (.continue_statement, 0, lm3), (.continuing_compound_statement, 3, lm55), (.return_statement, 0, lm3), (.func_call_statement, 0, lm3), (.statement_1, 0, lm29), (.statement_2, 0, lm29), (.statement_3, 0, lm29), (.statement_4, 0, lm29), (.statement_5, 0, lm29), (.statement_6, 0, lm29), (.statement_7, 0, lm29), (.statement_8, 0, lm29), (.statement_9, 0, lm29), (.statement_10, 0, lm29), (.statement_11, 0, lm29), (.statement_12, 0, lm29), (.statement_13, 0, lm29), (.statement_14, 0, lm29), (.statement_15, 0, lm29), (.variable_updating_statement_1, 0, lm3), (.variable_updating_statement_2, 0, lm3), (.variable_updating_statement_3, 0, lm3), (.const_assert, 0, lm3), (.assert_statement, 0, lm3), (.abbreviation_8_1, 0, lm28), (.abbreviation_8_2, 0, lm28), (.abbreviation_15_2, 1, lm29), (.abbreviation_26_1, 0, lm55), (.abbreviation_26_2, 0, lm55)]))
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.workgroup_size_attr_1, 3, lm6), (.workgroup_size_attr_2, 3, lm6), (.workgroup_size_attr_3, 3, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.ident, 0, 0x1000001), (.ident_pattern_token, 0, 0x1000001), (.type_alias_decl, 3, lm3), (.type_specifier, 0, lm3), (.template_elaborated_ident, 0, lm3)])
              .empty)
            (.node
              (.leaf [(.subgroup_size_attr, 6, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.literal_3, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_1, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_11_2, 1, lm3)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_3, 8, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.enable_extension_list, 2, lm3), (.abbreviation_4_1, 0, lm3), (.abbreviation_4_2, 0, lm3), (.abbreviation_5_2, 1, lm52), (.abbreviation_33, 0, lm52)])
              .empty)
            (.node
              (.leaf [(.subgroup_size_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm5), (.literal_2, 0, lm5), (.literal_3, 0, lm5), (.bool_literal_1, 0, lm5), (.bool_literal_2, 0, lm5), (.int_literal_1, 0, lm5), (.int_literal_2, 0, lm5), (.decimal_int_literal_1, 0, lm5), (.decimal_int_literal_2, 0, lm5), (.hex_int_literal, 0, lm5), (.float_literal_1, 0, lm5), (.float_literal_2, 0, lm5), (.decimal_float_literal_1, 0, lm5), (.decimal_float_literal_2, 0, lm5), (.decimal_float_literal_3, 0, lm5), (.decimal_float_literal_4, 0, lm5), (.decimal_float_literal_5, 0, lm5), (.hex_float_literal_1, 0, lm5), (.hex_float_literal_2, 0, lm5), (.hex_float_literal_3, 0, lm5), (.ident, 0, lm84), (.ident_pattern_token, 0, lm84), (.template_elaborated_ident, 0, lm111), (.primary_expression_1, 0, lm5), (.primary_expression_2, 0, lm5), (.primary_expression_3, 0, lm5), (.primary_expression_4, 0, lm5), (.call_expression, 0, lm5), (.call_phrase, 0, lm5), (.paren_expression, 0, lm5), (.unary_expression_1, 0, lm31), (.unary_expression_2, 0, lm31), (.unary_expression_3, 0, lm31), (.unary_expression_4, 0, lm31), (.unary_expression_5, 0, lm31), (.unary_expression_6, 0, lm31), (.singular_expression, 0, lm31), (.multiplicative_expression_1, 0, lm83), (.multiplicative_expression_2, 0, lm83), (.additive_expression_1, 0, lm82), (.additive_expression_2, 0, lm82), (.shift_expression_1, 0, lm34), (.shift_expression_2, 0, lm34), (.shift_expression_3, 0, lm34), (.relational_expression_5, 2, lm34)])
              .empty)
            (.node
              (.leaf [(.statement_2, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.ident, 0, lm63), (.ident_pattern_token, 0, lm63), (.function_header, 1, lm2)])
              .empty)
            (.node
              (.leaf [(.statement_2, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.component_or_swizzle_specifier_1, 2, lm50)])
              .empty)
            (.node
              (.leaf [(.switch_body, 3, lm13), (.switch_clause_1, 0, lm51), (.switch_clause_2, 0, lm51), (.case_clause, 0, lm51), (.default_alone_clause, 0, lm51), (.abbreviation_19_2, 1, lm51)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.diagnostic_directive, 2, lm58)])
              .empty)
            (.node
              (.leaf [(.component_or_swizzle_specifier_1, 0, lm50), (.component_or_swizzle_specifier_1, 3, lm50), (.component_or_swizzle_specifier_2, 0, lm50), (.component_or_swizzle_specifier_3, 0, lm50), (.abbreviation_14_1, 0, lm50), (.abbreviation_14_2, 0, lm50)])
              .empty))
          (.node
            (.node
              (.leaf [(.member_ident, 0, lm60), (.ident_pattern_token, 0, lm60), (.swizzle_name_1, 0, lm60), (.swizzle_name_2, 0, lm60), (.swizzle_name_3, 0, lm60), (.swizzle_name_4, 0, lm60), (.swizzle_name_5, 0, lm60), (.swizzle_name_6, 0, lm60), (.swizzle_name_7, 0, lm60), (.swizzle_name_8, 0, lm60), (.component_or_swizzle_specifier_2, 1, lm50), (.component_or_swizzle_specifier_3, 1, lm50)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_2, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.additive_expression_2, 1, lm130), (.additive_operator_1, 0, lm21), (.additive_operator_2, 0, lm21), (.shift_expression_1, 1, lm56)])
              .empty)
            (.node
              (.leaf [(.variable_or_value_statement_1, 1, lm3), (.variable_or_value_statement_2, 1, lm3)])
              .empty))
          (.node
            (.node
              (.leaf [(.template_arg_comma_list, 1, lm91), (.abbreviation_3_1, 0, lm53), (.abbreviation_3_2, 0, lm53)])
              .empty)
            (.node
              (.leaf [(.abbreviation_17_2, 2, lm72)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.hex_int_literal, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.param_list, 2, lm12), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12), (.abbreviation_29_2, 1, lm8), (.abbreviation_41, 0, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.builtin_attr_1, 2, lm6), (.builtin_attr_2, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_2, 7, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_13, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_8_1, 0, lm7), (.abbreviation_8_2, 0, lm7), (.abbreviation_40, 1, lm2)])
              .empty))
          (.node
            (.node
              (.leaf [(.binary_and_expression_2, 3, lm14), (.bitwise_expression_1, 3, lm69)])
              .empty)
            (.node
              (.leaf [(.continuing_compound_statement, 1, lm55), (.attribute_1, 0, lm2), (.attribute_2, 0, lm2), (.attribute_3, 0, lm2), (.attribute_4, 0, lm2), (.attribute_5, 0, lm2), (.attribute_6, 0, lm2), (.attribute_7, 0, lm2), (.attribute_8, 0, lm2), (.attribute_9, 0, lm2), (.attribute_10, 0, lm2), (.attribute_11, 0, lm2), (.attribute_12, 0, lm2), (.attribute_13, 0, lm2), (.attribute_14, 0, lm2), (.attribute_15, 0, lm2), (.attribute_16, 0, lm2), (.attribute_17, 0, lm2), (.attribute_18, 0, lm2), (.attribute_19, 0, lm2), (.align_attr, 0, lm2), (.binding_attr, 0, lm2), (.blend_src_attr, 0, lm2), (.builtin_attr_1, 0, lm2), (.builtin_attr_2, 0, lm2), (.const_attr, 0, lm2), (.diagnostic_attr, 0, lm2), (.group_attr, 0, lm2), (.id_attr, 0, lm2), (.interpolate_attr_1, 0, lm2), (.interpolate_attr_2, 0, lm2), (.invariant_attr, 0, lm2), (.location_attr, 0, lm2), (.must_use_attr, 0, lm2), (.size_attr, 0, lm2), (.subgroup_size_attr, 0, lm2), (.workgroup_size_attr_1, 0, lm2), (.workgroup_size_attr_2, 0, lm2), (.workgroup_size_attr_3, 0, lm2), (.vertex_attr, 0, lm2), (.fragment_attr, 0, lm2), (.compute_attr, 0, lm2), (.abbreviation_8_2, 1, lm2)])
              .empty))))))

private def certSub4 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, lm52), (.language_extension_name, 0, lm52), (.requires_directive, 1, lm58), (.language_extension_list, 0, lm3)])
              (.leaf [(.abbreviation_39, 2, lm41)]))
            (.node
              (.leaf [(.abbreviation_30_2, 1, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.ident, 0, 0x401000001), (.ident_pattern_token, 0, 0x401000001), (.type_specifier, 0, lm61), (.template_elaborated_ident, 0, lm61), (.abbreviation_36, 1, lm61)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_2, 6, lm6), (.workgroup_size_attr_3, 6, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.statement_1, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.function_decl, 3, lm32)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_2, 8, lm6)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.enable_directive, 3, lm58)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_1, 4, lm6), (.workgroup_size_attr_2, 4, lm6), (.workgroup_size_attr_3, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm5), (.literal_2, 0, lm5), (.literal_3, 0, lm5), (.bool_literal_1, 0, lm5), (.bool_literal_2, 0, lm5), (.int_literal_1, 0, lm5), (.int_literal_2, 0, lm5), (.decimal_int_literal_1, 0, lm5), (.decimal_int_literal_2, 0, lm5), (.hex_int_literal, 0, lm5), (.float_literal_1, 0, lm5), (.float_literal_2, 0, lm5), (.decimal_float_literal_1, 0, lm5), (.decimal_float_literal_2, 0, lm5), (.decimal_float_literal_3, 0, lm5), (.decimal_float_literal_4, 0, lm5), (.decimal_float_literal_5, 0, lm5), (.hex_float_literal_1, 0, lm5), (.hex_float_literal_2, 0, lm5), (.hex_float_literal_3, 0, lm5), (.ident, 0, lm84), (.ident_pattern_token, 0, lm84), (.template_elaborated_ident, 0, lm111), (.primary_expression_1, 0, lm5), (.primary_expression_2, 0, lm5), (.primary_expression_3, 0, lm5), (.primary_expression_4, 0, lm5), (.call_expression, 0, lm5), (.call_phrase, 0, lm5), (.paren_expression, 0, lm5), (.unary_expression_1, 0, lm31), (.unary_expression_2, 0, lm31), (.unary_expression_3, 0, lm31), (.unary_expression_4, 0, lm31), (.unary_expression_5, 0, lm31), (.unary_expression_6, 0, lm31), (.singular_expression, 0, lm31), (.multiplicative_expression_1, 0, lm83), (.multiplicative_expression_2, 0, lm83), (.additive_expression_1, 0, lm82), (.additive_expression_2, 0, lm82), (.shift_expression_1, 0, lm34), (.shift_expression_2, 0, lm34), (.shift_expression_3, 0, lm34), (.relational_expression_6, 2, lm34)])
              .empty)
            (.node
              (.leaf [(.statement_8, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, 0xc0e5000000000e040008000), (.attribute_1, 1, lm6), (.align_attr, 1, lm6), (.binding_attr, 1, lm6), (.blend_src_attr, 1, lm6), (.builtin_attr_1, 1, lm6), (.builtin_attr_2, 1, lm6), (.const_attr, 1, lm6), (.diagnostic_attr, 1, lm6), (.group_attr, 1, lm6), (.id_attr, 1, lm6), (.interpolate_attr_1, 1, lm6), (.interpolate_attr_2, 1, lm6), (.invariant_attr, 1, lm6), (.location_attr, 1, lm6), (.must_use_attr, 1, lm6), (.size_attr, 1, lm6), (.subgroup_size_attr, 1, lm6), (.workgroup_size_attr_1, 1, lm6), (.workgroup_size_attr_2, 1, lm6), (.workgroup_size_attr_3, 1, lm6), (.vertex_attr, 1, lm6), (.fragment_attr, 1, lm6), (.compute_attr, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.statement_8, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.shift_expression_2, 3, lm56)])
              .empty)
            (.node
              (.leaf [(.continuing_statement, 1, lm55), (.continuing_compound_statement, 0, lm55), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_31_3, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.abbreviation_27_2, 1, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm40), (.literal_2, 0, lm40), (.literal_3, 0, lm40), (.bool_literal_1, 0, lm40), (.bool_literal_2, 0, lm40), (.int_literal_1, 0, lm40), (.int_literal_2, 0, lm40), (.decimal_int_literal_1, 0, lm40), (.decimal_int_literal_2, 0, lm40), (.hex_int_literal, 0, lm40), (.float_literal_1, 0, lm40), (.float_literal_2, 0, lm40), (.decimal_float_literal_1, 0, lm40), (.decimal_float_literal_2, 0, lm40), (.decimal_float_literal_3, 0, lm40), (.decimal_float_literal_4, 0, lm40), (.decimal_float_literal_5, 0, lm40), (.hex_float_literal_1, 0, lm40), (.hex_float_literal_2, 0, lm40), (.hex_float_literal_3, 0, lm40), (.ident, 0, 0x7fffce8001000002), (.ident_pattern_token, 0, 0x7fffce8001000002), (.template_elaborated_ident, 0, 0x7fffce8000000002), (.primary_expression_1, 0, lm40), (.primary_expression_2, 0, lm40), (.primary_expression_3, 0, lm40), (.primary_expression_4, 0, lm40), (.call_expression, 0, lm40), (.call_phrase, 0, lm40), (.paren_expression, 0, lm40), (.component_or_swizzle_specifier_1, 1, lm50), (.unary_expression_1, 0, lm98), (.unary_expression_2, 0, lm98), (.unary_expression_3, 0, lm98), (.unary_expression_4, 0, lm98), (.unary_expression_5, 0, lm98), (.unary_expression_6, 0, lm98), (.singular_expression, 0, lm98), (.multiplicative_expression_1, 0, 0x1fe74c0000000000), (.multiplicative_expression_2, 0, 0x1fe74c0000000000), (.additive_expression_1, 0, 0x1fe40c0000000000), (.additive_expression_2, 0, 0x1fe40c0000000000), (.shift_expression_1, 0, lm139), (.shift_expression_2, 0, lm139), (.shift_expression_3, 0, lm139), (.relational_expression_1, 0, lm96), (.relational_expression_2, 0, lm96), (.relational_expression_3, 0, lm96), (.relational_expression_4, 0, lm96), (.relational_expression_5, 0, lm96), (.relational_expression_6, 0, lm96), (.relational_expression_7, 0, lm96), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm94), (.bitwise_expression_2, 0, lm94), (.bitwise_expression_3, 0, lm94), (.expression_1, 0, lm94), (.expression_2, 0, lm94), (.expression_3, 0, lm94), (.expression_4, 0, lm94)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_3, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.relational_expression_1, 1, lm34), (.relational_expression_2, 1, lm34), (.relational_expression_3, 1, lm34), (.relational_expression_4, 1, lm34), (.relational_expression_5, 1, lm34), (.relational_expression_6, 1, lm34), (.relational_expression_7, 1, lm34)])
              .empty)
            (.node
              (.leaf [(.core_lhs_expression_3, 1, lm70)])
              .empty))
          (.node
            (.node
              (.leaf [(.template_arg_expression, 1, lm53)])
              .empty)
            (.node
              (.leaf [(.abbreviation_18_2, 1, lm13)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.decimal_float_literal_1, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.param, 2, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.group_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.variable_or_value_statement_3, 3, lm3), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_14, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.function_header, 6, lm2)])
              .empty))
          (.node
            (.node
              (.leaf [(.binary_xor_expression_2, 3, lm18), (.bitwise_expression_3, 3, lm69)])
              .empty)
            (.node
              (.leaf [(.loop_statement, 7, lm13)])
              .empty))))))

private def certSub5 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.diagnostic_directive, 1, lm58), (.diagnostic_control, 0, lm3)])
              (.leaf [(.break_statement, 1, lm3), (.break_if_statement, 1, lm55)]))
            (.node
              (.leaf [(.attribute_1, 3, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.optionally_typed_ident, 2, lm61)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_1, 6, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.int_literal_1, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 4, lm135)])
              .empty))
          (.node
            (.node
              (.leaf [(.compound_statement, 1, lm135), (.attribute_1, 0, lm2), (.attribute_2, 0, lm2), (.attribute_3, 0, lm2), (.attribute_4, 0, lm2), (.attribute_5, 0, lm2), (.attribute_6, 0, lm2), (.attribute_7, 0, lm2), (.attribute_8, 0, lm2), (.attribute_9, 0, lm2), (.attribute_10, 0, lm2), (.attribute_11, 0, lm2), (.attribute_12, 0, lm2), (.attribute_13, 0, lm2), (.attribute_14, 0, lm2), (.attribute_15, 0, lm2), (.attribute_16, 0, lm2), (.attribute_17, 0, lm2), (.attribute_18, 0, lm2), (.attribute_19, 0, lm2), (.align_attr, 0, lm2), (.binding_attr, 0, lm2), (.blend_src_attr, 0, lm2), (.builtin_attr_1, 0, lm2), (.builtin_attr_2, 0, lm2), (.const_attr, 0, lm2), (.diagnostic_attr, 0, lm2), (.group_attr, 0, lm2), (.id_attr, 0, lm2), (.interpolate_attr_1, 0, lm2), (.interpolate_attr_2, 0, lm2), (.invariant_attr, 0, lm2), (.location_attr, 0, lm2), (.must_use_attr, 0, lm2), (.size_attr, 0, lm2), (.subgroup_size_attr, 0, lm2), (.workgroup_size_attr_1, 0, lm2), (.workgroup_size_attr_2, 0, lm2), (.workgroup_size_attr_3, 0, lm2), (.vertex_attr, 0, lm2), (.fragment_attr, 0, lm2), (.compute_attr, 0, lm2), (.abbreviation_8_2, 1, lm2)])
              .empty)
            (.node
              (.leaf [(.variable_or_value_statement_3, 4, lm3)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.language_extension_list, 2, lm3), (.abbreviation_4_1, 0, lm3), (.abbreviation_4_2, 0, lm3), (.abbreviation_6_2, 1, lm52), (.abbreviation_34, 0, lm52)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm85), (.ident_pattern_token, 0, lm85), (.template_elaborated_ident, 0, lm63), (.variable_or_value_statement_1, 0, lm3), (.variable_or_value_statement_2, 0, lm3), (.variable_or_value_statement_3, 0, lm3), (.variable_or_value_statement_4, 0, lm3), (.variable_decl, 0, lm61), (.call_expression, 0, lm59), (.call_phrase, 0, lm121), (.lhs_expression_1, 0, lm71), (.lhs_expression_2, 0, lm71), (.lhs_expression_3, 0, lm71), (.core_lhs_expression_1, 0, lm59), (.core_lhs_expression_2, 0, lm59), (.core_lhs_expression_3, 0, lm59), (.compound_statement, 0, lm29), (.compound_statement, 3, lm135), (.assignment_statement_1, 0, lm3), (.assignment_statement_2, 0, lm3), (.increment_statement, 0, lm3), (.decrement_statement, 0, lm3), (.if_statement, 0, lm29), (.switch_statement, 0, lm29), (.loop_statement, 0, lm29), (.for_statement, 0, lm29), (.while_statement, 0, lm29), (.break_statement, 0, lm3), (.continue_statement, 0, lm3), (.return_statement, 0, lm3), (.func_call_statement, 0, lm3), (.statement_1, 0, lm29), (.statement_2, 0, lm29), (.statement_3, 0, lm29), (.statement_4, 0, lm29), (.statement_5, 0, lm29), (.statement_6, 0, lm29), (.statement_7, 0, lm29), (.statement_8, 0, lm29), (.statement_9, 0, lm29), (.statement_10, 0, lm29), (.statement_11, 0, lm29), (.statement_12, 0, lm29), (.statement_13, 0, lm29), (.statement_14, 0, lm29), (.statement_15, 0, lm29), (.variable_updating_statement_1, 0, lm3), (.variable_updating_statement_2, 0, lm3), (.variable_updating_statement_3, 0, lm3), (.const_assert, 0, lm3), (.assert_statement, 0, lm3), (.abbreviation_8_1, 0, lm28), (.abbreviation_8_2, 0, lm28), (.abbreviation_15_2, 1, lm29)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm5), (.literal_2, 0, lm5), (.literal_3, 0, lm5), (.bool_literal_1, 0, lm5), (.bool_literal_2, 0, lm5), (.int_literal_1, 0, lm5), (.int_literal_2, 0, lm5), (.decimal_int_literal_1, 0, lm5), (.decimal_int_literal_2, 0, lm5), (.hex_int_literal, 0, lm5), (.float_literal_1, 0, lm5), (.float_literal_2, 0, lm5), (.decimal_float_literal_1, 0, lm5), (.decimal_float_literal_2, 0, lm5), (.decimal_float_literal_3, 0, lm5), (.decimal_float_literal_4, 0, lm5), (.decimal_float_literal_5, 0, lm5), (.hex_float_literal_1, 0, lm5), (.hex_float_literal_2, 0, lm5), (.hex_float_literal_3, 0, lm5), (.ident, 0, lm84), (.ident_pattern_token, 0, lm84), (.template_elaborated_ident, 0, lm111), (.primary_expression_1, 0, lm5), (.primary_expression_2, 0, lm5), (.primary_expression_3, 0, lm5), (.primary_expression_4, 0, lm5), (.call_expression, 0, lm5), (.call_phrase, 0, lm5), (.paren_expression, 0, lm5), (.unary_expression_1, 0, lm31), (.unary_expression_2, 0, lm31), (.unary_expression_3, 0, lm31), (.unary_expression_4, 0, lm31), (.unary_expression_5, 0, lm31), (.unary_expression_6, 0, lm31), (.singular_expression, 0, lm31), (.multiplicative_expression_1, 0, lm83), (.multiplicative_expression_2, 0, lm83), (.additive_expression_1, 0, lm82), (.additive_expression_2, 0, lm82), (.shift_expression_1, 0, lm34), (.shift_expression_2, 0, lm34), (.shift_expression_3, 0, lm34), (.relational_expression_7, 2, lm34)])
              .empty)
            (.node
              (.leaf [(.statement_13, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.global_variable_decl, 2, lm3), (.abbreviation_11_1, 0, lm3), (.abbreviation_11_2, 0, lm3), (.abbreviation_37, 0, lm3)])
              .empty)
            (.node
              (.leaf [(.abbreviation_15_2, 2, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.shift_expression_3, 3, lm56)])
              .empty)
            (.node
              (.leaf [(.abbreviation_22_2, 1, lm55)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident, 0, lm136), (.ident_pattern_token, 0, lm136), (.struct_decl, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.param_list, 1, lm12), (.abbreviation_29_1, 0, lm8), (.abbreviation_29_2, 0, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_14_2, 1, lm50)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_4, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.short_circuit_and_expression_1, 1, lm15), (.short_circuit_or_expression_1, 1, lm16), (.expression_1, 1, lm69)])
              .empty)
            (.node
              (.leaf [(.call_expression, 1, lm59), (.func_call_statement, 1, lm35)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_12_2, 1, lm12)])
              .empty)
            (.node
              (.leaf [(.if_statement, 4, lm13)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.decimal_float_literal_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.function_header, 5, lm2), (.abbreviation_28_1, 0, lm2), (.abbreviation_28_2, 0, lm2), (.abbreviation_40, 0, lm2)])
              .empty))
          (.node
            (.node
              (.leaf [(.id_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.variable_or_value_statement_4, 3, lm3), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_16, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_28_2, 1, lm2)])
              .empty))
          (.node
            (.node
              (.leaf [(.variable_decl, 3, lm61)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm85), (.ident_pattern_token, 0, lm85), (.template_elaborated_ident, 0, lm63), (.call_expression, 0, lm59), (.call_phrase, 0, lm70), (.lhs_expression_1, 0, lm71), (.lhs_expression_2, 0, lm71), (.lhs_expression_3, 0, lm71), (.core_lhs_expression_1, 0, lm59), (.core_lhs_expression_2, 0, lm59), (.core_lhs_expression_3, 0, lm59), (.assignment_statement_1, 0, lm12), (.assignment_statement_2, 0, lm12), (.increment_statement, 0, lm12), (.decrement_statement, 0, lm12), (.for_header, 4, lm12), (.for_update_1, 0, lm12), (.for_update_2, 0, lm12), (.func_call_statement, 0, lm12), (.variable_updating_statement_1, 0, lm12), (.variable_updating_statement_2, 0, lm12), (.variable_updating_statement_3, 0, lm12), (.abbreviation_25_1, 0, lm12), (.abbreviation_25_2, 0, lm12)])
              .empty))))))

private def certSub6 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_1_2, 2, lm58)])
              (.leaf [(.abbreviation_26_2, 1, lm55)]))
            (.node
              (.leaf [(.abbreviation_37, 2, lm3)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_10_2, 1, lm61)])
              .empty)
            (.node
              (.leaf [(.variable_or_value_statement_3, 2, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.int_literal_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm107), (.ident_pattern_token, 0, lm107), (.variable_or_value_statement_3, 1, lm3), (.optionally_typed_ident, 0, lm93)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_33, 2, lm52)])
              .empty)
            (.node
              (.leaf [(.variable_or_value_statement_4, 4, lm3)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.requires_directive, 3, lm58)])
              .empty)
            (.node
              (.leaf [(.diagnostic_control, 6, lm109)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm43), (.literal_2, 0, lm43), (.literal_3, 0, lm43), (.bool_literal_1, 0, lm43), (.bool_literal_2, 0, lm43), (.int_literal_1, 0, lm43), (.int_literal_2, 0, lm43), (.decimal_int_literal_1, 0, lm43), (.decimal_int_literal_2, 0, lm43), (.hex_int_literal, 0, lm43), (.float_literal_1, 0, lm43), (.float_literal_2, 0, lm43), (.decimal_float_literal_1, 0, lm43), (.decimal_float_literal_2, 0, lm43), (.decimal_float_literal_3, 0, lm43), (.decimal_float_literal_4, 0, lm43), (.decimal_float_literal_5, 0, lm43), (.hex_float_literal_1, 0, lm43), (.hex_float_literal_2, 0, lm43), (.hex_float_literal_3, 0, lm43), (.ident, 0, 0x1080000000fff4f8143000003), (.ident_pattern_token, 0, 0x1080000000fff4f8143000003), (.template_elaborated_ident, 0, 0x1080000000fff4f8142000003), (.primary_expression_1, 0, lm43), (.primary_expression_2, 0, lm43), (.primary_expression_3, 0, lm43), (.primary_expression_4, 0, lm43), (.call_expression, 0, lm43), (.call_phrase, 0, lm43), (.paren_expression, 0, lm43), (.unary_expression_1, 0, lm102), (.unary_expression_2, 0, lm102), (.unary_expression_3, 0, lm102), (.unary_expression_4, 0, lm102), (.unary_expression_5, 0, lm102), (.unary_expression_6, 0, lm102), (.singular_expression, 0, lm102), (.multiplicative_expression_1, 0, 0x1080000000fe74d0142000001), (.multiplicative_expression_2, 0, 0x1080000000fe74d0142000001), (.additive_expression_1, 0, 0x1080000000fe40d0142000001), (.additive_expression_2, 0, 0x1080000000fe40d0142000001), (.shift_expression_1, 0, lm143), (.shift_expression_2, 0, lm143), (.shift_expression_3, 0, lm143), (.relational_expression_1, 0, lm101), (.relational_expression_2, 0, lm101), (.relational_expression_3, 0, lm101), (.relational_expression_4, 0, lm101), (.relational_expression_5, 0, lm101), (.relational_expression_6, 0, lm101), (.relational_expression_7, 0, lm101), (.short_circuit_and_expression_2, 2, lm15), (.expression_3, 2, lm69)])
              .empty)
            (.node
              (.leaf [(.statement_15, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.compound_statement, 0, lm32), (.function_decl, 2, lm32), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)
            (.node
              (.leaf [(.statement_13, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.multiplicative_expression_2, 3, lm57)])
              .empty)
            (.node
              (.leaf [(.loop_statement, 6, lm13)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident, 0, lm93), (.ident_pattern_token, 0, lm93), (.type_alias_decl, 1, lm3)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm92), (.ident_pattern_token, 0, lm92), (.param, 1, lm8), (.attribute_1, 0, lm7), (.attribute_2, 0, lm7), (.attribute_3, 0, lm7), (.attribute_4, 0, lm7), (.attribute_5, 0, lm7), (.attribute_6, 0, lm7), (.attribute_7, 0, lm7), (.attribute_8, 0, lm7), (.attribute_9, 0, lm7), (.attribute_10, 0, lm7), (.attribute_11, 0, lm7), (.attribute_12, 0, lm7), (.attribute_13, 0, lm7), (.attribute_14, 0, lm7), (.attribute_15, 0, lm7), (.attribute_16, 0, lm7), (.attribute_17, 0, lm7), (.attribute_18, 0, lm7), (.attribute_19, 0, lm7), (.align_attr, 0, lm7), (.binding_attr, 0, lm7), (.blend_src_attr, 0, lm7), (.builtin_attr_1, 0, lm7), (.builtin_attr_2, 0, lm7), (.const_attr, 0, lm7), (.diagnostic_attr, 0, lm7), (.group_attr, 0, lm7), (.id_attr, 0, lm7), (.interpolate_attr_1, 0, lm7), (.interpolate_attr_2, 0, lm7), (.invariant_attr, 0, lm7), (.location_attr, 0, lm7), (.must_use_attr, 0, lm7), (.size_attr, 0, lm7), (.subgroup_size_attr, 0, lm7), (.workgroup_size_attr_1, 0, lm7), (.workgroup_size_attr_2, 0, lm7), (.workgroup_size_attr_3, 0, lm7), (.vertex_attr, 0, lm7), (.fragment_attr, 0, lm7), (.compute_attr, 0, lm7), (.abbreviation_8_2, 1, lm7)])
              .empty))
          (.node
            (.node
              (.leaf [(.singular_expression, 2, lm27)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_5, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.short_circuit_and_expression_2, 1, lm15), (.expression_3, 1, lm69)])
              .empty)
            (.node
              (.leaf [(.assignment_statement_1, 1, lm35), (.compound_assignment_operator_1, 0, lm21), (.compound_assignment_operator_2, 0, lm21), (.compound_assignment_operator_3, 0, lm21), (.compound_assignment_operator_4, 0, lm21), (.compound_assignment_operator_5, 0, lm21), (.compound_assignment_operator_6, 0, lm21), (.compound_assignment_operator_7, 0, lm21), (.compound_assignment_operator_8, 0, lm21), (.compound_assignment_operator_9, 0, lm21), (.compound_assignment_operator_10, 0, lm21), (.increment_statement, 1, lm35), (.decrement_statement, 1, lm35), (.abbreviation_16_1, 0, lm21), (.abbreviation_16_2, 0, lm21)])
              .empty))
          (.node
            (.node
              (.leaf [(.expression_comma_list, 1, lm12), (.abbreviation_13_1, 0, lm8), (.abbreviation_13_2, 0, lm8)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_3, 9, lm6)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.decimal_float_literal_3, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.align_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.interpolate_attr_1, 2, lm6), (.interpolate_attr_2, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.core_lhs_expression_2, 3, lm70)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_15, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.align_attr, 6, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.global_value_decl_2, 4, lm3)])
              .empty)
            (.node
              (.leaf [(.else_if_clause, 4, lm72)])
              .empty))))))

private def certSub7 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_directive_2, 1, lm58)])
              (.leaf [(.continuing_compound_statement, 4, lm55)]))
            (.node
              (.leaf [(.compound_statement, 2, lm135), (.abbreviation_15_1, 0, lm29), (.abbreviation_15_2, 0, lm29)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.global_value_decl_1, 3, lm3), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3)])
              .empty)
            (.node
              (.leaf [(.variable_or_value_statement_4, 2, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.literal_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm107), (.ident_pattern_token, 0, lm107), (.variable_or_value_statement_4, 1, lm3), (.optionally_typed_ident, 0, lm93)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_34, 2, lm52)])
              .empty)
            (.node
              (.leaf [(.if_clause, 3, lm72)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.severity_control_name, 1, lm67)])
              .empty)
            (.node
              (.leaf [(.diagnostic_rule_name_2, 3, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm44), (.literal_2, 0, lm44), (.literal_3, 0, lm44), (.bool_literal_1, 0, lm44), (.bool_literal_2, 0, lm44), (.int_literal_1, 0, lm44), (.int_literal_2, 0, lm44), (.decimal_int_literal_1, 0, lm44), (.decimal_int_literal_2, 0, lm44), (.hex_int_literal, 0, lm44), (.float_literal_1, 0, lm44), (.float_literal_2, 0, lm44), (.decimal_float_literal_1, 0, lm44), (.decimal_float_literal_2, 0, lm44), (.decimal_float_literal_3, 0, lm44), (.decimal_float_literal_4, 0, lm44), (.decimal_float_literal_5, 0, lm44), (.hex_float_literal_1, 0, lm44), (.hex_float_literal_2, 0, lm44), (.hex_float_literal_3, 0, lm44), (.ident, 0, 0x10800000017ff4f8143000003), (.ident_pattern_token, 0, 0x10800000017ff4f8143000003), (.template_elaborated_ident, 0, 0x10800000017ff4f8142000003), (.primary_expression_1, 0, lm44), (.primary_expression_2, 0, lm44), (.primary_expression_3, 0, lm44), (.primary_expression_4, 0, lm44), (.call_expression, 0, lm44), (.call_phrase, 0, lm44), (.paren_expression, 0, lm44), (.unary_expression_1, 0, lm104), (.unary_expression_2, 0, lm104), (.unary_expression_3, 0, lm104), (.unary_expression_4, 0, lm104), (.unary_expression_5, 0, lm104), (.unary_expression_6, 0, lm104), (.singular_expression, 0, lm104), (.multiplicative_expression_1, 0, 0x10800000017e74d0142000001), (.multiplicative_expression_2, 0, 0x10800000017e74d0142000001), (.additive_expression_1, 0, 0x10800000017e40d0142000001), (.additive_expression_2, 0, 0x10800000017e40d0142000001), (.shift_expression_1, 0, lm144), (.shift_expression_2, 0, lm144), (.shift_expression_3, 0, lm144), (.relational_expression_1, 0, lm103), (.relational_expression_2, 0, lm103), (.relational_expression_3, 0, lm103), (.relational_expression_4, 0, lm103), (.relational_expression_5, 0, lm103), (.relational_expression_6, 0, lm103), (.relational_expression_7, 0, lm103), (.short_circuit_or_expression_2, 2, lm16), (.expression_2, 2, lm69)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm9), (.literal_2, 0, lm9), (.literal_3, 0, lm9), (.bool_literal_1, 0, lm9), (.bool_literal_2, 0, lm9), (.int_literal_1, 0, lm9), (.int_literal_2, 0, lm9), (.decimal_int_literal_1, 0, lm9), (.decimal_int_literal_2, 0, lm9), (.hex_int_literal, 0, lm9), (.float_literal_1, 0, lm9), (.float_literal_2, 0, lm9), (.decimal_float_literal_1, 0, lm9), (.decimal_float_literal_2, 0, lm9), (.decimal_float_literal_3, 0, lm9), (.decimal_float_literal_4, 0, lm9), (.decimal_float_literal_5, 0, lm9), (.hex_float_literal_1, 0, lm9), (.hex_float_literal_2, 0, lm9), (.hex_float_literal_3, 0, lm9), (.ident, 0, lm90), (.ident_pattern_token, 0, lm90), (.template_elaborated_ident, 0, lm124), (.primary_expression_1, 0, lm9), (.primary_expression_2, 0, lm9), (.primary_expression_3, 0, lm9), (.primary_expression_4, 0, lm9), (.call_expression, 0, lm9), (.call_phrase, 0, lm9), (.paren_expression, 0, lm9), (.unary_expression_1, 0, lm37), (.unary_expression_2, 0, lm37), (.unary_expression_3, 0, lm37), (.unary_expression_4, 0, lm37), (.unary_expression_5, 0, lm37), (.unary_expression_6, 0, lm37), (.singular_expression, 0, lm37), (.multiplicative_expression_1, 0, lm89), (.multiplicative_expression_2, 0, lm89), (.additive_expression_1, 0, lm88), (.additive_expression_2, 0, lm88), (.shift_expression_1, 0, lm81), (.shift_expression_2, 0, lm81), (.shift_expression_3, 0, lm81), (.relational_expression_1, 0, lm36), (.relational_expression_2, 0, lm36), (.relational_expression_3, 0, lm36), (.relational_expression_4, 0, lm36), (.relational_expression_5, 0, lm36), (.relational_expression_6, 0, lm36), (.relational_expression_7, 0, lm36), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm2), (.bitwise_expression_2, 0, lm2), (.bitwise_expression_3, 0, lm2), (.expression_1, 0, lm2), (.expression_2, 0, lm2), (.expression_3, 0, lm2), (.expression_4, 0, lm2), (.if_clause, 1, lm72)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_8_2, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.assert_statement, 1, lm3)])
              .empty))
          (.node
            (.node
              (.leaf [(.multiplicative_expression_1, 1, lm57)])
              .empty)
            (.node
              (.leaf [(.for_statement, 6, lm13)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident, 0, lm107), (.ident_pattern_token, 0, lm107), (.optionally_typed_ident, 0, lm93), (.global_value_decl_1, 1, lm3)])
              .empty)
            (.node
              (.leaf [(.function_header, 4, lm2)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm24), (.literal_2, 0, lm24), (.literal_3, 0, lm24), (.bool_literal_1, 0, lm24), (.bool_literal_2, 0, lm24), (.int_literal_1, 0, lm24), (.int_literal_2, 0, lm24), (.decimal_int_literal_1, 0, lm24), (.decimal_int_literal_2, 0, lm24), (.hex_int_literal, 0, lm24), (.float_literal_1, 0, lm24), (.float_literal_2, 0, lm24), (.decimal_float_literal_1, 0, lm24), (.decimal_float_literal_2, 0, lm24), (.decimal_float_literal_3, 0, lm24), (.decimal_float_literal_4, 0, lm24), (.decimal_float_literal_5, 0, lm24), (.hex_float_literal_1, 0, lm24), (.hex_float_literal_2, 0, lm24), (.hex_float_literal_3, 0, lm24), (.ident, 0, lm128), (.ident_pattern_token, 0, lm128), (.template_elaborated_ident, 0, 0x1080000001fe0078142000003), (.primary_expression_1, 0, lm24), (.primary_expression_2, 0, lm24), (.primary_expression_3, 0, lm24), (.primary_expression_4, 0, lm24), (.call_expression, 0, lm24), (.call_phrase, 0, lm24), (.paren_expression, 0, lm24), (.unary_expression_1, 0, lm56), (.unary_expression_2, 0, lm56), (.unary_expression_3, 0, lm56), (.unary_expression_4, 0, lm56), (.unary_expression_5, 0, lm56), (.unary_expression_6, 0, lm56), (.singular_expression, 0, lm56), (.shift_expression_2, 2, lm56)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_6, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.short_circuit_or_expression_2, 1, lm16), (.expression_2, 1, lm69)])
              .empty)
            (.node
              (.leaf [(.component_or_swizzle_specifier_1, 0, lm68), (.component_or_swizzle_specifier_2, 0, lm68), (.component_or_swizzle_specifier_3, 0, lm68), (.lhs_expression_1, 1, lm68), (.abbreviation_14_1, 0, lm68), (.abbreviation_14_2, 0, lm68)])
              .empty))
          (.node
            (.node
              (.leaf [(.argument_expression_list, 2, lm145)])
              .empty)
            (.node
              (.leaf [(.switch_body, 2, lm13), (.switch_clause_1, 0, lm51), (.switch_clause_2, 0, lm51), (.case_clause, 0, lm51), (.default_alone_clause, 0, lm51), (.abbreviation_19_1, 0, lm51), (.abbreviation_19_2, 0, lm51)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.decimal_float_literal_4, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.binding_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.invariant_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.assignment_statement_2, 3, lm35)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_17, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.binding_attr, 6, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.function_header, 3, lm2), (.param_list, 0, lm12), (.param, 0, lm8), (.abbreviation_8_1, 0, lm7), (.abbreviation_8_2, 0, lm7), (.abbreviation_27_1, 0, lm12), (.abbreviation_27_2, 0, lm12)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 0, lm51), (.case_clause, 3, lm51), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty))))))

private def certSub8 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_directive_3, 1, lm58)])
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3), (.break_if_statement, 2, lm55)]))
            (.node
              (.leaf [(.abbreviation_4_2, 1, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.paren_expression, 2, lm4)])
              .empty)
            (.node
              (.leaf [(.core_lhs_expression_2, 2, lm70)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.float_literal_1, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.ident, 0, 0x38001000002), (.ident_pattern_token, 0, 0x38001000002), (.template_elaborated_ident, 0, lm63), (.call_expression, 0, lm113), (.call_phrase, 0, lm113), (.lhs_expression_1, 0, lm12), (.lhs_expression_2, 0, lm12), (.lhs_expression_3, 0, lm12), (.core_lhs_expression_1, 0, lm113), (.core_lhs_expression_2, 0, lm113), (.core_lhs_expression_2, 1, lm70), (.core_lhs_expression_3, 0, lm113)])
              .empty))
          (.node
            (.node
              (.leaf [(.diagnostic_control, 4, lm109), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty)
            (.node
              (.leaf [(.switch_statement, 4, lm13)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.diagnostic_control, 2, lm109)])
              .empty)
            (.node
              (.leaf [(.struct_member, 0, lm73), (.abbreviation_4_2, 1, lm55), (.abbreviation_8_1, 0, lm7), (.abbreviation_8_2, 0, lm7), (.abbreviation_35, 1, lm73)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm45), (.literal_2, 0, lm45), (.literal_3, 0, lm45), (.bool_literal_1, 0, lm45), (.bool_literal_2, 0, lm45), (.int_literal_1, 0, lm45), (.int_literal_2, 0, lm45), (.decimal_int_literal_1, 0, lm45), (.decimal_int_literal_2, 0, lm45), (.hex_int_literal, 0, lm45), (.float_literal_1, 0, lm45), (.float_literal_2, 0, lm45), (.decimal_float_literal_1, 0, lm45), (.decimal_float_literal_2, 0, lm45), (.decimal_float_literal_3, 0, lm45), (.decimal_float_literal_4, 0, lm45), (.decimal_float_literal_5, 0, lm45), (.hex_float_literal_1, 0, lm45), (.hex_float_literal_2, 0, lm45), (.hex_float_literal_3, 0, lm45), (.ident, 0, 0x1080000002000078143000003), (.ident_pattern_token, 0, 0x1080000002000078143000003), (.template_elaborated_ident, 0, 0x1080000002000078142000003), (.primary_expression_1, 0, lm45), (.primary_expression_2, 0, lm45), (.primary_expression_3, 0, lm45), (.primary_expression_4, 0, lm45), (.call_expression, 0, lm45), (.call_phrase, 0, lm45), (.paren_expression, 0, lm45), (.unary_expression_1, 0, lm105), (.unary_expression_2, 0, lm105), (.unary_expression_3, 0, lm105), (.unary_expression_4, 0, lm105), (.unary_expression_5, 0, lm105), (.unary_expression_6, 0, lm105), (.singular_expression, 0, lm105), (.binary_or_expression_2, 2, lm17), (.bitwise_expression_2, 2, lm69)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm9), (.literal_2, 0, lm9), (.literal_3, 0, lm9), (.bool_literal_1, 0, lm9), (.bool_literal_2, 0, lm9), (.int_literal_1, 0, lm9), (.int_literal_2, 0, lm9), (.decimal_int_literal_1, 0, lm9), (.decimal_int_literal_2, 0, lm9), (.hex_int_literal, 0, lm9), (.float_literal_1, 0, lm9), (.float_literal_2, 0, lm9), (.decimal_float_literal_1, 0, lm9), (.decimal_float_literal_2, 0, lm9), (.decimal_float_literal_3, 0, lm9), (.decimal_float_literal_4, 0, lm9), (.decimal_float_literal_5, 0, lm9), (.hex_float_literal_1, 0, lm9), (.hex_float_literal_2, 0, lm9), (.hex_float_literal_3, 0, lm9), (.ident, 0, lm90), (.ident_pattern_token, 0, lm90), (.template_elaborated_ident, 0, lm124), (.primary_expression_1, 0, lm9), (.primary_expression_2, 0, lm9), (.primary_expression_3, 0, lm9), (.primary_expression_4, 0, lm9), (.call_expression, 0, lm9), (.call_phrase, 0, lm9), (.paren_expression, 0, lm9), (.unary_expression_1, 0, lm37), (.unary_expression_2, 0, lm37), (.unary_expression_3, 0, lm37), (.unary_expression_4, 0, lm37), (.unary_expression_5, 0, lm37), (.unary_expression_6, 0, lm37), (.singular_expression, 0, lm37), (.multiplicative_expression_1, 0, lm89), (.multiplicative_expression_2, 0, lm89), (.additive_expression_1, 0, lm88), (.additive_expression_2, 0, lm88), (.shift_expression_1, 0, lm81), (.shift_expression_2, 0, lm81), (.shift_expression_3, 0, lm81), (.relational_expression_1, 0, lm36), (.relational_expression_2, 0, lm36), (.relational_expression_3, 0, lm36), (.relational_expression_4, 0, lm36), (.relational_expression_5, 0, lm36), (.relational_expression_6, 0, lm36), (.relational_expression_7, 0, lm36), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm2), (.bitwise_expression_2, 0, lm2), (.bitwise_expression_3, 0, lm2), (.expression_1, 0, lm2), (.expression_2, 0, lm2), (.expression_3, 0, lm2), (.expression_4, 0, lm2), (.switch_statement, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_2, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.statement_15, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.multiplicative_expression_2, 1, lm57), (.multiplicative_operator_1, 0, lm21), (.multiplicative_operator_2, 0, lm21), (.multiplicative_operator_3, 0, lm21), (.additive_expression_2, 3, lm130)])
              .empty)
            (.node
              (.leaf [(.for_header, 3, lm12)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3), (.const_assert, 1, lm3)])
              .empty)
            (.node
              (.leaf [(.align_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm24), (.literal_2, 0, lm24), (.literal_3, 0, lm24), (.bool_literal_1, 0, lm24), (.bool_literal_2, 0, lm24), (.int_literal_1, 0, lm24), (.int_literal_2, 0, lm24), (.decimal_int_literal_1, 0, lm24), (.decimal_int_literal_2, 0, lm24), (.hex_int_literal, 0, lm24), (.float_literal_1, 0, lm24), (.float_literal_2, 0, lm24), (.decimal_float_literal_1, 0, lm24), (.decimal_float_literal_2, 0, lm24), (.decimal_float_literal_3, 0, lm24), (.decimal_float_literal_4, 0, lm24), (.decimal_float_literal_5, 0, lm24), (.hex_float_literal_1, 0, lm24), (.hex_float_literal_2, 0, lm24), (.hex_float_literal_3, 0, lm24), (.ident, 0, lm128), (.ident_pattern_token, 0, lm128), (.template_elaborated_ident, 0, 0x1080000001fe0078142000003), (.primary_expression_1, 0, lm24), (.primary_expression_2, 0, lm24), (.primary_expression_3, 0, lm24), (.primary_expression_4, 0, lm24), (.call_expression, 0, lm24), (.call_phrase, 0, lm24), (.paren_expression, 0, lm24), (.unary_expression_1, 0, lm56), (.unary_expression_2, 0, lm56), (.unary_expression_3, 0, lm56), (.unary_expression_4, 0, lm56), (.unary_expression_5, 0, lm56), (.unary_expression_6, 0, lm56), (.singular_expression, 0, lm56), (.shift_expression_3, 2, lm56)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_7, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.binary_or_expression_2, 1, lm17), (.bitwise_expression_2, 1, lm69)])
              .empty)
            (.node
              (.leaf [(.statement_14, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_1, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm85), (.ident_pattern_token, 0, lm85), (.template_elaborated_ident, 0, lm63), (.variable_or_value_statement_1, 0, lm3), (.variable_or_value_statement_2, 0, lm3), (.variable_or_value_statement_3, 0, lm3), (.variable_or_value_statement_4, 0, lm3), (.variable_decl, 0, lm61), (.call_expression, 0, lm59), (.call_phrase, 0, lm121), (.lhs_expression_1, 0, lm71), (.lhs_expression_2, 0, lm71), (.lhs_expression_3, 0, lm71), (.core_lhs_expression_1, 0, lm59), (.core_lhs_expression_2, 0, lm59), (.core_lhs_expression_3, 0, lm59), (.compound_statement, 0, lm13), (.assignment_statement_1, 0, lm3), (.assignment_statement_2, 0, lm3), (.increment_statement, 0, lm3), (.decrement_statement, 0, lm3), (.if_statement, 0, lm13), (.switch_statement, 0, lm13), (.loop_statement, 0, lm13), (.loop_statement, 5, lm13), (.for_statement, 0, lm13), (.while_statement, 0, lm13), (.break_statement, 0, lm3), (.continue_statement, 0, lm3), (.continuing_statement, 0, lm55), (.return_statement, 0, lm3), (.func_call_statement, 0, lm3), (.statement_1, 0, lm13), (.statement_2, 0, lm13), (.statement_3, 0, lm13), (.statement_4, 0, lm13), (.statement_5, 0, lm13), (.statement_6, 0, lm13), (.statement_7, 0, lm13), (.statement_8, 0, lm13), (.statement_9, 0, lm13), (.statement_10, 0, lm13), (.statement_11, 0, lm13), (.statement_12, 0, lm13), (.statement_13, 0, lm13), (.statement_14, 0, lm13), (.statement_15, 0, lm13), (.variable_updating_statement_1, 0, lm3), (.variable_updating_statement_2, 0, lm3), (.variable_updating_statement_3, 0, lm3), (.const_assert, 0, lm3), (.assert_statement, 0, lm3), (.abbreviation_8_1, 0, lm28), (.abbreviation_8_2, 0, lm28), (.abbreviation_15_2, 1, lm13), (.abbreviation_22_1, 0, lm55), (.abbreviation_22_2, 0, lm55)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.decimal_float_literal_5, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.blend_src_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.location_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.variable_or_value_statement_2, 3, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_18, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.blend_src_attr, 6, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.diagnostic_attr, 3, lm6)])
              .empty)
            (.node
              (.leaf [(.case_selectors, 2, lm99), (.abbreviation_4_1, 0, lm99), (.abbreviation_4_2, 0, lm99), (.abbreviation_21_2, 1, lm41), (.abbreviation_39, 0, lm41)])
              .empty))))))

private def certSub9 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_directive_1, 1, lm58)])
              (.leaf [(.continuing_compound_statement, 5, lm55)]))
            (.node
              (.leaf [(.diagnostic_control, 5, lm109)])
              .empty))
          (.node
            (.node
              (.leaf [(.unary_expression_2, 2, lm27)])
              .empty)
            (.node
              (.leaf [(.lhs_expression_2, 2, lm68)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.float_literal_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm122), (.ident_pattern_token, 0, lm122), (.template_elaborated_ident, 0, lm63), (.call_expression, 0, lm70), (.call_phrase, 0, lm70), (.lhs_expression_1, 0, lm68), (.lhs_expression_2, 0, lm68), (.lhs_expression_2, 1, lm68), (.lhs_expression_3, 0, lm68), (.core_lhs_expression_1, 0, lm70), (.core_lhs_expression_2, 0, lm70), (.core_lhs_expression_3, 0, lm70)])
              .empty))
          (.node
            (.node
              (.leaf [(.diagnostic_name_token, 1, lm142)])
              .empty)
            (.node
              (.leaf [(.switch_body, 1, lm13), (.attribute_1, 0, lm2), (.attribute_2, 0, lm2), (.attribute_3, 0, lm2), (.attribute_4, 0, lm2), (.attribute_5, 0, lm2), (.attribute_6, 0, lm2), (.attribute_7, 0, lm2), (.attribute_8, 0, lm2), (.attribute_9, 0, lm2), (.attribute_10, 0, lm2), (.attribute_11, 0, lm2), (.attribute_12, 0, lm2), (.attribute_13, 0, lm2), (.attribute_14, 0, lm2), (.attribute_15, 0, lm2), (.attribute_16, 0, lm2), (.attribute_17, 0, lm2), (.attribute_18, 0, lm2), (.attribute_19, 0, lm2), (.align_attr, 0, lm2), (.binding_attr, 0, lm2), (.blend_src_attr, 0, lm2), (.builtin_attr_1, 0, lm2), (.builtin_attr_2, 0, lm2), (.const_attr, 0, lm2), (.diagnostic_attr, 0, lm2), (.group_attr, 0, lm2), (.id_attr, 0, lm2), (.interpolate_attr_1, 0, lm2), (.interpolate_attr_2, 0, lm2), (.invariant_attr, 0, lm2), (.location_attr, 0, lm2), (.must_use_attr, 0, lm2), (.size_attr, 0, lm2), (.subgroup_size_attr, 0, lm2), (.workgroup_size_attr_1, 0, lm2), (.workgroup_size_attr_2, 0, lm2), (.workgroup_size_attr_3, 0, lm2), (.vertex_attr, 0, lm2), (.fragment_attr, 0, lm2), (.compute_attr, 0, lm2), (.abbreviation_8_2, 1, lm2)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.diagnostic_directive, 3, lm58)])
              .empty)
            (.node
              (.leaf [(.struct_body_decl, 4, lm32)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm42), (.literal_2, 0, lm42), (.literal_3, 0, lm42), (.bool_literal_1, 0, lm42), (.bool_literal_2, 0, lm42), (.int_literal_1, 0, lm42), (.int_literal_2, 0, lm42), (.decimal_int_literal_1, 0, lm42), (.decimal_int_literal_2, 0, lm42), (.hex_int_literal, 0, lm42), (.float_literal_1, 0, lm42), (.float_literal_2, 0, lm42), (.decimal_float_literal_1, 0, lm42), (.decimal_float_literal_2, 0, lm42), (.decimal_float_literal_3, 0, lm42), (.decimal_float_literal_4, 0, lm42), (.decimal_float_literal_5, 0, lm42), (.hex_float_literal_1, 0, lm42), (.hex_float_literal_2, 0, lm42), (.hex_float_literal_3, 0, lm42), (.ident, 0, 0x1080000000000878143000003), (.ident_pattern_token, 0, 0x1080000000000878143000003), (.template_elaborated_ident, 0, 0x1080000000000878142000003), (.primary_expression_1, 0, lm42), (.primary_expression_2, 0, lm42), (.primary_expression_3, 0, lm42), (.primary_expression_4, 0, lm42), (.call_expression, 0, lm42), (.call_phrase, 0, lm42), (.paren_expression, 0, lm42), (.unary_expression_1, 0, lm100), (.unary_expression_2, 0, lm100), (.unary_expression_3, 0, lm100), (.unary_expression_4, 0, lm100), (.unary_expression_5, 0, lm100), (.unary_expression_6, 0, lm100), (.singular_expression, 0, lm100), (.binary_and_expression_2, 2, lm14), (.bitwise_expression_1, 2, lm69)])
              .empty)
            (.node
              (.leaf [(.loop_statement, 2, lm13), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_3, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 1, lm13), (.if_statement, 1, lm13), (.if_clause, 0, lm72), (.switch_statement, 1, lm13), (.loop_statement, 1, lm13), (.for_statement, 1, lm13), (.while_statement, 1, lm13), (.attribute_1, 0, lm28), (.attribute_2, 0, lm28), (.attribute_3, 0, lm28), (.attribute_4, 0, lm28), (.attribute_5, 0, lm28), (.attribute_6, 0, lm28), (.attribute_7, 0, lm28), (.attribute_8, 0, lm28), (.attribute_9, 0, lm28), (.attribute_10, 0, lm28), (.attribute_11, 0, lm28), (.attribute_12, 0, lm28), (.attribute_13, 0, lm28), (.attribute_14, 0, lm28), (.attribute_15, 0, lm28), (.attribute_16, 0, lm28), (.attribute_17, 0, lm28), (.attribute_18, 0, lm28), (.attribute_19, 0, lm28), (.align_attr, 0, lm28), (.binding_attr, 0, lm28), (.blend_src_attr, 0, lm28), (.builtin_attr_1, 0, lm28), (.builtin_attr_2, 0, lm28), (.const_attr, 0, lm28), (.diagnostic_attr, 0, lm28), (.group_attr, 0, lm28), (.id_attr, 0, lm28), (.interpolate_attr_1, 0, lm28), (.interpolate_attr_2, 0, lm28), (.invariant_attr, 0, lm28), (.location_attr, 0, lm28), (.must_use_attr, 0, lm28), (.size_attr, 0, lm28), (.subgroup_size_attr, 0, lm28), (.workgroup_size_attr_1, 0, lm28), (.workgroup_size_attr_2, 0, lm28), (.workgroup_size_attr_3, 0, lm28), (.vertex_attr, 0, lm28), (.fragment_attr, 0, lm28), (.compute_attr, 0, lm28), (.abbreviation_8_2, 1, lm28)])
              .empty))
          (.node
            (.node
              (.leaf [(.multiplicative_expression_1, 1, lm57), (.shift_expression_2, 1, lm56), (.shift_expression_3, 1, lm56)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 0, lm72), (.else_if_clause, 3, lm72), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_31_1, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.binding_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.multiplicative_operator_1, 1, lm21)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_8, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.binary_and_expression_2, 1, lm14), (.bitwise_expression_1, 1, lm69)])
              .empty)
            (.node
              (.leaf [(.variable_updating_statement_1, 1, lm35)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_2, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 0, lm13), (.for_statement, 5, lm13), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.hex_float_literal_1, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.ident_pattern_token, 0, lm8), (.builtin_attr_2, 5, lm6), (.depth_mode_name, 0, lm8), (.abbreviation_4_2, 1, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.must_use_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.assignment_statement_1, 3, lm35)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_19, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.depth_mode_name, 1, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.align_attr, 3, lm6)])
              .empty)
            (.node
              (.leaf [(.default_alone_clause, 3, lm51)])
              .empty))))))

private def certSub10 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.translation_unit, 2, lm146), (.global_decl_1, 0, lm32), (.global_decl_2, 0, lm32), (.global_decl_3, 0, lm32), (.global_decl_4, 0, lm32), (.global_decl_5, 0, lm32), (.struct_decl, 0, lm32), (.type_alias_decl, 0, lm3), (.global_variable_decl, 0, lm3), (.global_value_decl_1, 0, lm3), (.global_value_decl_2, 0, lm3), (.global_assert, 0, lm32), (.const_assert, 0, lm3), (.function_decl, 0, lm32), (.abbreviation_2_2, 1, lm32), (.abbreviation_8_1, 0, lm30), (.abbreviation_8_2, 0, lm30), (.abbreviation_31_1, 0, lm32), (.abbreviation_31_2, 0, lm32), (.abbreviation_31_3, 0, lm32)])
              (.leaf [(.break_if_statement, 3, lm55)]))
            (.node
              (.leaf [(.diagnostic_rule_name_2, 2, lm8), (.ident_pattern_token, 0, lm8), (.diagnostic_name_token, 0, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.unary_expression_3, 2, lm27)])
              .empty)
            (.node
              (.leaf [(.lhs_expression_3, 2, lm68)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.template_list, 0, lm115), (.template_elaborated_ident, 1, lm115), (.abbreviation_9_1, 0, lm115), (.abbreviation_9_2, 0, lm115)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm122), (.ident_pattern_token, 0, lm122), (.template_elaborated_ident, 0, lm63), (.call_expression, 0, lm70), (.call_phrase, 0, lm70), (.lhs_expression_1, 0, lm68), (.lhs_expression_2, 0, lm68), (.lhs_expression_3, 0, lm68), (.lhs_expression_3, 1, lm68), (.core_lhs_expression_1, 0, lm70), (.core_lhs_expression_2, 0, lm70), (.core_lhs_expression_3, 0, lm70)])
              .empty))
          (.node
            (.node
              (.leaf [(.diagnostic_rule_name_1, 1, lm8), (.diagnostic_rule_name_2, 1, lm8)])
              .empty)
            (.node
              (.leaf [(.loop_statement, 4, lm13), (.abbreviation_15_1, 0, lm13), (.abbreviation_15_2, 0, lm13)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.struct_decl, 2, lm32), (.struct_body_decl, 0, lm32)])
              .empty)
            (.node
              (.leaf [(.abbreviation_7_2, 2, lm73)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm46), (.literal_2, 0, lm46), (.literal_3, 0, lm46), (.bool_literal_1, 0, lm46), (.bool_literal_2, 0, lm46), (.int_literal_1, 0, lm46), (.int_literal_2, 0, lm46), (.decimal_int_literal_1, 0, lm46), (.decimal_int_literal_2, 0, lm46), (.hex_int_literal, 0, lm46), (.float_literal_1, 0, lm46), (.float_literal_2, 0, lm46), (.decimal_float_literal_1, 0, lm46), (.decimal_float_literal_2, 0, lm46), (.decimal_float_literal_3, 0, lm46), (.decimal_float_literal_4, 0, lm46), (.decimal_float_literal_5, 0, lm46), (.hex_float_literal_1, 0, lm46), (.hex_float_literal_2, 0, lm46), (.hex_float_literal_3, 0, lm46), (.ident, 0, 0x1080000004000078143000003), (.ident_pattern_token, 0, 0x1080000004000078143000003), (.template_elaborated_ident, 0, 0x1080000004000078142000003), (.primary_expression_1, 0, lm46), (.primary_expression_2, 0, lm46), (.primary_expression_3, 0, lm46), (.primary_expression_4, 0, lm46), (.call_expression, 0, lm46), (.call_phrase, 0, lm46), (.paren_expression, 0, lm46), (.unary_expression_1, 0, lm106), (.unary_expression_2, 0, lm106), (.unary_expression_3, 0, lm106), (.unary_expression_4, 0, lm106), (.unary_expression_5, 0, lm106), (.unary_expression_6, 0, lm106), (.singular_expression, 0, lm106), (.binary_xor_expression_2, 2, lm18), (.bitwise_expression_3, 2, lm69)])
              .empty)
            (.node
              (.leaf [(.for_statement, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_4, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_35, 2, lm73)])
              .empty))
          (.node
            (.node
              (.leaf [(.relational_expression_2, 3, lm34)])
              .empty)
            (.node
              (.leaf [(.case_selector_1, 1, lm41)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_4, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.blend_src_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.multiplicative_operator_2, 1, lm21)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_9, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.binary_xor_expression_2, 1, lm18), (.bitwise_expression_3, 1, lm69)])
              .empty)
            (.node
              (.leaf [(.variable_updating_statement_2, 1, lm35)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_3, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3), (.for_header, 2, lm12), (.abbreviation_24_1, 0, lm3), (.abbreviation_24_2, 0, lm3)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.hex_float_literal_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.builtin_attr_1, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.size_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 0, lm72), (.if_clause, 2, lm72), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, lm52), (.enable_extension_name, 0, lm52), (.abbreviation_4_2, 1, lm3), (.abbreviation_33, 1, lm52)])
              .empty)
            (.node
              (.leaf [(.builtin_attr_2, 6, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.binding_attr, 3, lm6)])
              .empty)
            (.node
              (.leaf [(.continuing_compound_statement, 2, lm55), (.abbreviation_15_1, 0, lm29), (.abbreviation_15_2, 0, lm29)])
              .empty))))))

private def certSub11 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 1, 0x10c0e5fff7fffcfe5c3008003)])
              (.leaf [(.break_if_statement, 4, lm55)]))
            (.node
              (.leaf [(.struct_body_decl, 3, lm32), (.abbreviation_4_1, 0, lm55), (.abbreviation_4_2, 0, lm55), (.abbreviation_7_2, 1, lm73), (.abbreviation_35, 0, lm73)])
              .empty))
          (.node
            (.node
              (.leaf [(.unary_expression_4, 2, lm27)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm22), (.literal_2, 0, lm22), (.literal_3, 0, lm22), (.bool_literal_1, 0, lm22), (.bool_literal_2, 0, lm22), (.int_literal_1, 0, lm22), (.int_literal_2, 0, lm22), (.decimal_int_literal_1, 0, lm22), (.decimal_int_literal_2, 0, lm22), (.hex_int_literal, 0, lm22), (.float_literal_1, 0, lm22), (.float_literal_2, 0, lm22), (.decimal_float_literal_1, 0, lm22), (.decimal_float_literal_2, 0, lm22), (.decimal_float_literal_3, 0, lm22), (.decimal_float_literal_4, 0, lm22), (.decimal_float_literal_5, 0, lm22), (.hex_float_literal_1, 0, lm22), (.hex_float_literal_2, 0, lm22), (.hex_float_literal_3, 0, lm22), (.ident, 0, lm119), (.ident_pattern_token, 0, lm119), (.template_elaborated_ident, 0, 0x7fffcb8000000003), (.primary_expression_1, 0, lm22), (.primary_expression_2, 0, lm22), (.primary_expression_3, 0, lm22), (.primary_expression_4, 0, lm22), (.call_expression, 0, lm22), (.call_phrase, 0, lm22), (.paren_expression, 0, lm22), (.unary_expression_1, 0, lm75), (.unary_expression_2, 0, lm75), (.unary_expression_3, 0, lm75), (.unary_expression_4, 0, lm75), (.unary_expression_5, 0, lm75), (.unary_expression_6, 0, lm75), (.singular_expression, 0, lm75), (.multiplicative_expression_1, 0, lm118), (.multiplicative_expression_2, 0, lm118), (.additive_expression_1, 0, lm117), (.additive_expression_2, 0, lm117), (.shift_expression_1, 0, lm108), (.shift_expression_2, 0, lm108), (.shift_expression_3, 0, lm108), (.relational_expression_1, 0, lm74), (.relational_expression_2, 0, lm74), (.relational_expression_3, 0, lm74), (.relational_expression_4, 0, lm74), (.relational_expression_5, 0, lm74), (.relational_expression_6, 0, lm74), (.relational_expression_7, 0, lm74), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm35), (.bitwise_expression_2, 0, lm35), (.bitwise_expression_3, 0, lm35), (.expression_1, 0, lm35), (.expression_2, 0, lm35), (.expression_3, 0, lm35), (.expression_4, 0, lm35), (.assignment_statement_2, 2, lm35)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.primary_expression_1, 1, lm4), (.call_phrase, 1, lm4), (.argument_expression_list, 0, lm4)])
              .empty)
            (.node
              (.leaf [(.assignment_statement_2, 1, lm35)])
              .empty))
          (.node
            (.node
              (.leaf [(.struct_body_decl, 2, lm32), (.abbreviation_7_1, 0, lm73), (.abbreviation_7_2, 0, lm73)])
              .empty)
            (.node
              (.leaf [(.for_init_1, 1, lm3)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident, 1, 0x108000fff7fffcf85c3000003)])
              .empty)
            (.node
              (.leaf [(.ident, 0, 0x1000000000000000081000000), (.ident_pattern_token, 0, 0x1000000000000000081000000), (.struct_member, 3, lm73), (.type_specifier, 0, lm73), (.template_elaborated_ident, 0, lm73)])
              .empty))
          (.node
            (.node
              (.leaf [(.ident, 0, lm116), (.ident_pattern_token, 0, lm116), (.variable_decl, 2, lm61), (.optionally_typed_ident, 0, lm61)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm9), (.literal_2, 0, lm9), (.literal_3, 0, lm9), (.bool_literal_1, 0, lm9), (.bool_literal_2, 0, lm9), (.int_literal_1, 0, lm9), (.int_literal_2, 0, lm9), (.decimal_int_literal_1, 0, lm9), (.decimal_int_literal_2, 0, lm9), (.hex_int_literal, 0, lm9), (.float_literal_1, 0, lm9), (.float_literal_2, 0, lm9), (.decimal_float_literal_1, 0, lm9), (.decimal_float_literal_2, 0, lm9), (.decimal_float_literal_3, 0, lm9), (.decimal_float_literal_4, 0, lm9), (.decimal_float_literal_5, 0, lm9), (.hex_float_literal_1, 0, lm9), (.hex_float_literal_2, 0, lm9), (.hex_float_literal_3, 0, lm9), (.ident, 0, lm90), (.ident_pattern_token, 0, lm90), (.template_elaborated_ident, 0, lm124), (.primary_expression_1, 0, lm9), (.primary_expression_2, 0, lm9), (.primary_expression_3, 0, lm9), (.primary_expression_4, 0, lm9), (.call_expression, 0, lm9), (.call_phrase, 0, lm9), (.paren_expression, 0, lm9), (.unary_expression_1, 0, lm37), (.unary_expression_2, 0, lm37), (.unary_expression_3, 0, lm37), (.unary_expression_4, 0, lm37), (.unary_expression_5, 0, lm37), (.unary_expression_6, 0, lm37), (.singular_expression, 0, lm37), (.multiplicative_expression_1, 0, lm89), (.multiplicative_expression_2, 0, lm89), (.additive_expression_1, 0, lm88), (.additive_expression_2, 0, lm88), (.shift_expression_1, 0, lm81), (.shift_expression_2, 0, lm81), (.shift_expression_3, 0, lm81), (.relational_expression_1, 0, lm36), (.relational_expression_2, 0, lm36), (.relational_expression_3, 0, lm36), (.relational_expression_4, 0, lm36), (.relational_expression_5, 0, lm36), (.relational_expression_6, 0, lm36), (.relational_expression_7, 0, lm36), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm2), (.bitwise_expression_2, 0, lm2), (.bitwise_expression_3, 0, lm2), (.expression_1, 0, lm2), (.expression_2, 0, lm2), (.expression_3, 0, lm2), (.expression_4, 0, lm2), (.while_statement, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_5, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.struct_body_decl, 5, lm32)])
              .empty))
          (.node
            (.node
              (.leaf [(.relational_expression_3, 3, lm34)])
              .empty)
            (.node
              (.leaf [(.case_selector_2, 1, lm41)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_3, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.builtin_value_name, 1, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.multiplicative_operator_3, 1, lm21)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_10, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.expression_4, 1, lm69)])
              .empty)
            (.node
              (.leaf [(.variable_updating_statement_3, 1, lm35)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_4, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm9), (.literal_2, 0, lm9), (.literal_3, 0, lm9), (.bool_literal_1, 0, lm9), (.bool_literal_2, 0, lm9), (.int_literal_1, 0, lm9), (.int_literal_2, 0, lm9), (.decimal_int_literal_1, 0, lm9), (.decimal_int_literal_2, 0, lm9), (.hex_int_literal, 0, lm9), (.float_literal_1, 0, lm9), (.float_literal_2, 0, lm9), (.decimal_float_literal_1, 0, lm9), (.decimal_float_literal_2, 0, lm9), (.decimal_float_literal_3, 0, lm9), (.decimal_float_literal_4, 0, lm9), (.decimal_float_literal_5, 0, lm9), (.hex_float_literal_1, 0, lm9), (.hex_float_literal_2, 0, lm9), (.hex_float_literal_3, 0, lm9), (.ident, 0, lm90), (.ident_pattern_token, 0, lm90), (.template_elaborated_ident, 0, lm124), (.primary_expression_1, 0, lm9), (.primary_expression_2, 0, lm9), (.primary_expression_3, 0, lm9), (.primary_expression_4, 0, lm9), (.call_expression, 0, lm9), (.call_phrase, 0, lm9), (.paren_expression, 0, lm9), (.unary_expression_1, 0, lm37), (.unary_expression_2, 0, lm37), (.unary_expression_3, 0, lm37), (.unary_expression_4, 0, lm37), (.unary_expression_5, 0, lm37), (.unary_expression_6, 0, lm37), (.singular_expression, 0, lm37), (.multiplicative_expression_1, 0, lm89), (.multiplicative_expression_2, 0, lm89), (.additive_expression_1, 0, lm88), (.additive_expression_2, 0, lm88), (.shift_expression_1, 0, lm81), (.shift_expression_2, 0, lm81), (.shift_expression_3, 0, lm81), (.relational_expression_1, 0, lm36), (.relational_expression_2, 0, lm36), (.relational_expression_3, 0, lm36), (.relational_expression_4, 0, lm36), (.relational_expression_5, 0, lm36), (.relational_expression_6, 0, lm36), (.relational_expression_7, 0, lm36), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm2), (.bitwise_expression_2, 0, lm2), (.bitwise_expression_3, 0, lm2), (.expression_1, 0, lm2), (.expression_2, 0, lm2), (.expression_3, 0, lm2), (.expression_4, 0, lm2), (.else_if_clause, 2, lm72)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.hex_float_literal_3, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.group_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.subgroup_size_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.switch_statement, 3, lm13), (.switch_body, 0, lm13), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.enable_extension_list, 3, lm3)])
              .empty)
            (.node
              (.leaf [(.builtin_attr_1, 6, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.blend_src_attr, 3, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_25_2, 1, lm12)])
              .empty))))))

private def certSub12 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.enable_extension_name, 1, lm52)])
              .empty)
            (.node
              (.leaf [(.struct_member, 2, lm73)])
              .empty))
          (.node
            (.node
              (.leaf [(.unary_expression_5, 2, lm27)])
              .empty)
            (.node
              (.leaf [(.abbreviation_24_2, 1, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.component_or_swizzle_specifier_1, 0, lm27), (.component_or_swizzle_specifier_2, 0, lm27), (.component_or_swizzle_specifier_3, 0, lm27), (.singular_expression, 1, lm27), (.abbreviation_14_1, 0, lm27), (.abbreviation_14_2, 0, lm27)])
              .empty)
            (.node
              (.leaf [(.break_statement, 1, lm3)])
              .empty))
          (.node
            (.node
              (.leaf [(.member_ident, 0, lm92), (.ident_pattern_token, 0, lm92), (.struct_member, 1, lm73), (.attribute_1, 0, lm7), (.attribute_2, 0, lm7), (.attribute_3, 0, lm7), (.attribute_4, 0, lm7), (.attribute_5, 0, lm7), (.attribute_6, 0, lm7), (.attribute_7, 0, lm7), (.attribute_8, 0, lm7), (.attribute_9, 0, lm7), (.attribute_10, 0, lm7), (.attribute_11, 0, lm7), (.attribute_12, 0, lm7), (.attribute_13, 0, lm7), (.attribute_14, 0, lm7), (.attribute_15, 0, lm7), (.attribute_16, 0, lm7), (.attribute_17, 0, lm7), (.attribute_18, 0, lm7), (.attribute_19, 0, lm7), (.align_attr, 0, lm7), (.binding_attr, 0, lm7), (.blend_src_attr, 0, lm7), (.builtin_attr_1, 0, lm7), (.builtin_attr_2, 0, lm7), (.const_attr, 0, lm7), (.diagnostic_attr, 0, lm7), (.group_attr, 0, lm7), (.id_attr, 0, lm7), (.interpolate_attr_1, 0, lm7), (.interpolate_attr_2, 0, lm7), (.invariant_attr, 0, lm7), (.location_attr, 0, lm7), (.must_use_attr, 0, lm7), (.size_attr, 0, lm7), (.subgroup_size_attr, 0, lm7), (.workgroup_size_attr_1, 0, lm7), (.workgroup_size_attr_2, 0, lm7), (.workgroup_size_attr_3, 0, lm7), (.vertex_attr, 0, lm7), (.fragment_attr, 0, lm7), (.compute_attr, 0, lm7), (.abbreviation_8_2, 1, lm7)])
              .empty)
            (.node
              (.leaf [(.for_statement, 4, lm13)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.type_alias_decl, 2, lm3)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm23), (.literal_2, 0, lm23), (.literal_3, 0, lm23), (.bool_literal_1, 0, lm23), (.bool_literal_2, 0, lm23), (.int_literal_1, 0, lm23), (.int_literal_2, 0, lm23), (.decimal_int_literal_1, 0, lm23), (.decimal_int_literal_2, 0, lm23), (.hex_int_literal, 0, lm23), (.float_literal_1, 0, lm23), (.float_literal_2, 0, lm23), (.decimal_float_literal_1, 0, lm23), (.decimal_float_literal_2, 0, lm23), (.decimal_float_literal_3, 0, lm23), (.decimal_float_literal_4, 0, lm23), (.decimal_float_literal_5, 0, lm23), (.hex_float_literal_1, 0, lm23), (.hex_float_literal_2, 0, lm23), (.hex_float_literal_3, 0, lm23), (.ident, 0, lm127), (.ident_pattern_token, 0, lm127), (.template_arg_expression, 0, lm53), (.template_elaborated_ident, 0, 0x1000000007fffca8002000002), (.primary_expression_1, 0, lm23), (.primary_expression_2, 0, lm23), (.primary_expression_3, 0, lm23), (.primary_expression_4, 0, lm23), (.call_expression, 0, lm23), (.call_phrase, 0, lm23), (.paren_expression, 0, lm23), (.unary_expression_1, 0, lm77), (.unary_expression_2, 0, lm77), (.unary_expression_3, 0, lm77), (.unary_expression_4, 0, lm77), (.unary_expression_5, 0, lm77), (.unary_expression_6, 0, lm77), (.singular_expression, 0, lm77), (.multiplicative_expression_1, 0, lm126), (.multiplicative_expression_2, 0, lm126), (.additive_expression_1, 0, lm125), (.additive_expression_2, 0, lm125), (.shift_expression_1, 0, lm110), (.shift_expression_2, 0, lm110), (.shift_expression_3, 0, lm110), (.relational_expression_1, 0, lm76), (.relational_expression_2, 0, lm76), (.relational_expression_3, 0, lm76), (.relational_expression_4, 0, lm76), (.relational_expression_5, 0, lm76), (.relational_expression_6, 0, lm76), (.relational_expression_7, 0, lm76), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm53), (.bitwise_expression_2, 0, lm53), (.bitwise_expression_3, 0, lm53), (.expression_1, 0, lm53), (.expression_2, 0, lm53), (.expression_3, 0, lm53), (.expression_4, 0, lm53), (.abbreviation_4_2, 1, lm91), (.abbreviation_32, 1, lm53)])
              .empty))
          (.node
            (.node
              (.leaf [(.global_value_decl_2, 3, lm3), (.abbreviation_11_1, 0, lm3), (.abbreviation_11_2, 0, lm3), (.abbreviation_37, 0, lm3)])
              .empty)
            (.node
              (.leaf [(.if_statement, 2, lm13), (.abbreviation_17_1, 0, lm72), (.abbreviation_17_2, 0, lm72)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_6, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.struct_member, 4, lm73)])
              .empty))
          (.node
            (.node
              (.leaf [(.relational_expression_4, 3, lm34)])
              .empty)
            (.node
              (.leaf [(.case_clause, 2, lm51), (.abbreviation_20_1, 0, lm2), (.abbreviation_20_2, 0, lm2)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_1, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.builtin_attr_1, 4, lm6), (.builtin_attr_2, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm25), (.literal_2, 0, lm25), (.literal_3, 0, lm25), (.bool_literal_1, 0, lm25), (.bool_literal_2, 0, lm25), (.int_literal_1, 0, lm25), (.int_literal_2, 0, lm25), (.decimal_int_literal_1, 0, lm25), (.decimal_int_literal_2, 0, lm25), (.hex_int_literal, 0, lm25), (.float_literal_1, 0, lm25), (.float_literal_2, 0, lm25), (.decimal_float_literal_1, 0, lm25), (.decimal_float_literal_2, 0, lm25), (.decimal_float_literal_3, 0, lm25), (.decimal_float_literal_4, 0, lm25), (.decimal_float_literal_5, 0, lm25), (.hex_float_literal_1, 0, lm25), (.hex_float_literal_2, 0, lm25), (.hex_float_literal_3, 0, lm25), (.ident, 0, lm132), (.ident_pattern_token, 0, lm132), (.template_elaborated_ident, 0, 0x1080000001fe74f8142000003), (.primary_expression_1, 0, lm25), (.primary_expression_2, 0, lm25), (.primary_expression_3, 0, lm25), (.primary_expression_4, 0, lm25), (.call_expression, 0, lm25), (.call_phrase, 0, lm25), (.paren_expression, 0, lm25), (.unary_expression_1, 0, lm57), (.unary_expression_2, 0, lm57), (.unary_expression_3, 0, lm57), (.unary_expression_4, 0, lm57), (.unary_expression_5, 0, lm57), (.unary_expression_6, 0, lm57), (.singular_expression, 0, lm57), (.multiplicative_expression_2, 2, lm57)])
              .empty)
            (.node
              (.leaf [(.increment_statement, 2, lm35)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.const_assert, 2, lm3)])
              .empty)
            (.node
              (.leaf [(.statement_3, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_5, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.else_clause, 2, lm13)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm39), (.literal_2, 0, lm39), (.literal_3, 0, lm39), (.bool_literal_1, 0, lm39), (.bool_literal_2, 0, lm39), (.int_literal_1, 0, lm39), (.int_literal_2, 0, lm39), (.decimal_int_literal_1, 0, lm39), (.decimal_int_literal_2, 0, lm39), (.hex_int_literal, 0, lm39), (.float_literal_1, 0, lm39), (.float_literal_2, 0, lm39), (.decimal_float_literal_1, 0, lm39), (.decimal_float_literal_2, 0, lm39), (.decimal_float_literal_3, 0, lm39), (.decimal_float_literal_4, 0, lm39), (.decimal_float_literal_5, 0, lm39), (.hex_float_literal_1, 0, lm39), (.hex_float_literal_2, 0, lm39), (.hex_float_literal_3, 0, lm39), (.ident, 0, 0x7fffcb8001000002), (.ident_pattern_token, 0, 0x7fffcb8001000002), (.template_elaborated_ident, 0, 0x7fffcb8000000002), (.primary_expression_1, 0, lm39), (.primary_expression_2, 0, lm39), (.primary_expression_3, 0, lm39), (.primary_expression_4, 0, lm39), (.call_expression, 0, lm39), (.call_phrase, 0, lm39), (.paren_expression, 0, lm39), (.paren_expression, 1, lm4), (.unary_expression_1, 0, lm97), (.unary_expression_2, 0, lm97), (.unary_expression_3, 0, lm97), (.unary_expression_4, 0, lm97), (.unary_expression_5, 0, lm97), (.unary_expression_6, 0, lm97), (.singular_expression, 0, lm97), (.multiplicative_expression_1, 0, 0x1fe7490000000000), (.multiplicative_expression_2, 0, 0x1fe7490000000000), (.additive_expression_1, 0, 0x1fe4090000000000), (.additive_expression_2, 0, 0x1fe4090000000000), (.shift_expression_1, 0, lm138), (.shift_expression_2, 0, lm138), (.shift_expression_3, 0, lm138), (.relational_expression_1, 0, lm95), (.relational_expression_2, 0, lm95), (.relational_expression_3, 0, lm95), (.relational_expression_4, 0, lm95), (.relational_expression_5, 0, lm95), (.relational_expression_6, 0, lm95), (.relational_expression_7, 0, lm95), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm12), (.bitwise_expression_2, 0, lm12), (.bitwise_expression_3, 0, lm12), (.expression_1, 0, lm12), (.expression_2, 0, lm12), (.expression_3, 0, lm12), (.expression_4, 0, lm12)])
              .empty)
            (.node
              (.leaf [(.id_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.workgroup_size_attr_1, 2, lm6), (.workgroup_size_attr_2, 2, lm6), (.workgroup_size_attr_3, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.loop_statement, 3, lm13), (.attribute_1, 0, lm2), (.attribute_2, 0, lm2), (.attribute_3, 0, lm2), (.attribute_4, 0, lm2), (.attribute_5, 0, lm2), (.attribute_6, 0, lm2), (.attribute_7, 0, lm2), (.attribute_8, 0, lm2), (.attribute_9, 0, lm2), (.attribute_10, 0, lm2), (.attribute_11, 0, lm2), (.attribute_12, 0, lm2), (.attribute_13, 0, lm2), (.attribute_14, 0, lm2), (.attribute_15, 0, lm2), (.attribute_16, 0, lm2), (.attribute_17, 0, lm2), (.attribute_18, 0, lm2), (.attribute_19, 0, lm2), (.align_attr, 0, lm2), (.binding_attr, 0, lm2), (.blend_src_attr, 0, lm2), (.builtin_attr_1, 0, lm2), (.builtin_attr_2, 0, lm2), (.const_attr, 0, lm2), (.diagnostic_attr, 0, lm2), (.group_attr, 0, lm2), (.id_attr, 0, lm2), (.interpolate_attr_1, 0, lm2), (.interpolate_attr_2, 0, lm2), (.invariant_attr, 0, lm2), (.location_attr, 0, lm2), (.must_use_attr, 0, lm2), (.size_attr, 0, lm2), (.subgroup_size_attr, 0, lm2), (.workgroup_size_attr_1, 0, lm2), (.workgroup_size_attr_2, 0, lm2), (.workgroup_size_attr_3, 0, lm2), (.vertex_attr, 0, lm2), (.fragment_attr, 0, lm2), (.compute_attr, 0, lm2), (.abbreviation_8_2, 1, lm2)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_5_2, 2, lm52)])
              .empty)
            (.node
              (.leaf [(.group_attr, 6, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, lm8), (.builtin_value_name, 0, lm8), (.builtin_attr_1, 3, lm6), (.builtin_attr_2, 3, lm6)])
              .empty)
            (.node
              (.leaf [(.for_update_2, 1, lm12)])
              .empty))))))

private def certSub13 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.enable_extension_list, 1, lm3), (.abbreviation_5_1, 0, lm52), (.abbreviation_5_2, 0, lm52)])
              .empty)
            (.node
              (.leaf [(.template_list, 3, lm134)])
              .empty))
          (.node
            (.node
              (.leaf [(.unary_expression_6, 2, lm27)])
              .empty)
            (.node
              (.leaf [(.return_statement, 2, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.primary_expression_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.continue_statement, 1, lm3)])
              .empty))
          (.node
            (.node
              (.leaf [(.type_alias_decl, 4, lm3)])
              .empty)
            (.node
              (.leaf [(.abbreviation_23_2, 1, lm3)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.optionally_typed_ident, 1, lm61), (.abbreviation_10_1, 0, lm61), (.abbreviation_10_2, 0, lm61), (.abbreviation_36, 0, lm61)])
              .empty)
            (.node
              (.leaf [(.template_arg_comma_list, 3, lm91)])
              .empty))
          (.node
            (.node
              (.leaf [(.function_header, 2, lm2)])
              .empty)
            (.node
              (.leaf [(.abbreviation_41, 2, lm8)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_7, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_32, 2, lm53)])
              .empty))
          (.node
            (.node
              (.leaf [(.relational_expression_5, 3, lm34)])
              .empty)
            (.node
              (.leaf [(.case_selectors, 1, lm99), (.abbreviation_21_1, 0, lm41), (.abbreviation_21_2, 0, lm41)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_2, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.group_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.additive_operator_2, 1, lm21)])
              .empty)
            (.node
              (.leaf [(.decrement_statement, 2, lm35)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_3, 2, lm32)])
              .empty)
            (.node
              (.leaf [(.statement_4, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_6, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_3, 10, lm6)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm4), (.literal_2, 0, lm4), (.literal_3, 0, lm4), (.bool_literal_1, 0, lm4), (.bool_literal_2, 0, lm4), (.int_literal_1, 0, lm4), (.int_literal_2, 0, lm4), (.decimal_int_literal_1, 0, lm4), (.decimal_int_literal_2, 0, lm4), (.hex_int_literal, 0, lm4), (.float_literal_1, 0, lm4), (.float_literal_2, 0, lm4), (.decimal_float_literal_1, 0, lm4), (.decimal_float_literal_2, 0, lm4), (.decimal_float_literal_3, 0, lm4), (.decimal_float_literal_4, 0, lm4), (.decimal_float_literal_5, 0, lm4), (.hex_float_literal_1, 0, lm4), (.hex_float_literal_2, 0, lm4), (.hex_float_literal_3, 0, lm4), (.ident, 0, lm86), (.ident_pattern_token, 0, lm86), (.template_elaborated_ident, 0, lm114), (.primary_expression_1, 0, lm4), (.primary_expression_2, 0, lm4), (.primary_expression_3, 0, lm4), (.primary_expression_4, 0, lm4), (.call_expression, 0, lm4), (.call_phrase, 0, lm4), (.paren_expression, 0, lm4), (.unary_expression_1, 0, lm27), (.unary_expression_2, 0, lm27), (.unary_expression_2, 1, lm27), (.unary_expression_3, 0, lm27), (.unary_expression_4, 0, lm27), (.unary_expression_5, 0, lm27), (.unary_expression_6, 0, lm27), (.singular_expression, 0, lm27)])
              .empty)
            (.node
              (.leaf [(.ident_pattern_token, 0, lm8), (.interpolate_sampling_name, 0, lm8), (.interpolate_attr_2, 5, lm6), (.abbreviation_4_2, 1, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.vertex_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm85), (.ident_pattern_token, 0, lm85), (.template_elaborated_ident, 0, lm63), (.variable_or_value_statement_1, 0, lm3), (.variable_or_value_statement_2, 0, lm3), (.variable_or_value_statement_3, 0, lm3), (.variable_or_value_statement_4, 0, lm3), (.variable_decl, 0, lm61), (.call_expression, 0, lm59), (.call_phrase, 0, lm121), (.lhs_expression_1, 0, lm71), (.lhs_expression_2, 0, lm71), (.lhs_expression_3, 0, lm71), (.core_lhs_expression_1, 0, lm59), (.core_lhs_expression_2, 0, lm59), (.core_lhs_expression_3, 0, lm59), (.assignment_statement_1, 0, lm3), (.assignment_statement_2, 0, lm3), (.increment_statement, 0, lm3), (.decrement_statement, 0, lm3), (.for_statement, 3, lm13), (.for_header, 0, lm12), (.for_init_1, 0, lm3), (.for_init_2, 0, lm3), (.for_init_3, 0, lm3), (.func_call_statement, 0, lm3), (.variable_updating_statement_1, 0, lm3), (.variable_updating_statement_2, 0, lm3), (.variable_updating_statement_3, 0, lm3), (.abbreviation_23_1, 0, lm3), (.abbreviation_23_2, 0, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, lm52), (.language_extension_name, 0, lm52), (.abbreviation_4_2, 1, lm3), (.abbreviation_34, 1, lm52)])
              .empty)
            (.node
              (.leaf [(.id_attr, 6, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.group_attr, 3, lm6)])
              .empty)
            (.node
              (.leaf [(.for_update_1, 1, lm12)])
              .empty))))))

private def certSub14 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.enable_directive, 2, lm58)])
              .empty)
            (.node
              (.leaf [(.template_arg_comma_list, 2, lm91), (.abbreviation_3_2, 1, lm53), (.abbreviation_4_1, 0, lm91), (.abbreviation_4_2, 0, lm91), (.abbreviation_32, 0, lm53)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm23), (.literal_2, 0, lm23), (.literal_3, 0, lm23), (.bool_literal_1, 0, lm23), (.bool_literal_2, 0, lm23), (.int_literal_1, 0, lm23), (.int_literal_2, 0, lm23), (.decimal_int_literal_1, 0, lm23), (.decimal_int_literal_2, 0, lm23), (.hex_int_literal, 0, lm23), (.float_literal_1, 0, lm23), (.float_literal_2, 0, lm23), (.decimal_float_literal_1, 0, lm23), (.decimal_float_literal_2, 0, lm23), (.decimal_float_literal_3, 0, lm23), (.decimal_float_literal_4, 0, lm23), (.decimal_float_literal_5, 0, lm23), (.hex_float_literal_1, 0, lm23), (.hex_float_literal_2, 0, lm23), (.hex_float_literal_3, 0, lm23), (.ident, 0, lm127), (.ident_pattern_token, 0, lm127), (.template_list, 1, lm134), (.template_arg_comma_list, 0, lm91), (.template_arg_expression, 0, lm53), (.template_elaborated_ident, 0, 0x1000000007fffca8002000002), (.primary_expression_1, 0, lm23), (.primary_expression_2, 0, lm23), (.primary_expression_3, 0, lm23), (.primary_expression_4, 0, lm23), (.call_expression, 0, lm23), (.call_phrase, 0, lm23), (.paren_expression, 0, lm23), (.unary_expression_1, 0, lm77), (.unary_expression_2, 0, lm77), (.unary_expression_3, 0, lm77), (.unary_expression_4, 0, lm77), (.unary_expression_5, 0, lm77), (.unary_expression_6, 0, lm77), (.singular_expression, 0, lm77), (.multiplicative_expression_1, 0, lm126), (.multiplicative_expression_2, 0, lm126), (.additive_expression_1, 0, lm125), (.additive_expression_2, 0, lm125), (.shift_expression_1, 0, lm110), (.shift_expression_2, 0, lm110), (.shift_expression_3, 0, lm110), (.relational_expression_1, 0, lm76), (.relational_expression_2, 0, lm76), (.relational_expression_3, 0, lm76), (.relational_expression_4, 0, lm76), (.relational_expression_5, 0, lm76), (.relational_expression_6, 0, lm76), (.relational_expression_7, 0, lm76), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm53), (.bitwise_expression_2, 0, lm53), (.bitwise_expression_3, 0, lm53), (.expression_1, 0, lm53), (.expression_2, 0, lm53), (.expression_3, 0, lm53), (.expression_4, 0, lm53)])
              .empty)
            (.node
              (.leaf [(.statement_12, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.call_expression, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3), (.return_statement, 1, lm3), (.abbreviation_24_1, 0, lm3), (.abbreviation_24_2, 0, lm3)])
              .empty))
          (.node
            (.node
              (.leaf [(.type_specifier, 1, 0x1000000000000010480000001)])
              .empty)
            (.node
              (.leaf [(.for_init_3, 1, lm3)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_value_decl_1, 2, lm3)])
              .empty)
            (.node
              (.leaf [(.abbreviation_3_2, 2, lm53)])
              .empty))
          (.node
            (.node
              (.leaf [(.diagnostic_attr, 2, lm6), (.diagnostic_control, 0, lm6)])
              .empty)
            (.node
              (.leaf [(.param, 4, lm8)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_8, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_38, 2, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.relational_expression_6, 3, lm34)])
              .empty)
            (.node
              (.leaf [(.abbreviation_20_2, 1, lm2)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_31_2, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.id_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.additive_operator_1, 1, lm21)])
              .empty)
            (.node
              (.leaf [(.abbreviation_16_2, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_1, 2, lm32)])
              .empty)
            (.node
              (.leaf [(.statement_5, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_7, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm26), (.literal_2, 0, lm26), (.literal_3, 0, lm26), (.bool_literal_1, 0, lm26), (.bool_literal_2, 0, lm26), (.int_literal_1, 0, lm26), (.int_literal_2, 0, lm26), (.decimal_int_literal_1, 0, lm26), (.decimal_int_literal_2, 0, lm26), (.hex_int_literal, 0, lm26), (.float_literal_1, 0, lm26), (.float_literal_2, 0, lm26), (.decimal_float_literal_1, 0, lm26), (.decimal_float_literal_2, 0, lm26), (.decimal_float_literal_3, 0, lm26), (.decimal_float_literal_4, 0, lm26), (.decimal_float_literal_5, 0, lm26), (.hex_float_literal_1, 0, lm26), (.hex_float_literal_2, 0, lm26), (.hex_float_literal_3, 0, lm26), (.ident, 0, lm133), (.ident_pattern_token, 0, lm133), (.template_elaborated_ident, 0, 0x1080000007fffca8140000002), (.primary_expression_1, 0, lm26), (.primary_expression_2, 0, lm26), (.primary_expression_3, 0, lm26), (.primary_expression_4, 0, lm26), (.call_expression, 0, lm26), (.call_phrase, 0, lm26), (.paren_expression, 0, lm26), (.unary_expression_1, 0, lm79), (.unary_expression_2, 0, lm79), (.unary_expression_3, 0, lm79), (.unary_expression_4, 0, lm79), (.unary_expression_5, 0, lm79), (.unary_expression_6, 0, lm79), (.singular_expression, 0, lm79), (.multiplicative_expression_1, 0, lm131), (.multiplicative_expression_2, 0, lm131), (.additive_expression_1, 0, lm129), (.additive_expression_2, 0, lm129), (.shift_expression_1, 0, lm112), (.shift_expression_2, 0, lm112), (.shift_expression_3, 0, lm112), (.relational_expression_1, 0, lm78), (.relational_expression_2, 0, lm78), (.relational_expression_3, 0, lm78), (.relational_expression_4, 0, lm78), (.relational_expression_5, 0, lm78), (.relational_expression_6, 0, lm78), (.relational_expression_7, 0, lm78), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm41), (.bitwise_expression_2, 0, lm41), (.bitwise_expression_3, 0, lm41), (.expression_1, 0, lm41), (.expression_2, 0, lm41), (.expression_3, 0, lm41), (.expression_4, 0, lm41), (.case_clause, 1, lm51), (.case_selectors, 0, lm99), (.case_selector_1, 0, lm41), (.case_selector_2, 0, lm41)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm4), (.literal_2, 0, lm4), (.literal_3, 0, lm4), (.bool_literal_1, 0, lm4), (.bool_literal_2, 0, lm4), (.int_literal_1, 0, lm4), (.int_literal_2, 0, lm4), (.decimal_int_literal_1, 0, lm4), (.decimal_int_literal_2, 0, lm4), (.hex_int_literal, 0, lm4), (.float_literal_1, 0, lm4), (.float_literal_2, 0, lm4), (.decimal_float_literal_1, 0, lm4), (.decimal_float_literal_2, 0, lm4), (.decimal_float_literal_3, 0, lm4), (.decimal_float_literal_4, 0, lm4), (.decimal_float_literal_5, 0, lm4), (.hex_float_literal_1, 0, lm4), (.hex_float_literal_2, 0, lm4), (.hex_float_literal_3, 0, lm4), (.ident, 0, lm86), (.ident_pattern_token, 0, lm86), (.template_elaborated_ident, 0, lm114), (.primary_expression_1, 0, lm4), (.primary_expression_2, 0, lm4), (.primary_expression_3, 0, lm4), (.primary_expression_4, 0, lm4), (.call_expression, 0, lm4), (.call_phrase, 0, lm4), (.paren_expression, 0, lm4), (.unary_expression_1, 0, lm27), (.unary_expression_2, 0, lm27), (.unary_expression_3, 0, lm27), (.unary_expression_3, 1, lm27), (.unary_expression_4, 0, lm27), (.unary_expression_5, 0, lm27), (.unary_expression_6, 0, lm27), (.singular_expression, 0, lm27)])
              .empty)
            (.node
              (.leaf [(.interpolate_attr_1, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.fragment_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 0, lm13), (.while_statement, 3, lm13), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.language_extension_list, 3, lm3)])
              .empty)
            (.node
              (.leaf [(.interpolate_sampling_name, 1, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.id_attr, 3, lm6)])
              .empty)
            (.node
              (.leaf [(.for_header, 5, lm12)])
              .empty))))))

private def certSub15 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.language_extension_name, 1, lm52)])
              .empty)
            (.node
              (.leaf [(.expression_comma_list, 2, lm12), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12), (.abbreviation_13_2, 1, lm8), (.abbreviation_38, 0, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_9_2, 1, lm134)])
              .empty)
            (.node
              (.leaf [(.statement_9, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.primary_expression_4, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.statement_12, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_36, 2, lm61)])
              .empty)
            (.node
              (.leaf [(.for_init_2, 1, lm3)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.bool_literal_1, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.abbreviation_4_2, 1, lm12), (.abbreviation_38, 1, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.const_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.ident, 0, 0x80000000000000041000000), (.ident_pattern_token, 0, 0x80000000000000041000000), (.template_elaborated_ident, 0, lm2), (.attribute_1, 0, lm7), (.attribute_2, 0, lm7), (.attribute_3, 0, lm7), (.attribute_4, 0, lm7), (.attribute_5, 0, lm7), (.attribute_6, 0, lm7), (.attribute_7, 0, lm7), (.attribute_8, 0, lm7), (.attribute_9, 0, lm7), (.attribute_10, 0, lm7), (.attribute_11, 0, lm7), (.attribute_12, 0, lm7), (.attribute_13, 0, lm7), (.attribute_14, 0, lm7), (.attribute_15, 0, lm7), (.attribute_16, 0, lm7), (.attribute_17, 0, lm7), (.attribute_18, 0, lm7), (.attribute_19, 0, lm7), (.align_attr, 0, lm7), (.binding_attr, 0, lm7), (.blend_src_attr, 0, lm7), (.builtin_attr_1, 0, lm7), (.builtin_attr_2, 0, lm7), (.const_attr, 0, lm7), (.diagnostic_attr, 0, lm7), (.group_attr, 0, lm7), (.id_attr, 0, lm7), (.interpolate_attr_1, 0, lm7), (.interpolate_attr_2, 0, lm7), (.invariant_attr, 0, lm7), (.location_attr, 0, lm7), (.must_use_attr, 0, lm7), (.size_attr, 0, lm7), (.subgroup_size_attr, 0, lm7), (.workgroup_size_attr_1, 0, lm7), (.workgroup_size_attr_2, 0, lm7), (.workgroup_size_attr_3, 0, lm7), (.vertex_attr, 0, lm7), (.fragment_attr, 0, lm7), (.compute_attr, 0, lm7), (.abbreviation_8_2, 1, lm7), (.abbreviation_40, 2, lm2)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_9, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.param, 0, lm8), (.abbreviation_4_2, 1, lm12), (.abbreviation_8_1, 0, lm7), (.abbreviation_8_2, 0, lm7), (.abbreviation_41, 1, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.relational_expression_7, 3, lm34)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 0, lm51), (.default_alone_clause, 2, lm51), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_assert, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.interpolate_type_name, 1, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm25), (.literal_2, 0, lm25), (.literal_3, 0, lm25), (.bool_literal_1, 0, lm25), (.bool_literal_2, 0, lm25), (.int_literal_1, 0, lm25), (.int_literal_2, 0, lm25), (.decimal_int_literal_1, 0, lm25), (.decimal_int_literal_2, 0, lm25), (.hex_int_literal, 0, lm25), (.float_literal_1, 0, lm25), (.float_literal_2, 0, lm25), (.decimal_float_literal_1, 0, lm25), (.decimal_float_literal_2, 0, lm25), (.decimal_float_literal_3, 0, lm25), (.decimal_float_literal_4, 0, lm25), (.decimal_float_literal_5, 0, lm25), (.hex_float_literal_1, 0, lm25), (.hex_float_literal_2, 0, lm25), (.hex_float_literal_3, 0, lm25), (.ident, 0, lm132), (.ident_pattern_token, 0, lm132), (.template_elaborated_ident, 0, 0x1080000001fe74f8142000003), (.primary_expression_1, 0, lm25), (.primary_expression_2, 0, lm25), (.primary_expression_3, 0, lm25), (.primary_expression_4, 0, lm25), (.call_expression, 0, lm25), (.call_phrase, 0, lm25), (.paren_expression, 0, lm25), (.unary_expression_1, 0, lm57), (.unary_expression_2, 0, lm57), (.unary_expression_3, 0, lm57), (.unary_expression_4, 0, lm57), (.unary_expression_5, 0, lm57), (.unary_expression_6, 0, lm57), (.singular_expression, 0, lm57), (.multiplicative_expression_1, 0, lm57), (.multiplicative_expression_2, 0, lm57), (.additive_expression_2, 2, lm130)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm22), (.literal_2, 0, lm22), (.literal_3, 0, lm22), (.bool_literal_1, 0, lm22), (.bool_literal_2, 0, lm22), (.int_literal_1, 0, lm22), (.int_literal_2, 0, lm22), (.decimal_int_literal_1, 0, lm22), (.decimal_int_literal_2, 0, lm22), (.hex_int_literal, 0, lm22), (.float_literal_1, 0, lm22), (.float_literal_2, 0, lm22), (.decimal_float_literal_1, 0, lm22), (.decimal_float_literal_2, 0, lm22), (.decimal_float_literal_3, 0, lm22), (.decimal_float_literal_4, 0, lm22), (.decimal_float_literal_5, 0, lm22), (.hex_float_literal_1, 0, lm22), (.hex_float_literal_2, 0, lm22), (.hex_float_literal_3, 0, lm22), (.ident, 0, lm119), (.ident_pattern_token, 0, lm119), (.template_elaborated_ident, 0, 0x7fffcb8000000003), (.primary_expression_1, 0, lm22), (.primary_expression_2, 0, lm22), (.primary_expression_3, 0, lm22), (.primary_expression_4, 0, lm22), (.call_expression, 0, lm22), (.call_phrase, 0, lm22), (.paren_expression, 0, lm22), (.unary_expression_1, 0, lm75), (.unary_expression_2, 0, lm75), (.unary_expression_3, 0, lm75), (.unary_expression_4, 0, lm75), (.unary_expression_5, 0, lm75), (.unary_expression_6, 0, lm75), (.singular_expression, 0, lm75), (.multiplicative_expression_1, 0, lm118), (.multiplicative_expression_2, 0, lm118), (.additive_expression_1, 0, lm117), (.additive_expression_2, 0, lm117), (.shift_expression_1, 0, lm108), (.shift_expression_2, 0, lm108), (.shift_expression_3, 0, lm108), (.relational_expression_1, 0, lm74), (.relational_expression_2, 0, lm74), (.relational_expression_3, 0, lm74), (.relational_expression_4, 0, lm74), (.relational_expression_5, 0, lm74), (.relational_expression_6, 0, lm74), (.relational_expression_7, 0, lm74), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm35), (.bitwise_expression_2, 0, lm35), (.bitwise_expression_3, 0, lm35), (.expression_1, 0, lm35), (.expression_2, 0, lm35), (.expression_3, 0, lm35), (.expression_4, 0, lm35), (.assignment_statement_1, 2, lm35)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_2, 2, lm32)])
              .empty)
            (.node
              (.leaf [(.statement_6, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_8, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.default_alone_clause, 1, lm51), (.abbreviation_20_1, 0, lm2), (.abbreviation_20_2, 0, lm2)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm4), (.literal_2, 0, lm4), (.literal_3, 0, lm4), (.bool_literal_1, 0, lm4), (.bool_literal_2, 0, lm4), (.int_literal_1, 0, lm4), (.int_literal_2, 0, lm4), (.decimal_int_literal_1, 0, lm4), (.decimal_int_literal_2, 0, lm4), (.hex_int_literal, 0, lm4), (.float_literal_1, 0, lm4), (.float_literal_2, 0, lm4), (.decimal_float_literal_1, 0, lm4), (.decimal_float_literal_2, 0, lm4), (.decimal_float_literal_3, 0, lm4), (.decimal_float_literal_4, 0, lm4), (.decimal_float_literal_5, 0, lm4), (.hex_float_literal_1, 0, lm4), (.hex_float_literal_2, 0, lm4), (.hex_float_literal_3, 0, lm4), (.ident, 0, lm86), (.ident_pattern_token, 0, lm86), (.template_elaborated_ident, 0, lm114), (.primary_expression_1, 0, lm4), (.primary_expression_2, 0, lm4), (.primary_expression_3, 0, lm4), (.primary_expression_4, 0, lm4), (.call_expression, 0, lm4), (.call_phrase, 0, lm4), (.paren_expression, 0, lm4), (.unary_expression_1, 0, lm27), (.unary_expression_2, 0, lm27), (.unary_expression_3, 0, lm27), (.unary_expression_4, 0, lm27), (.unary_expression_4, 1, lm27), (.unary_expression_5, 0, lm27), (.unary_expression_6, 0, lm27), (.singular_expression, 0, lm27)])
              .empty)
            (.node
              (.leaf [(.location_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.compute_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.if_statement, 3, lm13), (.else_if_clause, 0, lm72), (.else_clause, 0, lm13), (.abbreviation_17_2, 1, lm72), (.abbreviation_18_1, 0, lm13), (.abbreviation_18_2, 0, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_6_2, 2, lm52)])
              .empty)
            (.node
              (.leaf [(.interpolate_attr_2, 6, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, lm8), (.interpolate_attr_1, 3, lm6), (.interpolate_attr_2, 3, lm6), (.interpolate_type_name, 0, lm8)])
              .empty)
            (.node
              (.leaf [(.case_clause, 4, lm51)])
              .empty))))))

private def certTree : BTree (List (Production × Nat × Nat)) :=
  .node
    (.node
      (.node (.node certSub0 certSub8) (.node certSub4 certSub12))
      (.node (.node certSub2 certSub10) (.node certSub6 certSub14)))
    (.node
      (.node (.node certSub1 certSub9) (.node certSub5 certSub13))
      (.node (.node certSub3 certSub11) (.node certSub7 certSub15)))


/-! ## 4. Pure-kernel verification of WGSL's 524-state LALR(1) table -/

private def firstDropMask : List (Symbol Token Nonterminal) → Nat → Nat
  | [], tail => tail
  | .token t :: _, _ => 1 <<< t.ctorIdx
  | .list B :: rest, tail =>
    let f := firstMask B
    if isNullable B then f ||| firstDropMask rest tail else f

private theorem firstDropMask_sound {syms : List (Symbol Token Nonterminal)} {la la' : Option Token}
    {tail : Nat}
    (hf : SymSeqFirst isNullable (fun B t => (firstMask B).testBit t.ctorIdx = true) syms la la')
    (htail : tail.testBit (optTokenIdx la) = true) :
    (firstDropMask syms tail).testBit (optTokenIdx la') = true := by
  induction hf with
  | nil la => simpa [firstDropMask] using htail
  | tok t rest la => simp [firstDropMask, optTokenIdx]
  | @nt_first B rest la t hB =>
    simp only [firstDropMask, optTokenIdx]
    split
    · exact testBit_or_left hB
    · exact hB
  | @nt_skip B rest la la' hnull _ ih =>
    simp only [firstDropMask, hnull, ite_true]
    exact testBit_or_right (ih htail)

theorem allProds_mem (p : Production) : p ∈ allProds := by
  cases p <;> decide

private theorem prodsOf_complete (p : Production) : p ∈ prodsOf (Production.left p) := by
  cases p <;> decide

def symNull : Symbol Token Nonterminal → Bool
  | .token _ => false
  | .list B => isNullable B

private def checkNullProds : Bool :=
  allProds.all fun p => if (Production.right p).all symNull then isNullable (Production.left p) else true

theorem allProds_all_split (f : Production → Bool)
    (h1 : (allProds.take 160).all f = true)
    (h2 : (allProds.drop 160).all f = true) :
    allProds.all f = true := by
  have := List.take_append_drop 160 allProds
  rw [← this, List.all_append, h1, h2]; rfl

private theorem checkNullProds_ok : checkNullProds = true :=
  allProds_all_split _ rfl rfl

private def checkFirstProds : Bool :=
  allProds.all fun p => maskSub (firstDropMask (Production.right p) 0) (firstMask (Production.left p))

private theorem checkFirstProds_ok : checkFirstProds = true :=
  allProds_all_split _ rfl rfl

theorem wgsl_isNull_sound : ∀ B t, Derives grammar (.list B) t → t.leaves = [] → isNullable B = true := by
  suffices h : ∀ n sym t, Derives grammar sym t → nodeCount t ≤ n → t.leaves = [] → symNull sym = true by
    intro B t hd hl; exact h _ _ _ hd (Nat.le_refl _) hl
  intro n
  induction n with
  | zero =>
    intro sym t hd hsz hl
    cases hd with
    | token _ _ _ => simp [Tree.leaves] at hl
    | node _ _ _ => simp [nodeCount] at hsz
  | succ n ih =>
    intro sym t hd hsz hl
    cases hd with
    | token _ _ _ => simp [Tree.leaves] at hl
    | node p parts hparts =>
      simp only [nodeCount] at hsz
      simp only [symNull, grammar]
      have hall : (Production.right p).all symNull = true := by
        have step : ∀ {syms : List (Symbol Token Nonterminal)} {ts : List (Tree Token Production)},
            DerivesAll grammar syms ts → nodeCountAll ts ≤ n → Tree.leavesOfAll ts = [] →
            syms.all symNull = true := by
          intro syms
          induction syms with
          | nil => intro _ _ _ _; rfl
          | cons s syms ihs =>
            intro ts hda hns hls
            cases hda with
            | @cons _ u _ us hu hus =>
              simp only [nodeCountAll] at hns
              simp only [Tree.leavesOfAll, List.append_eq_nil_iff] at hls
              simp only [List.all_cons, Bool.and_eq_true]
              exact ⟨ih s u hu (by omega) hls.1, ihs hus (by omega) hls.2⟩
        exact step hparts (by omega) hl
      have hchk := (List.all_eq_true.1 checkNullProds_ok) p (allProds_mem p)
      rw [hall] at hchk
      simpa using hchk

private theorem wgsl_first_sound : ∀ B t tok text place rest, Derives grammar (.list B) t →
    t.leaves = (tok, text, place) :: rest → (firstMask B).testBit tok.ctorIdx = true := by
  suffices h : ∀ n sym t tok text place rest, Derives grammar sym t → nodeCount t ≤ n →
      t.leaves = (tok, text, place) :: rest →
      (match sym with
       | .token u => u = tok
       | .list B => (firstMask B).testBit tok.ctorIdx = true) by
    intro B t tok text place rest hd hl
    exact h _ _ _ _ _ _ _ hd (Nat.le_refl _) hl
  intro n
  induction n with
  | zero =>
    intro sym t tok text place rest hd hsz hl
    cases hd with
    | token u _ _ => simp [Tree.leaves] at hl; exact hl.1.1
    | node _ _ _ => simp [nodeCount] at hsz
  | succ n ih =>
    intro sym t tok text place rest hd hsz hl
    cases hd with
    | token u _ _ => simp [Tree.leaves] at hl; exact hl.1.1
    | node p parts hparts =>
      simp only [nodeCount] at hsz
      have step : ∀ {syms : List (Symbol Token Nonterminal)} {ts : List (Tree Token Production)} {rest' : _},
          DerivesAll grammar syms ts → nodeCountAll ts ≤ n →
          Tree.leavesOfAll ts = (tok, text, place) :: rest' →
          (firstDropMask syms 0).testBit tok.ctorIdx = true := by
        intro syms ts rest' hda hns hls
        induction syms generalizing ts rest' with
        | nil =>
          cases hda; simp [Tree.leavesOfAll] at hls
        | cons s syms ihs =>
          cases hda with
          | @cons _ u _ us hu hus =>
            simp only [nodeCountAll] at hns
            simp only [Tree.leavesOfAll] at hls
            cases hlu : u.leaves with
            | nil =>
              rw [hlu, List.nil_append] at hls
              cases s with
              | token tok' => cases hu; simp [Tree.leaves] at hlu
              | list B =>
                have hnB := wgsl_isNull_sound B u hu hlu
                simp only [firstDropMask, hnB, ite_true]
                exact testBit_or_right (ihs hus (by omega) hls)
            | cons hd' tl' =>
              obtain ⟨t0, tx0, pl0⟩ := hd'
              rw [hlu, List.cons_append, List.cons.injEq] at hls
              have ht0 : t0 = tok := by cases hls.1; rfl
              subst ht0
              have hres := ih s u t0 tx0 pl0 tl' hu (by omega) hlu
              cases s with
              | token tok' =>
                subst hres
                simp [firstDropMask]
              | list B =>
                simp only [firstDropMask]
                split
                · exact testBit_or_left hres
                · exact hres
      have hfd := step hparts (by omega) hl
      have hchk := (List.all_eq_true.1 checkFirstProds_ok) p (allProds_mem p)
      exact testBit_of_maskSub hchk hfd

private def itemMask (s : Nat) (p : Production) (d : Nat) : Nat :=
  match certTree.get s with
  | none => 0
  | some lst =>
    match lst.find? (fun e => e.1 == p && e.2.1 == d) with
    | some (_, _, m) => m
    | none => 0

def shiftMaskOf (shifts : List (Token × Nat)) : Nat × Bool :=
  shifts.foldl (fun (m, ok) (t, _) =>
    let b := 1 <<< t.ctorIdx
    (m ||| b, ok && (m &&& b == 0))) (0, true)

private def afterOk (after : List (Nonterminal × Nat)) : Bool :=
  (after.foldl (fun (m, ok) (nt, _) =>
    let b := 1 <<< nt.ctorIdx
    (m ||| b, ok && (m &&& b == 0))) (0, true)).2

def reduceEntryMask (entry : Production × Bool × List Token) : Nat :=
  let m := entry.2.2.foldl (fun m t => m ||| (1 <<< t.ctorIdx)) 0
  if entry.2.1 then m ||| (1 <<< eofBit) else m

def checkReduces (shiftMask : Nat) (isEnd : Bool)
    (reduces : List (Production × Bool × List Token)) : Bool :=
  let initSeen := if isEnd then shiftMask ||| (1 <<< eofBit) else shiftMask
  (reduces.foldl (fun (seen, ok) e =>
    let em := reduceEntryMask e
    (seen ||| em, ok && (seen &&& em == 0))) (initSeen, true)).2

def prodRedMask (p : Production) (reduces : List (Production × Bool × List Token)) : Nat :=
  reduces.foldl (fun m e => if e.1 == p then m ||| reduceEntryMask e else m) 0

private def checkItem (s : Nat) (st : State Token Nonterminal Production)
    (item : Production × Nat × Nat) : Bool :=
  let (p, d, mask) := item
  let rhs := Production.right p
  match rhs[d]? with
  | some (.token t) =>
    match st.shifts.lookup t with
    | some s' => decide (s' < 524) && maskSub mask (itemMask s' p (d + 1))
    | none => false
  | some (.list B) =>
    match st.after.lookup B with
    | some s' =>
      decide (s' < 524) && maskSub mask (itemMask s' p (d + 1)) &&
      let fmask := firstDropMask (rhs.drop (d + 1)) mask
      (prodsOf B).all fun q => maskSub fmask (itemMask s q 0)
    | none => false
  | none =>
    d == rhs.length && maskSub mask (prodRedMask p st.reduces)

def checkOneState (s : Nat) (st : State Token Nonterminal Production) : Bool :=
  let (sm, sok) := shiftMaskOf st.shifts
  sok && afterOk st.after && checkReduces sm st.isEnd st.reduces &&
  match certTree.get s with
  | none => false
  | some lst => lst.all (checkItem s st)

private def checkStatesFrom : List (State Token Nonterminal Production) → Nat → Bool
  | [], _ => true
  | st :: sts, s => checkOneState s st && checkStatesFrom sts (s + 1)

private theorem checkStatesFrom_get {sts : List (State Token Nonterminal Production)} {start offset : Nat}
    {st : State Token Nonterminal Production}
    (h : checkStatesFrom sts start = true) (hget : sts[offset]? = some st) :
    checkOneState (start + offset) st = true := by
  induction sts generalizing start offset with
  | nil => simp at hget
  | cons s ss ih =>
    simp only [checkStatesFrom, Bool.and_eq_true] at h
    cases offset with
    | zero => simp at hget; subst hget; simpa using h.1
    | succ k =>
      have := ih h.2 (by simpa using hget)
      have heq : start + 1 + k = start + (k + 1) := by omega
      rwa [heq] at this

-- Verify all 524 states via `rfl` in chunks of 40 states.
private theorem check_chunk_0 : checkStatesFrom ((Gen.states.drop 0).take 40) 0 = true := rfl
private theorem check_chunk_1 : checkStatesFrom ((Gen.states.drop 40).take 40) 40 = true := rfl
private theorem check_chunk_2 : checkStatesFrom ((Gen.states.drop 80).take 40) 80 = true := rfl
private theorem check_chunk_3 : checkStatesFrom ((Gen.states.drop 120).take 40) 120 = true := rfl
private theorem check_chunk_4 : checkStatesFrom ((Gen.states.drop 160).take 40) 160 = true := rfl
private theorem check_chunk_5 : checkStatesFrom ((Gen.states.drop 200).take 40) 200 = true := rfl
private theorem check_chunk_6 : checkStatesFrom ((Gen.states.drop 240).take 40) 240 = true := rfl
private theorem check_chunk_7 : checkStatesFrom ((Gen.states.drop 280).take 40) 280 = true := rfl
private theorem check_chunk_8 : checkStatesFrom ((Gen.states.drop 320).take 40) 320 = true := rfl
private theorem check_chunk_9 : checkStatesFrom ((Gen.states.drop 360).take 40) 360 = true := rfl
private theorem check_chunk_10 : checkStatesFrom ((Gen.states.drop 400).take 40) 400 = true := rfl
private theorem check_chunk_11 : checkStatesFrom ((Gen.states.drop 440).take 40) 440 = true := rfl
private theorem check_chunk_12 : checkStatesFrom ((Gen.states.drop 480).take 40) 480 = true := rfl
private theorem check_chunk_13 : checkStatesFrom ((Gen.states.drop 520).take 40) 520 = true := by
  have h : (Gen.states.drop 260).drop 260 = Gen.states.drop 520 := by rw [List.drop_drop]
  rw [← h]; rfl

private theorem wgsl_states_len : Gen.states.length = 524 := by
  have h1 : (Gen.states.take 131).length = 131 := rfl
  have h2 : ((Gen.states.drop 131).take 131).length = 131 := rfl
  have h3 : (((Gen.states.drop 131).drop 131).take 131).length = 131 := rfl
  have h4 : (((Gen.states.drop 131).drop 131).drop 131).length = 131 := rfl
  have ha : ∀ xs : List (State Token Nonterminal Production),
      xs.length = (xs.take 131).length + (xs.drop 131).length := fun xs => by
    have h := congrArg List.length (List.take_append_drop 131 xs)
    rw [List.length_append] at h
    exact h.symm
  rw [ha Gen.states, ha (Gen.states.drop 131), ha ((Gen.states.drop 131).drop 131), h1, h2, h3, h4]

theorem wgsl_states_ok : ∀ s st, Gen.states[s]? = some st → checkOneState s st = true := by
  intro s st hget
  have hlt : s < 524 := by
    have h1 := (List.getElem?_eq_some_iff.1 hget).1
    rw [wgsl_states_len] at h1; exact h1
  have slice : ∀ lo, lo ≤ s → s < lo + 40 →
      checkStatesFrom ((Gen.states.drop lo).take 40) lo = true →
      checkOneState s st = true := by
    intro lo hle hhi hck
    have hidx : ((Gen.states.drop lo).take 40)[s - lo]? = some st := by
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      rwa [show lo + (s - lo) = s by omega]
    have := checkStatesFrom_get hck hidx
    rwa [show lo + (s - lo) = s by omega] at this
  by_cases h0 : s < 40; · exact slice 0 (by omega) h0 check_chunk_0
  by_cases h1 : s < 80; · exact slice 40 (by omega) h1 check_chunk_1
  by_cases h2 : s < 120; · exact slice 80 (by omega) h2 check_chunk_2
  by_cases h3 : s < 160; · exact slice 120 (by omega) h3 check_chunk_3
  by_cases h4 : s < 200; · exact slice 160 (by omega) h4 check_chunk_4
  by_cases h5 : s < 240; · exact slice 200 (by omega) h5 check_chunk_5
  by_cases h6 : s < 280; · exact slice 240 (by omega) h6 check_chunk_6
  by_cases h7 : s < 320; · exact slice 280 (by omega) h7 check_chunk_7
  by_cases h8 : s < 360; · exact slice 320 (by omega) h8 check_chunk_8
  by_cases h9 : s < 400; · exact slice 360 (by omega) h9 check_chunk_9
  by_cases h10 : s < 440; · exact slice 400 (by omega) h10 check_chunk_10
  by_cases h11 : s < 480; · exact slice 440 (by omega) h11 check_chunk_11
  by_cases h12 : s < 520; · exact slice 480 (by omega) h12 check_chunk_12
  exact slice 520 (by omega) (by omega) check_chunk_13

/-! ### Connecting `checkOneState` to `actionOf` and `afterOf` -/

private theorem shiftMask_fold_inv (shifts : List (Token × Nat)) (m0 : Nat) (ok0 : Bool) :
    let res := shifts.foldl (fun (m, ok) (t, _) =>
      let b := 1 <<< t.ctorIdx
      (m ||| b, ok && (m &&& b == 0))) (m0, ok0)
    (∀ i, m0.testBit i = true → res.1.testBit i = true) ∧
    (∀ t to, (t, to) ∈ shifts → res.1.testBit t.ctorIdx = true) ∧
    (res.2 = true → ok0 = true ∧
      (∀ t to, (t, to) ∈ shifts → m0.testBit t.ctorIdx = false) ∧
      (∀ t to1 to2, (t, to1) ∈ shifts → (t, to2) ∈ shifts → to1 = to2)) := by
  induction shifts generalizing m0 ok0 with
  | nil => exact ⟨fun _ h => h, nofun, fun h => ⟨h, nofun, nofun⟩⟩
  | cons entry rest ih =>
    obtain ⟨t, to⟩ := entry
    simp only [List.foldl_cons]
    have step := ih (m0 ||| (1 <<< t.ctorIdx)) (ok0 && (m0 &&& (1 <<< t.ctorIdx) == 0))
    refine ⟨fun i hi => step.1 i (testBit_or_left hi), ?_, ?_⟩
    · intro u uo hu
      cases hu with
      | head => exact step.1 _ (testBit_or_right (testBit_shiftLeft_self _))
      | tail _ hu => exact step.2.1 u uo hu
    · intro hok
      obtain ⟨hpair, hfresh, huniq⟩ := step.2.2 hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hpair
      have hdisj : m0.testBit t.ctorIdx = false := by
        have := congrArg (fun n => n.testBit t.ctorIdx) hpair.2
        simp only [Nat.testBit_and, testBit_shiftLeft_self, Bool.and_true, Nat.zero_testBit] at this
        exact this
      refine ⟨hpair.1, ?_, ?_⟩
      · intro u uo hu
        cases hu with
        | head => exact hdisj
        | tail _ hu =>
          have := hfresh u uo hu
          simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
          exact this.1
      · intro u o1 o2 h1 h2
        cases h1 with
        | head =>
          cases h2 with
          | head => rfl
          | tail _ h2 =>
            have := hfresh t o2 h2
            simp [Nat.testBit_or] at this
        | tail _ h1 =>
          cases h2 with
          | head =>
            have := hfresh t o1 h1
            simp [Nat.testBit_or] at this
          | tail _ h2 => exact huniq u o1 o2 h1 h2

theorem reduceEntryMask_spec (e : Production × Bool × List Token) (la : Option Token) :
    (reduceEntryMask e).testBit (optTokenIdx la) = true ↔
    (match la with | none => e.2.1 = true | some t => t ∈ e.2.2) := by
  have fold_spec : ∀ (toks : List Token) (m0 : Nat) (i : Nat),
      (toks.foldl (fun m t => m ||| (1 <<< t.ctorIdx)) m0).testBit i = true ↔
      m0.testBit i = true ∨ ∃ t ∈ toks, t.ctorIdx = i := by
    intro toks
    induction toks with
    | nil => intro m0 i; simp
    | cons t toks ih =>
      intro m0 i
      simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro ((hm | ht) | ⟨u, hu, heq⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨t, .head _, (testBit_shiftLeft_eq ht).symm⟩
        · exact Or.inr ⟨u, .tail _ hu, heq⟩
      · rintro (hm | ⟨u, hu, heq⟩)
        · exact Or.inl (Or.inl hm)
        · cases hu with
          | head => exact Or.inl (Or.inr (heq ▸ testBit_shiftLeft_self _))
          | tail _ hu => exact Or.inr ⟨u, hu, heq⟩
  have tok_inj : ∀ {t u : Token}, t.ctorIdx = u.ctorIdx → t = u := fun h => Token.ctorIdx_inj h
  unfold reduceEntryMask
  cases la with
  | none =>
    simp only [optTokenIdx]
    by_cases he : e.2.1 = true
    · simp [he, Nat.testBit_or]
    · have hf : e.2.1 = false := by cases h' : e.2.1 <;> simp_all
      simp only [hf, Bool.false_eq_true, ite_false, fold_spec, Nat.zero_testBit, false_or]
      constructor
      · rintro ⟨t, _, heq⟩
        have hlt := Token.ctorIdx_lt t
        have : Token.all.length = 110 := rfl
        simp [eofBit] at heq; omega
      · intro h; cases h
  | some t =>
    simp only [optTokenIdx]
    have hneq : t.ctorIdx ≠ eofBit := by
      have := Token.ctorIdx_lt t
      have : Token.all.length = 110 := rfl
      simp [eofBit]; omega
    have hsplit_bit : (if e.2.1 = true then e.2.2.foldl (fun m t => m ||| (1 <<< t.ctorIdx)) 0 ||| (1 <<< eofBit)
        else e.2.2.foldl (fun m t => m ||| (1 <<< t.ctorIdx)) 0).testBit t.ctorIdx =
        (e.2.2.foldl (fun m t => m ||| (1 <<< t.ctorIdx)) 0).testBit t.ctorIdx := by
      split
      · simp only [Nat.testBit_or]
        have : (1 <<< eofBit).testBit t.ctorIdx = false := by
          cases hb : (1 <<< eofBit).testBit t.ctorIdx with
          | false => rfl
          | true => exact absurd (testBit_shiftLeft_eq hb) hneq
        simp [this]
      · rfl
    rw [hsplit_bit, fold_spec]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
    exact Iff.intro (fun h => (let ⟨u, hu, heq⟩ := h; (tok_inj (t := u) (u := t) heq) ▸ hu)) (fun ht => ⟨t, ht, rfl⟩)

theorem prodRedMask_spec (p : Production) (reduces : List (Production × Bool × List Token))
    (m0 : Nat) (i : Nat) :
    (reduces.foldl (fun m e => if e.1 == p then m ||| reduceEntryMask e else m) m0).testBit i = true ↔
    m0.testBit i = true ∨ ∃ e ∈ reduces, e.1 = p ∧ (reduceEntryMask e).testBit i = true := by
  induction reduces generalizing m0 with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons, ih]
    by_cases hp : e.1 = p
    · simp only [hp, beq_self_eq_true, ite_true, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro ((hm | he) | ⟨e', he', hp', hi'⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨e, .head _, hp, he⟩
        · exact Or.inr ⟨e', .tail _ he', hp', hi'⟩
      · rintro (hm | ⟨e', he', hp', hi'⟩)
        · exact Or.inl (Or.inl hm)
        · cases he' with
          | head => exact Or.inl (Or.inr hi')
          | tail _ he' => exact Or.inr ⟨e', he', hp', hi'⟩
    · simp only [show (e.1 == p) = false by simp [hp], Bool.false_eq_true, ite_false]
      constructor
      · rintro (hm | ⟨e', he', hp', hi'⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨e', .tail _ he', hp', hi'⟩
      · rintro (hm | ⟨e', he', hp', hi'⟩)
        · exact Or.inl hm
        · cases he' with
          | head => exact absurd hp' hp
          | tail _ he' => exact Or.inr ⟨e', he', hp', hi'⟩

private theorem checkReduces_disj (reduces : List (Production × Bool × List Token))
    (seen0 : Nat) (ok0 : Bool) :
    (reduces.foldl (fun (seen, ok) e =>
      let em := reduceEntryMask e
      (seen ||| em, ok && (seen &&& em == 0))) (seen0, ok0)).2 = true →
    ok0 = true ∧
    (∀ e ∈ reduces, ∀ i, (reduceEntryMask e).testBit i = true → seen0.testBit i = false) ∧
    (∀ (l r : List (Production × Bool × List Token)) (e : Production × Bool × List Token),
      reduces = l ++ e :: r → ∀ e' ∈ l, ∀ i,
        (reduceEntryMask e).testBit i = true → (reduceEntryMask e').testBit i = false) := by
  induction reduces generalizing seen0 ok0 with
  | nil => exact fun h => ⟨h, nofun, fun l _ _ hl => by cases l <;> cases hl⟩
  | cons e rest ih =>
    simp only [List.foldl_cons]
    intro hok
    obtain ⟨hpair, hfresh, hrest⟩ := ih _ _ hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hpair
    refine ⟨hpair.1, ?_, ?_⟩
    · intro e' he' i hi
      cases he' with
      | head =>
        have := congrArg (fun n => n.testBit i) hpair.2
        simp only [Nat.testBit_and, hi, Bool.and_true, Nat.zero_testBit] at this
        exact this
      | tail _ he' =>
        have := hfresh e' he' i hi
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1
    · intro l r e1 hl e' he' i hi
      cases l with
      | nil => cases he'
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        cases he' with
        | head =>
          have he1_mem : e1 ∈ tl ++ e1 :: r := by simp
          have := hfresh e1 he1_mem i hi
          simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
          exact this.2
        | tail _ he' => exact hrest tl r e1 rfl e' he' i hi

private theorem checkReduces_unique (reduces : List (Production × Bool × List Token))
    (seen0 : Nat) (ok0 : Bool)
    (hok : (reduces.foldl (fun (seen, ok) e =>
      let em := reduceEntryMask e
      (seen ||| em, ok && (seen &&& em == 0))) (seen0, ok0)).2 = true) :
    ∀ e1 e2, e1 ∈ reduces → e2 ∈ reduces → ∀ i,
      (reduceEntryMask e1).testBit i = true → (reduceEntryMask e2).testBit i = true →
      e1.1 = e2.1 := by
  have split_mem : ∀ {α : Type} {xs : List α} {x : α}, x ∈ xs → ∃ l r, xs = l ++ x :: r := by
    intro α xs x hx
    induction xs with
    | nil => cases hx
    | cons a as ih =>
      cases hx with
      | head => exact ⟨[], as, rfl⟩
      | tail _ hx =>
        obtain ⟨l, r, rfl⟩ := ih hx
        exact ⟨a :: l, r, rfl⟩
  have ⟨_, _, hdisj⟩ := checkReduces_disj reduces seen0 ok0 hok
  intro e1 e2 h1 h2 i hi1 hi2
  obtain ⟨l1, r1, rfl⟩ := split_mem h1
  have hmem2 : e2 ∈ l1 ∨ e2 = e1 ∨ e2 ∈ r1 := by
    simpa [List.mem_append] using h2
  rcases hmem2 with hl | rfl | hr
  · have := hdisj l1 r1 e1 rfl e2 hl i hi1; rw [hi2] at this; cases this
  · rfl
  · obtain ⟨l2, r2, hreq⟩ := split_mem hr
    have hsplit : l1 ++ e1 :: r1 = (l1 ++ e1 :: l2) ++ e2 :: r2 := by simp [hreq, List.append_assoc]
    have := hdisj (l1 ++ e1 :: l2) r2 e2 hsplit e1 (by simp) i hi2
    rw [hi1] at this; cases this

theorem row_shift_eq {st : State Token Nonterminal Production}
    (hsok : (shiftMaskOf st.shifts).2 = true)
    {t : Token} {to : Nat} (hmem : (t, to) ∈ st.shifts) :
    (actions.row st)[optTokenIdx (some t)]?.getD .refuse = .shift to := by
  have hlt : t.ctorIdx < actions.count + 1 := by
    have := Token.ctorIdx_lt t
    show t.ctorIdx < Token.all.length + 1; omega
  have huniq := (shiftMaskOf st.shifts |> fun _ => (shiftMask_fold_inv st.shifts 0 true).2.2) hsok
  have hneq_end : actions.count ≠ t.ctorIdx := by
    have := Token.ctorIdx_lt t
    show Token.all.length ≠ t.ctorIdx; omega
  unfold actions.row
  dsimp only
  simp only [optTokenIdx]
  have hbase_sz : (st.reduces.foldl (fun row (p, atEnd, tokens) =>
      let row := tokens.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce p)) row
      if atEnd then row.setIfInBounds actions.count (.reduce p) else row)
      (Array.replicate (actions.count + 1) Action.refuse)).size = actions.count + 1 := by
    have sz_inv : ∀ (rs : List (Production × Bool × List Token)) (arr : Array (Action Production)),
        (rs.foldl (fun row (p, atEnd, tokens) =>
          let row := tokens.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce p)) row
          if atEnd then row.setIfInBounds actions.count (.reduce p) else row) arr).size = arr.size := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons e rs ih =>
        intro arr
        simp only [List.foldl_cons]
        rw [ih]
        have inner : ∀ (ts : List Token) (a : Array (Action Production)),
            (ts.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce e.1)) a).size = a.size := by
          intro ts; induction ts with
          | nil => intro _; rfl
          | cons _ _ iht => intro _; simp [List.foldl_cons, iht, Array.size_setIfInBounds]
        cases e.2.1 <;> simp [Array.size_setIfInBounds, inner]
    rw [sz_inv, Array.size_replicate]
  have hhit : (st.shifts.foldl (fun row (t, to) => row.setIfInBounds t.ctorIdx (.shift to))
      (st.reduces.foldl (fun row (p, atEnd, tokens) =>
        let row := tokens.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce p)) row
        if atEnd then row.setIfInBounds actions.count (.reduce p) else row)
        (Array.replicate (actions.count + 1) Action.refuse)))[t.ctorIdx]? = some (.shift to) := by
    apply foldl_setIfInBounds_hit st.shifts _ (fun x => x.1.ctorIdx) (fun x => Action.shift x.2) t.ctorIdx (Action.shift to)
      (by rw [hbase_sz]; exact hlt)
    · exact ⟨(t, to), hmem, rfl, rfl⟩
    · intro y hy hfy
      have : y.1 = t := Token.ctorIdx_inj hfy
      congr 1
      exact huniq.2.2 t y.2 to (this ▸ hy) hmem
  split
  · rw [Array.getElem?_setIfInBounds, ite_eq_right (by omega), hhit]; rfl
  · rw [hhit]; rfl

theorem actions_count_eq : actions.count = eofBit := rfl

theorem optTokenIdx_lt_row (la : Option Token) : optTokenIdx la < actions.count + 1 := by
  rw [actions_count_eq]
  cases la with
  | none => show eofBit < eofBit + 1; exact Nat.lt_succ_self _
  | some t =>
    show t.ctorIdx < eofBit + 1
    exact Nat.lt_trans (Token.ctorIdx_lt t) (Nat.lt_succ_self _)

private theorem inner_red_size (q : Production) (ts : List Token) (a : Array (Action Production)) :
    (ts.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce q)) a).size = a.size := by
  induction ts generalizing a with
  | nil => rfl
  | cons _ _ iht =>
    rw [List.foldl_cons, iht, Array.size_setIfInBounds]

def redStepFn (row : Array (Action Production)) (e : Production × Bool × List Token) :
    Array (Action Production) :=
  let row := e.2.2.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce e.1)) row
  if e.2.1 then row.setIfInBounds actions.count (.reduce e.1) else row

private theorem redStepFn_size (arr : Array (Action Production)) (e : Production × Bool × List Token) :
    (redStepFn arr e).size = arr.size := by
  rcases e with ⟨q, atEnd, ts⟩
  unfold redStepFn
  dsimp only
  cases atEnd
  · exact inner_red_size q ts arr
  · rw [ite_eq_left rfl, Array.size_setIfInBounds, inner_red_size]

private theorem redStepFn_miss (arr : Array (Action Production)) (hd : Production × Bool × List Token)
    (la : Option Token) (hf : (reduceEntryMask hd).testBit (optTokenIdx la) = false) :
    (redStepFn arr hd)[optTokenIdx la]? = arr[optTokenIdx la]? := by
  rcases hd with ⟨q, atEnd, ts⟩
  unfold redStepFn
  dsimp only
  cases la with
  | none =>
    cases atEnd
    · exact foldl_setIfInBounds_miss ts arr Token.ctorIdx (fun _ => .reduce q) eofBit (fun t _ =>
        Nat.ne_of_lt (Token.ctorIdx_lt t))
    · have h := (reduceEntryMask_spec (q, true, ts) none).2 rfl
      rw [hf] at h
      exact Bool.noConfusion h
  | some t =>
    have hnm : t ∉ ts := fun hm => by
      have h := (reduceEntryMask_spec (q, atEnd, ts) (some t)).2 hm
      rw [hf] at h
      exact Bool.noConfusion h
    have hmiss : (ts.foldl (fun row u => row.setIfInBounds u.ctorIdx (.reduce q)) arr)[t.ctorIdx]? =
        arr[t.ctorIdx]? :=
      foldl_setIfInBounds_miss ts arr Token.ctorIdx (fun _ => .reduce q) t.ctorIdx (fun u hu heq =>
        hnm ((Token.ctorIdx_inj heq) ▸ hu))
    cases atEnd
    · exact hmiss
    · rw [ite_eq_left rfl, Array.getElem?_setIfInBounds,
        ite_eq_right (by rw [actions_count_eq]; exact Nat.ne_of_gt (Token.ctorIdx_lt t))]
      exact hmiss

private theorem redStepFn_hit (arr : Array (Action Production)) (hd : Production × Bool × List Token)
    (la : Option Token) (hsz : arr.size = actions.count + 1)
    (ht : (reduceEntryMask hd).testBit (optTokenIdx la) = true) :
    (redStepFn arr hd)[optTokenIdx la]? = some (.reduce hd.1) := by
  have hlt : optTokenIdx la < arr.size := by rw [hsz]; exact optTokenIdx_lt_row la
  have hspec := (reduceEntryMask_spec hd la).1 ht
  rcases hd with ⟨q, atEnd, ts⟩
  unfold redStepFn
  dsimp only at hspec ⊢
  cases la with
  | none =>
    cases atEnd
    · exact Bool.noConfusion hspec
    · dsimp only [optTokenIdx]
      rw [ite_eq_left rfl, Array.getElem?_setIfInBounds,
        ite_eq_left actions_count_eq,
        ite_eq_left (by rw [inner_red_size, hsz, actions_count_eq]; exact Nat.lt_succ_self _)]
  | some t =>
    have hhit : (ts.foldl (fun row u => row.setIfInBounds u.ctorIdx (.reduce q)) arr)[t.ctorIdx]? =
        some (.reduce q) :=
      foldl_setIfInBounds_hit ts arr Token.ctorIdx (fun _ => .reduce q) t.ctorIdx (.reduce q)
        hlt ⟨t, hspec, rfl, rfl⟩ (fun _ _ _ => rfl)
    cases atEnd
    · exact hhit
    · rw [ite_eq_left rfl, Array.getElem?_setIfInBounds,
        ite_eq_right (by rw [actions_count_eq]; exact Nat.ne_of_gt (Token.ctorIdx_lt t))]
      exact hhit

theorem red_fold_miss (rs : List (Production × Bool × List Token))
    (arr : Array (Action Production)) (la : Option Token)
    (hall : ∀ e' ∈ rs, (reduceEntryMask e').testBit (optTokenIdx la) = false) :
    (rs.foldl redStepFn arr)[optTokenIdx la]? = arr[optTokenIdx la]? := by
  induction rs generalizing arr with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.foldl_cons,
      ih (redStepFn arr hd) (fun e' he' => hall e' (.tail _ he')),
      redStepFn_miss arr hd la (hall hd (.head _))]

private theorem red_fold_hit (rs : List (Production × Bool × List Token))
    (arr : Array (Action Production)) (p : Production) (la : Option Token)
    (hsz : arr.size = actions.count + 1)
    (hex : ∃ e' ∈ rs, e'.1 = p ∧ (reduceEntryMask e').testBit (optTokenIdx la) = true)
    (hall : ∀ e' ∈ rs, (reduceEntryMask e').testBit (optTokenIdx la) = true → e'.1 = p) :
    (rs.foldl redStepFn arr)[optTokenIdx la]? = some (.reduce p) := by
  induction rs generalizing arr with
  | nil =>
    obtain ⟨_, hm, _⟩ := hex
    nomatch hm
  | cons hd tl ih =>
    rw [List.foldl_cons]
    have hsz2 : (redStepFn arr hd).size = actions.count + 1 := (redStepFn_size arr hd).trans hsz
    by_cases htl : ∃ e' ∈ tl, (reduceEntryMask e').testBit (optTokenIdx la) = true
    · obtain ⟨e', he', hb'⟩ := htl
      exact ih (redStepFn arr hd) hsz2
        ⟨e', he', hall e' (.tail _ he') hb', hb'⟩
        (fun e'' he'' => hall e'' (.tail _ he''))
    · have htl_f : ∀ e' ∈ tl, (reduceEntryMask e').testBit (optTokenIdx la) = false := fun e' he' =>
        Bool.eq_false_iff.2 fun hb => htl ⟨e', he', hb⟩
      rw [red_fold_miss tl (redStepFn arr hd) la htl_f]
      obtain ⟨e', he', hp', hb'⟩ := hex
      cases he' with
      | head => rw [redStepFn_hit arr hd la hsz hb', hp']
      | tail _ he' => exact absurd ⟨e', he', hb'⟩ htl

theorem row_reduce_eq {st : State Token Nonterminal Production}
    (_hsok : (shiftMaskOf st.shifts).2 = true)
    (hrok : checkReduces (shiftMaskOf st.shifts).1 st.isEnd st.reduces = true)
    {p : Production} {la : Option Token}
    (hpm : (prodRedMask p st.reduces).testBit (optTokenIdx la) = true) :
    (actions.row st)[optTokenIdx la]?.getD .refuse = .reduce p := by
  unfold prodRedMask at hpm
  rw [prodRedMask_spec] at hpm
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hpm
  obtain ⟨ent, he_mem, he_p, he_bit⟩ := hpm
  unfold checkReduces at hrok
  dsimp only at hrok
  let initSeen := if st.isEnd then (shiftMaskOf st.shifts).1 ||| (1 <<< eofBit) else (shiftMaskOf st.shifts).1
  have hdisj := checkReduces_disj st.reduces initSeen true hrok
  have huniq := checkReduces_unique st.reduces initSeen true hrok
  have hnot_init : initSeen.testBit (optTokenIdx la) = false :=
    hdisj.2.1 ent he_mem (optTokenIdx la) he_bit
  have hnot_shift : ∀ t to, (t, to) ∈ st.shifts → t.ctorIdx ≠ optTokenIdx la := by
    intro t to hm heq
    have hsbit : (shiftMaskOf st.shifts).1.testBit (optTokenIdx la) = true := by
      have h1 := (shiftMask_fold_inv st.shifts 0 true).2.1 t to hm
      rwa [heq] at h1
    cases hend : st.isEnd
    · change (if st.isEnd then (shiftMaskOf st.shifts).1 ||| (1 <<< eofBit) else (shiftMaskOf st.shifts).1).testBit (optTokenIdx la) = false at hnot_init
      rw [hend, ite_eq_right Bool.false_ne_true, hsbit] at hnot_init
      exact Bool.noConfusion hnot_init
    · change (if st.isEnd then (shiftMaskOf st.shifts).1 ||| (1 <<< eofBit) else (shiftMaskOf st.shifts).1).testBit (optTokenIdx la) = false at hnot_init
      rw [hend, ite_eq_left rfl, Nat.testBit_or, hsbit, Bool.true_or] at hnot_init
      exact Bool.noConfusion hnot_init
  have hnot_end : st.isEnd = true → actions.count ≠ optTokenIdx la := by
    intro hend heq
    rw [actions_count_eq] at heq
    change (if st.isEnd then (shiftMaskOf st.shifts).1 ||| (1 <<< eofBit) else (shiftMaskOf st.shifts).1).testBit (optTokenIdx la) = false at hnot_init
    rw [hend, ite_eq_left rfl, ← heq, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow_self, Bool.or_true] at hnot_init
    exact Bool.noConfusion hnot_init
  have hred_eq : (st.reduces.foldl redStepFn (Array.replicate (actions.count + 1) Action.refuse))[optTokenIdx la]? = some (.reduce p) :=
    red_fold_hit st.reduces _ p la (Array.size_replicate ..)
      ⟨ent, he_mem, he_p, he_bit⟩
      (fun e' he' hb' => (huniq e' ent he' he_mem (optTokenIdx la) hb' he_bit).trans he_p)
  have hsh_miss := foldl_setIfInBounds_miss st.shifts
    (st.reduces.foldl redStepFn (Array.replicate (actions.count + 1) Action.refuse))
    (fun x => x.1.ctorIdx) (fun x => Action.shift x.2)
    (optTokenIdx la) (fun x hx => hnot_shift x.1 x.2 hx)
  unfold actions.row
  dsimp only
  have hred_fn : (fun row (x : Production × Bool × List Token) =>
      if x.2.1 = true then
        (x.2.2.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce x.1)) row).setIfInBounds
          actions.count (.reduce x.1)
      else x.2.2.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce x.1)) row) = redStepFn := rfl
  rw [hred_fn]
  cases hend : st.isEnd
  · rw [ite_eq_right Bool.false_ne_true, hsh_miss, hred_eq]; rfl
  · rw [ite_eq_left rfl, Array.getElem?_setIfInBounds, ite_eq_right (hnot_end hend), hsh_miss, hred_eq]; rfl

theorem row_accept_eq {st : State Token Nonterminal Production} (hend : st.isEnd = true) :
    (actions.row st)[optTokenIdx none]?.getD .refuse = .accept := by
  unfold actions.row
  dsimp only
  have hcnt : actions.count = eofBit := rfl
  rw [ite_eq_left hend, Array.getElem?_setIfInBounds]
  have hsz : (st.shifts.foldl (fun row (t, to) => row.setIfInBounds t.ctorIdx (.shift to))
      (st.reduces.foldl (fun row (p, atEnd, tokens) =>
        let row := tokens.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce p)) row
        if atEnd then row.setIfInBounds actions.count (.reduce p) else row)
      (Array.replicate (actions.count + 1) Action.refuse))).size = actions.count + 1 := by
    have sh_sz : ∀ (ss : List (Token × Nat)) (a : Array (Action Production)),
        (ss.foldl (fun row (t, to) => row.setIfInBounds t.ctorIdx (.shift to)) a).size = a.size := by
      intro ss; induction ss with
      | nil => intro _; rfl
      | cons _ _ ih => intro _; simp [List.foldl_cons, ih, Array.size_setIfInBounds]
    have red_sz : ∀ (rs : List (Production × Bool × List Token)) (a : Array (Action Production)),
        (rs.foldl (fun row (p, atEnd, tokens) =>
          let row := tokens.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce p)) row
          if atEnd then row.setIfInBounds actions.count (.reduce p) else row) a).size = a.size := by
      intro rs; induction rs with
      | nil => intro _; rfl
      | cons e _ ih =>
        intro a; simp only [List.foldl_cons]; rw [ih]
        have inner : ∀ (ts : List Token) (a : Array (Action Production)),
            (ts.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce e.1)) a).size = a.size := by
          intro ts; induction ts with
          | nil => intro _; rfl
          | cons _ _ iht => intro _; simp [List.foldl_cons, iht, Array.size_setIfInBounds]
        cases e.2.1 <;> simp [Array.size_setIfInBounds, inner]
    rw [sh_sz, red_sz, Array.size_replicate]
  rw [show optTokenIdx none = actions.count from hcnt.symm, ite_eq_left rfl]
  simp [hsz]

private theorem check_start_and_accept :
    (prodsOf .translation_unit).all (fun p => maskSub (1 <<< eofBit) (itemMask 0 p 0)) = true ∧
    (afterOf 0 .translation_unit = some 1 ∧ actionOf 1 none = .accept) := by
  refine ⟨rfl, ?_, ?_⟩
  · have hs : Gen.states[0]? = some (Gen.states[0]'(by rw [wgsl_states_len]; omega)) :=
      List.getElem?_eq_getElem (by rw [wgsl_states_len]; omega)
    rw [afterOf_eq_lookup hs]; rfl
  · have hs : Gen.states[1]? = some (Gen.states[1]'(by rw [wgsl_states_len]; omega)) :=
      List.getElem?_eq_getElem (by rw [wgsl_states_len]; omega)
    rw [actionOf_eq_row hs]
    exact row_accept_eq rfl

/-- Unconditional LALR(1) completeness certificate for WGSL's 524-state parser table `Gen.states`. -/
private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)} {a : α} {b : β}
    (h : xs.lookup a = some b) : (a, b) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons x xs ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h
      have h1 : a = x.1 := eq_of_beq heq
      cases x; subst h1 h; exact .head _
    · exact .tail _ (ih h)

private def wgsl_table_valid :
    LRTableValid grammar .translation_unit actionOf afterOf isNullable
      (fun B t => (firstMask B).testBit t.ctorIdx = true) where
  items s p k la := s < 524 ∧ (itemMask s p k).testBit (optTokenIdx la) = true
  isNull_sound := wgsl_isNull_sound
  first_sound := wgsl_first_sound
  start_items := by
    intro p hp
    have hmem : p ∈ prodsOf .translation_unit := hp ▸ prodsOf_complete p
    have hsub := (List.all_eq_true.1 check_start_and_accept.1) p hmem
    exact ⟨by omega, testBit_of_maskSub hsub (by simp [optTokenIdx])⟩
  accept_ready := ⟨1, check_start_and_accept.2⟩
  closure := by
    intro s p k la B q la' ⟨hlt, hit⟩ hsym hq hfirst
    have hst : Gen.states[s]? = some (Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)) := by
      simp [hlt, wgsl_states_len]
    let st := Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)
    have hok := wgsl_states_ok s st hst
    simp only [checkOneState, Bool.and_eq_true] at hok
    obtain ⟨_, hall⟩ := hok
    cases hget : certTree.get s with
    | none => simp [itemMask, hget] at hit
    | some lst =>
      rw [hget] at hall
      cases hfind : lst.find? (fun e => e.1 == p && e.2.1 == k) with
      | none => simp [itemMask, hget, hfind] at hit
      | some entry =>
        obtain ⟨p', k', mask⟩ := entry
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨hp_eq, hk_eq⟩ := hpred
        subst hp_eq hk_eq
        have hchk := (List.all_eq_true.1 hall) (p', k', mask) hmem
        simp only [itemMask, hget, hfind] at hit
        unfold checkItem at hchk
        have hsym' : (Production.right p')[k']? = some (.list B) := hsym
        simp only [hsym'] at hchk
        cases haf : st.after.lookup B with
        | none => simp [haf] at hchk
        | some s' =>
          simp only [haf, Bool.and_eq_true] at hchk
          have hq_mem : q ∈ prodsOf B := hq ▸ prodsOf_complete q
          have hsub := (List.all_eq_true.1 hchk.2) q hq_mem
          exact ⟨hlt, testBit_of_maskSub hsub (firstDropMask_sound hfirst hit)⟩
  shift := by
    intro s p k la t ⟨hlt, hit⟩ hsym
    have hst : Gen.states[s]? = some (Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)) := by
      simp [hlt, wgsl_states_len]
    let st := Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)
    have hok := wgsl_states_ok s st hst
    simp only [checkOneState, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hsok, _⟩, _⟩, hall⟩ := hok
    cases hget : certTree.get s with
    | none => simp [itemMask, hget] at hit
    | some lst =>
      rw [hget] at hall
      cases hfind : lst.find? (fun e => e.1 == p && e.2.1 == k) with
      | none => simp [itemMask, hget, hfind] at hit
      | some entry =>
        obtain ⟨p', k', mask⟩ := entry
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨hp_eq, hk_eq⟩ := hpred
        subst hp_eq hk_eq
        have hchk := (List.all_eq_true.1 hall) (p', k', mask) hmem
        simp only [itemMask, hget, hfind] at hit
        unfold checkItem at hchk
        have hsym' : (Production.right p')[k']? = some (.token t) := hsym
        simp only [hsym'] at hchk
        cases hsh : st.shifts.lookup t with
        | none => simp [hsh] at hchk
        | some s' =>
          simp only [hsh, Bool.and_eq_true, decide_eq_true_eq] at hchk
          refine ⟨s', ?_, ⟨hchk.1, testBit_of_maskSub hchk.2 hit⟩⟩
          rw [actionOf_eq_row hst]
          exact row_shift_eq hsok (mem_of_lookup_eq_some hsh)
  goto := by
    intro s p k la B ⟨hlt, hit⟩ hsym
    have hst : Gen.states[s]? = some (Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)) := by
      simp [hlt, wgsl_states_len]
    let st := Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)
    have hok := wgsl_states_ok s st hst
    simp only [checkOneState, Bool.and_eq_true] at hok
    obtain ⟨_, hall⟩ := hok
    cases hget : certTree.get s with
    | none => simp [itemMask, hget] at hit
    | some lst =>
      rw [hget] at hall
      cases hfind : lst.find? (fun e => e.1 == p && e.2.1 == k) with
      | none => simp [itemMask, hget, hfind] at hit
      | some entry =>
        obtain ⟨p', k', mask⟩ := entry
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨hp_eq, hk_eq⟩ := hpred
        subst hp_eq hk_eq
        have hchk := (List.all_eq_true.1 hall) (p', k', mask) hmem
        simp only [itemMask, hget, hfind] at hit
        unfold checkItem at hchk
        have hsym' : (Production.right p')[k']? = some (.list B) := hsym
        simp only [hsym'] at hchk
        cases haf : st.after.lookup B with
        | none => simp [haf] at hchk
        | some s' =>
          simp only [haf, Bool.and_eq_true, decide_eq_true_eq] at hchk
          refine ⟨s', ?_, ⟨hchk.1.1, testBit_of_maskSub hchk.1.2 hit⟩⟩
          rw [afterOf_eq_lookup hst]
          exact haf
  reduce := by
    intro s p k la ⟨hlt, hit⟩ hk
    have hst : Gen.states[s]? = some (Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)) := by
      simp [hlt, wgsl_states_len]
    let st := Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)
    have hok := wgsl_states_ok s st hst
    simp only [checkOneState, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hsok, _⟩, hrok⟩, hall⟩ := hok
    cases hget : certTree.get s with
    | none => simp [itemMask, hget] at hit
    | some lst =>
      rw [hget] at hall
      cases hfind : lst.find? (fun e => e.1 == p && e.2.1 == k) with
      | none => simp [itemMask, hget, hfind] at hit
      | some entry =>
        obtain ⟨p', k', mask⟩ := entry
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨hp_eq, hk_eq⟩ := hpred
        subst hp_eq hk_eq
        have hchk := (List.all_eq_true.1 hall) (p', k', mask) hmem
        simp only [itemMask, hget, hfind] at hit
        unfold checkItem at hchk
        have hnone : (Production.right p')[k']? = none := by
          rw [List.getElem?_eq_none]; have : (Production.right p').length = k' := hk.symm; omega
        simp only [hnone, Bool.and_eq_true] at hchk
        rw [actionOf_eq_row hst]
        exact row_reduce_eq hsok hrok (testBit_of_maskSub hchk.2 hit)


private theorem wgsl_table_nonempty :
    Nonempty (LRTableValid grammar .translation_unit actionOf afterOf isNullable
      (fun B t => (firstMask B).testBit t.ctorIdx = true)) :=
  ⟨wgsl_table_valid⟩

theorem wgsl_listDriver_parse_complete {tree : SyntaxTree}
    (hderives : Derives grammar (.list .translation_unit) tree) :
    (listDriver grammar .translation_unit actionOf afterOf).parse (treeSteps tree) tree.leaves = .ok tree := by
  obtain ⟨V⟩ := wgsl_table_nonempty
  exact listDriver_parse_complete V hderives

end Shaders.Wgsl
