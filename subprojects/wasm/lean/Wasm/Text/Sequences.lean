import Wasm.Text.Blocks

/-!
# Instructions one behind the other

`Seq` is between the grammar and the reader: it has the nodes of a text from left to right, as the reader takes them, and a folded instruction in its own order, where the grammar writes it out first and derives that (spec 016 FR2).
-/

namespace Wasm.Text

variable {I : Around} {J J' : IdCtxt} {ns ms rest : List Node} {name : Option Name}

/-! ## The relation -/

/-- The label of a block once more, or nothing: "if id'? = eps \\/ id'? = id?". -/
inductive Again : Option Name → List Node → Prop where
  | none {name : Option Name} : Again name []
  | some {t : Token} {nm : Name} : t.kind = .id nm → Again (some nm) [.atom t]

/-- What stands behind the label of a block, and what the block is so far. -/
inductive Head (J : IdCtxt) : String → List Node → Form → Prop where
  | block {hd : List Node} {bt : BlockType} : Spec.Tblocktype_ J (wordsOf hd) bt → Head J "block" hd (.last (.BLOCK bt))
  | loop {hd : List Node} {bt : BlockType} : Spec.Tblocktype_ J (wordsOf hd) bt → Head J "loop" hd (.last (.LOOP bt))
  | if_ {hd : List Node} {bt : BlockType} : Spec.Tblocktype_ J (wordsOf hd) bt → Head J "if" hd (.first bt)
  | try_ {hd : List Node} {bt : BlockType} : Spec.Tblocktype_ J (wordsOf hd) bt → Head J "try" hd (.tried bt)
  | table {hd cl : List Node} {bt : BlockType} {cs : List Catch} : Spec.Tblocktype_ J (wordsOf hd) bt → Clauses J (wordsOf cl) cs → Head J "try_table" (hd ++ cl) (.last (.TRY_TABLE bt cs))

mutual
/-- Instructions, one behind the other. -/
inductive Seq : IdCtxt → List Node → List Instr → Prop where
  | nil {J : IdCtxt} : Seq J [] []
  | plain {J : IdCtxt} {t : Token} {ms ns : List Node} {i : Instr} {is : List Instr} : t.isWord = true → Found J (t.text :: wordsOf ms) i → Seq J ns is → Seq J (.atom t :: (ms ++ ns)) (i :: is)
  | block {J J' : IdCtxt} {t : Token} {lab hd body tail ns : List Node} {name : Option Name} {form : Form} {is js : List Instr} {i : Instr} : t.isWord = true → Spec.Tlabel_ J (wordsOf lab) (name, J') → Head J t.text hd form →
      Seq J' body is → Tail J J' name form is tail i → Seq J ns js → Seq J (.atom t :: (lab ++ (hd ++ (body ++ (tail ++ ns))))) (i :: js)
  | folded {J : IdCtxt} {source : List Char} {inside ns : List Node} {is js : List Instr} : Fold J inside is → Seq J ns js → Seq J (.list source inside :: ns) (is ++ js)
/-- What follows the first instructions `is` of a block, up to its end: `J'` is the context in it. -/
inductive Tail : (J J' : IdCtxt) → Option Name → Form → (is : List Instr) → List Node → Instr → Prop where
  | end_ {J J' : IdCtxt} {name : Option Name} {form : Form} {is : List Instr} {t : Token} {lab : List Node} : t.isWord = true → t.text = "end" → Again name lab → Tail J J' name form is (.atom t :: lab) (form.close is)
  | else_ {J J' : IdCtxt} {name : Option Name} {form next : Form} {is js : List Instr} {t : Token} {lab body tail : List Node} {i : Instr} : t.isWord = true → t.text = "else" → Again name lab → form.withElse is = some next →
      Seq J' body js → Tail J J' name next js tail i → Tail J J' name form is (.atom t :: (lab ++ (body ++ tail))) i
  | catch_ {J J' : IdCtxt} {name : Option Name} {form : Form} {next : TagIdx → Form} {is js : List Instr} {t u : Token} {x : TagIdx} {lab body tail : List Node} {i : Instr} : t.isWord = true → t.text = "catch" → Again name lab →
      Indexed J .tagidx [u.text] x → form.withCatch is = some next → Seq J' body js → Tail J J' name (next x) js tail i → Tail J J' name form is (.atom t :: (lab ++ (.atom u :: (body ++ tail)))) i
  | catchAll {J J' : IdCtxt} {name : Option Name} {form next : Form} {is js : List Instr} {t : Token} {lab body tail : List Node} {i : Instr} : t.isWord = true → t.text = "catch_all" → Again name lab → form.withCatchAll is = some next →
      Seq J' body js → Tail J J' name next js tail i → Tail J J' name form is (.atom t :: (lab ++ (body ++ tail))) i
  | delegate {J J' : IdCtxt} {name : Option Name} {form : Form} {next : LabelIdx → Instr} {is : List Instr} {t u : Token} {l : LabelIdx} {lab : List Node} : t.isWord = true → t.text = "delegate" → Again name lab →
      Indexed J .labelidx [u.text] l → form.withDelegate is = some next → Tail J J' name form is (.atom t :: (lab ++ [.atom u])) (next l)
/-- What is in the brackets of a folded instruction. -/
inductive Fold : IdCtxt → List Node → List Instr → Prop where
  | plain {J : IdCtxt} {t : Token} {ms ns : List Node} {i : Instr} {is : List Instr} : t.isWord = true → Found J (t.text :: wordsOf ms) i → Seq J ns is → Fold J (.atom t :: (ms ++ ns)) (is ++ [i])
  | block {J J' : IdCtxt} {t : Token} {lab hd body : List Node} {name : Option Name} {form : Form} {is : List Instr} : t.isWord = true → t.text ≠ "if" → t.text ≠ "try" → Spec.Tlabel_ J (wordsOf lab) (name, J') → Head J t.text hd form →
      Seq J' body is → Fold J (.atom t :: (lab ++ (hd ++ body))) [form.close is]
  | if_ {J J' : IdCtxt} {t u : Token} {source : List Char} {lab hd before first : List Node} {name : Option Name} {bt : BlockType} {is js : List Instr} : t.isWord = true → t.text = "if" → Spec.Tlabel_ J (wordsOf lab) (name, J') →
      Spec.Tblocktype_ J (wordsOf hd) bt → Conditions J before is → u.text = "then" → Seq J' first js → Fold J (.atom t :: (lab ++ (hd ++ (before ++ [.list source (.atom u :: first)])))) (is ++ [.IF_ELSE bt js []])
  | ifElse {J J' : IdCtxt} {t u v : Token} {source source' : List Char} {lab hd before first second : List Node} {name : Option Name} {bt : BlockType} {is js ks : List Instr} : t.isWord = true → t.text = "if" →
      Spec.Tlabel_ J (wordsOf lab) (name, J') → Spec.Tblocktype_ J (wordsOf hd) bt → Conditions J before is → u.text = "then" → Seq J' first js → v.text = "else" → Seq J' second ks →
      Fold J (.atom t :: (lab ++ (hd ++ (before ++ [.list source (.atom u :: first), .list source' (.atom v :: second)])))) (is ++ [.IF_ELSE bt js ks])
  | try_ {J J' : IdCtxt} {t u : Token} {source : List Char} {lab hd body clauses : List Node} {name : Option Name} {bt : BlockType} {is : List Instr} {cs : List Clause} : t.isWord = true → t.text = "try" → Spec.Tlabel_ J (wordsOf lab) (name, J') →
      Spec.Tblocktype_ J (wordsOf hd) bt → u.text = "do" → Seq J' body is → Caught J J' clauses cs → Fold J (.atom t :: (lab ++ (hd ++ (.list source (.atom u :: body) :: clauses)))) [.TRY bt is cs]
  | delegate {J J' : IdCtxt} {t u v w : Token} {source source' : List Char} {lab hd body : List Node} {name : Option Name} {bt : BlockType} {is : List Instr} {l : LabelIdx} : t.isWord = true → t.text = "try" → Spec.Tlabel_ J (wordsOf lab) (name, J') →
      Spec.Tblocktype_ J (wordsOf hd) bt → u.text = "do" → Seq J' body is → v.text = "delegate" → Indexed J .labelidx [w.text] l →
      Fold J (.atom t :: (lab ++ (hd ++ [.list source (.atom u :: body), .list source' [.atom v, .atom w]]))) [.TRY_DELEGATE bt is l]
/-- The folded instructions in front of `(then …)`. -/
inductive Conditions : IdCtxt → List Node → List Instr → Prop where
  | nil {J : IdCtxt} : Conditions J [] []
  | cons {J : IdCtxt} {source : List Char} {inside ns : List Node} {is js : List Instr} : Fold J inside is → Conditions J ns js → Conditions J (.list source inside :: ns) (is ++ js)
/-- The clauses of a folded `try`. -/
inductive Caught : (J J' : IdCtxt) → List Node → List Clause → Prop where
  | nil {J J' : IdCtxt} : Caught J J' [] []
  | catch_ {J J' : IdCtxt} {source : List Char} {t u : Token} {x : TagIdx} {body ns : List Node} {is : List Instr} {cs : List Clause} : t.text = "catch" → Indexed J .tagidx [u.text] x → Seq J' body is → Caught J J' ns cs →
      Caught J J' (.list source (.atom t :: .atom u :: body) :: ns) (.CATCH x is :: cs)
  | catchAll {J J' : IdCtxt} {source : List Char} {t : Token} {body : List Node} {is : List Instr} : t.text = "catch_all" → Seq J' body is → Caught J J' [.list source (.atom t :: body)] [.CATCH_ALL is]
end

/-! ## What can begin an instruction -/

/-- The words that begin, divide and end blocks. -/
def structure_ : List String := ["block", "loop", "if", "try_table", "try", "end", "else", "catch", "catch_all", "delegate"]

/-- Whether a word is no operand of an instruction in front of it. -/
def isNext (w : String) : Bool := (nat? w.toList).isNone && !isNumber w.toList && (behind? "offset=" w).isNone && (behind? "align=" w).isNone

/-- Whether a word is a keyword that stands for itself. -/
def isCalm (w : String) : Bool := isNext w && !structure_.contains w && !isBlockWord w && !["type", "param", "result", "then", "catch_ref", "catch_all_ref", "do", "(", ")"].contains w

theorem structure_next : ∀ w ∈ structure_, isNext w = true := by decide +kernel
theorem rows_calm : (plainRows.all fun p => isCalm p.1) = true := by decide +kernel
theorem hand_calm : ∀ w ∈ keywordsByHand, isCalm w = true := by decide +kernel

/-- No keyword of a plain instruction begins, divides or ends a block, or can be an operand. -/
theorem Found.calm {w : String} {us : List String} {v : Instr} (h : Found J (w :: us) v) : isCalm w = true := by
  generalize e : w :: us = ws at h
  cases h with
  | row r _ => cases e; exact List.all_eq_true.mp rows_calm _ (row_mem r)
  | hand d => cases e; exact hand_calm _ d.keyword

end Wasm.Text
