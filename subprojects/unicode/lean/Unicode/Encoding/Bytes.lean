import Unicode.Encoding.Laws

/-!
# Encoding schemes give the same text again (chapter 3, §3.10)

Code units that are written as the bytes of a scheme are read from them again, for every string of a form, whether it is well-formed or not (`parse_serialize`): in both orders, with a byte order mark and without one. Without one the text may not begin with what looks like one, which is why §3.10/requirement-6 warns of it.
-/

namespace Unicode

namespace EncodingForm

/-- The bytes of a unit are that unit again. -/
theorem parse_bytesOf (form : EncodingForm) (order : ByteOrder) {unit : Nat} (h : form.isString [unit] = true) (rest : List Nat) :
    form.parse order (order.arrange (form.bytesOf unit) ++ rest) = ((unit :: (form.parse order rest).1), (form.parse order rest).2) := by
  have hu : unit < form.unitCount := by rw [isString, List.all_cons, List.all_nil, Bool.and_true, Nat.blt_eq] at h; exact h
  cases form with
  | utf8 => cases order <;> (simp only [parse]; rfl)
  | utf16 =>
    rw [unitCount] at hu
    cases order <;> simp only [bytesOf, ByteOrder.arrange, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, parse, List.foldl_cons, List.foldl_nil, Prod.mk.injEq, List.cons.injEq, and_true] <;> omega
  | utf32 =>
    rw [unitCount] at hu
    cases order <;> simp only [bytesOf, ByteOrder.arrange, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, parse, List.foldl_cons, List.foldl_nil, Prod.mk.injEq, List.cons.injEq, and_true] <;> omega

theorem parse_serialize (form : EncodingForm) (order : ByteOrder) : ∀ {units : List Nat}, form.isString units = true → form.parse order (form.serialize order units) = (units, 0)
  | [], _ => by cases form <;> simp [serialize, parse]
  | unit :: units, h => by
    rw [isString, List.all_cons, Bool.and_eq_true] at h
    rw [serialize, List.flatMap_cons, form.parse_bytesOf order (by rw [isString, List.all_cons, List.all_nil, Bool.and_true]; exact h.1)]
    have := form.parse_serialize order (units := units) h.2
    rw [serialize] at this
    rw [this]

end EncodingForm

namespace EncodingScheme

/-- spec 061 FR15, FR20: D95 to D101, §3.10/prose-4, §3.10/prose-7, §3.10/prose-10, §3.10/prose-13, §3.10/prose-18, §3.10/prose-21 and §3.10/prose-24: what a scheme with an order in its name has written is read as the same code units, whatever these are; U+FEFF at the beginning stays a part of them (§3.10/prose-9). [Unicode Standard: 3.10/prose-9] -/
theorem parse_serialize {scheme : EncodingScheme} {order : ByteOrder} (ho : scheme.order? = some order) {units : List Nat} (h : scheme.form.isString units = true) :
    scheme.parse (scheme.serialize units) = (units, 0) := by
  rw [parse, serialize, ho]
  exact scheme.form.parse_serialize order h

/-- spec 061 FR15, FR20: D98 and D101, §3.10/prose-15 and §3.10/prose-26: with a byte order mark, UTF-16 and UTF-32 are read right in either order, whatever somebody believes the order to be, and the mark is no part of the text. [Unicode Standard: 3.10/prose-15/1 to 3, prose-26/1 to 3] -/
theorem parse_serialize_marked {scheme : EncodingScheme} (ho : scheme.order? = none) (order believed : ByteOrder) {units : List Nat} (h : scheme.form.isString units = true) :
    scheme.parse (scheme.serialize units order true) believed = (units, 0) := by
  have key := scheme.form.parse_serialize order h
  cases scheme <;> first | cases ho | skip
  all_goals
    cases order <;> exact key

/-- spec 061 FR15, FR20: §3.10/requirement-2, §3.10/requirement-3 and §3.10/requirement-6: without a mark the order has to be known, or is big-endian; and the text must not begin with a unit whose bytes are a mark. -/
theorem parse_serialize_unmarked {scheme : EncodingScheme} (order : ByteOrder) {units : List Nat} (h : scheme.form.isString units = true) (hm : scheme.markedOrder? (scheme.serialize units order) = none) :
    scheme.parse (scheme.serialize units order) order = (units, 0) := by
  rw [parse, hm]
  rw [serialize]
  cases ho : scheme.order? with
  | some own => exact scheme.form.parse_serialize own h
  | none => exact scheme.form.parse_serialize order h

end EncodingScheme

end Unicode
