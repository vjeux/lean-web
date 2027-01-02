import Crypto.Cms.Enveloped

/-!
# What is encrypted for a reader is what the reader gets

Each cipher for contents gives back what it encrypted, each wrap the key that it wrapped, and encrypted data its content (spec 063 FR20).
-/

namespace Crypto

theorem Cbc.size_encrypt {B : Type} [BlockType B] {cipher : CipherOn B} {iv : B} {plaintext ciphertext : ByteArray} (h : encrypt cipher iv plaintext = some ciphertext) : ciphertext.size = plaintext.size := by
  unfold encrypt at h
  split at h
  · next whole =>
    simp only [Option.some.injEq] at h
    rw [← h, size_encryptBlocks, ByteArray.size_empty, Nat.zero_add, div_mul_size whole]
  · simp at h

/-- A byte with its parity stays as it is. -/
theorem Des.oddParity_oddParity (b : UInt8) : oddParity (oddParity b) = oddParity b := by
  have all : ∀ n : Fin 256, oddParity (oddParity (UInt8.ofNat n.val)) = oddParity (UInt8.ofNat n.val) := by decide +kernel
  have own := all ⟨b.toNat, b.toNat_lt⟩
  simpa using own

/-! ## Key wrap with Triple DES and with RC2 (RFC 3217) -/

namespace TripleDesWrap

@[simp] theorem size_reverse (bytes : ByteArray) : (reverse bytes).size = bytes.size := size_tabulate _ _

theorem reverse_reverse (bytes : ByteArray) : reverse (reverse bytes) = bytes := by
  refine ext_getElem! (by simp) fun i h => ?_
  simp only [size_reverse] at h
  rw [reverse, getElem!_tabulate _ (by simpa using h), size_reverse, reverse, getElem!_tabulate _ (by omega)]
  congr 1
  omega

theorem size_checksum (key : ByteArray) : (checksum key).size = 8 := by
  have := Hash.sha1.size_digest key
  simp only [checksum, ByteArray.size_extract, this]
  rfl

/-- The text in whole blocks that was wrapped comes back (RFC 3217, 3.1 and 3.2, and 4.1 and 4.2). -/
theorem unwrapText_wrapText {kek : CipherOn UInt64} {iv : UInt64} {text wrapped : ByteArray} (one : 8 ≤ text.size) (h : wrapText kek iv text = some wrapped) : unwrapText kek wrapped = some text := by
  simp only [wrapText, bind, Option.bind_eq_some_iff] at h
  obtain ⟨temp1, first, second⟩ := h
  have size1 := Cbc.size_encrypt first
  have size2 := Cbc.size_encrypt second
  simp only [ByteArray.size_append, size_checksum, size_reverse, size_push64BE, ByteArray.size_empty] at size1 size2
  have back := Cbc.decrypt_encrypt second
  have inner := Cbc.decrypt_encrypt first
  have vector : read64BE (push64BE .empty iv ++ temp1) 0 = iv := by rw [read64BE_append_left (by simp), read64BE_push64BE]
  have rest : (push64BE .empty iv ++ temp1).extract 8 (push64BE .empty iv ++ temp1).size = temp1 :=
    ByteArray.extract_append_eq_right (by simp) (by simp)
  have front : (text ++ checksum text).extract 0 ((text ++ checksum text).size - 8) = text :=
    ByteArray.extract_append_eq_left (by simp [size_checksum])
  have tail : (text ++ checksum text).extract ((text ++ checksum text).size - 8) (text ++ checksum text).size = checksum text :=
    ByteArray.extract_append_eq_right (by simp [size_checksum]) (by simp)
  have large : ¬wrapped.size < 24 := by omega
  simp only [unwrapText, bind, large, ite_false, Option.bind_some, back, reverse_reverse, vector, rest, inner, front, tail, ite_true]

/-- A key with its parity comes back as it is with it (RFC 3217, 3.1, step 1, and 3.2, step 8). -/
theorem unwrap_wrap {kek : CipherOn UInt64} {iv : UInt64} {key wrapped : ByteArray} (h : wrap kek iv key = some wrapped) : unwrap kek wrapped = some (tabulate 24 fun i => Des.oddParity key[i]!) := by
  unfold wrap at h
  split at h
  · have text := unwrapText_wrapText (by simp) h
    have size : wrapped.size = 40 := by
      simp only [wrapText, bind, Option.bind_eq_some_iff] at h
      obtain ⟨temp1, first, second⟩ := h
      have size1 := Cbc.size_encrypt first
      have size2 := Cbc.size_encrypt second
      simp only [ByteArray.size_append, size_checksum, size_reverse, size_push64BE, ByteArray.size_empty, size_tabulate] at size1 size2
      omega
    have parity : ((List.range (tabulate 24 fun i => Des.oddParity key[i]!).size).all fun i => Des.oddParity (tabulate 24 fun i => Des.oddParity key[i]!)[i]! == (tabulate 24 fun i => Des.oddParity key[i]!)[i]!) = true := by
      simp only [List.all_eq_true, List.mem_range, size_tabulate, beq_iff_eq]
      intro i h
      rw [getElem!_tabulate _ h, Des.oddParity_oddParity]
    simp only [unwrap, bind, size, ne_eq, not_true_eq_false, ite_false, Option.bind_some, text, parity, ite_true]
  · simp at h

end TripleDesWrap

theorem Rc2.unwrap_wrap {kek : CipherOn UInt64} {iv : UInt64} {padding key wrapped : ByteArray} (h : Rc2.wrap kek iv padding key = some wrapped) : Rc2.unwrap kek wrapped = some key := by
  simp only [Rc2.wrap] at h
  split at h
  · next own =>
    obtain ⟨small, short, whole⟩ := own
    generalize ht : ByteArray.empty.push key.size.toUInt8 ++ key ++ padding = text at h whole
    have size : text.size = 1 + key.size + padding.size := by rw [← ht]; simp
    have back := TripleDesWrap.unwrapText_wrapText (by omega) h
    have first : text[0]! = key.size.toUInt8 := by
      rw [← ht, ByteArray.append_assoc, getElem!_append_left (by simp), getElem!_eq_getElem (by simp)]
      rfl
    have number : text[0]!.toNat = key.size := by rw [first]; simp; omega
    have own : text.extract 1 (key.size + 1) = key := by
      rw [← ht, ByteArray.append_assoc]
      have : (ByteArray.empty.push key.size.toUInt8 ++ (key ++ padding)).extract 1 (key.size + 1) = (key ++ padding).extract 0 key.size := by
        have := ByteArray.extract_append_size_add (a := ByteArray.empty.push key.size.toUInt8) (b := key ++ padding) (i := 0) (j := key.size)
        simpa [Nat.add_comm] using this
      rw [this]
      exact ByteArray.extract_append_eq_left rfl
    simp only [Rc2.unwrap, bind, back, Option.bind_some, number, own]
    rw [ite_eq_left (by omega)]
  · simp at h

namespace Cms

/-! ## The wrap of a password's key (RFC 3211) -/

section Double
variable {B : Type} [BlockType B]

/-- A block that is cut out is the one that is read at its place. -/
theorem read_extract {bytes : ByteArray} {i : Nat} (h : i + BlockType.size B ≤ bytes.size) : (BlockType.read (bytes.extract i (i + BlockType.size B)) 0 : B) = BlockType.read bytes i := by
  rw [← BlockType.bytes_read h, BlockType.read_bytes]

/-- The last of some blocks that are decrypted needs only itself and the one before it. -/
theorem decryptBlocks_succ (cipher : CipherOn B) (ciphertext : ByteArray) (n i : Nat) (previous : B) :
    Cbc.decryptBlocks cipher ciphertext (n + 1) i previous .empty =
      Cbc.decryptBlocks cipher ciphertext n i previous .empty ++ BlockType.push (BlockType.xor (cipher.decrypt (BlockType.read ciphertext (i + n * BlockType.size B)))
        (if n = 0 then previous else BlockType.read ciphertext (i + (n - 1) * BlockType.size B))) .empty := by
  induction n generalizing i previous with
  | zero => simp [Cbc.decryptBlocks]
  | succ n ih =>
    have step (n : Nat) : Cbc.decryptBlocks cipher ciphertext (n + 1) i previous .empty =
        BlockType.push (BlockType.xor (cipher.decrypt (BlockType.read ciphertext i)) previous) .empty ++ Cbc.decryptBlocks cipher ciphertext n (i + BlockType.size B) (BlockType.read ciphertext i) .empty := by
      rw [Cbc.decryptBlocks]
      exact Cbc.decryptBlocks_eq_append ..
    have place : i + BlockType.size B + n * BlockType.size B = i + (n + 1) * BlockType.size B := by rw [Nat.succ_mul]; omega
    rw [step, ih, step, place, ByteArray.append_assoc]
    cases n with
    | zero => simp
    | succ m =>
      have before : i + BlockType.size B + (m + 1 - 1) * BlockType.size B = i + (m + 1 + 1 - 1) * BlockType.size B := by simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
      simp only [before, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ite_false]

/-- So the last block of what was encrypted comes out of the last two of the ciphertext. -/
theorem decrypt_last {cipher : CipherOn B} {iv : B} {plaintext ciphertext : ByteArray} (two : 2 * BlockType.size B ≤ ciphertext.size) (h : Cbc.decrypt cipher iv ciphertext = some plaintext) :
    Cbc.decrypt cipher (BlockType.read ciphertext (ciphertext.size - 2 * BlockType.size B)) (ciphertext.extract (ciphertext.size - BlockType.size B) ciphertext.size) =
      some (BlockType.push (BlockType.read plaintext (plaintext.size - BlockType.size B) : B) .empty) := by
  have positive := BlockType.size_pos (B := B)
  unfold Cbc.decrypt at h
  split at h
  · next whole =>
    obtain ⟨n, blocks⟩ : ∃ n, ciphertext.size / BlockType.size B = n + 2 := by
      have : 2 ≤ ciphertext.size / BlockType.size B := (Nat.le_div_iff_mul_le positive).mpr two
      exact ⟨ciphertext.size / BlockType.size B - 2, by omega⟩
    have size : ciphertext.size = (n + 2) * BlockType.size B := by rw [← blocks, Cbc.div_mul_size whole]
    simp only [Option.some.injEq, blocks] at h
    rw [decryptBlocks_succ] at h
    simp only [Nat.zero_add, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ite_false, Nat.add_sub_cancel] at h
    have own : ciphertext.extract (ciphertext.size - BlockType.size B) ciphertext.size = BlockType.push (BlockType.read ciphertext ((n + 1) * BlockType.size B) : B) .empty := by
      rw [BlockType.bytes_read (by rw [size]; simp only [Nat.succ_mul]; omega)]
      congr 1
      · rw [size]; simp only [Nat.succ_mul]; omega
      · rw [size]; simp only [Nat.succ_mul]
    have before : ciphertext.size - 2 * BlockType.size B = n * BlockType.size B := by rw [size]; simp only [Nat.succ_mul]; omega
    have last : plaintext.size - BlockType.size B = (Cbc.decryptBlocks cipher ciphertext (n + 1) 0 iv .empty).size := by rw [← h]; simp
    rw [own, before, last, ← h]
    have read := Cbc.read_between (Cbc.decryptBlocks cipher ciphertext (n + 1) 0 iv .empty) .empty
      (BlockType.xor (cipher.decrypt (BlockType.read ciphertext ((n + 1) * BlockType.size B))) (BlockType.read ciphertext (n * BlockType.size B)))
    rw [ByteArray.append_empty] at read
    rw [read]
    simp [Cbc.decrypt, Nat.div_self positive, Cbc.decryptBlocks]
  · simp at h

/-- What was encrypted twice comes back (RFC 3211, 2.3.1 and 2.3.2). The reader has the last block first, which is the vector that the outer layer began with. -/
theorem decryptTwice_encryptTwice {kek : CipherOn B} {iv : B} {text wrapped : ByteArray} (two : 2 * BlockType.size B ≤ text.size) (h : encryptTwice kek iv text = some wrapped) : decryptTwice kek iv wrapped = some text := by
  simp only [encryptTwice, bind, Option.bind_eq_some_iff] at h
  obtain ⟨once, first, second⟩ := h
  have size1 := Cbc.size_encrypt first
  have size2 := Cbc.size_encrypt second
  have whole : wrapped.size % BlockType.size B = 0 := by
    rw [size2]
    unfold Cbc.encrypt at second
    split at second
    · assumption
    · simp at second
  have back := Cbc.decrypt_encrypt second
  have last := decrypt_last (by omega) back
  have enough : 2 * BlockType.size B ≤ wrapped.size := by omega
  simp [decryptTwice, guard, whole, enough, last, back, Cbc.decrypt_encrypt first]

end Double

/-- A key with its length and its check value is read from that again (RFC 3211, 2.3.1 and 2.3.2). -/
theorem unformatted_formatted {blockSize : Nat} {key padding text : ByteArray} (h : formatted blockSize key padding = some text) : unformatted text = some key ∧ 2 * blockSize ≤ text.size := by
  simp only [formatted] at h
  split at h
  · next own =>
    obtain ⟨long, small, _, two, _⟩ := own
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨?_, two⟩
    generalize hc : tabulate 3 (fun i => ~~~key[i]!) = check
    have three : check.size = 3 := by rw [← hc]; simp
    have first : (ByteArray.empty.push key.size.toUInt8 ++ check ++ key ++ padding)[0]! = key.size.toUInt8 := by
      rw [ByteArray.append_assoc, ByteArray.append_assoc, getElem!_append_left (by simp), getElem!_eq_getElem (by simp)]
      rfl
    have number : (ByteArray.empty.push key.size.toUInt8 ++ check ++ key ++ padding)[0]!.toNat = key.size := by rw [first]; simp; omega
    have own : (ByteArray.empty.push key.size.toUInt8 ++ check ++ key ++ padding).extract 4 (4 + key.size) = key := by
      have := ByteArray.extract_append_size_add (a := ByteArray.empty.push key.size.toUInt8 ++ check) (b := key ++ padding) (i := 0) (j := key.size)
      have size : (ByteArray.empty.push key.size.toUInt8 ++ check).size = 4 := by simp [three]
      rw [size, ByteArray.extract_append_eq_left rfl] at this
      rw [ByteArray.append_assoc]
      exact this
    have valid : (ByteArray.empty.push key.size.toUInt8 ++ check ++ key ++ padding).extract 1 4 = check := by
      have := ByteArray.extract_append_size_add (a := ByteArray.empty.push key.size.toUInt8) (b := check ++ (key ++ padding)) (i := 0) (j := 3)
      have size : (ByteArray.empty.push key.size.toUInt8).size = 1 := by simp
      rw [size, ByteArray.extract_append_eq_left three.symm] at this
      rw [ByteArray.append_assoc, ByteArray.append_assoc]
      exact this
    simp only [unformatted, number, own, valid, hc]
    rw [ite_eq_left (by simp [three]; omega)]
  · simp at h

/-! ## Every cipher, and every wrap -/

/-- spec 063 FR20: The same vector and key give the content back (RFC 5652, 6.3), by every cipher for contents. -/
theorem ContentCipher.decrypt_encrypt {own : ContentCipher} {key content encrypted : ByteArray} (h : own.encrypt key content = some encrypted) : own.decrypt key encrypted = some content := by
  match own, h with
  | .of cipher iv, h =>
    simp only [ContentCipher.encrypt, Pkix.PasswordCipher.encrypt] at h
    simp only [ContentCipher.decrypt, Pkix.PasswordCipher.decrypt]
    split at h
    · simp at h
    · next sizes =>
      rw [ite_eq_right sizes]
      cases cipher with
      | of128 cipher n =>
        simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
        obtain ⟨own, isKey, rfl⟩ := h
        exact ⟨own, isKey, Cbc.decryptPadded_encryptPadded ..⟩
      | desEde3 =>
        simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
        obtain ⟨own, isKey, rfl⟩ := h
        exact ⟨own, isKey, Cbc.decryptPadded_encryptPadded ..⟩
  | .des iv, h =>
    simp only [ContentCipher.encrypt] at h
    split at h
    · next sizes =>
      simp only [Option.some.injEq] at h
      simp only [ContentCipher.decrypt, ite_eq_left sizes, ← h, Cbc.decryptPadded_encryptPadded]
    · simp at h
  | .rc2 bits iv, h =>
    simp only [ContentCipher.encrypt] at h
    split at h
    · next size =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨cipher, isKey, rfl⟩ := h
      simp only [ContentCipher.decrypt, ite_eq_left size, isKey, Option.bind_some, Cbc.decryptPadded_encryptPadded]
    · simp at h
  | .rc4, h => exact Rc4.apply_apply h

/-- What a wrap gives back of a key: itself, but for Triple DES, whose keys get their parity (RFC 3217, 3.1, step 1), and for RC2, AES and ARIA by themselves. -/
def KeyWrap.kept (own : KeyWrap) (key : ByteArray) : ByteArray := match own with
  | .tripleDes => tabulate 24 fun i => Des.oddParity key[i]!
  | _ => key

/-- spec 063 FR20: The key that one side wrapped comes back to the other. -/
theorem KeyWrap.unwrap_wrap {own : KeyWrap} {kek key random wrapped : ByteArray} (h : own.wrap kek key random = some wrapped) : own.unwrap kek wrapped = some (own.kept key) := by
  simp only [KeyWrap.wrap, bind, guard] at h
  simp only [KeyWrap.unwrap, bind, guard]
  split at h
  · next size =>
    simp only [size, ite_true, pure, Option.bind_some] at h ⊢
    match own, h with
    | .of cipher n isPadded, h =>
      cases isPadded with
      | true =>
        simp only [ite_true, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨own, isKey, h⟩ := h
        exact ⟨own, isKey, KeyWrapPadded.unwrap_wrap h⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨own, isKey, h⟩ := h
        exact ⟨own, isKey, Crypto.KeyWrap.unwrap_wrap h⟩
    | .tripleDes, h =>
      simp only at h ⊢
      split at h
      · simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨own, isKey, h⟩ := h
        exact ⟨own, isKey, TripleDesWrap.unwrap_wrap h⟩
      · simp at h
    | .rc2, h =>
      simp only at h ⊢
      split at h
      · simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨own, isKey, h⟩ := h
        exact ⟨own, isKey, Rc2.unwrap_wrap h⟩
      · simp at h
    | .twice (.of (.of128 cipher n) iv), h =>
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨own, isKey, text, form, h⟩ := h
      obtain ⟨back, two⟩ := unformatted_formatted form
      exact ⟨own, isKey, text, decryptTwice_encryptTwice two h, back⟩
    | .twice (.of .desEde3 iv), h =>
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨own, isKey, text, form, h⟩ := h
      obtain ⟨back, two⟩ := unformatted_formatted form
      exact ⟨own, isKey, text, decryptTwice_encryptTwice two h, back⟩
    | .twice (.des iv), h =>
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨text, form, h⟩ := h
      obtain ⟨back, two⟩ := unformatted_formatted form
      exact ⟨text, decryptTwice_encryptTwice two h, back⟩
    | .twice (.rc2 bits iv), h =>
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨own, isKey, text, form, h⟩ := h
      obtain ⟨back, two⟩ := unformatted_formatted form
      exact ⟨own, isKey, text, decryptTwice_encryptTwice two h, back⟩
    | .twice .rc4, h => simp at h
  · next =>
    have nothing : (failure : Option Unit) = none := rfl
    simp [nothing] at h

/-- spec 063 FR20: Encrypted data that was made with a key opens with it, and has the content and its type (RFC 5652, 8). -/
theorem EncryptedData.decrypt_make {content key : ByteArray} {cipher : ContentCipher} {type : List Nat} {attributes : Option (List Attribute)} {own : EncryptedData}
    (h : EncryptedData.make content key cipher type attributes = .ok own) (same : contentCipherOf own.encrypted.algorithm = .ok cipher) : own.decrypt key = .ok content ∧ own.encrypted.type = type := by
  simp only [EncryptedData.make, bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · next isAllowed =>
    split at h
    · next encrypted isKey =>
      split at h
      · simp at h
      · next algorithm named =>
        simp only [Except.ok.injEq] at h
        subst h
        refine ⟨?_, rfl⟩
        simp only at same
        have plain := ContentCipher.decrypt_encrypt isKey
        simp [EncryptedData.decrypt, isAllowed, Encrypted.decrypt, same, bind, Except.bind, plain, pure, Except.pure]
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- spec 063 FR20: Digested data that was made from a content is right, and gives it back (RFC 5652, 7). -/
theorem DigestedData.verify_make {content : ByteArray} {algorithm : Pkix.AlgorithmIdentifier} {type : List Nat} {own : DigestedData} (h : DigestedData.make content algorithm type = .ok own) : own.verify = .ok content := by
  simp only [DigestedData.make, bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · next hash named =>
    simp only [Except.ok.injEq] at h
    subst h
    have read : messageDigestOf algorithm = .ok hash := by
      simp only [digestToWrite, bind, Except.bind, pure, Except.pure] at named
      split at named
      · simp at named
      · next own read =>
        split at named
        · simp [throw, throwThe, MonadExceptOf.throw] at named
        · simp only [Except.ok.injEq] at named
          rw [read, named]
    simp [DigestedData.verify, read, bind, Except.bind, pure, Except.pure]

end Cms

end Crypto
