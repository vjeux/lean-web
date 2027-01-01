import Pdf.Encrypt

/-!
# Encryption and decryption round-trip (ISO 32000-2, 7.6)

For every valid configuration of the standard security handler (revisions 2, 3, 4 and 6),
decryption undoes encryption with the right key, the password checks accept the passwords
that made the key (and characterize exactly which inputs are accepted), and revision 6's
`Perms` entry confirms the permissions and metadata flag.

Spec 070 FR8, FR22.
-/

namespace Pdf

namespace DecryptEncrypt

/-! ## ByteArray extract helpers -/

private theorem extract_zero_eq {b : ByteArray} {n : Nat} (h : b.size = n) :
    b.extract 0 n = b := by
  subst h
  exact ByteArray.extract_zero_size

private theorem extract_append_left_le {a b : ByteArray} {i j : Nat} (hj : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by
  apply Crypto.ext_getElem!
  · simp only [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro k hk
    simp only [ByteArray.size_extract, ByteArray.size_append] at hk
    rw [Crypto.getElem!_extract (by simp [ByteArray.size_append]; omega),
        Crypto.getElem!_extract (by simp; omega),
        Crypto.getElem!_append_left (by omega)]

private theorem extract_append_right_le {a b : ByteArray} {i j : Nat} (hi : a.size ≤ i) :
    (a ++ b).extract i j = b.extract (i - a.size) (j - a.size) := by
  apply Crypto.ext_getElem!
  · simp only [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro k hk
    simp only [ByteArray.size_extract, ByteArray.size_append] at hk
    rw [Crypto.getElem!_extract (by simp [ByteArray.size_append]; omega),
        Crypto.getElem!_extract (by simp; omega),
        show i + k = a.size + (i - a.size + k) by omega,
        Crypto.getElem!_append_right (by omega)]

private theorem option_bind_eq_some_iff {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    x.bind f = some b ↔ ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => simp
  | some a => simp

private theorem stateT_bind_eq_some {σ α β : Type} {m : StateT σ Option α} {f : α → StateT σ Option β}
    {s s' : σ} {b : β} (h : (m >>= f).run s = some (b, s')) :
    ∃ a s1, m.run s = some (a, s1) ∧ (f a).run s1 = some (b, s') := by
  change (m s).bind (fun p => f p.1 p.2) = some (b, s') at h
  obtain ⟨⟨a, s1⟩, hm, hf⟩ := option_bind_eq_some_iff.mp h
  exact ⟨a, s1, hm, hf⟩

/-! ## Helper lemmas on `Handler` (revisions 2 to 4) -/

private theorem size_passwordPadding : Gen.passwordPadding.size = 32 := by decide +kernel

private theorem padded_size (password : ByteArray) : (Handler.padded password).size = 32 := by
  simp only [Handler.padded, ByteArray.size_extract, ByteArray.size_append, size_passwordPadding]
  omega

private theorem padded_padded (password : ByteArray) :
    Handler.padded (Handler.padded password) = Handler.padded password := by
  have hsz := padded_size password
  unfold Handler.padded at hsz ⊢
  rw [extract_append_left_le (by omega), extract_zero_eq hsz]

private theorem fileKey_padded (handler : Handler) (password : ByteArray) :
    handler.fileKey (Handler.padded password) = handler.fileKey password := by
  simp only [Handler.fileKey, padded_padded]

private theorem size_digested (times first : Nat) (digest : ByteArray) (h : digest.size = 16) :
    (Handler.digested times first digest).size = 16 := by
  induction times generalizing digest with
  | zero => exact h
  | succ times ih => apply ih; simp [Handler.md5]

private theorem size_fileKey (handler : Handler) (password : ByteArray) (hlen : handler.length ≤ 16) :
    (handler.fileKey password).size = handler.length := by
  unfold Handler.fileKey
  have hd : (if 3 ≤ handler.revision then
      Handler.digested 50 handler.length
        (Handler.md5 (if 4 ≤ handler.revision && !handler.encryptsMetadata
          then Handler.padded password ++ handler.owner ++ Crypto.ofNatLE 4 handler.permissionBits
            ++ handler.identifier ++ ⟨#[255, 255, 255, 255]⟩
          else Handler.padded password ++ handler.owner ++ Crypto.ofNatLE 4 handler.permissionBits
            ++ handler.identifier))
    else Handler.md5 (if 4 ≤ handler.revision && !handler.encryptsMetadata
      then Handler.padded password ++ handler.owner ++ Crypto.ofNatLE 4 handler.permissionBits
        ++ handler.identifier ++ ⟨#[255, 255, 255, 255]⟩
      else Handler.padded password ++ handler.owner ++ Crypto.ofNatLE 4 handler.permissionBits
        ++ handler.identifier)).size = 16 := by
    split
    · exact size_digested 50 handler.length _ (by simp [Handler.md5])
    · simp [Handler.md5]
  rw [ByteArray.size_extract, hd]
  omega

private theorem size_chained {key : ByteArray} {counters : List Nat} {data out : ByteArray}
    (h : Handler.chained key counters data = some out) : out.size = data.size := by
  induction counters generalizing data with
  | nil =>
    simp only [Handler.chained, Option.some.injEq] at h
    exact congrArg ByteArray.size h.symm
  | cons counter rest ih =>
    simp only [Handler.chained] at h
    obtain ⟨mid, hmid, hrest⟩ := option_bind_eq_some_iff.mp h
    rw [ih hrest, Crypto.Rc4.size_apply hmid]

private theorem chained_append (key : ByteArray) (xs ys : List Nat) (data : ByteArray) :
    Handler.chained key (xs ++ ys) data =
      (Handler.chained key xs data).bind (Handler.chained key ys) := by
  induction xs generalizing data with
  | nil => simp [Handler.chained]
  | cons counter rest ih =>
    simp only [List.cons_append, Handler.chained, Option.bind_assoc]
    cases Crypto.Rc4.apply ⟨(key.toList.map (· ^^^ counter.toUInt8)).toArray⟩ data with
    | none => rfl
    | some mid => exact ih mid

private theorem chained_reverse {key : ByteArray} {counters : List Nat} {data out : ByteArray}
    (h : Handler.chained key counters data = some out) :
    Handler.chained key counters.reverse out = some data := by
  induction counters generalizing data with
  | nil =>
    simp only [Handler.chained, Option.some.injEq] at h
    subst h; rfl
  | cons counter rest ih =>
    simp only [Handler.chained] at h
    obtain ⟨mid, hmid, hrest⟩ := option_bind_eq_some_iff.mp h
    rw [List.reverse_cons, chained_append, ih hrest, Option.bind_some]
    simpa [Handler.chained] using Crypto.Rc4.apply_apply hmid

private theorem chained_reverse_iff {key : ByteArray} {counters : List Nat} {data out : ByteArray} :
    Handler.chained key counters.reverse out = some data ↔
      Handler.chained key counters data = some out := by
  constructor
  · intro h
    have := chained_reverse h
    rwa [List.reverse_reverse] at this
  · exact chained_reverse

private theorem size_userCheck {handler : Handler} {key check : ByteArray}
    (h : handler.userCheck key = some check) :
    check.size = if handler.revision = 2 then 32 else 16 := by
  rw [size_chained h]
  split <;> simp [size_passwordPadding, Handler.md5]

/-! ## Revision 6 helpers -/

private theorem size_times (n : Nat) (bytes : ByteArray) :
    (Handler.times n bytes).size = n * bytes.size := by
  induction n with
  | zero => simp [Handler.times]
  | succ n ih =>
    simp only [Handler.times, ByteArray.size_append, ih, Nat.succ_mul]
    omega

private theorem size_sha256 (m : Crypto.Bits) : (Crypto.Sha2.digest256 m).size = 32 :=
  Crypto.Sha2.size_final32 _ _

private theorem size_sha384 (m : Crypto.Bits) : (Crypto.Sha2.digest384 m).size = 48 := by
  simp [Crypto.Sha2.digest384]

private theorem size_sha512 (m : Crypto.Bits) : (Crypto.Sha2.digest512 m).size = 64 :=
  Crypto.Sha2.size_final64 _ _

private theorem aes_withKey_isSome_16 {key : ByteArray} (h : key.size = 16) :
    (Crypto.Aes.withKey key).isSome := by
  simp [Crypto.Aes.withKey, Crypto.Aes.roundsFor, h]

private theorem hash_rounds_spec (password user : ByteArray) (left : Nat) (digest : ByteArray)
    (hd : 32 ≤ digest.size) :
    ∃ out, Handler.hash.rounds password user left digest = some out ∧ 32 ≤ out.size := by
  induction left generalizing digest with
  | zero => exact ⟨digest, rfl, hd⟩
  | succ left ih =>
    have hk : (digest.extract 0 16).size = 16 := by simp; omega
    obtain ⟨cipher, hcipher⟩ := Option.isSome_iff_exists.mp (aes_withKey_isSome_16 hk)
    have hmod : (Handler.times 64 (password ++ digest ++ user)).size % 16 = 0 := by
      rw [size_times]; omega
    let sealed := Crypto.Cbc.encryptBlocks cipher
      (Handler.times 64 (password ++ digest ++ user))
      ((Handler.times 64 (password ++ digest ++ user)).size / 16) 0 (.read digest 16) .empty
    have hsealed : Crypto.Cbc.encrypt cipher (.read digest 16)
        (Handler.times 64 (password ++ digest ++ user)) = some sealed := by
      simp [Crypto.Cbc.encrypt, hmod, sealed]
    let nextDigest := match Crypto.toNatBE (sealed.extract 0 16) % 3 with
      | 0 => Crypto.Sha2.digest256 { bytes := sealed }
      | 1 => Crypto.Sha2.digest384 { bytes := sealed }
      | _ => Crypto.Sha2.digest512 { bytes := sealed }
    have hnext : 32 ≤ nextDigest.size := by
      show 32 ≤ (match Crypto.toNatBE (sealed.extract 0 16) % 3 with
        | 0 => Crypto.Sha2.digest256 { bytes := sealed }
        | 1 => Crypto.Sha2.digest384 { bytes := sealed }
        | _ => Crypto.Sha2.digest512 { bytes := sealed }).size
      split
      · rw [size_sha256]; exact Nat.le_refl _
      · rw [size_sha384]; omega
      · rw [size_sha512]; omega
    have hcond : ∀ (c : Bool),
        (if c = true then some nextDigest else Handler.hash.rounds password user left nextDigest) =
          some (if c then nextDigest else nextDigest) ∨
        ∃ out, (if c = true then some nextDigest else Handler.hash.rounds password user left nextDigest) =
          some out ∧ 32 ≤ out.size := by
      intro c
      cases c with
      | true => exact Or.inl rfl
      | false =>
        right
        obtain ⟨out, hout, hsz⟩ := ih nextDigest hnext
        exact ⟨out, by simp [hout], hsz⟩
    have hrounds : Handler.hash.rounds password user (left + 1) digest =
        if (decide (64 ≤ 287 - left) && decide (sealed[sealed.size - 1]!.toNat + 32 ≤ 287 - left)) = true
        then some nextDigest else Handler.hash.rounds password user left nextDigest := by
      rw [Handler.hash.rounds]
      rw [hcipher]
      change (Crypto.Cbc.encrypt cipher (.read digest 16) (Handler.times 64 (password ++ digest ++ user))).bind
        (fun sealed =>
          let digest := match Crypto.toNatBE (sealed.extract 0 16) % 3 with
            | 0 => Crypto.Sha2.digest256 { bytes := sealed }
            | 1 => Crypto.Sha2.digest384 { bytes := sealed }
            | _ => Crypto.Sha2.digest512 { bytes := sealed }
          let round := 287 - left
          if 64 ≤ round && sealed[sealed.size - 1]!.toNat + 32 ≤ round then some digest
          else Handler.hash.rounds password user left digest) = _
      rw [hsealed]
      rfl
    rw [hrounds]
    cases hc : (decide (64 ≤ 287 - left) && decide (sealed[sealed.size - 1]!.toNat + 32 ≤ 287 - left)) with
    | true => exact ⟨nextDigest, by simp, hnext⟩
    | false =>
      obtain ⟨out, hout, hsz⟩ := ih nextDigest hnext
      exact ⟨out, by simp [hout], hsz⟩

private theorem hash_spec (password behind user : ByteArray) :
    ∃ h, Handler.hash password behind user = some h ∧ h.size = 32 := by
  unfold Handler.hash
  obtain ⟨out, hout, hsz⟩ := hash_rounds_spec password user 287
    (Crypto.Sha2.digest256 { bytes := password ++ behind ++ user }) (by rw [size_sha256]; exact Nat.le_refl _)
  refine ⟨out.extract 0 32, by simp [hout], ?_⟩
  rw [ByteArray.size_extract]; omega

private theorem openKey_eq_some_iff {secret sealed key : ByteArray} :
    Handler.openKey secret sealed = some key ↔ Handler.sealKey secret key = some sealed := by
  unfold Handler.openKey Handler.sealKey
  rw [option_bind_eq_some_iff, option_bind_eq_some_iff]
  constructor
  · rintro ⟨cipher, hcipher, hdec⟩
    exact ⟨cipher, hcipher, Crypto.Cbc.encrypt_decrypt hdec⟩
  · rintro ⟨cipher, hcipher, henc⟩
    exact ⟨cipher, hcipher, Crypto.Cbc.decrypt_encrypt henc⟩

private theorem size_sealKey {secret key sealed : ByteArray} (h : Handler.sealKey secret key = some sealed) :
    sealed.size = key.size := by
  unfold Handler.sealKey at h
  obtain ⟨cipher, _, henc⟩ := option_bind_eq_some_iff.mp h
  unfold Crypto.Cbc.encrypt at henc
  split at henc
  · next hmod =>
    simp only [Option.some.injEq] at henc
    subst henc
    have size : Crypto.BlockType.size Crypto.Block = 16 := rfl
    rw [size] at hmod
    rw [Crypto.Cbc.size_encryptBlocks, ByteArray.size_empty, Nat.zero_add, size]
    omega
  · simp at henc

private theorem extract_entry_parts {check validation secretSalt : ByteArray}
    (hc : check.size = 32) (hv : validation.size = 8) (hs : secretSalt.size = 8) :
    let entry := check ++ validation ++ secretSalt
    entry.size = 48 ∧ entry.extract 0 32 = check ∧ entry.extract 32 40 = validation ∧
      entry.extract 40 48 = secretSalt := by
  have hv_le : 40 ≤ (check ++ validation).size := by rw [ByteArray.size_append, hc, hv]; exact Nat.le_refl _
  have hs_le : (check ++ validation).size ≤ 40 := by rw [ByteArray.size_append, hc, hv]; exact Nat.le_refl _
  refine ⟨by simp [hc, hv, hs], ?_, ?_, ?_⟩
  · rw [ByteArray.append_assoc, extract_append_left_le (by omega), extract_zero_eq hc]
  · rw [extract_append_left_le hv_le, extract_append_right_le (by omega), hc]
    exact extract_zero_eq hv
  · rw [extract_append_right_le hs_le, ByteArray.size_append, hc, hv]
    exact extract_zero_eq hs

private theorem entries6_spec {password user key validation secretSalt entry sealed : ByteArray}
    (hv : validation.size = 8) (hs : secretSalt.size = 8)
    (h : Handler.entries6 password user key validation secretSalt = some (entry, sealed)) :
    entry.size = 48 ∧
    sealed.size = key.size ∧
    Handler.as6 password user entry sealed = some key := by
  unfold Handler.entries6 at h
  cases hcheck : Handler.hash password validation user with
  | none => rw [hcheck] at h; cases h
  | some check =>
    rw [hcheck] at h
    dsimp only [bind, Option.bind] at h
    cases hsecret : Handler.hash password secretSalt user with
    | none => rw [hsecret] at h; cases h
    | some secret =>
      rw [hsecret] at h
      dsimp only [Option.bind] at h
      cases hsealed : Handler.sealKey secret key with
      | none => rw [hsealed] at h; cases h
      | some s =>
        rw [hsealed] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨check', hcheck', hcsz⟩ := hash_spec password validation user
        rw [hcheck'] at hcheck
        cases hcheck
        obtain ⟨hesz, he0, he32, he40⟩ := extract_entry_parts hcsz hv hs
        refine ⟨hesz, size_sealKey hsealed, ?_⟩
        unfold Handler.as6
        rw [he0, he32, he40, hcheck']
        dsimp only [bind, Option.bind]
        rw [ite_eq_left rfl, hsecret]
        dsimp only [Option.bind]
        exact openKey_eq_some_iff.mpr hsealed

private theorem as6_eq_some_iff (password user entry sealed key : ByteArray) :
    Handler.as6 password user entry sealed = some key ↔
      Handler.hash password (entry.extract 32 40) user = some (entry.extract 0 32) ∧
      ∃ secret, Handler.hash password (entry.extract 40 48) user = some secret ∧
        Handler.sealKey secret key = some sealed := by
  unfold Handler.as6
  constructor
  · intro h
    cases hcheck : Handler.hash password (entry.extract 32 40) user with
    | none => rw [hcheck] at h; cases h
    | some check =>
      rw [hcheck] at h
      dsimp only [bind, Option.bind] at h
      split at h
      · next heq =>
        subst heq
        cases hsecret : Handler.hash password (entry.extract 40 48) user with
        | none => rw [hsecret] at h; cases h
        | some secret =>
          rw [hsecret] at h
          dsimp only [Option.bind] at h
          exact ⟨rfl, secret, rfl, openKey_eq_some_iff.mp h⟩
      · cases h
  · rintro ⟨hcheck, secret, hsecret, hseal⟩
    rw [hcheck]
    dsimp only [bind, Option.bind]
    rw [ite_eq_left rfl, hsecret]
    dsimp only [Option.bind]
    exact openKey_eq_some_iff.mpr hseal

private theorem permissionBits_lt (handler : Handler) : handler.permissionBits < 256 ^ 4 := by
  unfold Handler.permissionBits
  have h1 : 0 ≤ handler.permissions % (2 : Int) ^ 32 := Int.emod_nonneg _ (by decide)
  have h2 : handler.permissions % (2 : Int) ^ 32 < (2 : Int) ^ 32 := Int.emod_lt_of_pos _ (by decide)
  omega

private theorem size_tag (b : Bool) : (if b then "T" else "F").toUTF8.size = 1 := by
  cases b <;> decide +kernel

private theorem size_adb : ("adb".toUTF8).size = 3 := by decide +kernel

private theorem size_ff4 : (⟨#[255, 255, 255, 255]⟩ : ByteArray).size = 4 := by decide +kernel

private theorem sealedPermissions?_sealPermissions {handler : Handler} {key chance sealed : ByteArray}
    (hc : chance.size = 4) (h : handler.sealPermissions key chance = some sealed) :
    sealed.size = 16 ∧
    ({ handler with sealed }).sealedPermissions? key = some (handler.permissionBits, handler.encryptsMetadata) ∧
    ({ handler with sealed }).confirms key = true := by
  unfold Handler.sealPermissions at h
  obtain ⟨cipher, hcipher, hsealed⟩ := Option.map_eq_some_iff.mp h
  let block := Crypto.ofNatLE 4 handler.permissionBits ++ ⟨#[255, 255, 255, 255]⟩
    ++ (if handler.encryptsMetadata then "T" else "F").toUTF8 ++ "adb".toUTF8 ++ chance
  have hsealedEq : sealed = (cipher.encrypt (.read block 0)).bytes := hsealed.symm
  subst hsealedEq
  have htag := size_tag handler.encryptsMetadata
  have hadb := size_adb
  have hff := size_ff4
  have hblockSize : block.size = 16 := by
    change (Crypto.ofNatLE 4 handler.permissionBits ++ ⟨#[255, 255, 255, 255]⟩
      ++ (if handler.encryptsMetadata then "T" else "F").toUTF8 ++ "adb".toUTF8 ++ chance).size = 16
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
        Crypto.size_ofNatLE, hff, htag, hadb, hc]
  have hdec : (cipher.decrypt (.read (cipher.encrypt (.read block 0)).bytes 0)).bytes = block := by
    rw [Crypto.Block.read_bytes, cipher.decrypt_encrypt, Crypto.Block.bytes_read (by omega),
      Nat.zero_add, extract_zero_eq hblockSize]
  have h04 : block.extract 0 4 = Crypto.ofNatLE 4 handler.permissionBits := by
    simp only [block, ByteArray.append_assoc]
    rw [extract_append_left_le (by simp), extract_zero_eq (Crypto.size_ofNatLE 4 _)]
  have h89 : block.extract 8 9 = (if handler.encryptsMetadata then "T" else "F").toUTF8 := by
    have hpre : (Crypto.ofNatLE 4 handler.permissionBits ++ ⟨#[255, 255, 255, 255]⟩).size = 8 := by
      rw [ByteArray.size_append, Crypto.size_ofNatLE, hff]
    have h9le1 : 9 ≤ (Crypto.ofNatLE 4 handler.permissionBits ++ ⟨#[255, 255, 255, 255]⟩
        ++ (if handler.encryptsMetadata then "T" else "F").toUTF8 ++ "adb".toUTF8).size := by
      rw [ByteArray.size_append, ByteArray.size_append, hpre, htag, hadb]; omega
    have h9le2 : 9 ≤ (Crypto.ofNatLE 4 handler.permissionBits ++ ⟨#[255, 255, 255, 255]⟩
        ++ (if handler.encryptsMetadata then "T" else "F").toUTF8).size := by
      rw [ByteArray.size_append, hpre, htag]; exact Nat.le_refl _
    calc block.extract 8 9
        = (Crypto.ofNatLE 4 handler.permissionBits ++ ⟨#[255, 255, 255, 255]⟩
            ++ (if handler.encryptsMetadata then "T" else "F").toUTF8 ++ "adb".toUTF8).extract 8 9 :=
          extract_append_left_le h9le1
      _ = (Crypto.ofNatLE 4 handler.permissionBits ++ ⟨#[255, 255, 255, 255]⟩
            ++ (if handler.encryptsMetadata then "T" else "F").toUTF8).extract 8 9 :=
          extract_append_left_le h9le2
      _ = (if handler.encryptsMetadata then "T" else "F").toUTF8.extract 0 1 := by
          rw [extract_append_right_le (by omega), hpre]
      _ = (if handler.encryptsMetadata then "T" else "F").toUTF8 := extract_zero_eq htag
  have h912 : block.extract 9 12 = "adb".toUTF8 := by
    have hpre : (Crypto.ofNatLE 4 handler.permissionBits ++ ⟨#[255, 255, 255, 255]⟩
        ++ (if handler.encryptsMetadata then "T" else "F").toUTF8).size = 9 := by
      rw [ByteArray.size_append, ByteArray.size_append, Crypto.size_ofNatLE, hff, htag]
    have h12le : 12 ≤ (Crypto.ofNatLE 4 handler.permissionBits ++ ⟨#[255, 255, 255, 255]⟩
        ++ (if handler.encryptsMetadata then "T" else "F").toUTF8 ++ "adb".toUTF8).size := by
      rw [ByteArray.size_append, hpre, hadb]; exact Nat.le_refl _
    calc block.extract 9 12
        = (Crypto.ofNatLE 4 handler.permissionBits ++ ⟨#[255, 255, 255, 255]⟩
            ++ (if handler.encryptsMetadata then "T" else "F").toUTF8 ++ "adb".toUTF8).extract 9 12 :=
          extract_append_left_le h12le
      _ = "adb".toUTF8.extract 0 3 := by
          rw [extract_append_right_le (by omega), hpre]
      _ = "adb".toUTF8 := extract_zero_eq hadb
  have hfind : ([true, false].find? fun is => decide (block.extract 8 9 = (if is then "T" else "F").toUTF8)) =
      some handler.encryptsMetadata := by
    rw [h89]
    cases handler.encryptsMetadata <;> decide +kernel
  have hsp : ({ handler with sealed := (cipher.encrypt (.read block 0)).bytes } : Handler).sealedPermissions? key =
      some (handler.permissionBits, handler.encryptsMetadata) := by
    unfold Handler.sealedPermissions?
    rw [hcipher]
    dsimp only [bind, Option.bind]
    rw [hdec, Crypto.Block.size_bytes, h912, h04, Crypto.toNatLE_ofNatLE (permissionBits_lt handler)]
    simp only [Bool.and_self, decide_true, guard, ↓reduceIte, pure]
    rw [hfind]
  exact ⟨Crypto.Block.size_bytes _, hsp, by
    unfold Handler.confirms
    rw [hsp]
    simp [Handler.permissionBits]⟩

/-! ## `stripObj`: invariance of stream-filter lookup under string encryption -/

mutual

private def stripObj : Object → Object
  | .string _ => .string .empty
  | .array xs => .array (stripItems xs)
  | .dictionary xs => .dictionary (stripEntries xs)
  | .stream xs _ => .stream (stripEntries xs) .empty
  | o => o

private def stripItems : List Object → List Object
  | [] => []
  | x :: xs => stripObj x :: stripItems xs

private def stripEntries : Dictionary → Dictionary
  | [] => []
  | (k, v) :: rest => (k, stripObj v) :: stripEntries rest

end

mutual

private theorem stripObj_idem : ∀ (o : Object), stripObj (stripObj o) = stripObj o
  | .string _ => rfl
  | .array ys => by simp only [stripObj, stripItems_idem ys]
  | .dictionary ys => by simp only [stripObj, stripEntries_idem ys]
  | .stream ys _ => by simp only [stripObj, stripEntries_idem ys]
  | .null => rfl
  | .boolean _ => rfl
  | .integer _ => rfl
  | .real _ => rfl
  | .name _ => rfl
  | .reference _ _ => rfl

private theorem stripItems_idem : ∀ (xs : List Object), stripItems (stripItems xs) = stripItems xs
  | [] => rfl
  | x :: xs => by simp only [stripItems, stripObj_idem x, stripItems_idem xs]

private theorem stripEntries_idem : ∀ (xs : Dictionary), stripEntries (stripEntries xs) = stripEntries xs
  | [] => rfl
  | (_, v) :: rest => by simp only [stripEntries, stripObj_idem v, stripEntries_idem rest]

end

private theorem stripEntries_lookup (xs : Dictionary) (k : String) :
    (stripEntries xs).lookup k = (xs.lookup k).map stripObj := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v⟩
    simp only [stripEntries, List.lookup_cons]
    cases (k == k') with
    | true => rfl
    | false => exact ih

private theorem stripObj_isNull (o : Object) :
    ((stripObj o) matches .null) = (o matches .null) := by
  cases o <;> rfl

private theorem stripObj_follow (place : Place) (o : Object) :
    stripObj (place.follow o) = stripObj (place.follow (stripObj o)) := by
  unfold Place.follow
  cases place.objects.size with
  | zero => cases o <;> simp only [Place.follow.go, stripObj, stripItems_idem, stripEntries_idem]
  | succ n => cases o <;> simp only [Place.follow.go, stripObj, stripItems_idem, stripEntries_idem]

private theorem stripEntries_entries (o : Object) :
    stripEntries o.entries = (stripObj o).entries := by
  cases o <;> simp [Object.entries, stripObj, stripEntries]

private theorem stripObj_place_find? (place : Place) (xs : Dictionary) (k : String) :
    (place.find? (stripEntries xs) k).map stripObj = (place.find? xs k).map stripObj := by
  unfold Place.find?
  rw [stripEntries_lookup]
  cases hl : xs.lookup k with
  | none => rfl
  | some v =>
    have hn : (!(place.follow (stripObj v) matches .null)) = (!(place.follow v matches .null)) := by
      rw [← stripObj_isNull, ← stripObj_follow, stripObj_isNull]
    change Option.map stripObj (if !(place.follow (stripObj v) matches .null) then some (stripObj v) else none) =
           Option.map stripObj (if !(place.follow v matches .null) then some v else none)
    rw [hn]
    cases (!(place.follow v matches .null)) with
    | true => exact congrArg some (stripObj_idem v)
    | false => rfl

private theorem stripObj_own? (entry : Entry) (place : Place) (xs : Dictionary) :
    (entry.own? place (stripEntries xs)).map stripObj = (entry.own? place xs).map stripObj := by
  unfold Entry.own?
  induction entry.key.names with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.findSome?_cons]
    have hf := stripObj_place_find? place xs k
    cases h1 : place.find? (stripEntries xs) k <;> cases h2 : place.find? xs k <;>
      simp only [h1, h2, Option.map_none, Option.map_some] at hf ⊢
    · exact ih
    · cases hf
    · cases hf
    · exact hf

private theorem stripObj_eq_dict_iff {a b : Object} (h : stripObj a = stripObj b) :
    (∀ d1, a = .dictionary d1 → ∃ d2, b = .dictionary d2 ∧ stripEntries d1 = stripEntries d2) ∧
    (∀ d2, b = .dictionary d2 → ∃ d1, a = .dictionary d1 ∧ stripEntries d1 = stripEntries d2) := by
  constructor
  · rintro d1 rfl
    cases b with
    | dictionary d2 => exact ⟨d2, rfl, by simp only [stripObj] at h; injection h⟩
    | _ => simp only [stripObj] at h; cases h
  · rintro d2 rfl
    cases a with
    | dictionary d1 => exact ⟨d1, rfl, by simp only [stripObj] at h; injection h⟩
    | _ => simp only [stripObj] at h; cases h

private theorem stripEntries_parents_go (place : Place) (more : Nat) (xs ys : Dictionary)
    (h : stripEntries xs = stripEntries ys) :
    (Place.parents.go place more xs).map stripEntries =
      (Place.parents.go place more ys).map stripEntries := by
  induction more generalizing xs ys with
  | zero => rfl
  | succ more ih =>
    unfold Place.parents.go
    have hl : (xs.lookup "Parent").map stripObj = (ys.lookup "Parent").map stripObj := by
      rw [← stripEntries_lookup, h, stripEntries_lookup]
    cases h1 : xs.lookup "Parent" with
    | none =>
      rw [h1] at hl
      cases h2 : ys.lookup "Parent" with
      | none => rfl
      | some _ => rw [h2] at hl; cases hl
    | some v1 =>
      rw [h1] at hl
      cases h2 : ys.lookup "Parent" with
      | none => rw [h2] at hl; cases hl
      | some v2 =>
        rw [h2] at hl
        have hv : stripObj v1 = stripObj v2 := by
          change some (stripObj v1) = some (stripObj v2) at hl
          injection hl
        have hfv : stripObj (place.follow v1) = stripObj (place.follow v2) := by
          have e1 := stripObj_follow place v1
          have e2 := stripObj_follow place v2
          rw [e1, e2, hv]
        have ⟨hdL, hdR⟩ := stripObj_eq_dict_iff hfv
        change List.map stripEntries (match some (place.follow v1) with
          | some (.dictionary parent) => parent :: Place.parents.go place more parent
          | _ => []) =
          List.map stripEntries (match some (place.follow v2) with
          | some (.dictionary parent) => parent :: Place.parents.go place more parent
          | _ => [])
        cases hf1 : place.follow v1 with
        | dictionary d1 =>
          obtain ⟨d2, hf2, hd⟩ := hdL d1 hf1
          rw [hf2]
          change stripEntries d1 :: (Place.parents.go place more d1).map stripEntries =
                 stripEntries d2 :: (Place.parents.go place more d2).map stripEntries
          rw [hd, ih d1 d2 hd]
        | _ =>
          cases hf2 : place.follow v2 with
          | dictionary d2 =>
            obtain ⟨d1, hf1', _⟩ := hdR d2 hf2
            rw [hf1] at hf1'; cases hf1'
          | _ => rfl

private theorem stripEntries_ancestors (place : Place) (xs ys : Dictionary)
    (h : stripEntries xs = stripEntries ys) :
    (place.ancestors xs).map stripEntries =
      (place.ancestors ys).map stripEntries := by
  unfold Place.ancestors
  cases place.above with
  | some _ => rfl
  | none => exact stripEntries_parents_go place place.objects.size xs ys h

private theorem stripObj_findSome?_own? (entry : Entry) (place : Place) (xs ys : List Dictionary)
    (h : xs.map stripEntries = ys.map stripEntries) :
    (xs.findSome? (entry.own? place)).map stripObj = (ys.findSome? (entry.own? place)).map stripObj := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hxy, hrest⟩ := h
      simp only [List.findSome?_cons]
      have ho : (entry.own? place x).map stripObj = (entry.own? place y).map stripObj := by
        rw [← stripObj_own? entry place x, hxy, stripObj_own? entry place y]
      cases h1 : entry.own? place x <;> cases h2 : entry.own? place y <;>
        simp only [h1, h2, Option.map_none, Option.map_some] at ho ⊢
      · exact ih ys hrest
      · cases ho
      · cases ho
      · exact ho

private theorem stripObj_entry_find? (entry : Entry) (place : Place) (xs ys : Dictionary)
    (h : stripEntries xs = stripEntries ys) :
    (entry.find? place xs).map stripObj = (entry.find? place ys).map stripObj := by
  unfold Entry.find?
  have ho : (entry.own? place xs).map stripObj = (entry.own? place ys).map stripObj := by
    rw [← stripObj_own? entry place xs, h, stripObj_own? entry place ys]
  cases h1 : entry.own? place xs <;> cases h2 : entry.own? place ys <;>
    simp only [h1, h2, Option.map_none, Option.map_some] at ho ⊢
  · cases entry.isInheritable place with
    | false => rfl
    | true => exact stripObj_findSome?_own? entry place _ _ (stripEntries_ancestors place xs ys h)
  · cases ho
  · cases ho
  · exact ho

private theorem stripObj_table_given_follow (table : Table) (place : Place) (xs ys : Dictionary)
    (h : stripEntries xs = stripEntries ys) (more : Nat) (entry : Entry) :
    (Table.given.follow table place xs more entry).map stripObj =
      (Table.given.follow table place ys more entry).map stripObj := by
  induction more generalizing entry with
  | zero => rfl
  | succ more ih =>
    unfold Table.given.follow
    have hf := stripObj_entry_find? entry place xs ys h
    cases h1 : entry.find? place xs with
    | some o1 =>
      rw [h1] at hf
      cases h2 : entry.find? place ys with
      | none => rw [h2] at hf; cases hf
      | some o2 =>
        rw [h2] at hf
        dsimp only [Option.map_some] at hf ⊢
        congr 1
        rw [stripObj_follow place _, show stripObj o1 = stripObj o2 by injection hf, ← stripObj_follow place _]
    | none =>
      rw [h1] at hf
      cases h2 : entry.find? place ys with
      | some _ => rw [h2] at hf; cases hf
      | none =>
        have hother : ∀ (key : String),
            ((match table.entry? key with
              | some e => Table.given.follow table place xs more e
              | none => (place.find? xs key).map place.follow).map stripObj) =
            ((match table.entry? key with
              | some e => Table.given.follow table place ys more e
              | none => (place.find? ys key).map place.follow).map stripObj) := by
          intro key
          cases table.entry? key with
          | some e => exact ih e
          | none =>
            have hp : (place.find? xs key).map stripObj = (place.find? ys key).map stripObj := by
              rw [← stripObj_place_find? place xs key, h, stripObj_place_find? place ys key]
            cases hp1 : place.find? xs key with
            | none =>
              rw [hp1] at hp
              cases hp2 : place.find? ys key with
              | none => simp only [Option.map_none]
              | some _ => rw [hp2] at hp; cases hp
            | some a1 =>
              rw [hp1] at hp
              cases hp2 : place.find? ys key with
              | none => rw [hp2] at hp; cases hp
              | some a2 =>
                rw [hp2] at hp
                dsimp only [Option.map_some] at hp ⊢
                congr 1
                rw [stripObj_follow place _, show stripObj a1 = stripObj a2 by injection hp, ← stripObj_follow place _]
        cases entry.default with
        | none => rfl
        | some d =>
          cases d with
          | value _ => rfl
          | viewers => rfl
          | none => rfl
          | entry key => exact hother key
          | pair first key =>
            have hmap : ∀ {r1 r2 : Option Object},
                r1.map stripObj = r2.map stripObj →
                (r1.map fun second => Object.array [first, second]).map stripObj =
                  (r2.map fun second => Object.array [first, second]).map stripObj := by
              intro r1 r2 hr
              cases r1 with
              | none =>
                cases r2 with
                | none => rfl
                | some _ => cases hr
              | some s1 =>
                cases r2 with
                | none => cases hr
                | some s2 =>
                  have hs : stripObj s1 = stripObj s2 := by
                    simp only [Option.map_some, Option.some.injEq] at hr; exact hr
                  simp only [Option.map_some, stripObj, stripItems, hs]
            exact hmap (hother key)

/-- `always` holds for each entry that the text has for every dictionary, as those of streams that are read here (`Table.counts`). -/
private theorem stripObj_table_get (table : Table) (place : Place) (xs ys : Dictionary)
    (h : stripEntries xs = stripEntries ys) (entry : Entry) (always : ∀ d, table.counts place d entry = true) :
    (table.get place xs entry).map stripObj =
      (table.get place ys entry).map stripObj := by
  unfold Table.get
  rw [always xs, always ys]
  exact stripObj_table_given_follow table place xs ys h table.entries.length entry

private theorem stripObj_getElem?_items (xs : List Object) (i : Nat) :
    (stripItems xs)[i]?.map stripObj = xs[i]?.map stripObj := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp only [stripItems, List.getElem?_cons_zero, Option.map_some, stripObj_idem]
    | succ i =>
      simp only [stripItems, List.getElem?_cons_succ]
      exact ih i

private theorem stripItems_length (xs : List Object) : (stripItems xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [stripItems, ih]

private theorem stripObj_getD_null (o : Option Object) :
    stripObj (o.getD .null) = (o.map stripObj).getD .null := by
  cases o <;> rfl

private def selectParam (len i : Nat) : Object → Object
  | .array all => all[i]?.getD .null
  | object => if len = 1 then object else .null

private theorem stripObj_selectParam (len i : Nat) {p1 p2 : Object} (hp : stripObj p1 = stripObj p2) :
    stripObj (selectParam len i p1) = stripObj (selectParam len i p2) := by
  cases p1 with
  | array a1 =>
    cases p2 with
    | array a2 =>
      have ha : stripItems a1 = stripItems a2 := by simp only [stripObj] at hp; injection hp
      simp only [selectParam, stripObj_getD_null]
      rw [← stripObj_getElem?_items a1 i, ha, stripObj_getElem?_items a2 i]
    | _ => simp only [stripObj] at hp; cases hp
  | _ =>
    cases p2 with
    | array _ => simp only [stripObj] at hp; cases hp
    | _ =>
      by_cases h1 : len = 1
      · simp only [selectParam, h1, ↓reduceIte, hp]
      · simp only [selectParam, h1, ↓reduceIte]

private theorem stripObj_eq_name {a b : Object} (h : stripObj a = stripObj b) :
    (∀ s1, a = .name s1 → b = .name s1) ∧ (∀ s2, b = .name s2 → a = .name s2) := by
  constructor
  · rintro s1 rfl
    cases b with
    | name s2 =>
      have : s1 = s2 := by simp only [stripObj] at h; injection h
      rw [this]
    | _ => simp only [stripObj] at h; cases h
  · rintro s2 rfl
    cases a with
    | name s1 =>
      have : s1 = s2 := by simp only [stripObj] at h; injection h
      rw [this]
    | _ => simp only [stripObj] at h; cases h

private def filterStep (place : Place) (len : Nat) (params : Object) (pair : Nat × Object) :
    Except Fault (String × Dictionary) :=
  let own := selectParam len pair.1 params
  match place.follow pair.2 with
  | .name "Crypt" => if pair.1 = 0 then .ok ("Crypt", (place.follow own).entries) else .error ⟨0, .filter "Crypt"⟩
  | .name name => .ok (name, (place.follow own).entries)
  | _ => .error ⟨0, .object⟩

private theorem filterStep_strip (place : Place) (len : Nat) (p1 p2 : Object)
    (hp : stripObj p1 = stripObj p2) (i : Nat) (x1 x2 : Object) (hx : stripObj x1 = stripObj x2) :
    (filterStep place len p1 (i, x1)).map (fun (n, d) => (n, stripEntries d)) =
      (filterStep place len p2 (i, x2)).map (fun (n, d) => (n, stripEntries d)) := by
  unfold filterStep
  have hentries :
      stripEntries (place.follow (selectParam len i p1)).entries =
      stripEntries (place.follow (selectParam len i p2)).entries := by
    rw [stripEntries_entries, stripEntries_entries, stripObj_follow,
        stripObj_selectParam len i hp, ← stripObj_follow]
  have hfx : stripObj (place.follow x1) = stripObj (place.follow x2) := by
    rw [stripObj_follow, hx, ← stripObj_follow]
  have ⟨hnL, hnR⟩ := stripObj_eq_name hfx
  cases h1 : place.follow x1 with
  | name s1 =>
    have h2 := hnL s1 h1
    rw [h2]
    dsimp only
    by_cases hc : s1 = "Crypt"
    · subst hc
      by_cases h0 : i = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
        change Except.ok ("Crypt", stripEntries (place.follow (selectParam len i p1)).entries) =
               Except.ok ("Crypt", stripEntries (place.follow (selectParam len i p2)).entries)
        rw [hentries]
      · rw [ite_eq_right h0, ite_eq_right h0]
        rfl
    · simp only [Except.map, hentries]
  | _ =>
    cases h2 : place.follow x2 with
    | name s2 =>
      have := hnR s2 h2
      rw [h1] at this; cases this
    | _ => rfl

private theorem mapM_filterStep_strip (place : Place) (len : Nat) (p1 p2 : Object)
    (hp : stripObj p1 = stripObj p2) (xs ys : List Object) (hxy : stripItems xs = stripItems ys)
    (start : Nat) :
    ((xs.mapIdx (fun i x => (start + i, x))).mapM (filterStep place len p1)).map
      (List.map fun (n, d) => (n, stripEntries d)) =
    ((ys.mapIdx (fun i y => (start + i, y))).mapM (filterStep place len p2)).map
      (List.map fun (n, d) => (n, stripEntries d)) := by
  induction xs generalizing ys start with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [stripItems] at hxy
  | cons x xs ih =>
    cases ys with
    | nil => simp [stripItems] at hxy
    | cons y ys =>
      simp only [stripItems, List.cons.injEq] at hxy
      obtain ⟨hx, hrest⟩ := hxy
      have hidx : ∀ (zs : List Object),
          zs.mapIdx (fun i z => (start + (i + 1), z)) = zs.mapIdx (fun i z => (start + 1 + i, z)) := by
        intro zs
        have hf : (fun (i : Nat) (z : Object) => (start + (i + 1), z)) =
                  (fun (i : Nat) (z : Object) => (start + 1 + i, z)) := by
          funext i z; exact Prod.ext (by omega) rfl
        rw [hf]
      have hstep := filterStep_strip place len p1 p2 hp start x y hx
      have htail := ih ys hrest (start + 1)
      simp only [List.mapIdx_cons, Nat.add_zero, List.mapM_cons, hidx]
      cases h1 : filterStep place len p1 (start, x) <;>
      cases h2 : filterStep place len p2 (start, y) <;>
      rw [h1, h2] at hstep
      · -- error, error
        simp only [Except.map, Except.error.injEq] at hstep
        simp only [bind, Except.bind, Except.map, hstep]
      · simp [Except.map] at hstep
      · simp [Except.map] at hstep
      · -- ok, ok
        rename_i a b
        have hab : (a.1, stripEntries a.2) = (b.1, stripEntries b.2) := by
          simp only [Except.map, Except.ok.injEq] at hstep; exact hstep
        simp only [bind, Except.bind]
        cases ht1 : (xs.mapIdx (fun i x => (start + 1 + i, x))).mapM (filterStep place len p1) <;>
        cases ht2 : (ys.mapIdx (fun i y => (start + 1 + i, y))).mapM (filterStep place len p2) <;>
        rw [ht1, ht2] at htail
        · simp only [Except.map, Except.error.injEq] at htail
          simp only [Except.map, htail]
        · simp [Except.map] at htail
        · simp [Except.map] at htail
        · rename_i t1 t2
          have htEq : List.map (fun (n, d) => (n, stripEntries d)) t1 =
              List.map (fun (n, d) => (n, stripEntries d)) t2 := by
            simp only [Except.map, Except.ok.injEq] at htail; exact htail
          simp only [pure, Except.pure, Except.map, List.map_cons, hab, htEq]

private theorem stripEntries_ownFilter? (place : Place) (xs ys : Dictionary)
    (h : stripEntries xs = stripEntries ys) :
    Security.ownFilter? place xs = Security.ownFilter? place ys := by
  unfold Security.ownFilter? Filter.named Filter.namedBy
  have hflt := stripObj_table_get Gen.Stream place xs ys h Gen.Stream.Filter (fun _ => rfl)
  have hpar := stripObj_table_get Gen.Stream place xs ys h Gen.Stream.DecodeParms (fun _ => rfl)
  have hp : stripObj ((Gen.Stream.get place xs Gen.Stream.DecodeParms).getD .null) =
      stripObj ((Gen.Stream.get place ys Gen.Stream.DecodeParms).getD .null) := by
    rw [stripObj_getD_null, stripObj_getD_null, hpar]
  have hcrypt : ∀ (d1 d2 : Dictionary), stripEntries d1 = stripEntries d2 →
      (match Gen.CryptParameters.get place d1 Gen.CryptParameters.Name with
       | some (.name name) => some name
       | _ => some "Identity") =
      (match Gen.CryptParameters.get place d2 Gen.CryptParameters.Name with
       | some (.name name) => some name
       | _ => some "Identity") := by
    intro d1 d2 hd
    have hname := stripObj_table_get Gen.CryptParameters place d1 d2 hd Gen.CryptParameters.Name (fun _ => rfl)
    cases h1 : Gen.CryptParameters.get place d1 Gen.CryptParameters.Name with
    | none =>
      rw [h1] at hname
      cases h2 : Gen.CryptParameters.get place d2 Gen.CryptParameters.Name with
      | none => rfl
      | some _ => rw [h2] at hname; cases hname
    | some o1 =>
      rw [h1] at hname
      cases h2 : Gen.CryptParameters.get place d2 Gen.CryptParameters.Name with
      | none => rw [h2] at hname; cases hname
      | some o2 =>
        rw [h2] at hname
        have ho : stripObj o1 = stripObj o2 := by
          simp only [Option.map_some, Option.some.injEq] at hname; exact hname
        have ⟨hnL, hnR⟩ := stripObj_eq_name ho
        cases o1 with
        | name s1 => rw [hnL s1 rfl]
        | _ =>
          cases o2 with
          | name s2 => cases hnR s2 rfl
          | _ => rfl
  cases hf1 : Gen.Stream.get place xs Gen.Stream.Filter with
  | none =>
    rw [hf1] at hflt
    cases hf2 : Gen.Stream.get place ys Gen.Stream.Filter with
    | none => rfl
    | some _ => rw [hf2] at hflt; cases hflt
  | some o1 =>
    rw [hf1] at hflt
    cases hf2 : Gen.Stream.get place ys Gen.Stream.Filter with
    | none => rw [hf2] at hflt; cases hflt
    | some o2 =>
      rw [hf2] at hflt
      have ho : stripObj o1 = stripObj o2 := by
        simp only [Option.map_some, Option.some.injEq] at hflt; exact hflt
      cases o1 with
      | name s1 =>
        have h2 := (stripObj_eq_name ho).1 s1 rfl
        rw [h2]
        dsimp only
        by_cases hc : s1 = "Crypt"
        · subst hc
          have hfirst : stripObj (match (Gen.Stream.get place xs Gen.Stream.DecodeParms).getD .null with
              | .array (first :: _) => first | o => o) =
            stripObj (match (Gen.Stream.get place ys Gen.Stream.DecodeParms).getD .null with
              | .array (first :: _) => first | o => o) := by
            generalize (Gen.Stream.get place xs Gen.Stream.DecodeParms).getD .null = p1 at hp ⊢
            generalize (Gen.Stream.get place ys Gen.Stream.DecodeParms).getD .null = p2 at hp ⊢
            cases p1 with
            | array a1 =>
              cases p2 with
              | array a2 =>
                have ha : stripItems a1 = stripItems a2 := by simp only [stripObj] at hp; injection hp
                cases a1 with
                | nil =>
                  cases a2 with
                  | nil => exact hp
                  | cons _ _ => simp [stripItems] at ha
                | cons x1 r1 =>
                  cases a2 with
                  | nil => simp [stripItems] at ha
                  | cons x2 r2 => simp only [stripItems, List.cons.injEq] at ha; exact ha.1
              | _ => simp only [stripObj] at hp; cases hp
            | _ =>
              cases p2 with
              | array _ => simp only [stripObj] at hp; cases hp
              | _ => exact hp
          have h1 := stripObj_follow place (match (Gen.Stream.get place xs Gen.Stream.DecodeParms).getD .null with
              | .array (first :: _) => first | o => o)
          have h2 := stripObj_follow place (match (Gen.Stream.get place ys Gen.Stream.DecodeParms).getD .null with
              | .array (first :: _) => first | o => o)
          have hent : stripEntries (place.follow (match (Gen.Stream.get place xs Gen.Stream.DecodeParms).getD .null with
              | .array (first :: _) => first | o => o)).entries =
            stripEntries (place.follow (match (Gen.Stream.get place ys Gen.Stream.DecodeParms).getD .null with
              | .array (first :: _) => first | o => o)).entries := by
            rw [stripEntries_entries, stripEntries_entries, h1, hfirst, ← h2]
          exact hcrypt _ _ hent
        · simp [hc]
      | array a1 =>
        cases o2 with
        | array a2 =>
          have ha : stripItems a1 = stripItems a2 := by simp only [stripObj] at ho; injection ho
          have hlen : a1.length = a2.length := by
            have := congrArg List.length ha
            simpa [stripItems_length] using this
          have hm := mapM_filterStep_strip place a2.length
            ((Gen.Stream.get place xs Gen.Stream.DecodeParms).getD .null)
            ((Gen.Stream.get place ys Gen.Stream.DecodeParms).getD .null)
            hp a1 a2 ha 0
          simp only [Nat.zero_add] at hm
          have hconv : ∀ (zs : List Object) (par : Object),
              ((zs.mapIdx (·, ·)).mapM (fun pair =>
                let own := match par with | .array all => all[pair.1]?.getD .null | object => if zs.length = 1 then object else .null
                match place.follow pair.2 with
                | .name "Crypt" => if pair.1 = 0 then .ok ("Crypt", (place.follow own).entries) else .error ⟨0, .filter "Crypt"⟩
                | .name name => .ok (name, (place.follow own).entries)
                | _ => .error ⟨0, .object⟩)) =
              (zs.mapIdx (fun i x => (i, x))).mapM (filterStep place zs.length par) := fun _ _ => rfl
          change (match ((a1.mapIdx (·, ·)).mapM (filterStep place a1.length ((Gen.Stream.get place xs Gen.Stream.DecodeParms).getD .null))) with
            | .ok (("Crypt", parameters) :: _) =>
              match Gen.CryptParameters.get place parameters Gen.CryptParameters.Name with
              | some (.name name) => some name
              | _ => some "Identity"
            | _ => none) =
            (match ((a2.mapIdx (·, ·)).mapM (filterStep place a2.length ((Gen.Stream.get place ys Gen.Stream.DecodeParms).getD .null))) with
            | .ok (("Crypt", parameters) :: _) =>
              match Gen.CryptParameters.get place parameters Gen.CryptParameters.Name with
              | some (.name name) => some name
              | _ => some "Identity"
            | _ => none)
          rw [hlen]
          cases hm1 : (a1.mapIdx (fun i x => (i, x))).mapM (filterStep place a2.length _) with
          | error e1 =>
            rw [hm1] at hm
            cases hm2 : (a2.mapIdx (fun i x => (i, x))).mapM (filterStep place a2.length _) with
            | error e2 => rfl
            | ok _ => rw [hm2] at hm; simp [Except.map] at hm
          | ok l1 =>
            rw [hm1] at hm
            cases hm2 : (a2.mapIdx (fun i x => (i, x))).mapM (filterStep place a2.length _) with
            | error _ => rw [hm2] at hm; simp [Except.map] at hm
            | ok l2 =>
              rw [hm2] at hm
              have hl : l1.map (fun (n, d) => (n, stripEntries d)) = l2.map (fun (n, d) => (n, stripEntries d)) := by
                simp only [Except.map, Except.ok.injEq] at hm; exact hm
              cases l1 with
              | nil =>
                cases l2 with
                | nil => rfl
                | cons _ _ => cases hl
              | cons p1 r1 =>
                cases l2 with
                | nil => cases hl
                | cons p2 r2 =>
                  rcases p1 with ⟨n1, d1⟩
                  rcases p2 with ⟨n2, d2⟩
                  simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hl
                  obtain ⟨⟨hnameEq, hdictEq⟩, _⟩ := hl
                  subst hnameEq
                  by_cases hc : n1 = "Crypt"
                  · subst hc; exact hcrypt d1 d2 hdictEq
                  · simp [hc]
        | _ => simp only [stripObj] at ho; cases ho
      | _ =>
        cases o2 with
        | name s2 => have := (stripObj_eq_name ho).2 s2 rfl; cases this
        | array _ => simp only [stripObj] at ho; cases ho
        | _ => rfl

private theorem stripEntries_streamMethod? (security : Security) (place : Place) (isEmbedded : Bool)
    (number generation : Nat) (xs ys : Dictionary) (h : stripEntries xs = stripEntries ys) :
    security.streamMethod? place isEmbedded number generation xs =
      security.streamMethod? place isEmbedded number generation ys := by
  unfold Security.streamMethod?
  rw [stripEntries_ownFilter? place xs ys h]
  have hl : (xs.lookup "Type").map stripObj = (ys.lookup "Type").map stripObj := by
    rw [← stripEntries_lookup, h, stripEntries_lookup]
  have ht : (place.follow ((xs.lookup "Type").getD .null) == .name "XRef") =
      (place.follow ((ys.lookup "Type").getD .null) == .name "XRef") := by
    have hd : stripObj ((xs.lookup "Type").getD .null) = stripObj ((ys.lookup "Type").getD .null) := by
      rw [stripObj_getD_null, stripObj_getD_null, hl]
    have hf : stripObj (place.follow ((xs.lookup "Type").getD .null)) =
        stripObj (place.follow ((ys.lookup "Type").getD .null)) := by
      rw [stripObj_follow, hd, ← stripObj_follow]
    have ⟨hnL, hnR⟩ := stripObj_eq_name hf
    cases h1 : place.follow ((xs.lookup "Type").getD .null) with
    | name s1 => rw [hnL s1 h1]
    | _ =>
      cases h2 : place.follow ((ys.lookup "Type").getD .null) with
      | name s2 =>
        have := hnR s2 h2
        rw [h1] at this; cases this
      | _ => rfl
  simp only [ht]

/-! ## `Object.eachString` and `Encrypt.encrypted` round-trip -/

mutual

private theorem eachString_stripObj {one : ByteArray → StateT Nat Option ByteArray} :
    ∀ {object sealedObj : Object} {u u' : Nat},
      (object.eachString one).run u = some (sealedObj, u') → stripObj sealedObj = stripObj object
  | .string _, _, _, _, h => by
    rw [Object.eachString] at h
    obtain ⟨_, _, _, h⟩ := stateT_bind_eq_some h
    cases h; rfl
  | .array _, _, _, _, h => by
    rw [Object.eachString] at h
    obtain ⟨_, _, hi, h⟩ := stateT_bind_eq_some h
    cases h; simp only [stripObj, eachItem_stripItems hi]
  | .dictionary _, _, _, _, h => by
    rw [Object.eachString] at h
    obtain ⟨_, _, he, h⟩ := stateT_bind_eq_some h
    cases h; simp only [stripObj, eachEntry_stripEntries he]
  | .stream _ _, _, _, _, h => by
    rw [Object.eachString] at h
    obtain ⟨_, _, he, h⟩ := stateT_bind_eq_some h
    cases h; simp only [stripObj, eachEntry_stripEntries he]
  | .null, _, _, _, h => by cases h; rfl
  | .boolean _, _, _, _, h => by cases h; rfl
  | .integer _, _, _, _, h => by cases h; rfl
  | .real _, _, _, _, h => by cases h; rfl
  | .name _, _, _, _, h => by cases h; rfl
  | .reference _ _, _, _, _, h => by cases h; rfl

private theorem eachItem_stripItems {one : ByteArray → StateT Nat Option ByteArray} :
    ∀ {items sealedItems : List Object} {u u' : Nat},
      (eachItem one items).run u = some (sealedItems, u') → stripItems sealedItems = stripItems items
  | [], _, _, _, h => by cases h; rfl
  | _ :: _, _, _, _, h => by
    rw [eachItem] at h
    obtain ⟨_, _, hi, h⟩ := stateT_bind_eq_some h
    obtain ⟨_, _, hr, h⟩ := stateT_bind_eq_some h
    cases h; simp only [stripItems, eachString_stripObj hi, eachItem_stripItems hr]

private theorem eachEntry_stripEntries {one : ByteArray → StateT Nat Option ByteArray} {isSig : Bool} :
    ∀ {entries sealedEntries : Dictionary} {u u' : Nat},
      (eachEntry one isSig entries).run u = some (sealedEntries, u') → stripEntries sealedEntries = stripEntries entries
  | [], _, _, _, h => by cases h; rfl
  | (k, v) :: rest, _, _, _, h => by
    rw [eachEntry] at h
    by_cases hskip : isSig && k == "Contents"
    · simp only [hskip, ↓reduceIte] at h
      obtain ⟨w, _, hv, h⟩ := stateT_bind_eq_some h
      obtain ⟨_, _, hr, h⟩ := stateT_bind_eq_some h
      obtain ⟨rfl, _⟩ := h
      have hvEq : w = v := by
        change some (v, _) = some (w, _) at hv
        exact (Prod.mk.inj (Option.some.inj hv)).1.symm
      rw [hvEq]
      simp only [stripEntries, eachEntry_stripEntries hr]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, hv, h⟩ := stateT_bind_eq_some h
      obtain ⟨_, _, hr, h⟩ := stateT_bind_eq_some h
      obtain ⟨rfl, _⟩ := h
      simp only [stripEntries, eachString_stripObj hv, eachEntry_stripEntries hr]

end

mutual

private theorem eachString_decrypt_encrypt {enc : ByteArray → Nat → Option ByteArray}
    {dec : ByteArray → Option ByteArray} (hinv : ∀ b u r, enc b u = some r → dec r = some b) :
    ∀ {object sealedObj : Object} {u u' : Nat},
      (Object.eachString (m := StateT Nat Option) (fun b u => (enc b u).map (·, u + 1)) object).run u = some (sealedObj, u') →
      Object.eachString (m := Option) dec sealedObj = some object
  | .string b, _, u, _, h => by
    rw [Object.eachString] at h
    obtain ⟨_, _, hmap, h⟩ := stateT_bind_eq_some h
    obtain ⟨rfl, _⟩ := h
    obtain ⟨r, hr, hpair⟩ := Option.map_eq_some_iff.mp hmap
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, _⟩ := hpair
    simp only [Object.eachString, hinv b u r hr]
    rfl
  | .array _, _, _, _, h => by
    rw [Object.eachString] at h
    obtain ⟨_, _, hi, h⟩ := stateT_bind_eq_some h
    obtain ⟨rfl, _⟩ := h
    simp only [Object.eachString, eachItem_decrypt_encrypt hinv hi]; rfl
  | .dictionary entries, _, _, _, h => by
    rw [Object.eachString] at h
    obtain ⟨sealedEntries, _, he, h⟩ := stateT_bind_eq_some h
    obtain ⟨rfl, _⟩ := h
    have hsig : (sealedEntries.lookup "ByteRange").isSome = (entries.lookup "ByteRange").isSome := by
      have hl : (sealedEntries.lookup "ByteRange").map stripObj = (entries.lookup "ByteRange").map stripObj := by
        rw [← stripEntries_lookup, eachEntry_stripEntries he, stripEntries_lookup]
      simpa using congrArg Option.isSome hl
    simp only [Object.eachString, hsig, eachEntry_decrypt_encrypt hinv he]; rfl
  | .stream _ _, _, _, _, h => by
    rw [Object.eachString] at h
    obtain ⟨_, _, he, h⟩ := stateT_bind_eq_some h
    obtain ⟨rfl, _⟩ := h
    simp only [Object.eachString, eachEntry_decrypt_encrypt hinv he]; rfl
  | .null, _, _, _, h => by cases h; rfl
  | .boolean _, _, _, _, h => by cases h; rfl
  | .integer _, _, _, _, h => by cases h; rfl
  | .real _, _, _, _, h => by cases h; rfl
  | .name _, _, _, _, h => by cases h; rfl
  | .reference _ _, _, _, _, h => by cases h; rfl

private theorem eachItem_decrypt_encrypt {enc : ByteArray → Nat → Option ByteArray}
    {dec : ByteArray → Option ByteArray} (hinv : ∀ b u r, enc b u = some r → dec r = some b) :
    ∀ {items sealedItems : List Object} {u u' : Nat},
      (eachItem (m := StateT Nat Option) (fun b u => (enc b u).map (·, u + 1)) items).run u = some (sealedItems, u') →
      eachItem (m := Option) dec sealedItems = some items
  | [], _, _, _, h => by cases h; rfl
  | _ :: _, _, _, _, h => by
    rw [eachItem] at h
    obtain ⟨_, _, hi, h⟩ := stateT_bind_eq_some h
    obtain ⟨_, _, hr, h⟩ := stateT_bind_eq_some h
    obtain ⟨rfl, _⟩ := h
    simp only [eachItem, eachString_decrypt_encrypt hinv hi, eachItem_decrypt_encrypt hinv hr]; rfl

private theorem eachEntry_decrypt_encrypt {enc : ByteArray → Nat → Option ByteArray}
    {dec : ByteArray → Option ByteArray} (hinv : ∀ b u r, enc b u = some r → dec r = some b)
    {isSig : Bool} :
    ∀ {entries sealedEntries : Dictionary} {u u' : Nat},
      (eachEntry (m := StateT Nat Option) (fun b u => (enc b u).map (·, u + 1)) isSig entries).run u = some (sealedEntries, u') →
      eachEntry (m := Option) dec isSig sealedEntries = some entries
  | [], _, _, _, h => by cases h; rfl
  | (k, v) :: rest, _, _, _, h => by
    rw [eachEntry] at h
    by_cases hskip : isSig && k == "Contents"
    · simp only [hskip, ↓reduceIte] at h
      obtain ⟨w, _, hv, h⟩ := stateT_bind_eq_some h
      obtain ⟨_, _, hr, h⟩ := stateT_bind_eq_some h
      obtain ⟨rfl, _⟩ := h
      have hvEq : w = v := by
        change some (v, _) = some (w, _) at hv
        exact (Prod.mk.inj (Option.some.inj hv)).1.symm
      rw [hvEq]
      simp only [eachEntry, hskip, ↓reduceIte, eachEntry_decrypt_encrypt hinv hr]; rfl
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, hv, h⟩ := stateT_bind_eq_some h
      obtain ⟨_, _, hr, h⟩ := stateT_bind_eq_some h
      obtain ⟨rfl, _⟩ := h
      simp only [eachEntry, hskip, Bool.false_eq_true, ↓reduceIte,
        eachString_decrypt_encrypt hinv hv, eachEntry_decrypt_encrypt hinv hr]; rfl

end

private theorem security_decrypt_encrypt {security : Security} {key : ByteArray}
    (hkeys : security.keys = []) (hopen : security.opened.map (·.2) = some key)
    {method : Method} {number generation : Nat} {vector : Crypto.Block} {data result : ByteArray}
    {isObjectKey : Bool} {filter : String}
    (h : method.encrypt (if isObjectKey then method.objectKey key number generation else key) vector data = some result) :
    security.decrypt method number generation result isObjectKey filter = some data := by
  unfold Security.decrypt
  by_cases hid : method = .identity
  · subst hid
    simpa [Method.encrypt] using h.symm
  · simp only [hid, ↓reduceIte, hkeys, List.lookup_nil, hopen]
    exact Method.decrypt_encrypt h

private theorem encrypted_roundtrip {security security' : Security} {key : ByteArray}
    {place : Place} {chance : Encrypt.Chance} {number generation : Nat} {object sealed : Object}
    (_hkeys : security.keys = []) (hkeys' : security'.keys = [])
    (hopen : security.opened.map (·.2) = some key) (hopen' : security'.opened.map (·.2) = some key)
    (hstr : security'.strings = security.strings) (hstm : security'.streams = security.streams)
    (hemb : security'.embedded = security.embedded) (hnamed : security'.named = security.named)
    (hdict : security'.dictionary = security.dictionary) (hmeta : security'.metadata = security.metadata)
    (h : Encrypt.encrypted security place (File.embeddedFiles place) chance number generation object = some sealed) :
    match object, sealed with
    | .stream entries data, .stream _ sealedData =>
      security'.unlock number generation sealed = some (.stream entries sealedData) ∧
      (security.dictionary ≠ some (number, generation) →
        security'.streamData place ((File.embeddedFiles place).contains number) number generation entries sealedData = some data)
    | _, _ => security'.unlock number generation sealed = some object := by
  unfold Encrypt.encrypted at h
  by_cases hd : security.dictionary = some (number, generation)
  · simp only [hd, ↓reduceIte, pure, Option.some.injEq] at h
    subst h
    have hdec_dict : security'.unlock number generation object = some object := by
      simp only [Security.unlock, hdict, hd, ↓reduceIte]
    cases object with
    | stream _ _ => exact ⟨hdec_dict, fun hne => absurd hd hne⟩
    | _ => exact hdec_dict
  · simp only [hd, ↓reduceIte] at h
    obtain ⟨⟨access, key'⟩, hopenEq⟩ : ∃ p, security.opened = some p := by
      cases ho : security.opened with
      | none => simp [ho] at hopen
      | some p => exact ⟨p, rfl⟩
    have hkeyEq : key' = key := by simpa [hopenEq] using hopen
    subst hkeyEq
    rw [hopenEq] at h
    dsimp only [bind, Option.bind] at h
    obtain ⟨⟨value, use⟩, hrun, hrest⟩ := option_bind_eq_some_iff.mp h
    have hinv : ∀ b u r,
        security.strings.encrypt (security.strings.objectKey key' number generation) (chance number u) b = some r →
        security'.decrypt security'.strings number generation r (filter := "StrF") = some b := by
      intro b u r hr
      rw [hstr]
      exact security_decrypt_encrypt hkeys' hopen' hr
    have hunlock := eachString_decrypt_encrypt hinv hrun
    have hstrip := eachString_stripObj hrun
    have hdict' : security'.dictionary ≠ some (number, generation) := by rw [hdict]; exact hd
    cases object with
    | stream entries data =>
      rw [Object.eachString] at hrun
      obtain ⟨sealedEntries, _, hentries, hrunRet⟩ := stateT_bind_eq_some hrun
      cases hrunRet
      obtain ⟨⟨method, isObjectKey⟩, hmethod, hsealedData⟩ := option_bind_eq_some_iff.mp hrest
      obtain ⟨sealedData, hencData, hret⟩ := option_bind_eq_some_iff.mp hsealedData
      cases hret
      refine ⟨?_, fun _ => ?_⟩
      · simp only [Security.unlock, hdict', ↓reduceIte, Object.eachString,
          eachEntry_decrypt_encrypt hinv hentries]
        rfl
      · unfold Security.streamData
        have hsm : security'.streamMethod? place ((File.embeddedFiles place).contains number)
            number generation entries =
          security.streamMethod? place ((File.embeddedFiles place).contains number)
            number generation sealedEntries := by
          have hs : security'.streamMethod? place ((File.embeddedFiles place).contains number)
              number generation entries =
            security.streamMethod? place ((File.embeddedFiles place).contains number)
              number generation entries := by
            simp only [Security.streamMethod?, hnamed, hmeta, hemb, hstm]
          rw [hs]
          exact stripEntries_streamMethod? security place _ number generation entries sealedEntries
            (eachEntry_stripEntries hentries).symm
        rw [hsm, hmethod]
        dsimp only [Option.bind]
        exact security_decrypt_encrypt hkeys' hopen' hencData
    | null | boolean _ | integer _ | real _ | name _ | string _ | array _ | dictionary _ | reference _ _ =>
      cases value with
      | stream _ _ => simp [stripObj] at hstrip
      | _ =>
        cases hrest
        simp only [Security.unlock, hdict', ↓reduceIte, hunlock]

/-! ## `Encrypt.Choice.isPossible` and `Encrypt.Choice.handler` helpers -/

private theorem isPossible_spec {choice : Encrypt.Choice} (h : choice.isPossible = true) :
    (choice.revision = 2 ∨ choice.revision = 3 ∨ choice.revision = 4 ∨ choice.revision = 6) ∧
    (0 < choice.length ∧ choice.length ≤ 32) ∧
    (choice.revision ≤ 4 → choice.length ≤ 16) ∧
    choice.method.takes choice.length ∧
    (∀ m ∈ choice.embedded.toList, m.takes choice.length) := by
  unfold Encrypt.Choice.isPossible at h
  cases hr : choice.revision with
  | zero => simp [hr] at h
  | succ r =>
    cases r with
    | zero => simp [hr] at h
    | succ r =>
      cases r with
      | zero =>
        simp [hr] at h
        obtain ⟨⟨hl, hm, he⟩, _⟩ := h
        refine ⟨Or.inl rfl, by omega, fun _ => by omega, ?_, ?_⟩
        · simp [hm, Method.takes, hl]
        · intro m hm'; simp [he] at hm'
      | succ r =>
        cases r with
        | zero =>
          simp [hr] at h
          obtain ⟨⟨⟨hl1, hl2⟩, hm, he⟩, _⟩ := h
          refine ⟨Or.inr (Or.inl rfl), by omega, fun _ => hl2, ?_, ?_⟩
          · simp [hm, Method.takes]; omega
          · intro m hm'; simp [he] at hm'
        | succ r =>
          cases r with
          | zero =>
            simp [hr] at h
            obtain ⟨hl, hnot⟩ := h
            have htakes : ∀ m, m ≠ Method.aes256 → m.takes choice.length := by
              intro m hne
              cases m with
              | identity => trivial
              | rc4 => simp [Method.takes, hl]
              | aes128 => simp [Method.takes, hl]
              | aes256 => exact absurd rfl hne
            refine ⟨Or.inr (Or.inr (Or.inl rfl)), by omega, fun _ => by omega, ?_, ?_⟩
            · exact htakes _ (fun heq => by rw [heq] at hnot; exact hnot.1 rfl)
            · intro m hm'
              exact htakes _ (fun heq => by
                subst heq
                cases hemb : choice.embedded with
                | none => simp [hemb] at hm'
                | some e =>
                  simp [hemb] at hm'
                  exact hnot.2 (by rw [hemb, hm']))
          | succ r =>
            cases r with
            | zero => simp [hr] at h
            | succ r =>
              cases r with
              | zero =>
                simp [hr] at h
                obtain ⟨hl, hm, he⟩ := h
                have htakes : ∀ m, (m = Method.aes256 ∨ m = Method.identity) → m.takes choice.length := by
                  intro m hor
                  rcases hor with rfl | rfl
                  · simp [Method.takes, hl]
                  · trivial
                refine ⟨Or.inr (Or.inr (Or.inr rfl)), by omega, fun hle => by omega, htakes _ hm, ?_⟩
                intro m hm'
                cases hemb : choice.embedded with
                | none => simp [hemb] at hm'
                | some e =>
                  simp [hemb] at hm' he
                  subst hm'
                  exact htakes _ he
              | succ r => simp [hr] at h

private theorem open?_owner_eq {handler : Handler} {owner key : ByteArray}
    (hrev : handler.revision ≤ 4 → handler.asOwner owner = some key)
    (hrev6 : ¬handler.revision ≤ 4 → Handler.as6 owner handler.user handler.owner handler.ownerKey = some key) :
    handler.open? owner = some (.owner, key) := by
  unfold Handler.open?
  by_cases h : handler.revision ≤ 4
  · rw [ite_eq_left h, hrev h]
  · rw [ite_eq_right h, hrev6 h]

private theorem open?_user_spec {handler : Handler} {user key : ByteArray}
    (hrev : handler.revision ≤ 4 → handler.asUser user = some key)
    (hrev6 : ¬handler.revision ≤ 4 → Handler.as6 user .empty handler.user handler.userKey = some key) :
    handler.open? user = some (.user, key) ∨ ∃ k, handler.open? user = some (.owner, k) := by
  unfold Handler.open?
  by_cases h : handler.revision ≤ 4
  · rw [ite_eq_left h]
    cases ho : handler.asOwner user with
    | none => left; rw [hrev h]; rfl
    | some k => right; exact ⟨k, rfl⟩
  · rw [ite_eq_right h]
    cases ho : Handler.as6 user handler.user handler.owner handler.ownerKey with
    | none => left; rw [hrev6 h]; rfl
    | some k => right; exact ⟨k, rfl⟩

private theorem handler_ok_unpack {choice : Encrypt.Choice} {passwords : Encrypt.Passwords}
    {identifier : ByteArray} {chance : Encrypt.Chance} {handler : Handler} {key : ByteArray}
    (h : choice.handler passwords identifier chance = .ok (handler, key)) :
    choice.isPossible = true ∧
    ∃ user owner : ByteArray,
      Handler.bytesOf? choice.revision passwords.user = .ok (some user) ∧
      (match passwords.owner with
       | none => owner = user
       | some p => Handler.bytesOf? choice.revision p = .ok (some owner)) ∧
      (if choice.revision ≤ 4 then
        Encrypt.Choice.handler.older
          { revision := choice.revision, length := choice.length, permissions := choice.permissions,
            encryptsMetadata := choice.encryptsMetadata, identifier } owner user
      else
        Encrypt.Choice.handler.sixth chance
          { revision := choice.revision, length := choice.length, permissions := choice.permissions,
            encryptsMetadata := choice.encryptsMetadata, identifier } owner user) = some (handler, key) := by
  unfold Encrypt.Choice.handler at h
  cases hposs : choice.isPossible with
  | false => rw [hposs] at h; cases h
  | true =>
    rw [hposs] at h
    refine ⟨rfl, ?_⟩
    dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hu : Handler.bytesOf? choice.revision passwords.user with
    | error e => rw [hu] at h; cases h
    | ok optU =>
      rw [hu] at h
      cases optU with
      | none => cases h
      | some user =>
        dsimp only [pure, Except.pure] at h
        cases hpo : passwords.owner with
        | none =>
          rw [hpo] at h
          simp only [Option.mapM, Option.getD, pure, Except.pure, ne_eq, not_true_eq_false,
            decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
          refine ⟨user, user, rfl, rfl, ?_⟩
          cases hres : (if choice.revision ≤ 4 then _ else _) with
          | none => rw [hres] at h; cases h
          | some all => rw [hres] at h; cases h; rfl
        | some p =>
          rw [hpo] at h
          dsimp only [Option.mapM] at h
          cases hp : Handler.bytesOf? choice.revision p with
          | error e => rw [hp] at h; cases h
          | ok optP =>
            rw [hp] at h
            cases optP with
            | none => cases h
            | some owner =>
              dsimp only [Functor.map, Except.map, Option.map, Option.getD, pure, Except.pure, bind, Except.bind] at h
              refine ⟨user, owner, rfl, hp, ?_⟩
              split at h
              · cases h
              · cases hres : (if choice.revision ≤ 4 then
                    Encrypt.Choice.handler.older
                      { revision := choice.revision, length := choice.length, permissions := choice.permissions,
                        encryptsMetadata := choice.encryptsMetadata, identifier } owner user
                  else
                    Encrypt.Choice.handler.sixth chance
                      { revision := choice.revision, length := choice.length, permissions := choice.permissions,
                        encryptsMetadata := choice.encryptsMetadata, identifier } owner user) with
                | none =>
                  rw [hres] at h
                  by_cases hid : choice.method = .identity ∧ ¬owner = user <;>
                    simp [hid, throw, throwThe, MonadExceptOf.throw] at h
                | some all =>
                  rw [hres] at h
                  by_cases hid : choice.method = .identity ∧ ¬owner = user
                  · simp [hid, throw, throwThe, MonadExceptOf.throw] at h
                  · simp [hid] at h; rw [h]

end DecryptEncrypt

/-- spec 070 FR8, FR22: for every valid configuration of the standard security handler
(revisions 2, 3, 4 and 6):
1. `choice.method` and any `choice.embedded` method accept keys of `key.size` bytes, and
   `Method.decrypt` inverts `Method.encrypt` for the file key and every object key.
2. `Security.unlock` and `Security.streamData` invert `Encrypt.encrypted` for any
   standard-handler `Security` holding the same `key` (whether opened as owner or user).
3. The handler's password checks accept the owner and user passwords that made `key`
   (and the empty user password without prompting), characterize every accepted password
   input as an exact biconditional, and in revision 6 `Perms` confirms `P` and
   `EncryptMetadata`. -/
theorem decrypt_encrypt {choice : Encrypt.Choice} {passwords : Encrypt.Passwords}
    {identifier : ByteArray} {chance : Encrypt.Chance} {handler : Handler} {key : ByteArray}
    (h : choice.handler passwords identifier chance = .ok (handler, key)) :
    (choice.revision = 2 ∨ choice.revision = 3 ∨ choice.revision = 4 ∨ choice.revision = 6) ∧
    key.size = choice.length ∧
    handler.revision = choice.revision ∧
    handler.length = choice.length ∧
    choice.method.takes key.size ∧
    (∀ m ∈ choice.embedded.toList, m.takes key.size) ∧
    (∀ (method : Method), method.takes key.size → ∀ (number generation : Nat) (isObjectKey : Bool)
      (vector : Crypto.Block) (data : ByteArray),
      let k := if isObjectKey then method.objectKey key number generation else key
      ∃ result, method.encrypt k vector data = some result ∧ method.decrypt k result = some data) ∧
    (∀ (security security' : Security) (place : Place) (chance' : Encrypt.Chance)
      (number generation : Nat) (object sealed : Object),
      security.keys = [] → security'.keys = [] →
      security.opened.map (·.2) = some key → security'.opened.map (·.2) = some key →
      security'.strings = security.strings → security'.streams = security.streams →
      security'.embedded = security.embedded → security'.named = security.named →
      security'.dictionary = security.dictionary → security'.metadata = security.metadata →
      Encrypt.encrypted security place (File.embeddedFiles place) chance' number generation object = some sealed →
      (match object, sealed with
       | .stream entries data, .stream _ sealedData =>
         security'.unlock number generation sealed = some (.stream entries sealedData) ∧
         (security.dictionary ≠ some (number, generation) →
           security'.streamData place ((File.embeddedFiles place).contains number) number generation entries sealedData = some data)
       | _, _ => security'.unlock number generation sealed = some object)) ∧
    (∃ user owner : ByteArray,
      Handler.bytesOf? choice.revision passwords.user = .ok (some user) ∧
      (match passwords.owner with
       | none => owner = user
       | some p => Handler.bytesOf? choice.revision p = .ok (some owner)) ∧
      handler.open? owner = some (.owner, key) ∧
      (handler.open? user = some (.user, key) ∨ ∃ k, handler.open? user = some (.owner, k)) ∧
      (user = .empty → handler.openWithout? = some key) ∧
      (if choice.revision ≤ 4 then
        handler.asOwner owner = some key ∧
        handler.asUser user = some key ∧
        (∀ p, handler.asUser p = some key ↔ handler.fileKey p = key) ∧
        (∀ p, handler.ownerSecret p = handler.ownerSecret owner → handler.asOwner p = some key) ∧
        (∀ p k, handler.asOwner p = some k ↔
          ∃ recovered, Handler.chained (handler.ownerSecret p) handler.counters recovered = some handler.owner ∧
            handler.asUser recovered = some k)
      else
        handler.owner.size = 48 ∧
        handler.user.size = 48 ∧
        handler.ownerKey.size = 32 ∧
        handler.userKey.size = 32 ∧
        handler.sealed.size = 16 ∧
        handler.sealedPermissions? key = some (handler.permissionBits, handler.encryptsMetadata) ∧
        handler.confirms key = true ∧
        Handler.as6 owner handler.user handler.owner handler.ownerKey = some key ∧
        Handler.as6 user .empty handler.user handler.userKey = some key ∧
        (∀ p k, Handler.as6 p .empty handler.user handler.userKey = some k ↔
          Handler.hash p (handler.user.extract 32 40) .empty = some (handler.user.extract 0 32) ∧
          ∃ s, Handler.hash p (handler.user.extract 40 48) .empty = some s ∧
            Handler.sealKey s k = some handler.userKey) ∧
        (∀ p k, Handler.as6 p handler.user handler.owner handler.ownerKey = some k ↔
          Handler.hash p (handler.owner.extract 32 40) handler.user = some (handler.owner.extract 0 32) ∧
          ∃ s, Handler.hash p (handler.owner.extract 40 48) handler.user = some s ∧
            Handler.sealKey s k = some handler.ownerKey))) := by
  obtain ⟨hposs, user, owner, huserBytes, hownerBytes, hrest⟩ := DecryptEncrypt.handler_ok_unpack h
  obtain ⟨hrev, _, hlenLe16, hmethTakes, hembTakes⟩ := DecryptEncrypt.isPossible_spec hposs
  let baseHandler : Handler := {
    revision := choice.revision, length := choice.length, permissions := choice.permissions,
    encryptsMetadata := choice.encryptsMetadata, identifier }
  have methodRoundtrip : key.size = choice.length →
      ∀ (method : Method), method.takes key.size → ∀ (number generation : Nat) (isObjectKey : Bool)
        (vector : Crypto.Block) (data : ByteArray),
        let k := if isObjectKey then method.objectKey key number generation else key
        ∃ result, method.encrypt k vector data = some result ∧ method.decrypt k result = some data := by
    intro _ method htakes number generation isObjectKey vector data
    have hktakes : method.takes (if isObjectKey then method.objectKey key number generation else key).size := by
      cases isObjectKey with
      | false => exact htakes
      | true => exact Method.takes_objectKey htakes number generation
    obtain ⟨result, hr⟩ := Option.isSome_iff_exists.mp (Method.encrypt_isSome hktakes vector data)
    exact ⟨result, hr, Method.decrypt_encrypt hr⟩
  have encRoundtrip :
      ∀ (security security' : Security) (place : Place) (chance' : Encrypt.Chance)
        (number generation : Nat) (object sealed : Object),
        security.keys = [] → security'.keys = [] →
        security.opened.map (·.2) = some key → security'.opened.map (·.2) = some key →
        security'.strings = security.strings → security'.streams = security.streams →
        security'.embedded = security.embedded → security'.named = security.named →
        security'.dictionary = security.dictionary → security'.metadata = security.metadata →
        Encrypt.encrypted security place (File.embeddedFiles place) chance' number generation object = some sealed →
        (match object, sealed with
         | .stream entries data, .stream _ sealedData =>
           security'.unlock number generation sealed = some (.stream entries sealedData) ∧
           (security.dictionary ≠ some (number, generation) →
             security'.streamData place ((File.embeddedFiles place).contains number) number generation entries sealedData = some data)
         | _, _ => security'.unlock number generation sealed = some object) := by
    intro s s' pl ch n g o sl hk hk' ho ho' hst hsm hem hn hd hm henc
    have := DecryptEncrypt.encrypted_roundtrip hk hk' ho ho' hst hsm hem hn hd hm henc
    cases o <;> cases sl <;> exact this
  by_cases hrev4 : choice.revision ≤ 4
  · rw [ite_eq_left hrev4] at hrest
    unfold Encrypt.Choice.handler.older at hrest
    obtain ⟨ownerEnt, hownerEnt, hrest⟩ := DecryptEncrypt.option_bind_eq_some_iff.mp hrest
    obtain ⟨userEnt, huserEnt, hpair⟩ := DecryptEncrypt.option_bind_eq_some_iff.mp hrest
    cases hpair
    let h1 : Handler := { baseHandler with owner := ownerEnt }
    let h2 : Handler := { h1 with user := userEnt }
    have hkeySize : (h1.fileKey user).size = choice.length :=
      DecryptEncrypt.size_fileKey h1 user (hlenLe16 hrev4)
    have hcheckSome : ∃ check, h1.userCheck (h1.fileKey user) = some check ∧
        (if h2.revision = 2 then h2.user else h2.user.extract 0 16) = check := by
      obtain ⟨check, hcheck, rfl⟩ := Option.map_eq_some_iff.mp huserEnt
      have hcsz := DecryptEncrypt.size_userCheck hcheck
      refine ⟨check, hcheck, ?_⟩
      by_cases hr2 : choice.revision = 2
      · simp [h2, h1, baseHandler, hr2]
      · simp only [h2, h1, baseHandler, hr2, ↓reduceIte] at hcsz ⊢
        rw [DecryptEncrypt.extract_append_left_le (by omega), DecryptEncrypt.extract_zero_eq hcsz]
    obtain ⟨check, hcheck, hownCheck⟩ := hcheckSome
    have hasUser_iff_key : ∀ p, h2.asUser p = some (h1.fileKey user) ↔ h2.fileKey p = h1.fileKey user := by
      intro p
      unfold Handler.asUser
      have huc : h2.userCheck = h1.userCheck := rfl
      rw [huc, hownCheck]
      constructor
      · intro hp
        dsimp only at hp
        by_cases hmatch : h1.userCheck (h2.fileKey p) = some check
        · rw [ite_eq_left hmatch] at hp; injection hp
        · rw [ite_eq_right hmatch] at hp; cases hp
      · intro hp
        dsimp only
        rw [hp, hcheck, ite_eq_left rfl]
    have hasUser_user : h2.asUser user = some (h1.fileKey user) :=
      (hasUser_iff_key user).mpr rfl
    have hasOwner_iff : ∀ p k, h2.asOwner p = some k ↔
        ∃ recovered, Handler.chained (h2.ownerSecret p) h2.counters recovered = some h2.owner ∧
          h2.asUser recovered = some k := by
      intro p k
      unfold Handler.asOwner
      rw [DecryptEncrypt.option_bind_eq_some_iff]
      simp only [DecryptEncrypt.chained_reverse_iff]
    have hasOwner_of_secret : ∀ p, h2.ownerSecret p = h2.ownerSecret owner →
        h2.asOwner p = some (h1.fileKey user) := by
      intro p hsec
      rw [hasOwner_iff]
      refine ⟨Handler.padded user, ?_, ?_⟩
      · rw [hsec]; exact hownerEnt
      · rw [hasUser_iff_key, DecryptEncrypt.fileKey_padded]
        rfl
    have hasOwner_owner : h2.asOwner owner = some (h1.fileKey user) :=
      hasOwner_of_secret owner rfl
    have hrev4_h2 : h2.revision ≤ 4 := hrev4
    have hopenOwner : h2.open? owner = some (.owner, h1.fileKey user) :=
      DecryptEncrypt.open?_owner_eq (fun _ => hasOwner_owner) (fun hne => absurd hrev4_h2 hne)
    have hopenUser := DecryptEncrypt.open?_user_spec (handler := h2) (user := user) (key := h1.fileKey user)
      (fun _ => hasUser_user) (fun hne => absurd hrev4_h2 hne)
    have hmTakes' : choice.method.takes (h1.fileKey user).size := by rw [hkeySize]; exact hmethTakes
    have heTakes' : ∀ m ∈ choice.embedded.toList, m.takes (h1.fileKey user).size := by
      intro m hm; rw [hkeySize]; exact hembTakes m hm
    refine ⟨hrev, hkeySize, rfl, rfl, hmTakes', heTakes',
      methodRoundtrip hkeySize, encRoundtrip, user, owner, huserBytes, hownerBytes,
      hopenOwner, hopenUser, ?_, ?_⟩
    · intro huserEmpty
      subst huserEmpty
      unfold Handler.openWithout?
      rw [ite_eq_left (show h2.revision ≤ 4 from hrev4)]
      exact hasUser_user
    · rw [ite_eq_left hrev4]
      exact ⟨hasOwner_owner, hasUser_user, hasUser_iff_key, hasOwner_of_secret, hasOwner_iff⟩
  · have hrev6 : choice.revision = 6 := by omega
    rw [ite_eq_right hrev4] at hrest
    unfold Encrypt.Choice.handler.sixth at hrest
    obtain ⟨⟨userEntry, userKey⟩, huser6, hrest⟩ := DecryptEncrypt.option_bind_eq_some_iff.mp hrest
    obtain ⟨⟨ownerEntry, ownerKey⟩, howner6, hrest⟩ := DecryptEncrypt.option_bind_eq_some_iff.mp hrest
    obtain ⟨sealed, hperms, hpair⟩ := DecryptEncrypt.option_bind_eq_some_iff.mp hrest
    cases hpair
    let key6 := (chance 0 0).bytes ++ (chance 0 1).bytes
    have hkeySize : key6.size = choice.length := by
      have hl6 : choice.length = 32 := by
        unfold Encrypt.Choice.isPossible at hposs
        simp [hrev6] at hposs
        exact hposs.1
      simp [key6, hl6]
    have hsaltSize : ∀ u, ((chance 0 u).bytes.extract 0 8).size = 8 ∧
        ((chance 0 u).bytes.extract 8 16).size = 8 := fun _ => ⟨by simp, by simp⟩
    have hchance4 : ((chance 0 4).bytes.extract 0 4).size = 4 := by simp
    obtain ⟨hueSz, hukSz, has6User⟩ := DecryptEncrypt.entries6_spec
      (hsaltSize 2).1 (hsaltSize 2).2 huser6
    obtain ⟨hoeSz, hokSz, has6Owner⟩ := DecryptEncrypt.entries6_spec
      (hsaltSize 3).1 (hsaltSize 3).2 howner6
    obtain ⟨hsealedSz, hsp, hconf⟩ := DecryptEncrypt.sealedPermissions?_sealPermissions hchance4 hperms
    let h6 : Handler := { baseHandler with user := userEntry, userKey, owner := ownerEntry, ownerKey, sealed }
    have hopenOwner : h6.open? owner = some (.owner, key6) :=
      DecryptEncrypt.open?_owner_eq (fun hle => absurd hle hrev4) (fun _ => has6Owner)
    have hopenUser := DecryptEncrypt.open?_user_spec (handler := h6) (user := user) (key := key6)
      (fun hle => absurd hle hrev4) (fun _ => has6User)
    have hmTakes' : choice.method.takes key6.size := by rw [hkeySize]; exact hmethTakes
    have heTakes' : ∀ m ∈ choice.embedded.toList, m.takes key6.size := by
      intro m hm; rw [hkeySize]; exact hembTakes m hm
    refine ⟨hrev, hkeySize, rfl, rfl, hmTakes', heTakes',
      methodRoundtrip hkeySize, encRoundtrip, user, owner, huserBytes, hownerBytes,
      hopenOwner, hopenUser, ?_, ?_⟩
    · intro huserEmpty
      subst huserEmpty
      unfold Handler.openWithout?
      rw [ite_eq_right (show ¬h6.revision ≤ 4 from hrev4)]
      exact has6User
    · rw [ite_eq_right hrev4]
      exact ⟨hoeSz, hueSz, hokSz.trans (by simp), hukSz.trans (by simp),
        hsealedSz, hsp, hconf, has6Owner, has6User,
        fun p k => DecryptEncrypt.as6_eq_some_iff p .empty h6.user h6.userKey k,
        fun p k => DecryptEncrypt.as6_eq_some_iff p h6.user h6.owner h6.ownerKey k⟩

end Pdf
