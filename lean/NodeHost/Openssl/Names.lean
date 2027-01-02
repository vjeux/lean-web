import NodeHost.Gen.OpensslNames
import NodeHost.Openssl.Types

/-!
# How OpenSSL knows its algorithms by name

The lists in `NodeHost.Gen.OpensslNames` are OpenSSL's own tables. The manual says that an algorithm has several names, and that capitals count as small letters in them (`crypto(7)`, "ALGORITHM FETCHING"). It leaves open what
everybody sees of it: which name comes first, in which order `EVP_MD_do_all_provided(3)` goes over the algorithms of a kind, and which number a name has, which stands in the text of an error. That comes from how the library keeps the
names, so these functions follow its files, to which each has its link (spec 021 DEC-15). `NodeHost.Calls.NamesTest` holds all of it to what the release answers.
-/

namespace NodeHost.Openssl

/-- A name as the library compares it: capitals count as small letters. -/
def key (name : String) : String := .ofList (name.toList.map Char.toLower)

/-! ## Objects -/

def objectsByNumber : Std.HashMap Nat Gen.Object := .ofList (Gen.objects.map fun own => (own.nid, own))
/-- The objects in the order of their short names, in which capitals count, and of several with one name by their numbers (`sn_objs` in [`crypto/objects/obj_dat.pl`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/objects/obj_dat.pl)). -/
def objectsInOrder : Array Gen.Object := (Gen.objects.mergeSort fun a b => a.short < b.short || (a.short == b.short && a.nid ≤ b.nid)).toArray
/-- The object with a short name: of several, which are three without an entry of their own, the one that a search by halves meets first ([`crypto/bsearch.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/bsearch.c)). -/
def objectByShort? (short : String) : Option Gen.Object := go 64 0 objectsInOrder.size
where
  go : Nat → (from_ to_ : Nat) → Option Gen.Object
    | 0, _, _ => none
    | fuel + 1, from_, to_ =>
      if from_ ≥ to_ then none else
        let i := from_ + (to_ - from_) / 2
        let own := objectsInOrder[i]!
        if own.short == short then some own else if short < own.short then go fuel from_ i else go fuel (i + 1) to_

def shortName (nid : Nat) : String := ((objectsByNumber[nid]?).map (·.short)).getD ""
def longName (nid : Nat) : String := ((objectsByNumber[nid]?).map (·.long)).getD ""
/-- The number of an object by its short name, and 0 for none. -/
def numberOf (short : String) : Nat := ((objectByShort? short).map (·.nid)).getD 0

/-- An identifier in numbers with points. -/
def dotted (arcs : List Nat) : String := ".".intercalate (arcs.map toString)
/-- The identifier of an object, when it has one. -/
def identifier? (nid : Nat) : Option String := objectsByNumber[nid]?.bind fun own => if own.arcs.isEmpty then none else some (dotted own.arcs)

/-! ## The names of the methods that are older than providers

They stand in one table for all kinds, [`crypto/objects/o_names.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/objects/o_names.c). Its chains decide in which order `ossl_namemap_stored` meets them. -/

/-- The two kinds of names here, by their numbers `OBJ_NAME_TYPE_MD_METH` and `OBJ_NAME_TYPE_CIPHER_METH`. -/
inductive OlderKind where
  | digest | cipher
deriving DecidableEq, Repr
def OlderKind.number : OlderKind → UInt64
  | .digest => 1
  | .cipher => 2

/-- A name in the table. -/
structure OlderName where
  kind : OlderKind
  name : String
  /-- The place of a method in the list of its kind, or another name. -/
  leads : Nat ⊕ String

/-- `ossl_lh_strcasehash` of [`crypto/lhash/lhash.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/lhash/lhash.c): a number for a name, for which capitals count as small letters. -/
def hashOf (name : String) : UInt64 :=
  let (own, _) := name.toUTF8.toList.foldl (init := ((0 : UInt64), (0x100 : UInt64))) fun (own, n) c =>
    let v := n ||| (c.toUInt64 &&& ~~~(0x20 : UInt64))
    let r := ((v >>> 2) ^^^ v) &&& 0xF
    (((own <<< r ||| own >>> (32 - r)) &&& 0xFFFFFFFF) ^^^ (v * v), n + 0x100)
  own >>> 16 ^^^ own

/-- A table of names as [`crypto/lhash/lhash.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/lhash/lhash.c) has it: chains, of which one is divided into two each time that there are twice as many names as chains. -/
structure Table where
  chains : Array (List (UInt64 × OlderName)) := .replicate 8 []
  /-- How many chains there were when all had been divided the last time (`pmax`). -/
  half : Nat := 8
  count : Nat := 0

/-- The chain of a name (`getrn`): the first ones are divided already. -/
def Table.place (t : Table) (hash : UInt64) : Nat :=
  let i := hash.toNat % t.half
  if i < t.chains.size - t.half then hash.toNat % (2 * t.half) else i

/-- `expand`: the next chain is divided, and what goes to the new one stands there the other way round. -/
def Table.divided (t : Table) : Table :=
  let i := t.chains.size - t.half
  let (stays, goes) := ((t.chains[i]?).getD []).partition fun own => own.1.toNat % (2 * t.half) = i
  { t with chains := (t.chains.setIfInBounds i stays).push goes.reverse, half := if i + 1 ≥ t.half then 2 * t.half else t.half }

/-- `OPENSSL_LH_insert`, as `OBJ_NAME_add` calls it: a name that is there already is written as it is now, and leads where it leads now, and stays in its place. -/
def Table.insert (t : Table) (own : OlderName) : Table :=
  let t := if t.count * 256 / t.chains.size ≥ 512 then t.divided else t
  let hash := hashOf own.name ^^^ own.kind.number
  let i := t.place hash
  let isSame (other : UInt64 × OlderName) := other.1 == hash && other.2.kind == own.kind && key other.2.name == key own.name
  if ((t.chains[i]?).getD []).any isSame then { t with chains := t.chains.modify i (·.map fun other => if isSame other then (hash, own) else other) }
  else { t with chains := t.chains.modify i (· ++ [(hash, own)]), count := t.count + 1 }

/-- `OBJ_NAME_do_all`: the names of a kind, from the last chain to the first one. -/
def Table.all (t : Table) (kind : OlderKind) : List OlderName :=
  t.chains.toList.reverse.flatMap fun chain => chain.filterMap fun (_, own) => if own.kind == kind then some own else none

/-- `EVP_add_cipher` and `EVP_add_digest` of [`crypto/evp/names.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/names.c): a method gets the two names of its object, and the two of a digest's signature with RSA lead to its short one. -/
def Table.add (t : Table) (kind : OlderKind) (i nid : Nat) (signature : Nat := 0) : Table :=
  let t := (t.insert ⟨kind, shortName nid, .inl i⟩).insert ⟨kind, longName nid, .inl i⟩
  if signature = 0 || signature = nid then t else (t.insert ⟨kind, shortName signature, .inr (shortName nid)⟩).insert ⟨kind, longName signature, .inr (shortName nid)⟩

/-- All of them: the library adds its ciphers first (`OPENSSL_init_crypto` in [`crypto/init.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/init.c)), each list in its order. -/
def olderNames : Table :=
  let t := Gen.addedCiphers.zipIdx.foldl (init := ({} : Table)) fun t (own, i) => match own with
    | .method own => t.add .cipher i own.nid
    | .alias name to_ => t.insert ⟨.cipher, name, .inr to_⟩
  Gen.addedDigests.zipIdx.foldl (init := t) fun t (own, i) => match own with
    | .method own => t.add .digest i own.nid own.signature
    | .alias name to_ => t.insert ⟨.digest, name, .inr to_⟩

/-- The names of a kind in the order of their letters, as `EVP_MD_do_all_sorted` and `EVP_CIPHER_do_all_sorted` go over them. -/
def olderInOrder (kind : OlderKind) : List OlderName := (olderNames.all kind).mergeSort fun a b => a.name ≤ b.name

def olderPlaces (kind : OlderKind) : Std.HashMap String (Nat ⊕ String) := .ofList ((olderNames.all kind).map fun own => (key own.name, own.leads))
def olderDigestPlaces : Std.HashMap String (Nat ⊕ String) := olderPlaces .digest
def olderCipherPlaces : Std.HashMap String (Nat ⊕ String) := olderPlaces .cipher

/-- `OBJ_NAME_get`: the place of the method that a name leads to, over ten other names at most. -/
def placeBy (places : Std.HashMap String (Nat ⊕ String)) (name : String) : Option Nat := go 11 name
where
  go : Nat → String → Option Nat
    | 0, _ => none
    | fuel + 1, name => match places[key name]? with
      | some (.inl i) => some i
      | some (.inr to_) => go fuel to_
      | none => none

/-! ## The numbers of names, [`crypto/core_namemap.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/core_namemap.c)

All names of one algorithm have one number, by which the library goes from there on: to the algorithm of a kind, in the order of a kind, and into the text of an error. -/

/-- The number of a name, or 0 when nobody knows it. -/
def Names.number (own : Names) (name : String) : Nat := (own.numbers[key name]?).getD 0
/-- All names with a number, in the order in which they came. -/
def Names.named (own : Names) (n : Nat) : List String := if n = 0 then [] else (own.all[n - 1]?).getD []

/-- `ossl_namemap_add_name`: the number of a name that is known, or else this number, or the next one for 0. -/
def Names.addOne (own : Names) (n : Nat) (name : String) : Names × Nat :=
  if name.isEmpty then (own, 0) else
  match own.numbers[key name]? with
  | some n => (own, n)
  | none =>
    let (n, all) := if n = 0 then (own.all.size + 1, own.all.push [name]) else (n, own.all.modify (n - 1) (· ++ [name]))
    ({ own with numbers := own.numbers.insert (key name) n, all }, n)

/-- `ossl_namemap_add_names`: names that belong together get the number of those among them that are known, or the next one. -/
def Names.add (own : Names) (names : List String) : Names :=
  let n := (names.findSome? fun name => own.numbers[key name]?).getD 0
  (names.foldl (fun (own, n) name => own.addOne n name) (own, n)).1

/-- `get_legacy_evp_names`: the names of an object, of the one that it stands for, and its identifier. -/
def Names.addObject (own : Names) (nid : Nat) (base : Nat := 0) (more : Option String := none) : Names :=
  let names := (if base = 0 then [] else [shortName base, longName base]) ++ (if nid = 0 then [] else [shortName nid, longName nid] ++ (identifier? nid).toList) ++ more.toList
  (names.foldl (fun (own, n) name => own.addOne n name) (own, 0)).1

/-- `EVP_CIPHER_get_type(3)`: the number of the object that has an identifier. Those of CFB with fewer bits, and those of RC2 and RC4 with shorter keys, have the one of the others, and a cipher without an identifier has none. -/
def typeOfCipher (nid : Nat) : Nat :=
  let short := shortName nid
  let to_ := [("RC2-64-CBC", "RC2-CBC"), ("RC2-40-CBC", "RC2-CBC"), ("RC4-40", "RC4"), ("AES-128-CFB8", "AES-128-CFB"), ("AES-128-CFB1", "AES-128-CFB"), ("AES-192-CFB8", "AES-192-CFB"), ("AES-192-CFB1", "AES-192-CFB"),
    ("AES-256-CFB8", "AES-256-CFB"), ("AES-256-CFB1", "AES-256-CFB"), ("DES-CFB8", "DES-CFB"), ("DES-CFB1", "DES-CFB"), ("DES-EDE3-CFB8", "DES-EDE3-CFB"), ("DES-EDE3-CFB1", "DES-EDE3-CFB")]
  let isSame := ["RC2-CBC", "RC4", "AES-128-CFB", "AES-192-CFB", "AES-256-CFB", "DES-CFB", "DES-EDE3-CFB"].contains short
  match to_.lookup short with
  | some other => numberOf other
  | none => if isSame || (identifier? nid).isSome then nid else 0

/-- `get_legacy_pkey_meth_names`: the names of a kind of key. One that stands for another (`ASN1_PKEY_ALIAS`) belongs to the other's names, but for SM2; and X9.42's Diffie-Hellman has the name `DHX` besides. -/
def Names.addKey (own : Names) (kind : Gen.KeyMethod) : Names :=
  if kind.nid = 0 then own
  else if kind.flags % 2 = 1 then own.addObject kind.nid (if shortName kind.nid == "SM2" then 0 else kind.base) kind.name
  else
    let own := if shortName kind.nid == "dhpublicnumber" then own.addObject kind.nid 0 (some "DHX") else own
    own.addObject kind.nid 0 kind.name

/-- `ossl_namemap_stored`: what is there before any provider has said a name: the ciphers, the digests and the kinds of keys that are older. -/
def Names.stored : Names :=
  let ciphers := (olderNames.all .cipher).filterMap fun own => match placeBy olderCipherPlaces own.name |>.bind (Gen.addedCiphers[·]?) with
    | some (.method own) => some (typeOfCipher own.nid)
    | _ => none
  let digests := (olderNames.all .digest).filterMap fun own => match placeBy olderDigestPlaces own.name |>.bind (Gen.addedDigests[·]?) with
    | some (.method own) => some own.nid
    | _ => none
  Gen.keyMethods.foldl Names.addKey ((ciphers ++ digests).foldl (fun own nid => own.addObject nid) ({} : Names))

/-- The algorithms of a kind in the provider's order, each with its names and its properties. -/
def algorithmsOf : Kind → List (List String × String)
  | .digest => Gen.digests.map fun own => (own.names, own.properties)
  | .cipher => Gen.ciphers.map fun own => (own.names, own.properties)
  | .code => ofAll Gen.macs
  | .derivation => ofAll Gen.derivations
  | .generator => ofAll Gen.generators
  | .key => Gen.keys.map fun own => (own.names, own.properties)
  | .exchange => ofAll Gen.exchanges
  | .signature => ofAll Gen.signatures
  | .encryption => ofAll Gen.encryptions
  | .encapsulation => ofAll Gen.encapsulations
  | .decoder => ofAll Gen.decoders
  | .encoder => ofAll Gen.encoders
  | .store => ofAll Gen.stores
where
  ofAll (all : List Gen.Algorithm) : List (List String × String) := all.map fun own => (own.names, own.properties)
def namesOf (kind : Kind) : List (List String) := (algorithmsOf kind).map (·.1)

/-- The definitions in the provider's lists as clauses, each once. -/
def definitions : Std.HashMap String (List Property.Clause) :=
  let all := [Kind.digest, .cipher, .code, .derivation, .generator, .key, .exchange, .signature, .encryption, .encapsulation, .decoder, .encoder, .store].flatMap fun kind => (algorithmsOf kind).map (·.2)
  .ofList (all.eraseDups.map fun own => (own, ((Property.read (Property.definition own.toList)).1).getD []))

/-- Each kind brings the names of its algorithms when somebody asks for one of that kind for the first time (`ossl_method_construct` in [`crypto/core_fetch.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/core_fetch.c)). -/
def Names.bring (own : Names) (kind : Kind) : Names :=
  if own.brought.contains kind then own else { (namesOf kind).foldl Names.add own with brought := kind :: own.brought }

/-- The names that are there when a script begins. Random numbers have brought those of two kinds by then: Node asks for some before it does anything else with the library, and they come from a generator over a cipher. -/
def Names.first : Names := (Names.stored.bring .generator).bring .cipher

/-- The algorithms of a kind by the numbers of their names, in which order `EVP_MD_do_all_provided(3)` and its like go over them: each with its place in the list of its kind. -/
def Names.inOrder (own : Names) (kind : Kind) : List Nat :=
  let all := (namesOf kind).zipIdx.map fun (names, i) => (own.number (names.headD ""), i)
  (all.mergeSort fun a b => a.1 ≤ b.1).map (·.2)

/-! ## What a digest and a cipher say of themselves -/

/-- What a digest says of itself (`EVP_MD_get_type(3)`): the number of its object, the sizes of what comes out and of a block, its flags, and its first name. -/
structure Digest where
  nid : Nat
  size : Nat
  blockSize : Nat
  flags : Nat
  name : String
deriving Repr, Inhabited, BEq

/-- What a cipher says of itself (`EVP_CIPHER_get_nid(3)`). -/
structure Cipher where
  nid : Nat
  blockSize : Nat
  keySize : Nat
  ivSize : Nat
  flags : Nat
  name : String
deriving Repr, Inhabited, BEq

def ofOlderDigest (own : Gen.OlderDigest) : Digest := ⟨own.nid, own.size, own.blockSize, own.flags, shortName own.nid⟩
def ofOlderCipher (own : Gen.OlderCipher) : Cipher := ⟨own.nid, own.blockSize, own.keySize, own.ivSize, own.flags, shortName own.nid⟩

/-- `set_legacy_nid` in [`crypto/evp/digest.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/digest.c) and [`crypto/evp/evp_enc.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/evp_enc.c): an algorithm of the provider has the number of the older method that its names
lead to. None have names that lead to two. -/
def olderNumber (numbers : List (Option Nat)) : Nat := (numbers.findSome? id).getD 0

/-- `evp_md_cache_constants` in [`crypto/evp/digest.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/digest.c): the flags `EVP_MD_FLAG_XOF` and `EVP_MD_FLAG_DIGALGID_ABSENT` from the provider's `PROV_DIGEST_FLAG_XOF` and `PROV_DIGEST_FLAG_ALGID_ABSENT`. -/
def flagsOfDigest (own : Nat) : Nat := own % 2 * 0x2 + own / 2 % 2 * 0x8
/-- `evp_cipher_cache_constants` in [`crypto/evp/evp_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/evp_lib.c): the mode, and a flag `EVP_CIPH_…` for each `PROV_CIPHER_FLAG_…`: `FLAG_AEAD_CIPHER`, `CUSTOM_IV`, `FLAG_CTS`, `FLAG_TLS1_1_MULTIBLOCK`,
`RAND_KEY`, and `FLAG_CUSTOM_CIPHER` for one that takes a whole text. -/
def flagsOfCipher (own : Gen.Cipher) : Nat :=
  own.mode + own.flags % 2 * 0x200000 + own.flags / 2 % 2 * 0x10 + own.flags / 4 % 2 * 0x4000 + own.flags / 8 % 2 * 0x400000 + own.flags / 16 % 2 * 0x200 + (if own.isWhole then 0x100000 else 0)

/-- The digests of the provider, in its order. -/
def digests : Array Digest :=
  let names := Names.stored.bring .digest
  let one (own : Gen.Digest) : Digest :=
    let first := own.names.headD ""
    let nid := olderNumber ((names.named (names.number first)).map fun name => do match ← Gen.addedDigests[← placeBy olderDigestPlaces name]? with
      | .method own => some own.nid
      | .alias .. => none)
    ⟨nid, own.size, own.blockSize, flagsOfDigest own.flags, first⟩
  (Gen.digests.map one).toArray

/-- The ciphers of the provider, in its order. -/
def ciphers : Array Cipher :=
  let names := Names.stored.bring .cipher
  let one (own : Gen.Cipher) : Cipher :=
    let first := own.names.headD ""
    let nid := olderNumber ((names.named (names.number first)).map fun name => do match ← Gen.addedCiphers[← placeBy olderCipherPlaces name]? with
      | .method own => some own.nid
      | .alias .. => none)
    ⟨nid, own.blockBits / 8, own.keyBits / 8, own.ivBits / 8, flagsOfCipher own, first⟩
  (Gen.ciphers.map one).toArray

end NodeHost.Openssl
