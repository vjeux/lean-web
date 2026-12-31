import Crypto.Lattice.Vectors
import Crypto.Mac.Hmac
import Crypto.Rsa.Schemes

/-!
# SLH-DSA

FIPS 205: signatures that need no state and rest on hash functions alone, in the twelve parameter sets of its Table 2, with a context. What is random is an
argument (spec 063 FR14): the three values of a key, and addrnd for a signature, which the deterministic variant does without. The version that signs a digest
which was made before, HashSLH-DSA (10.2.2), is left out (spec 063 DEC-3).

Four schemes stand on each other: WOTS⁺ signs one string with chains of hashes (5), XMSS signs more of them with a tree over such keys (6), a hypertree is a tree
of these trees (7), and FORS signs the digest of the message, whose public key the hypertree signs (8). An array of strings of n bytes is all of them in one
string (4.4).
-/

namespace Crypto.SlhDsa

open Lattice (part)

/-! ## Addresses (4.2, 4.3) -/

/-- What the value is for that an address belongs to (4.2). -/
inductive Kind where
  | wotsHash | wotsPk | tree | forsTree | forsRoots | wotsPrf | forsPrf
deriving Repr, DecidableEq, Inhabited

/-- The number that stands for it in an address (4.2). -/
def Kind.number : Kind → Nat
  | .wotsHash => 0
  | .wotsPk => 1
  | .tree => 2
  | .forsTree => 3
  | .forsRoots => 4
  | .wotsPrf => 5
  | .forsPrf => 6

/-- An address (4.2): the place in the hypertree of what a function computes, another one for each call. Its last two words are the chain's address and that of
the hash in it for WOTS⁺ (Figures 3, 4 and 8), and the height and the index of a node in a tree (Figures 5 to 7 and 9). -/
structure Address where
  layer : Nat := 0
  tree : Nat := 0
  kind : Kind := .wotsHash
  keyPair : Nat := 0
  chainOrHeight : Nat := 0
  hashOrIndex : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- ADRS.setTypeAndClear (4.3): another kind of address at the same layer and tree, with zeros in its last 12 bytes. -/
def Address.withKind (a : Address) (kind : Kind) : Address := { layer := a.layer, tree := a.tree, kind }

/-- The 32 bytes of an address (Figure 2): the layer, the tree in 12 bytes, the kind and the last three words. -/
def Address.bytes (a : Address) : ByteArray :=
  ofNatBE 4 a.layer ++ ofNatBE 12 a.tree ++ ofNatBE 4 a.kind.number ++ ofNatBE 4 a.keyPair ++ ofNatBE 4 a.chainOrHeight ++ ofNatBE 4 a.hashOrIndex

/-- The 22 bytes of a compressed address (11.2, Figure 18): the layer and the kind have one byte each there, and the tree has eight. -/
def Address.compressed (a : Address) : ByteArray :=
  ofNatBE 1 a.layer ++ ofNatBE 8 a.tree ++ ofNatBE 1 a.kind.number ++ ofNatBE 4 a.keyPair ++ ofNatBE 4 a.chainOrHeight ++ ofNatBE 4 a.hashOrIndex

/-! ## Parameter sets (11) -/

/-- Which hash functions a parameter set has (11). -/
inductive Family where
  | sha2 | shake
deriving Repr, DecidableEq, Inhabited

/-- A parameter set (Table 2). -/
structure Params where
  family : Family
  /-- How many bytes a hash has: the security parameter. -/
  n : Nat
  /-- The height of the hypertree. -/
  h : Nat
  /-- How many layers of trees it has. -/
  d : Nat
  /-- The height h′ of each of these trees. -/
  height : Nat
  /-- The height of a tree of FORS. -/
  a : Nat
  /-- How many trees FORS has. -/
  k : Nat
  /-- How many bits of a string each chain of WOTS⁺ signs. -/
  lgW : Nat
deriving Repr, DecidableEq, Inhabited

def small128 (family : Family) : Params := ⟨family, 16, 63, 7, 9, 12, 14, 4⟩
def fast128 (family : Family) : Params := ⟨family, 16, 66, 22, 3, 6, 33, 4⟩
def small192 (family : Family) : Params := ⟨family, 24, 63, 7, 9, 14, 17, 4⟩
def fast192 (family : Family) : Params := ⟨family, 24, 66, 22, 3, 8, 33, 4⟩
def small256 (family : Family) : Params := ⟨family, 32, 64, 8, 8, 14, 22, 4⟩
def fast256 (family : Family) : Params := ⟨family, 32, 68, 17, 4, 9, 35, 4⟩

/-- The twelve parameter sets by their names, each with the lengths that Table 2 gives for the digest of a message, a public key and a signature. -/
def sets : List (String × Params × Nat × Nat × Nat) := [
  ("SLH-DSA-SHA2-128s", small128 .sha2, 30, 32, 7856), ("SLH-DSA-SHAKE-128s", small128 .shake, 30, 32, 7856),
  ("SLH-DSA-SHA2-128f", fast128 .sha2, 34, 32, 17088), ("SLH-DSA-SHAKE-128f", fast128 .shake, 34, 32, 17088),
  ("SLH-DSA-SHA2-192s", small192 .sha2, 39, 48, 16224), ("SLH-DSA-SHAKE-192s", small192 .shake, 39, 48, 16224),
  ("SLH-DSA-SHA2-192f", fast192 .sha2, 42, 48, 35664), ("SLH-DSA-SHAKE-192f", fast192 .shake, 42, 48, 35664),
  ("SLH-DSA-SHA2-256s", small256 .sha2, 47, 64, 29792), ("SLH-DSA-SHAKE-256s", small256 .shake, 47, 64, 29792),
  ("SLH-DSA-SHA2-256f", fast256 .sha2, 49, 64, 49856), ("SLH-DSA-SHAKE-256f", fast256 .shake, 49, 64, 49856)]

/-- gen_len_2 (Algorithm 1): how many chains sign the checksum, the fewest digits in base w that have room for each. -/
def genLen2 (n lgW : Nat) : Nat :=
  let w := 2 ^ lgW
  let len1 := (8 * n + lgW - 1) / lgW
  let most := len1 * (w - 1)
  let rec go : (fuel len2 capacity : Nat) → Nat
    | 0, len2, _ => len2
    | fuel + 1, len2, capacity => if capacity ≤ most then go fuel (len2 + 1) (capacity * w) else len2
  go most 1 w

namespace Params

variable (P : Params)

/-- How long a chain is (5.1). -/
def w : Nat := 2 ^ P.lgW

/-- How many chains sign a string of n bytes (5.2). -/
def len1 : Nat := (8 * P.n + P.lgW - 1) / P.lgW

/-- How many chains sign its checksum (5.3), by Algorithm 1. -/
def len2 : Nat := genLen2 P.n P.lgW

/-- How many chains a key of WOTS⁺ has (5.4). -/
def len : Nat := P.len1 + P.len2

/-- m, the length of the digest of a message, which the other parameters give (9). -/
def m : Nat := (P.h - P.height + 7) / 8 + (P.height + 7) / 8 + (P.k * P.a + 7) / 8

/-- The length of a signature of one tree (6): what WOTS⁺ signs, and the nodes on the way to the root. -/
def treeSignatureSize : Nat := (P.height + P.len) * P.n

/-- The length of a signature (9.3, Algorithm 20): a random string, what FORS signs, and what the hypertree does. -/
def signatureSize : Nat := (1 + P.k * (1 + P.a) + P.h + P.d * P.len) * P.n

end Params

/-- spec 063 FR7: what Table 2 has beside the six numbers that a set is made of, and what 3.1 and 5 say of all sets: h′ is h / d, the lengths of a digest, a public key and a signature, and three
chains for a checksum, by Algorithm 1 as by the logarithm of equation 5.3. -/
theorem sets_eq : ∀ set ∈ sets, set.2.1.height * set.2.1.d = set.2.1.h ∧ set.2.1.m = set.2.2.1 ∧ 2 * set.2.1.n = set.2.2.2.1 ∧ set.2.1.signatureSize = set.2.2.2.2 ∧
    set.2.1.len2 = 3 ∧ (set.2.1.len1 * (set.2.1.w - 1)).log2 / set.2.1.lgW + 1 = 3 ∧ set.2.1.len = 2 * set.2.1.n + 3 := by decide +kernel

/-! ## Hash functions (4.1, 11.1, 11.2) -/

/-- The hash function of a SHA2 set for all but PRF and F: SHA-256 for n = 16 (11.2.1), and SHA-512 for the others (11.2.2). -/
def Params.hash (P : Params) : Hash := if P.n = 16 then .sha256 else .sha512

/-- The first n bytes of a digest over PK.seed, zeros to the end of a block, the compressed address, and a string (11.2.1, 11.2.2). -/
def sha2 (P : Params) (hash : Hash) (seed : ByteArray) (a : Address) (message : ByteArray) : ByteArray :=
  (hash.digest (seed ++ zeros (hash.blockSize - P.n) ++ a.compressed ++ message)).extract 0 P.n

/-- The first n bytes of SHAKE256 over PK.seed, the address, and a string (11.1). -/
def shake (P : Params) (seed : ByteArray) (a : Address) (message : ByteArray) : ByteArray :=
  Sha3.shake256 (seed ++ a.bytes ++ message) (8 * P.n)

/-- PRF_msg (4.1): the random string R of a signature. -/
def prfMsg (P : Params) (prf random message : ByteArray) : ByteArray := match P.family with
  | .shake => Sha3.shake256 (prf ++ random ++ message) (8 * P.n)
  | .sha2 => (hmac P.hash prf (random ++ message)).extract 0 P.n

/-- H_msg (4.1): the digest of a message. -/
def hMsg (P : Params) (r seed root message : ByteArray) : ByteArray := match P.family with
  | .shake => Sha3.shake256 (r ++ seed ++ root ++ message) (8 * P.m)
  | .sha2 => (Rsa.mgf1 P.hash (r ++ seed ++ P.hash.digest (r ++ seed ++ root ++ message)) P.m).getD .empty

/-- PRF (4.1): a secret value of WOTS⁺ or FORS. -/
def prf (P : Params) (seed secret : ByteArray) (a : Address) : ByteArray := match P.family with
  | .shake => shake P seed a secret
  | .sha2 => sha2 P .sha256 seed a secret

/-- F (4.1): the hash of a string of n bytes. -/
def hashF (P : Params) (seed : ByteArray) (a : Address) (message : ByteArray) : ByteArray := match P.family with
  | .shake => shake P seed a message
  | .sha2 => sha2 P .sha256 seed a message

/-- T_ℓ (4.1): the hash of ℓ strings of n bytes. H is this for two of them. -/
def hashT (P : Params) (seed : ByteArray) (a : Address) (message : ByteArray) : ByteArray := match P.family with
  | .shake => shake P seed a message
  | .sha2 => sha2 P P.hash seed a message

/-! ## Numbers and strings (4.4)

toInt and toByte (Algorithms 2 and 3) are `toNatBE` and `ofNatBE`. -/

/-- base_2^b (Algorithm 4): the first numbers of b bits in a string, the first bit of a byte being its highest. Each round reads as many bytes as it needs, and
keeps the bits of the last one that are left over, which are fewer than 8 (4.4). -/
def base2b (x : ByteArray) (b count : Nat) : List Nat := go count 0 0 0
where
  go : (count at_ bits total : Nat) → List Nat
    | 0, _, _, _ => []
    | count + 1, at_, bits, total =>
      let more := (b - bits + 7) / 8
      let total := (List.range more).foldl (fun total i => (total <<< 8) + x[at_ + i]!.toNat) total
      let bits := bits + 8 * more - b
      (total >>> bits) % 2 ^ b :: go count (at_ + more) bits (total % 2 ^ bits)

/-- The strings for 0 to count - 1, one after the other. -/
def join : (count : Nat) → (Nat → ByteArray) → ByteArray
  | 0, _ => .empty
  | count + 1, f => join count f ++ f count

/-! ## WOTS⁺ (5) -/

/-- chain (Algorithm 5): a string after `steps` hashes, from the place `start` in its chain on. -/
def chain (P : Params) (seed : ByteArray) (a : Address) : (start steps : Nat) → ByteArray → ByteArray
  | _, 0, x => x
  | start, steps + 1, x => chain P seed a (start + 1) steps (hashF P seed { a with hashOrIndex := start } x)

/-- The secret value at the start of a chain (Algorithm 6, steps 1 to 6; Algorithm 7, steps 8 to 13). -/
def wotsSecret (P : Params) (secret seed : ByteArray) (a : Address) (i : Nat) : ByteArray :=
  prf P seed secret { a.withKind .wotsPrf with keyPair := a.keyPair, chainOrHeight := i }

/-- The hash of the ends of all chains, which is the public key (Algorithm 6, steps 10 to 13; Algorithm 8, steps 12 to 15). -/
def wotsCompress (P : Params) (seed : ByteArray) (a : Address) (ends : ByteArray) : ByteArray :=
  hashT P seed { a.withKind .wotsPk with keyPair := a.keyPair } ends

/-- wots_pkGen (Algorithm 6). -/
def wotsPublic (P : Params) (secret seed : ByteArray) (a : Address) : ByteArray :=
  wotsCompress P seed a (join P.len fun i => chain P seed { a with chainOrHeight := i } 0 (P.w - 1) (wotsSecret P secret seed a i))

/-- The place in each chain that a string gives (Algorithms 7 and 8, steps 1 to 7): its digits in base w, and those of the checksum, whose bits stand at the
start of whole bytes. -/
def places (P : Params) (message : ByteArray) : List Nat :=
  let digits := base2b message P.lgW P.len1
  let checksum := digits.foldl (fun sum digit => sum + P.w - 1 - digit) 0
  let checksum := checksum <<< ((8 - P.len2 * P.lgW % 8) % 8)
  digits ++ base2b (ofNatBE ((P.len2 * P.lgW + 7) / 8) checksum) P.lgW P.len2

/-- wots_sign (Algorithm 7), of a string of n bytes: a string of each chain (Figure 10). -/
def wotsSign (P : Params) (message secret seed : ByteArray) (a : Address) : ByteArray :=
  let places := places P message
  join P.len fun i => chain P seed { a with chainOrHeight := i } 0 (places.getD i 0) (wotsSecret P secret seed a i)

/-- wots_pkFromSig (Algorithm 8): the public key that a signature leads to. -/
def wotsRecover (P : Params) (signature message seed : ByteArray) (a : Address) : ByteArray :=
  let places := places P message
  wotsCompress P seed a (join P.len fun i =>
    chain P seed { a with chainOrHeight := i } (places.getD i 0) (P.w - 1 - places.getD i 0) (part signature P.n i))

/-! ## XMSS (6) -/

/-- xmss_node (Algorithm 9): a node of a tree, whose leaves are public keys of WOTS⁺, by its height and its index there. -/
def treeNode (P : Params) (secret seed : ByteArray) (a : Address) : (height index : Nat) → ByteArray
  | 0, i => wotsPublic P secret seed { a.withKind .wotsHash with keyPair := i }
  | z + 1, i => hashT P seed { a.withKind .tree with chainOrHeight := z + 1, hashOrIndex := i }
      (treeNode P secret seed a z (2 * i) ++ treeNode P secret seed a z (2 * i + 1))

/-- xmss_sign (Algorithm 10), by the key with the number `index` (Figure 11): what it signs, and on each level the node beside the one on the way to the root
(Figure 12). -/
def treeSign (P : Params) (message secret seed : ByteArray) (index : Nat) (a : Address) : ByteArray :=
  wotsSign P message secret seed { a.withKind .wotsHash with keyPair := index } ++
    join P.height fun j => treeNode P secret seed a j (index / 2 ^ j ^^^ 1)

/-- The way from a node up to the root of its tree, with the node beside it on each level (Algorithm 11, steps 8 to 18; Algorithm 17, steps 8 to 18): the one
with an even index stands on the left. -/
def climb (P : Params) (seed : ByteArray) (a : Address) (path : ByteArray) : (levels level index : Nat) → (node : ByteArray) → ByteArray
  | 0, _, _, node => node
  | levels + 1, k, index, node =>
    let beside := part path P.n k
    climb P seed a path levels (k + 1) (index / 2)
      (hashT P seed { a with chainOrHeight := k + 1, hashOrIndex := index / 2 } (if index % 2 = 0 then node ++ beside else beside ++ node))

/-- xmss_pkFromSig (Algorithm 11): the root that a signature leads to. -/
def treeRecover (P : Params) (index : Nat) (signature message seed : ByteArray) (a : Address) : ByteArray :=
  climb P seed (a.withKind .tree) (signature.extract (P.len * P.n) ((P.len + P.height) * P.n)) P.height 0 index
    (wotsRecover P (signature.extract 0 (P.len * P.n)) message seed { a.withKind .wotsHash with keyPair := index })

/-! ## The hypertree (7)

The key of a tree in one layer is signed by the tree above it: the lowest bits of a tree's index say by which of its keys, and the others which tree that is. -/

/-- ht_sign (Algorithm 12): the signatures of all layers, the lowest one first (Figure 13). -/
def hypertreeSign (P : Params) (message secret seed : ByteArray) (tree leaf : Nat) : ByteArray := go P.d 0 tree leaf message .empty
where
  go : (layers layer tree leaf : Nat) → (message signature : ByteArray) → ByteArray
    | 0, _, _, _, _, signature => signature
    | layers + 1, layer, tree, leaf, message, signature =>
      let a : Address := { layer, tree }
      let own := treeSign P message secret seed leaf a
      go layers (layer + 1) (tree >>> P.height) (tree % 2 ^ P.height) (treeRecover P leaf own message seed a) (signature ++ own)

/-- The root of the highest tree that a signature leads to (Algorithm 13, steps 1 to 12). -/
def hypertreeRecover (P : Params) (message signature seed : ByteArray) (tree leaf : Nat) : ByteArray := go P.d 0 tree leaf message
where
  go : (layers layer tree leaf : Nat) → (message : ByteArray) → ByteArray
    | 0, _, _, _, message => message
    | layers + 1, layer, tree, leaf, message =>
      go layers (layer + 1) (tree >>> P.height) (tree % 2 ^ P.height)
        (treeRecover P leaf (part signature P.treeSignatureSize layer) message seed { layer, tree })

/-- ht_verify (Algorithm 13). -/
def hypertreeVerify (P : Params) (message signature seed : ByteArray) (tree leaf : Nat) (root : ByteArray) : Bool :=
  hypertreeRecover P message signature seed tree leaf == root

/-! ## FORS (8) -/

/-- fors_skGen (Algorithm 14): a secret value, by its index in all trees together. -/
def forsSecret (P : Params) (secret seed : ByteArray) (a : Address) (index : Nat) : ByteArray :=
  prf P seed secret { a.withKind .forsPrf with keyPair := a.keyPair, hashOrIndex := index }

/-- fors_node (Algorithm 15): a node of the trees, whose leaves are hashes of secret values. Indices go on from one tree to the next (4.2). -/
def forsNode (P : Params) (secret seed : ByteArray) (a : Address) : (height index : Nat) → ByteArray
  | 0, i => hashF P seed { a with chainOrHeight := 0, hashOrIndex := i } (forsSecret P secret seed a i)
  | z + 1, i => hashT P seed { a with chainOrHeight := z + 1, hashOrIndex := i }
      (forsNode P secret seed a z (2 * i) ++ forsNode P secret seed a z (2 * i + 1))

/-- fors_sign (Algorithm 16), of the first k · a bits of a digest: of each tree one secret value, and the nodes beside its way to the root (Figure 14). -/
def forsSign (P : Params) (digest secret seed : ByteArray) (a : Address) : ByteArray :=
  let indices := base2b digest P.a P.k
  join P.k fun i =>
    let index := indices.getD i 0
    forsSecret P secret seed a (i * 2 ^ P.a + index) ++
      join P.a fun j => forsNode P secret seed a j (i * 2 ^ (P.a - j) + (index / 2 ^ j ^^^ 1))

/-- fors_pkFromSig (Algorithm 17): the public key that a signature leads to, the hash of the roots of all trees. -/
def forsRecover (P : Params) (signature digest seed : ByteArray) (a : Address) : ByteArray :=
  let indices := base2b digest P.a P.k
  hashT P seed { a.withKind .forsRoots with keyPair := a.keyPair } (join P.k fun i =>
    let own := part signature ((P.a + 1) * P.n) i
    let index := i * 2 ^ P.a + indices.getD i 0
    climb P seed a (own.extract P.n ((P.a + 1) * P.n)) P.a 0 index
      (hashF P seed { a with chainOrHeight := 0, hashOrIndex := index } (own.extract 0 P.n)))

/-! ## SLH-DSA (9) -/

/-- A private key (9.1, Figure 15). -/
structure PrivateKey where
  (secret prf seed root : ByteArray)
deriving Inhabited

/-- A public key (9.1, Figure 16). -/
structure PublicKey where
  (seed root : ByteArray)
deriving Inhabited

def PrivateKey.bytes (key : PrivateKey) : ByteArray := key.secret ++ key.prf ++ key.seed ++ key.root
def PublicKey.bytes (key : PublicKey) : ByteArray := key.seed ++ key.root

/-- The private key in a string of 4 n bytes. -/
def PrivateKey.read? (P : Params) (sk : ByteArray) : Option PrivateKey :=
  if sk.size = 4 * P.n then some ⟨part sk P.n 0, part sk P.n 1, part sk P.n 2, part sk P.n 3⟩ else none

/-- The public key in a string of 2 n bytes, which is all that there is to check (3.1). -/
def PublicKey.read? (P : Params) (pk : ByteArray) : Option PublicKey :=
  if pk.size = 2 * P.n then some ⟨part pk P.n 0, part pk P.n 1⟩ else none

/-- The root of the highest tree (Algorithm 18, steps 1 to 3). -/
def rootOf (P : Params) (secret seed : ByteArray) : ByteArray := treeNode P secret seed { layer := P.d - 1 } P.height 0

/-- slh_keygen_internal (Algorithm 18). -/
def keyGenInternal (P : Params) (secret prf seed : ByteArray) : PrivateKey := ⟨secret, prf, seed, rootOf P secret seed⟩

/-- What a digest says (Algorithm 19, steps 6 to 10; Algorithm 20, steps 9 to 13): the bits that FORS signs, and which tree of the lowest layer signs its public
key with which of its keys. -/
structure Selection where
  digest : ByteArray
  (tree leaf : Nat)

def select (P : Params) (digest : ByteArray) : Selection :=
  let first := (P.k * P.a + 7) / 8
  let second := first + (P.h - P.h / P.d + 7) / 8
  let third := second + (P.h + 8 * P.d - 1) / (8 * P.d)
  { digest := digest.extract 0 first
    tree := toNatBE (digest.extract first second) % 2 ^ (P.h - P.h / P.d)
    leaf := toNatBE (digest.extract second third) % 2 ^ (P.h / P.d) }

/-- The address of the key of FORS that a digest selects (Algorithm 19, steps 11 to 13; Algorithm 20, steps 14 to 16). -/
def Selection.address (own : Selection) : Address := { tree := own.tree, kind := .forsTree, keyPair := own.leaf }

/-- slh_sign_internal (Algorithm 19): R, what FORS signs, and what the hypertree does (Figure 17). Without a random string PK.seed stands in its place: the
deterministic variant (9.2). -/
def signInternal (P : Params) (message : ByteArray) (key : PrivateKey) (random : Option ByteArray) : ByteArray :=
  let r := prfMsg P key.prf (random.getD key.seed) message
  let own := select P (hMsg P r key.seed key.root message)
  let fors := forsSign P own.digest key.secret key.seed own.address
  r ++ fors ++ hypertreeSign P (forsRecover P fors own.digest key.seed own.address) key.secret key.seed own.tree own.leaf

/-- slh_verify_internal (Algorithm 20). -/
def verifyInternal (P : Params) (message signature : ByteArray) (key : PublicKey) : Bool :=
  signature.size = P.signatureSize &&
    let r := signature.extract 0 P.n
    let fors := signature.extract P.n ((1 + P.k * (1 + P.a)) * P.n)
    let hypertree := signature.extract ((1 + P.k * (1 + P.a)) * P.n) signature.size
    let own := select P (hMsg P r key.seed key.root message)
    hypertreeVerify P (forsRecover P fors own.digest key.seed own.address) hypertree key.seed own.tree own.leaf key.root

/-! ## What applications get (10) -/

/-- slh_keygen (Algorithm 21) from its three random strings of n bytes, SK.seed, SK.prf and PK.seed: the public key and the private key. `none` for another
length. -/
def keyGen (P : Params) (secret prf seed : ByteArray) : Option (ByteArray × ByteArray) :=
  if secret.size = P.n ∧ prf.size = P.n ∧ seed.size = P.n then
    let key := keyGenInternal P secret prf seed
    some (PublicKey.bytes ⟨key.seed, key.root⟩, key.bytes)
  else none

/-- What is signed of a message with a context (Algorithm 22, step 8; Algorithm 24, step 4; 10.2.1): 0, the context's length, the context and the message. -/
def withContext (context message : ByteArray) : ByteArray := ofNatBE 1 0 ++ ofNatBE 1 context.size ++ context ++ message

/-- slh_sign (Algorithm 22), with addrnd of n bytes, or without one for the deterministic variant. `none` for a context of more than 255 bytes, and for a key or
an addrnd of another length. -/
def sign (P : Params) (sk message context : ByteArray) (random : Option ByteArray) : Option ByteArray := do
  let key ← PrivateKey.read? P sk
  if context.size ≤ 255 ∧ random.all (·.size = P.n) then some (signInternal P (withContext context message) key random) else none

/-- slh_verify (Algorithm 24). False for a context of more than 255 bytes, and for a key of another length. -/
def verify (P : Params) (pk message context signature : ByteArray) : Bool :=
  context.size ≤ 255 && (PublicKey.read? P pk).any (verifyInternal P (withContext context message) signature)

/-- The check of a private key by whoever owns it (3.1): its length, and that its root is the one that its seeds give. -/
def isPrivateKey (P : Params) (sk : ByteArray) : Bool :=
  (PrivateKey.read? P sk).any fun key => rootOf P key.secret key.seed == key.root

end Crypto.SlhDsa
