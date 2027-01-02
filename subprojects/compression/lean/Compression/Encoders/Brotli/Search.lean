import Compression.Brotli.Dictionary
import Compression.Encoders.Brotli.Costs

/-!
# Where Brotli's encoder finds what came before

`static_dict.c`, `static_dict_lut.c`, `find_match_length.h` and `hash_to_binary_tree_inc.h` of Brotli as Firefox has it: the words of the static dictionary that the input has at a place, and the longest of each string that came before. Positions
are those of the whole input here. The source keeps the last 8 MiB of it in a ring (`ringbuffer.h`), which shows in one place (`tryShort`), and counts in 32 bits, which shows behind 3 GiB (`wrapped`).

The files, at the commit of Firefox that `external.toml` has:
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/find_match_length.h>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/hash_to_binary_tree_inc.h>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/ringbuffer.h>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/static_dict.c>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/static_dict_lut.c>.
-/

namespace Compression.Encoders.Brotli

open Compression.Brotli (word elementary)

/-- The window of `lgwin` 22, which is `BROTLI_DEFAULT_WINDOW`: how many positions there are in the trees, and the largest distance (`BROTLI_MAX_BACKWARD_LIMIT`). -/
def windowSize : Nat := 2 ^ 22
def mostBackward : Nat := windowSize - 16

/-- `FindMatchLengthWithLimit`: how many bytes from `i` on are those from `j` on, up to `limit`. -/
def matchLength (input : ByteArray) (i j : Nat) : (limit : Nat) → (done : Nat) → Nat
  | 0, done => done
  | limit + 1, done => if input[i + done]! = input[j + done]! then matchLength input i j limit (done + 1) else done

/-- `BROTLI_UNALIGNED_LOAD32LE`, times `kHashMul32`: the `bits` highest bits of it. -/
@[inline] def hash (bits : Nat) (a b c d : UInt8) : Nat :=
  let n : UInt32 := a.toUInt32 ||| b.toUInt32 <<< 8 ||| c.toUInt32 <<< 16 ||| d.toUInt32 <<< 24
  ((n * 0x1E35A7BD) >>> (32 - bits).toUInt32).toNat

/-! ## The static dictionary -/

/-- `DictWord`, with what it says: a word that the format can write without a prefix or a suffix, as it is or in capital letters. -/
structure Entry where
  length : Nat
  index : Nat
  /-- `transform`: as it is, with a capital letter, or all in capital letters, by the number that RFC 7932 has for that. -/
  kind : Nat
  bytes : ByteArray
deriving Inhabited

/-- The entry of a word, whose bytes are those of the text's transformation. -/
def Entry.of (length index kind : Nat) : Entry := ⟨length, index, kind, (elementary kind (word length index)).toByteArray⟩

def isSmall (b : UInt8) : Bool := 0x61 ≤ b && b ≤ 0x7A

/-- `Hash15` of some bytes. -/
def Entry.key (e : Entry) : Nat := hash 15 e.bytes[0]! e.bytes[1]! e.bytes[2]! e.bytes[3]!

/-- The table with one more entry, unless it has one with the same bytes already. -/
def addEntry (table : Array (List Entry)) (e : Entry) : Array (List Entry) :=
  let key := e.key
  if table[key]!.any fun other => other.length = e.length && other.bytes == e.bytes then table else table.modify key (e :: ·)

/-- The entries of one kind for all words of a length that `when` says yes to. -/
def addWords (length kind : Nat) (when : List UInt8 → Bool) (table : Array (List Entry)) : Array (List Entry) :=
  (List.range (2 ^ Gen.Brotli.sizeBits[length]!)).foldl (fun table i => if when (word length i) then addEntry table (.of length i kind) else table) table

/-- `DoBrotliEncoderInitStaticDictionaryLut`: what `kStaticDictionaryWords` and `kStaticDictionaryBuckets` have, which that function makes out of the dictionary: for each value of `Hash15` the words that begin so. For each length those come first that are
as the dictionary has them, then those with a capital letter, and then those of ASCII in capital letters, each unless it is there already. The source has the numbers of a table; the words themselves are here, and a list for each value. -/
def dictionaryTable (buckets : Nat) : Array (List Entry) :=
  (List.range 21).foldl (init := .replicate buckets []) fun table k =>
    let table := addWords (4 + k) 0 (fun _ => true) table
    let table := addWords (4 + k) 1 (fun own => isSmall (own.headD 0)) table
    addWords (4 + k) 2 (fun own => own.all (· < 128) && (own.drop 1).any isSmall) table

/-- The transformations of the text that put `pre` before a word and apply an elementary one to it, by their numbers, with what they put behind it. -/
def transformsWith (pre : List UInt8) (kind : Nat) : List (Nat × ByteArray) :=
  Gen.Brotli.transforms.toList.zipIdx.filterMap fun ((own, t, post), i) => if own = pre ∧ t = kind then some (i, post.toByteArray) else none

/-- What the encoder knows of the dictionary: the table, and the transformations behind each prefix that it looks for. The constant numbers of the source's comparisons are those of the text's list. -/
structure Dictionary where
  table : Array (List Entry)
  /-- Without a prefix, for each of the three kinds of entries; without what is behind a word that is as it is. -/
  plain : List (List (Nat × ByteArray))
  /-- Behind a space. -/
  spaced : List (List (Nat × ByteArray))
  /-- Behind `.`, `e `, `s `, `, `, a no-break space, ` the ` and `.com/`. -/
  behind : List (ByteArray × List (Nat × ByteArray))

def Dictionary.make (buckets : Nat := 2 ^ 15) : Dictionary where
  table := dictionaryTable buckets
  plain := [0, 1, 2].map (transformsWith [])
  spaced := [0, 1, 2].map (transformsWith [0x20])
  behind := prefixes.map fun pre => (pre.toByteArray, transformsWith pre 0)
where
  /-- `e `, `s `, `, `, ` the `, `.com/`, a no-break space, and `.`. -/
  prefixes : List (List UInt8) :=
    [[0x65, 0x20], [0x73, 0x20], [0x2C, 0x20], [0x20, 0x74, 0x68, 0x65, 0x20], [0x2E, 0x63, 0x6F, 0x6D, 0x2F], [0xC2, 0xA0], [0x2E]]

/-- `BROTLI_MAX_STATIC_DICTIONARY_MATCH_LEN` -/
def mostWord : Nat := 37

/-- The best word for each length of a string: how much its distance is more than the largest one of a copy, less 1, and the length that is written for it. -/
abbrev Found := Array (Option (Nat × Nat))

/-- `AddMatch`: the one with the smallest distance stays, and of these the one with the smallest length. -/
def add (found : Found) (length distance code : Nat) : Found :=
  found.modify length fun
    | none => some (distance, code)
    | some (d, c) => if distance < d ∨ distance = d ∧ code < c then some (distance, code) else some (d, c)

/-- Whether the input has some bytes at a place. -/
def hasAt (input : ByteArray) (pos : Nat) (bytes : ByteArray) : Bool :=
  go bytes.size 0
where
  go : (left i : Nat) → Bool
    | 0, _ => true
    | left + 1, i => input[pos + i]! = bytes[i]! && go left (i + 1)

/-- A word with a prefix of `before` bytes, and each of these transformations whose end the input has behind it, if the whole is not longer than `most`. -/
def addAll (input : ByteArray) (pos most before : Nat) (e : Entry) (transforms : List (Nat × ByteArray)) (found : Found) : Found :=
  let count := 2 ^ Gen.Brotli.sizeBits[e.length]!
  transforms.foldl (init := found) fun found (i, post) =>
    let length := before + e.length + post.size
    if length ≤ most ∧ length ≤ mostWord ∧ hasAt input (pos + before + e.length) post then add found length (e.index + i * count) e.length else found

/-- `kCutoffTransforms`: the transformation that leaves out the last `cut` bytes, from 0 to 9. -/
def cutoffs : Array Nat := #[0, 12, 27, 23, 42, 63, 56, 48, 59, 64]

/-- How many bytes of an entry the input has (`DictMatchLength`). -/
def Entry.matched (input : ByteArray) (pos most : Nat) (e : Entry) : Nat := go (min e.length most) 0
where
  go : (left i : Nat) → Nat
    | 0, i => i
    | left + 1, i => if input[pos + i]! = e.bytes[i]! then go left (i + 1) else i

/-- `BrotliFindAllStaticDictionaryMatches` with `BrotliFindAllStaticDictionaryMatchesFor`: for each length from `least` to `most` the word of the dictionary with the smallest distance that the input has at `pos`. -/
def Dictionary.search (d : Dictionary) (input : ByteArray) (pos least most : Nat) : Found :=
  let entries (i : Nat) := d.table[hash 15 input[i]! input[i + 1]! input[i + 2]! input[i + 3]!]!
  -- What stands behind a word counts only when there is some more.
  let isWhole (before : Nat) (e : Entry) := before + e.length ≤ most && e.matched input (pos + before) (most - before) = e.length
  let found : Found := .replicate (mostWord + 1) none
  let found := (entries pos).foldl (init := found) fun found e =>
    if e.kind = 0 then
      let count := 2 ^ Gen.Brotli.sizeBits[e.length]!
      let own := e.matched input pos most
      -- As it is; without its last byte, and with "ing " instead of that; without the last ones, up to nine.
      let found := if own = e.length then add found e.length e.index e.length else found
      let found := if e.length - 1 ≤ own then
          let found := add found (e.length - 1) (e.index + 12 * count) e.length
          if e.length + 2 < most && hasAt input (pos + e.length - 1) "ing ".toUTF8 then add found (e.length + 3) (e.index + 49 * count) e.length else found
        else found
      let from_ := max least (e.length - 9)
      let found := (List.range (min own (e.length - 2) + 1 - from_)).foldl (init := found) fun found k =>
        let length := from_ + k
        add found length (e.index + cutoffs[e.length - length]! * count) e.length
      if own < e.length || most ≤ e.length + 6 then found
      else addAll input pos most 0 e (d.plain.getD 0 []) found
    else if isWhole 0 e then
      let all := d.plain.getD e.kind []
      addAll input pos most 0 e (if e.length + 1 < most then all else all.filter (·.2.size = 0)) found
    else found
  let found := if 5 ≤ most && input[pos]! = 0x20 then
      (entries (pos + 1)).foldl (init := found) fun found e =>
        if isWhole 1 e then
          let all := d.spaced.getD e.kind []
          addAll input pos most 1 e (if e.length + 2 < most then all else all.filter (·.2.size = 0)) found
        else found
    else found
  d.behind.foldl (init := found) fun found (pre, all) =>
    let size := pre.size
    if size + 4 ≤ most && hasAt input pos pre then
      (entries (pos + size)).foldl (init := found) fun found e =>
        if e.kind = 0 && isWhole size e then
          addAll input pos most size e (if size ≠ 1 || e.length + 2 < most then all else all.filter (·.2.size = 0)) found
        else found
    else found

/-! ## The binary trees -/

/-- `BackwardMatch`: a string that came before, or a word, whose code says another length. -/
structure Match where
  distance : Nat
  length : Nat
  code : Nat
deriving Repr, DecidableEq, Inhabited

/-- `HashToBinaryTree` with `BUCKET_BITS` 17: for each beginning of four bytes the last position, and the strings that begin so, sorted in a tree whose root is the last one. A position is one more than it is here, and 0 is none. -/
structure Trees where
  buckets : Array Nat := .replicate (2 ^ 17) 0
  /-- The left and the right child of each position of the window. -/
  forest : Array Nat := #[]

/-- The trees with room for the positions below `n`. The source makes all the room at once. -/
def Trees.grow (t : Trees) (n : Nat) : Trees :=
  let size := 2 * min n windowSize
  if size ≤ t.forest.size then t else { t with forest := t.forest ++ Array.replicate (max size (min (2 * t.forest.size) (2 * windowSize)) - t.forest.size) 0 }

/-- `MAX_TREE_COMP_LENGTH` and `MAX_TREE_SEARCH_DEPTH` -/
def treeLength : Nat := 128
def treeDepth : Nat := 64

/-- The loop of `StoreAndFindMatches`: down the tree from `prev`, for at most `fuel` steps. `left` and `right` are the places that the next smaller and the next larger string go to, when the tree gets a new root. -/
def descend (input : ByteArray) (cur most backward : Nat) (reroots : Bool) :
    (fuel : Nat) → (prev left right bestLeft bestRight best : Nat) → (forest : Array Nat) → (found : Array Match) → Array Nat × Array Match
  | 0, _, left, right, _, _, _, forest, found => (if reroots then (forest.set! left 0).set! right 0 else forest, found)
  | fuel + 1, prev, left, right, bestLeft, bestRight, best, forest, found =>
    if prev = 0 || cur < prev || backward < cur + 1 - prev then (if reroots then (forest.set! left 0).set! right 0 else forest, found)
    else
      let p := prev - 1
      let known := min bestLeft bestRight
      let length := matchLength input cur p (most - known) known
      let (best, found) := if best < length then (length, found.push ⟨cur - p, length, length⟩) else (best, found)
      let node := 2 * (p % windowSize)
      if min most treeLength ≤ length then
        let (smaller, larger) := (forest[node]!, forest[node + 1]!)
        (if reroots then (forest.set! left smaller).set! right larger else forest, found)
      else if input[p + length]! < input[cur + length]! then
        let forest := if reroots then forest.set! left prev else forest
        descend input cur most backward reroots fuel forest[node + 1]! (node + 1) right length bestRight best forest found
      else
        let forest := if reroots then forest.set! right prev else forest
        descend input cur most backward reroots fuel forest[node]! left node bestLeft length best forest found

/-- `HashBytes`: the bucket of a string. -/
def keyAt (input : ByteArray) (p : Nat) : Nat := hash 17 input[p]! input[p + 1]! input[p + 2]! input[p + 3]!

/-- `StoreAndFindMatches`: the strings before `cur` that are longer than `best` and than those nearer. The position becomes the root when there is enough behind it. -/
def Trees.store (t : Trees) (input : ByteArray) (cur most backward best : Nat) (found : Array Match) (depth : Nat := treeDepth) : Trees × Array Match :=
  let key := keyAt input cur
  let reroots := treeLength ≤ most
  let node := 2 * (cur % windowSize)
  let { buckets, forest } := t
  let prev := buckets[key]!
  let (forest, found) := descend input cur most backward reroots depth prev node (node + 1) 0 0 best forest found
  ({ buckets := if reroots then buckets.set! key (cur + 1) else buckets, forest }, found)

/-- `Store` -/
def Trees.put (t : Trees) (input : ByteArray) (cur : Nat) (depth : Nat := treeDepth) : Trees := (t.store input cur treeLength mostBackward treeLength #[] depth).1

/-- The trees without anything in them (`HasherReset`, and `Prepare` of this kind of hasher). -/
def Trees.reset (t : Trees) : Trees := { t with buckets := .replicate (2 ^ 17) 0 }

/-- `StoreRange`: of a long string only the last 63 positions, and every eighth one before them when there are many. -/
def Trees.putRange (t : Trees) (input : ByteArray) (start stop : Nat) (depth : Nat := treeDepth) : Trees :=
  let i := if start + 63 ≤ stop then stop - 63 else start
  let t := if start + 512 ≤ i then (List.range ((i - start + 7) / 8)).foldl (fun t k => t.put input (start + 8 * k) depth) t else t
  (List.range (stop - i)).foldl (fun t k => t.put input (i + k) depth) t

/-- `StitchToPreviousBlock`: the last 127 positions before a block, which could not be stored while the block wasn't there. -/
def Trees.stitch (t : Trees) (input : ByteArray) (pos size : Nat) (depth : Nat := treeDepth) : Trees :=
  if 3 ≤ size && treeLength ≤ pos then
    let start := pos - treeLength + 1
    (List.range (min pos (start + size) - start)).foldl (init := t) fun t k =>
      let i := start + k
      (t.store input i treeLength (windowSize - 1 - max 15 (pos - i)) treeLength #[] depth).1
  else t

/-- The first loop of `FindAllMatches`: what is as long as two bytes and comes within the 64 positions before, until something has three. -/
def near (input : ByteArray) (cur most : Nat) : (left i best : Nat) → (found : Array Match) → Nat × Array Match
  | 0, _, best, found => (best, found)
  | left + 1, i, best, found =>
    if 2 < best || mostBackward < cur - i then (best, found)
    else if input[cur]! ≠ input[i]! || input[cur + 1]! ≠ input[i + 1]! then near input cur most left (i - 1) best found
    else
      let length := matchLength input i cur most 0
      if best < length then near input cur most left (i - 1) length (found.push ⟨cur - i, length, length⟩) else near input cur most left (i - 1) best found

/-- `FindAllMatches`: strings that came before `cur`, each longer than the one before it, and then words of the dictionary that are longer still. -/
def findAll (t : Trees) (d : Dictionary) (input : ByteArray) (cur most : Nat) (depth : Nat := treeDepth) : Trees × Array Match :=
  let backward := min cur mostBackward
  let stop := cur - 64
  let (best, found) := near input cur most (cur - 1 - stop) (cur - 1) 1 #[]
  let (t, found) := if best < most then t.store input cur most backward best found depth else (t, found)
  let best := (found.back?.map (·.length)).getD best
  let least := max 4 (best + 1)
  let words := d.search input cur least most
  let found := (List.range (min mostWord most + 1 - least)).foldl (init := found) fun found k =>
    match words[least + k]! with
    -- `max_distance` is never reached: no word is that far away.
    | some (distance, code) => found.push ⟨backward + distance + 1, least + k, code⟩
    | none => found
  (t, found)

end Compression.Encoders.Brotli
