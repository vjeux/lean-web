import Compression.Brotli.Code
import JpegXl.Gen.Tables
import JpegXl.Read

/-!
# Entropy decoding (ISO/IEC 18181-1, annex C)

Every number has a context. Contexts are put together to clusters, each of which has a distribution of tokens: a prefix code as Brotli writes it, or probabilities for an
asymmetric numeral system. A token says a small number itself, and of a larger one the first bits and how many follow. Tokens from a number on say that some numbers are
copied that were there before.
-/

namespace JpegXl

/-- How a token says a number (C.2.3). -/
structure Hybrid where
  exponent : Nat
  high : Nat := 0
  low : Nat := 0
deriving Repr, Inhabited

/-- C.2.3 -/
def Hybrid.read (logAlphabet : Nat) : M Hybrid := do
  -- It can be above the other one, and the next two are left out only where the two are the same.
  let exponent ← u (ceilLog2 (logAlphabet + 1))
  if exponent = logAlphabet then return { exponent }
  let high ← u (ceilLog2 (exponent + 1))
  must "C.2.3" (high ≤ exponent)
  let low ← u (ceilLog2 (exponent - high + 1))
  must "C.2.3" (low + high ≤ exponent)
  return { exponent, high, low }

/-- `ReadUint` (C.3.3) -/
@[inline] def Hybrid.number (own : Hybrid) (token : Nat) : M Nat := do
  let split := 1 <<< own.exponent
  if token < split then return token
  let n := own.exponent - own.high - own.low + ((token - split) >>> (own.high + own.low))
  must "C.3.3" (n < 32)
  let low := token % (1 <<< own.low)
  let high := (token >>> own.low) % (1 <<< own.high) + 1 <<< own.high
  let all := (((high <<< n) + (← u n)) <<< own.low) + low
  must "C.3.3" (all < 2 ^ 32)
  return all

/-- The probabilities of tokens, in 4096 parts, and the alias mapping that finds a token in them (C.2.6). -/
structure Ans where
  shares : Array UInt32
  logBucket : UInt32
  symbols : Array UInt32
  offsets : Array UInt32
  cutoffs : Array UInt32
deriving Inhabited

/-- C.2.6. `count` says how many tokens there are; the rest of the table has no share. -/
def Ans.of (shares : Array Nat) (count logAlphabet : Nat) : Except Stop Ans := do
  let logBucket := 12 - logAlphabet
  let bucket := 1 <<< logBucket
  let size := 1 <<< logAlphabet
  let done (symbols offsets cutoffs : Array Nat) : Ans :=
    { shares := shares.map (·.toUInt32), logBucket := logBucket.toUInt32, symbols := symbols.map (·.toUInt32), offsets := offsets.map (·.toUInt32),
      cutoffs := cutoffs.map (·.toUInt32) }
  if let [only] := (List.range size).filter fun i => shares.getD i 0 ≠ 0 then
    return done (.replicate size only) ((Array.range size).map (bucket * ·)) (.replicate size 0)
  let mut symbols := Array.range size
  let mut offsets := Array.replicate size 0
  let mut cutoffs := (Array.range size).map fun i => if i < count then shares.getD i 0 else 0
  let mut over : Array Nat := #[]
  let mut under : Array Nat := #[]
  for i in [0:size] do
    if cutoffs.getD i 0 > bucket then over := over.push i
    else if cutoffs.getD i 0 < bucket then under := under.push i
  -- Every round fills one bucket.
  for _ in [0:size] do
    if over.isEmpty then break
    let some b := under.back? | throw (.wrong "C.2.6")
    let o := over.back?.getD 0
    over := over.pop
    under := under.pop
    cutoffs := cutoffs.modify o (· - (bucket - cutoffs.getD b 0))
    symbols := symbols.setIfInBounds b o
    offsets := offsets.setIfInBounds b (cutoffs.getD o 0)
    if cutoffs.getD o 0 < bucket then under := under.push o
    else if cutoffs.getD o 0 > bucket then over := over.push o
  for i in [0:size] do
    if cutoffs.getD i 0 = bucket then
      symbols := symbols.setIfInBounds i i
      offsets := offsets.setIfInBounds i 0
      cutoffs := cutoffs.setIfInBounds i 0
    else offsets := offsets.modify i (· - cutoffs.getD i 0)
  return done symbols offsets cutoffs

/-- `U8` of C.2.5 -/
def u8 : M Nat := do
  if ← bool then
    let n ← u 3
    return (← u n) + 1 <<< n
  else return 0

/-- The prefix code of the numbers of bits, by the last seven bits that come (C.2.5): how long the code is, and the number. -/
def logCount : M Nat := do
  let of : List (Nat × Nat × Nat) := [(0b10001, 5, 0), (0b1011, 4, 1), (0b1111, 4, 2), (0b0011, 4, 3), (0b1001, 4, 4), (0b0111, 4, 5), (0b100, 3, 6), (0b010, 3, 7),
    (0b101, 3, 8), (0b110, 3, 9), (0b000, 3, 10), (0b100001, 6, 11), (0b0000001, 7, 12), (0b1000001, 7, 13)]
  let mut code := 0
  for length in [0:7] do
    code := code + (← u 1) <<< length
    if let some (_, _, n) := of.find? fun (own, size, _) => size = length + 1 && own = code then return n
  wrong "C.2.5"

/-- Reads the shares of tokens in 4096 parts, and how many tokens there are (C.2.5). -/
def shares (logAlphabet : Nat) : M (Array Nat × Nat) := do
  let size := 1 <<< logAlphabet
  let empty : Array Nat := .replicate size 0
  let within (count : Nat) : M Unit := must "C.2.5" (count ≤ size)
  if ← bool then
    if ← bool then
      let a ← u8
      let b ← u8
      must "C.2.5" (a ≠ b)
      within (1 + max a b)
      let share ← u 12
      return ((empty.setIfInBounds a share).setIfInBounds b (4096 - share), 1 + max a b)
    let only ← u8
    within (1 + only)
    return (empty.setIfInBounds only 4096, 1 + only)
  if ← bool then
    let count := (← u8) + 1
    within count
    return ((Array.range size).map fun i => if i < count then 4096 / count + (if i < 4096 % count then 1 else 0) else 0, count)
  let mut length := 0
  for _ in [0:3] do
    if ← bool then length := length + 1 else break
  let shift := (← u length) + 1 <<< length - 1
  must "C.2.5" (shift ≤ 13)
  let count := (← u8) + 3
  within count
  -- Outside of the array every number is 0 (C.2.5): so are the ones that are asked for with `getD` here.
  let mut logs : Array Nat := .replicate count 0
  let mut same : Array Nat := .replicate count 0
  let mut omitted : Option (Nat × Nat) := none
  let mut next := 0
  for i in [0:count] do
    if i < next then continue
    let log ← logCount
    logs := logs.setIfInBounds i log
    next := i + 1
    if log = 13 then
      let run ← u8
      must "C.2.5" (i + run + 4 ≤ count)
      same := same.setIfInBounds i (run + 5)
      next := i + run + 4
    else if (omitted.map (·.1)).all (· < log) then omitted := some (log, i)
  let some (_, place) := omitted | wrong "C.2.5"
  must "C.2.5" (logs.getD (place + 1) 0 ≠ 13)
  let mut all := empty
  let mut sum := 0
  let mut before := 0
  let mut left := 0
  for i in [0:count] do
    if same.getD i 0 ≠ 0 then
      left := same.getD i 0 - 1
      before := if i = 0 then 0 else all.getD (i - 1) 0
    let log := logs.getD i 0
    let mut own := 0
    if left > 0 then
      own := before
      left := left - 1
    else if i = place || log = 0 then continue
    else if log = 1 then own := 1
    else
      let bits := min (shift - ((12 - log + 1) >>> 1)) (log - 1)
      own := 1 <<< (log - 1) + (← u bits) <<< (log - 1 - bits)
    all := all.setIfInBounds i own
    sum := sum + own
  must "C.2.5" (sum ≤ 4096)
  return (all.setIfInBounds place (4096 - sum), count)

/-- What says a token. -/
inductive Code where
  | prefix_ (code : Compression.Full)
  | ans (table : Ans)
deriving Inhabited

/-- The settings of LZ77 (Table C.1), with how a length is said. -/
structure Lz77 where
  minSymbol : Nat
  minLength : Nat
  length : Hybrid

/-- All that is known before the first number (C.1). -/
structure Coder where
  lz77? : Option Lz77 := none
  isPrefix : Bool := true
  /-- The cluster of each context. The distances of LZ77 have one more, which is the last. -/
  clusters : Array Nat
  configs : Array Hybrid
  codes : Array Code
deriving Inhabited

namespace Coder

/-- `AliasMapping` and what goes on from it (C.2.6, C.3.2). -/
@[inline] def token (own : Coder) (cluster : Nat) : M Nat := do
  match own.codes.getD cluster default with
  | .prefix_ code => within "C.2.4" (code.read (ε := Empty))
  | .ans table =>
    let s ← get
    let x := s.ans &&& 0xFFF
    let i := (x >>> table.logBucket).toNat
    let place := x &&& ((1 <<< table.logBucket) - 1)
    let isAlias := place ≥ table.cutoffs.getD i 0
    let symbol := if isAlias then table.symbols.getD i 0 else i.toUInt32
    let offset := if isAlias then table.offsets.getD i 0 + place else place
    let state := table.shares.getD symbol.toNat 0 * (s.ans >>> 12) + offset
    if state < 0x10000 then
      set { s with ans := 0 }
      let more ← u 16
      modify fun s => { s with ans := (state <<< 16) ||| more.toUInt32 }
    else set { s with ans := state }
    return symbol.toNat

/-- Remembers a number for LZ77. -/
@[inline] def remember (n : Nat) : M Unit := modify fun s =>
  { s with window := if s.count < 2 ^ 20 then s.window.push n else s.window.setIfInBounds (s.count % 2 ^ 20) n, count := s.count + 1 }

/-- The next number, where numbers are being copied. -/
def copied : M Nat := do
  let n := (← get).window.getD ((← get).copyAt % 2 ^ 20) 0
  modify fun s => { s with toCopy := s.toCopy - 1, copyAt := s.copyAt + 1 }
  remember n
  return n

/-- `DecodeHybridVarLenUint` (C.3.3). `width` is `dist_multiplier`. -/
@[inline] def uint (own : Coder) (context : Nat) (width : Nat := 0) : M Nat := do
  let plain : M Nat := do
    let cluster := own.clusters.getD context 0
    (own.configs.getD cluster default).number (← own.token cluster)
  match own.lz77? with
  | none => plain
  | some lz =>
    if 0 < (← get).toCopy then copied else
    let cluster := own.clusters.getD context 0
    let token ← own.token cluster
    if token < lz.minSymbol then
      let n ← (own.configs.getD cluster default).number token
      remember n
      return n
    let length := (← lz.length.number (token - lz.minSymbol)) + lz.minLength
    let last := own.clusters.back?.getD 0
    let said ← (own.configs.getD last default).number (← own.token last)
    let distance : Nat :=
      if width = 0 then said + 1
      else if said < 120 then
        let (across, down) := Gen.kSpecialDistances.getD said (0, 0)
        (max 1 (across + width * down)).toNat
      else said - 119
    modify fun s => { s with toCopy := length, copyAt := s.count - min distance (min s.count (2 ^ 20)) }
    copied

/-- Begins a stream of numbers (C.3.2, C.3.3). -/
def start (own : Coder) : M Unit := do
  modify fun s => { s with ans := 0, window := #[], toCopy := 0, copyAt := 0, count := 0 }
  unless own.isPrefix do
    let state ← u 32
    modify fun s => { s with ans := state.toUInt32 }

/-- Ends a stream (C.3.2). -/
def finish (own : Coder) : M Unit := do must "C.3.2" (own.isPrefix || (← get).ans == 0x130000)

end Coder

/-- `InverseMoveToFrontTransform` (C.2.2) -/
def toFront (indices : Array Nat) : Array Nat :=
  (indices.foldl (init := (#[], Array.range 256)) fun (out, recent) i =>
    let value := recent.getD i 0
    (out.push value, #[value] ++ recent.extract 0 i ++ recent.extract (i + 1) recent.size)).1

/-- Checks the cluster of each context (C.2.2), and counts the clusters. -/
def counted (clusters : Array Nat) : M (Array Nat × Nat) := do
  let count := clusters.foldl max 0 + 1
  must "C.2.2" (count < 256)
  let there := clusters.foldl (init := Array.replicate count false) fun there c => there.setIfInBounds c true
  must "C.2.2" (there.all id)
  return (clusters, count)

/-- What is read before the first number of a stream with so many contexts (C.2.1). The clusters of its contexts can be a stream of their own (C.2.2), with one context, or
two when it has LZ77; that of these two has none, so there are three levels. -/
def coder : (depth : Nat) → (contexts : Nat) → (hasLz77 : Bool) → M Coder
  | 0, _, _ => wrong "C.2.2"
  | depth + 1, contexts, hasLz77 => do
    let mut lz77? : Option Lz77 := none
    if ← bool then
      must "C.2.2" hasLz77
      let minSymbol ← u32 (.value 224) (.value 512) (.value 4096) (.bits 15 8)
      let minLength ← u32 (.value 3) (.value 4) (.bits 2 5) (.bits 8 9)
      lz77? := some { minSymbol, minLength, length := ← Hybrid.read 8 }
    let contexts := if lz77?.isSome then contexts + 1 else contexts
    let mut clusters : Array Nat := #[0]
    let mut count := 1
    if contexts ≠ 1 then
      if ← bool then clusters := ← many contexts (u (← u 2))
      else
        let isMoved ← bool
        let own ← coder depth 1 (contexts ≠ 2)
        own.start
        clusters := ← many contexts (own.uint 0)
        own.finish
        must "C.2.2" (clusters.all (· < 256))
        if isMoved then clusters := toFront clusters
      (clusters, count) := ← counted clusters
    let isPrefix ← bool
    let logAlphabet ← if isPrefix then pure 15 else pure (5 + (← u 2))
    let configs ← many count (Hybrid.read logAlphabet)
    if isPrefix then
      let sizes ← many count do
        if ← bool then
          let n ← u 4
          let size := 1 + 1 <<< n + (← u n)
          must "C.2.1" (size ≤ 2 ^ 15)
          return size
        else return 1
      let codes ← sizes.mapM fun size => do
        if size = 1 then return Code.prefix_ (.symbol 0)
        return .prefix_ (← within "C.2.4" (Compression.Brotli.readCode { size }))
      return { lz77?, isPrefix, clusters, configs, codes }
    let codes ← many count do
      let (all, size) ← shares logAlphabet
      match Ans.of all size logAlphabet with
      | .ok table => return Code.ans table
      | .error e => throw e
    return { lz77?, isPrefix, clusters, configs, codes }

/-- C.2.1 -/
def readCoder (contexts : Nat) : M Coder := coder 3 contexts true

/-- The clusters of so many contexts by themselves, and how many clusters there are (C.2.2). -/
def readClusters (contexts : Nat) : M (Array Nat × Nat) := do
  if contexts = 1 then return (#[0], 1)
  if ← bool then counted (← many contexts (u (← u 2)))
  else
    let isMoved ← bool
    let own ← coder 2 1 (contexts ≠ 2)
    own.start
    let clusters ← many contexts (own.uint 0)
    own.finish
    must "C.2.2" (clusters.all (· < 256))
    counted (if isMoved then toFront clusters else clusters)

/-- A permutation of so many places, the first `fixed` of which stay (F.3.2). -/
def permutation (own : Coder) (size fixed : Nat) : M (Array Nat) := do
  let context (x : Nat) : Nat := min 7 (ceilLog2 (x + 1))
  let count ← own.uint (context size)
  must "F.3.2" (count ≤ size - fixed)
  let mut left := (Array.range size).extract fixed size
  let mut all := Array.range (min fixed size)
  let mut before := 0
  for i in [0:count] do
    before ← own.uint (context before)
    must "F.3.2" (before < size - fixed - i)
    all := all.push (left.getD before 0)
    left := left.eraseIdxIfInBounds before
  return all ++ left

end JpegXl
