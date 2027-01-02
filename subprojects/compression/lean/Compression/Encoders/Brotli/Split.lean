import Compression.Brotli.Stream
import Compression.Encoders.Brotli.Command
import Compression.Encoders.Brotli.Costs

/-!
# How Brotli's encoder splits a meta-block

`histogram.h`, `cluster_inc.h`, `block_splitter_inc.h`, `block_splitter.c`, `histogram.c` and `metablock.c` of Brotli as Firefox has it, for the quality 11: which symbols share a prefix code. As with what a command costs, the theorem about the
encoder's streams needs nothing of what is chosen here, but that each block has a type and each context a code.

The files, at the commit of Firefox that `external.toml` has:
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/block_splitter.c>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/block_splitter_inc.h>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/cluster_inc.h>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/histogram.c>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/histogram.h>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/metablock.c>.
-/

namespace Compression.Encoders.Brotli

/-! ## Histograms -/

/-- `Histogram`: how often each symbol comes up, all of them together, and what `populationCost` says of it. -/
structure Histogram where
  counts : Array Nat
  total : Nat := 0
  cost : Float := 0
deriving Inhabited

def Histogram.empty (size : Nat) : Histogram := { counts := .replicate size 0 }

/-- `HistogramAdd` -/
@[inline] def Histogram.add (h : Histogram) (symbol : Nat) : Histogram := { h with counts := h.counts.modify symbol (· + 1), total := h.total + 1 }

/-- `HistogramAddVector`: `count` symbols from `i` on. -/
def Histogram.addAll (h : Histogram) (data : Array Nat) (i count : Nat) : Histogram :=
  (List.range count).foldl (fun h k => h.add data[i + k]!) h

/-- `HistogramAddHistogram` -/
def Histogram.plus (a b : Histogram) : Histogram := { counts := a.counts.zipWith (· + ·) b.counts, total := a.total + b.total, cost := a.cost }

def Histogram.costed (h : Histogram) : Histogram := { h with cost := populationCost h.counts h.total }

/-! ## Histograms that become one (`cluster_inc.h`) -/

/-- `HistogramPair`: two clusters, what they would cost as one, and how much more that is. -/
structure Pair where
  first : Nat
  second : Nat
  combined : Float
  more : Float
deriving Inhabited

/-- `HistogramPairIsLess`: whether the second pair is the better one; of two that are as good, the one whose clusters are nearer. -/
def Pair.isLess (a b : Pair) : Bool := if a.more != b.more then a.more > b.more else a.second - a.first > b.second - b.first

/-- `ClusterCostDiff` -/
def clusterCost (a b : Nat) : Float := float a * fastLog2 a + float b * fastLog2 b - float (a + b) * fastLog2 (a + b)

/-- `BrotliCompareAndPushToQueue`: the best pair is the first one, and the others have no order. -/
def compareAndPush (out : Array Histogram) (sizes : Array Nat) (a b most : Nat) (pairs : Array Pair) : Array Pair :=
  if a = b then pairs
  else
    let (a, b) := (min a b, max a b)
    let (x, y) := (out[a]!, out[b]!)
    let more := half * clusterCost sizes[a]! sizes[b]! - x.cost - y.cost
    let combined : Option Float :=
      if x.total = 0 then some y.cost
      else if y.total = 0 then some x.cost
      else
        let threshold := match pairs[0]? with
          | none => infinite
          | some p => if 0 < p.more then p.more else 0
        let cost := populationCost (x.counts.zipWith (· + ·) y.counts) (x.total + y.total)
        if cost < threshold - more then some cost else none
    match combined with
    | none => pairs
    | some cost =>
      let p : Pair := { first := a, second := b, combined := cost, more := more + cost }
      match pairs[0]? with
      | some front =>
        if front.isLess p then (if pairs.size < most then pairs.push front else pairs).set! 0 p
        else if pairs.size < most then pairs.push p else pairs
      | none => if 0 < most then #[p] else #[]

/-- What `BrotliHistogramCombine` changes: the histograms, how many each has in it, the cluster of each symbol, and the clusters that are left. -/
structure Clusters where
  out : Array Histogram
  sizes : Array Nat
  symbols : Array Nat
  clusters : Array Nat

/-- The pairs without those of two clusters, where the best of them comes to the front on the way. -/
def without (pairs : Array Pair) (a b : Nat) : Array Pair := Id.run do
  let mut front := pairs[0]!
  let mut kept : Array Pair := #[]
  for p in pairs do
    if p.first = a || p.second = a || p.first = b || p.second = b then continue
    -- "Replace the top of the queue if needed." What is at the front may be a pair that goes.
    if front.isLess p then
      if kept.isEmpty then
        kept := #[p]
      else
        kept := (kept.push front).set! 0 p
      front := p
    else
      kept := kept.push p
      if kept.size = 1 then front := p
  return kept

/-- The clusters when the two of a pair have become one, which has the number of the first. -/
def Clusters.union (c : Clusters) (p : Pair) : Clusters where
  out := c.out.set! p.first { c.out[p.first]!.plus c.out[p.second]! with cost := p.combined }
  sizes := c.sizes.set! p.first (c.sizes[p.first]! + c.sizes[p.second]!)
  symbols := c.symbols.map fun s => if s = p.second then p.first else s
  clusters := c.clusters.filter (· ≠ p.second)

/-- The loop of `BrotliHistogramCombine`: the two whose union saves the most become one, as long as that saves something and then until there are `most` of them. -/
def combineLoop (most mostPairs : Nat) : (fuel : Nat) → (isForced : Bool) → (pairs : Array Pair) → Clusters → Clusters
  | 0, _, _, c => c
  | fuel + 1, isForced, pairs, c =>
    if c.clusters.size ≤ (if isForced then most else 1) then c
    else match pairs[0]? with
      | none => c
      | some best =>
        if (if isForced then infinite else 0) ≤ best.more then if isForced then c else combineLoop most mostPairs fuel true pairs c
        else
          let c := c.union best
          combineLoop most mostPairs fuel isForced (c.clusters.foldl (fun pairs other => compareAndPush c.out c.sizes best.first other mostPairs pairs) (without pairs best.first best.second)) c

/-- `BrotliHistogramCombine` -/
def combineHistograms (most mostPairs : Nat) (c : Clusters) : Clusters := Id.run do
  let mut pairs : Array Pair := #[]
  for i in [0:c.clusters.size] do
    for j in [i + 1:c.clusters.size] do
      pairs := compareAndPush c.out c.sizes c.clusters[i]! c.clusters[j]! mostPairs pairs
  return combineLoop most mostPairs (c.clusters.size + 2) false pairs c

/-- `BrotliHistogramBitCostDistance`: how much more a cluster costs with a histogram. -/
def costWith (h candidate : Histogram) : Float :=
  if h.total = 0 then 0 else populationCost (h.counts.zipWith (· + ·) candidate.counts) (h.total + candidate.total) - candidate.cost

/-- The cluster that a histogram costs the least in, where `own` comes first. -/
def nearest (out : Array Histogram) (clusters : Array Nat) (h : Histogram) (own : Nat) : Nat :=
  (clusters.foldl (init := (own, costWith h out[own]!)) fun (best, cost) c =>
    let other := costWith h out[c]!
    if other < cost then (c, other) else (best, cost)).1

/-- `BrotliHistogramRemap`: the nearest cluster of each of `count` histograms, where the one that the histogram before it has comes first. -/
def nearestOfAll (c : Clusters) (own : Array Histogram) (count : Nat) : Array Nat :=
  (List.range count).foldl (init := c.symbols) fun symbols i => symbols.set! i (nearest c.out c.clusters own[i]! (if i = 0 then symbols[0]! else symbols[i - 1]!))

/-- The numbers of some clusters in the order in which they come up first (`BrotliHistogramReindex`), and these clusters. -/
def reindex (symbols : Array Nat) (size : Nat) : Array Nat × Array Nat :=
  let (_, order, mapped) := symbols.foldl (init := (Array.replicate size none, #[], #[])) fun (numbers, order, mapped) s =>
    match numbers[s]! with
    | some n => (numbers, order, mapped.push n)
    | none => (numbers.set! s (some order.size), order.push s, mapped.push order.size)
  (mapped, order)

/-- `BrotliClusterHistograms` with `BrotliHistogramRemap`: the histograms that are left of some, 256 at most, and the one of each that there was. -/
def cluster (all : Array Histogram) : Array Histogram × Array Nat :=
  let size := all.size
  -- "For the first pass of clustering, we allow all pairs", 64 histograms at a time.
  let (c, left) := (List.range ((size + 63) / 64)).foldl (firstPass size) ({ out := all.map (·.costed), sizes := .replicate size 1, symbols := .range size, clusters := #[] }, #[])
  -- "For the second pass, we limit the total number of histogram pairs."
  let c := combineHistograms 256 (min (64 * left.size) (left.size / 2 * left.size)) { c with clusters := left }
  -- "Find the optimal map from original histograms to the final ones."
  let symbols := nearestOfAll c all size
  let empty := Histogram.empty all[0]!.counts.size
  let out := (List.range size).foldl (fun out i => out.modify symbols[i]! (·.plus all[i]!)) (c.clusters.foldl (fun out k => out.set! k empty) c.out)
  let (mapped, order) := reindex symbols size
  (order.map (out[·]!), mapped)
where
  /-- The clusters with those of 64 histograms more, and all that are left. -/
  firstPass (size : Nat) (before : Clusters × Array Nat) (i : Nat) : Clusters × Array Nat :=
    let c := combineHistograms 256 2048 { before.1 with clusters := (Array.range (min 64 (size - 64 * i))).map (64 * i + ·) }
    (c, before.2 ++ c.clusters)

/-! ## Blocks (`block_splitter_inc.h`) -/

/-- `BlockSplit`: the types of the blocks with their lengths, and how many types there are. -/
structure Blocks where
  types : Nat := 1
  blocks : List (Nat × Nat) := []
deriving Inhabited

/-- What differs between the three categories: `BrotliSplitBlock` has these numbers. -/
structure Splitter where
  alphabet : Nat
  symbolsPerHistogram : Nat
  mostHistograms : Nat
  stride : Nat
  switchCost : Float

def ofLiterals : Splitter := ⟨256, 544, 100, 70, 28.1⟩
def ofCommands : Splitter := ⟨704, 530, 50, 40, 13.5⟩
/-- `BROTLI_NUM_HISTOGRAM_DISTANCE_SYMBOLS` is 544. -/
def ofDistances : Splitter := ⟨544, 544, 50, 40, 14.6⟩

/-- `MyRand` -/
@[inline] def random (seed : UInt32) : UInt32 := seed * 16807

/-- `InitialEntropyCodes` and `RefineEntropyCodes`: histograms of samples from the whole. -/
def sampled (s : Splitter) (data : Array Nat) (count : Nat) : Array Histogram := Id.run do
  let size := data.size
  let mut all : Array Histogram := Array.emptyWithCapacity count
  let mut seed : UInt32 := 7
  for i in [0:count] do
    let mut pos := size * i / count
    if i ≠ 0 then
      seed := random seed
      pos := pos + seed.toNat % (size / count)
    if size ≤ pos + s.stride then pos := size - s.stride - 1
    all := all.push ((Histogram.empty s.alphabet).addAll data pos s.stride)
  seed := 7
  for i in [0:(2 * size / s.stride + 100 + count - 1) / count * count] do
    seed := random seed
    all := all.modify (i % count) fun h => h.addAll data (seed.toNat % (size - s.stride + 1)) s.stride
  return all

/-- By how much a change costs less at first: the first 2,000 symbols are a "prologue". -/
def lessAtFirst : Float := 0.77
def lessForEach : Float := 0.07 / 2000

/-- "Trace back from the last position and switch at the marked places": the other loop of `FindBlocks`, over the places before `i`. `width` bytes say for each place which histograms would rather change there. -/
def traceBack (signals : ByteArray) (width : Nat) : (i : Nat) → (own : UInt8) → (ids : ByteArray) → ByteArray
  | 0, _, ids => ids
  | i + 1, own, ids =>
    let own := if signals[i * width + own.toNat / 8]! &&& (1 <<< (own % 8)) ≠ 0 then ids[i]! else own
    traceBack signals width i own (setByte ids i own)

/-- The first loop of `FindBlocks`: for each symbol the histogram that is the best one up to there, and which ones would rather change there. -/
def bestBlocks (s : Splitter) (data : Array Nat) (all : Array Histogram) : ByteArray × ByteArray := Id.run do
  let size := data.size
  let count := all.size
  -- What a symbol costs in each histogram: `insert_cost`, with `BitCost`.
  let mut costs := FloatArray.emptyWithCapacity (s.alphabet * count)
  for symbol in [0:s.alphabet] do
    for j in [0:count] do
      let n := all[j]!.counts[symbol]!
      costs := costs.push (fastLog2 all[j]!.total - if n = 0 then -two else fastLog2 n)
  let width := (count + 7) / 8
  let mut cost : FloatArray := ⟨.replicate count 0⟩
  let mut signals : ByteArray := ByteArray.emptyWithCapacity (size * width)
  let mut ids : ByteArray := ByteArray.emptyWithCapacity size
  for i in [0:size] do
    let from_ := data[i]! * count
    let mut least : Float := infinite
    let mut best := 0
    for k in [0:count] do
      let c := cost[k]! + costs[from_ + k]!
      cost := cost.change k c
      if c < least then
        least := c
        best := k
    ids := ids.push best.toUInt8
    let change := if i < 2000 then s.switchCost * (lessAtFirst + lessForEach * float i) else s.switchCost
    for j in [0:width] do
      let mut signal : UInt8 := 0
      for bit in [0:min 8 (count - 8 * j)] do
        let k := 8 * j + bit
        let c := cost[k]! - least
        if change ≤ c then
          cost := cost.change k change
          signal := signal ||| (1 <<< bit.toUInt8)
        else
          cost := cost.change k c
      signals := signals.push signal
  return (signals, ids)

/-- `FindBlocks`: the histogram for each symbol by which all of them cost the least, where each change of it costs something too. -/
def findBlocks (s : Splitter) (data : Array Nat) (all : Array Histogram) : ByteArray :=
  if all.size ≤ 1 then ⟨.replicate data.size 0⟩
  else
    let (signals, ids) := bestBlocks s data all
    traceBack signals ((all.size + 7) / 8) (data.size - 1) ids[data.size - 1]! ids

/-- `RemapBlockIds` and `BuildBlockHistograms`: the histograms by these blocks, in the order in which they come up first. -/
def rebuilt (s : Splitter) (data : Array Nat) (ids : ByteArray) (count : Nat) : Array Histogram := Id.run do
  let mut numbers : Array Nat := .replicate count 256
  let mut all : Array Histogram := #[]
  for i in [0:data.size] do
    let id := ids[i]!.toNat
    if numbers[id]! = 256 then
      numbers := numbers.set! id all.size
      all := all.push (.empty s.alphabet)
    all := all.modify numbers[id]! (·.add data[i]!)
  return all

/-- How long each run of the same byte is. -/
def runs (ids : ByteArray) : Array Nat := Id.run do
  let mut all : Array Nat := #[]
  let mut length := 0
  for i in [0:ids.size] do
    length := length + 1
    if i + 1 = ids.size || ids[i]! ≠ ids[i + 1]! then
      all := all.push length
      length := 0
  return all

/-- `ClusterBlocks`: the blocks get types, of which there are 256 at most, and blocks of the same type that stand side by side become one. -/
def clusterBlocks (s : Splitter) (data : Array Nat) (ids : ByteArray) : Blocks :=
  let lengths := runs ids
  let own := ofRuns s data lengths.toList 0 (Array.emptyWithCapacity lengths.size)
  let (all, sizes, symbols) := (List.range ((lengths.size + 63) / 64)).foldl (combined own) (#[], #[], #[])
  let n := all.size
  let c := combineHistograms 256 (min (64 * n) (n / 2 * n)) { out := all, sizes, symbols, clusters := .range n }
  let (types, order) := reindex (nearestOfAll c own lengths.size) n
  { types := order.size, blocks := joinSame (types.toList.zip lengths.toList) }
where
  /-- The histogram of each run, the first of which begins at `pos`. -/
  ofRuns (s : Splitter) (data : Array Nat) : List Nat → (pos : Nat) → Array Histogram → Array Histogram
    | [], _, own => own
    | length :: rest, pos, own => ofRuns s data rest (pos + length) (own.push ((Histogram.empty s.alphabet).addAll data pos length))
  /-- One round of the first pass: 64 blocks become clusters by themselves, which come behind those that there are. -/
  combined (own : Array Histogram) (before : Array Histogram × Array Nat × Array Nat) (i : Nat) : Array Histogram × Array Nat × Array Nat :=
    let (all, sizes, symbols) := before
    let n := min 64 (own.size - 64 * i)
    let c := combineHistograms 64 2048 { out := (own.extract (64 * i) (64 * i + n)).map (·.costed), sizes := .replicate n 1, symbols := .range n, clusters := .range n }
    (all ++ c.clusters.map (c.out[·]!), sizes ++ c.clusters.map (c.sizes[·]!), symbols ++ c.symbols.map fun s => all.size + c.clusters.idxOf s)
  /-- From the last block on, each with those of its type that stand before it. -/
  joinSame : List (Nat × Nat) → List (Nat × Nat)
    | [] => []
    | (type, length) :: rest => match joinSame rest with
      | (other, more) :: after => if other = type then (type, length + more) :: after else (type, length) :: (other, more) :: after
      | [] => [(type, length)]

/-- `SplitByteVector` -/
def split (s : Splitter) (data : Array Nat) : Blocks :=
  if data.isEmpty then { types := 1, blocks := [] }
  else if data.size < 128 then { types := 1, blocks := [(0, data.size)] }
  else
    let first := sampled s data (min (data.size / s.symbolsPerHistogram + 1) s.mostHistograms)
    let (ids, _) := (List.range 10).foldl (init := (ByteArray.empty, first)) fun (_, all) _ =>
      let ids := findBlocks s data all
      (ids, rebuilt s data ids all.size)
    clusterBlocks s data ids

/-! ## A meta-block (`metablock.c`) -/

/-- `MetaBlockSplit`: what stands in a meta-block's header. -/
structure Plan where
  literals : Blocks
  commands : Blocks
  distances : Blocks
  /-- The number of the code for each type and context. -/
  literalMap : Array Nat
  distanceMap : Array Nat
  /-- How often each symbol comes up by each code. -/
  ofLiterals : Array (Array Nat)
  ofCommands : Array (Array Nat)
  ofDistances : Array (Array Nat)
deriving Inhabited

/-- `ComputeDistanceCost`: what the distances would cost with other parameters, if they can be written with them. -/
def distanceCost (commands : Array Command) (old new : DistanceParams) : Option Float := Id.run do
  let mut counts : Array Nat := .replicate 544 0
  let mut total := 0
  let mut extra : Float := 0
  for c in commands do
    if c.hasDistance then
      let code := c.distanceCode old
      if new.most < code then return none
      let (symbol, bits, _) := if old = new then (c.distance, c.extraBits, 0) else encodeDistance new code
      counts := counts.modify symbol (· + 1)
      total := total + 1
      extra := extra + float bits
  return some (populationCost counts total + extra)

/-- The loop of `BrotliBuildMetaBlock` over NDIRECT for a NPOSTFIX: as long as it doesn't get worse. -/
def tryDirect (commands : Array Command) (old : DistanceParams) (npostfix : Nat) :
    (fuel high : Nat) → (best : DistanceParams) → (cost : Float) → Nat × DistanceParams × Float
  | 0, high, best, cost => (high, best, cost)
  | fuel + 1, high, best, cost =>
    if 16 ≤ high then (high, best, cost)
    else
      let new : DistanceParams := ⟨npostfix, high * 2 ^ npostfix⟩
      match distanceCost commands old new with
      | none => (high, best, cost)
      | some own => if cost < own then (high, best, cost) else tryDirect commands old npostfix fuel (high + 1) new own

/-- NPOSTFIX and NDIRECT for some commands: the first one tried is what there was, so it isn't looked at again. -/
def chooseDistances (commands : Array Command) (old : DistanceParams) : DistanceParams :=
  ((List.range 4).foldl (init := (0, old, infinite)) fun (high, best, cost) npostfix =>
    let (high, best, cost) := tryDirect commands old npostfix 17 high best cost
    ((high - 1) / 2, best, cost)).2.1

/-- `RecomputeDistancePrefixes` -/
def Command.withParams (c : Command) (old new : DistanceParams) : Command :=
  if old ≠ new ∧ c.hasDistance then
    let (distance, extraBits, extra) := encodeDistance new (c.distanceCode old)
    { c with distance, extraBits, extra }
  else c

/-- `BlockSplitIterator`: the type of the current block and how many symbols it has left, and the blocks after it. -/
structure Walk where
  type : Nat
  left : Nat
  rest : List (Nat × Nat)
deriving Inhabited

def Blocks.walk (b : Blocks) : Walk := match b.blocks with
  | [] => ⟨0, 0, []⟩
  | (type, length) :: rest => ⟨type, length, rest⟩

/-- `BlockSplitIteratorNext` -/
def Walk.next (w : Walk) : Walk :=
  if w.left = 0 then match w.rest with
    | [] => w
    | (type, length) :: rest => ⟨type, length - 1, rest⟩
  else { w with left := w.left - 1 }

/-- The context of a literal at a place of the input, by the two bytes before it (`BROTLI_CONTEXT`), for the modes that the encoder uses: 3 is for signed numbers, and 2 for texts. -/
def contextAt (input : ByteArray) (isText : Bool) (pos : Nat) : Nat :=
  let p1 := if 1 ≤ pos then input[pos - 1]! else 0
  let p2 := if 2 ≤ pos then input[pos - 2]! else 0
  if isText then Gen.Brotli.UTF8 p1 p2 else Gen.Brotli.Signed p1 p2

/-- The literals of a command, `count` of them from `pos` on: each is counted by the type of its block and its context. -/
def countLiterals (input : ByteArray) (isText : Bool) : (count pos : Nat) → Walk → Array Histogram → Walk × Array Histogram
  | 0, _, w, all => (w, all)
  | count + 1, pos, w, all => countLiterals input isText count (pos + 1) w.next (all.modify (64 * w.next.type + contextAt input isText pos) (·.add input[pos]!.toNat))

/-- Where the walks over the blocks are, and how often each symbol came up in each block type and context. -/
structure Counts where
  literals : Walk
  commands : Walk
  distances : Walk
  ofLiterals : Array Histogram
  ofCommands : Array Histogram
  ofDistances : Array Histogram

/-- The loop of `BrotliBuildHistogramsWithContext` over the commands, the first of which begins at `pos`. -/
def countCommands (input : ByteArray) (isText : Bool) : List Command → (pos : Nat) → Counts → Counts
  | [], _, c => c
  | command :: rest, pos, { literals, commands, distances, ofLiterals, ofCommands, ofDistances } =>
    let ofCommands := ofCommands.modify commands.next.type (·.add command.symbol)
    let (literals, ofLiterals) := countLiterals input isText command.insert pos literals ofLiterals
    countCommands input isText rest (pos + command.insert + command.copy) <|
      if command.hasDistance then
        { literals, commands := commands.next, distances := distances.next, ofLiterals, ofCommands
          ofDistances := ofDistances.modify (4 * distances.next.type + command.distanceContext) (·.add command.distance) }
      else { literals, commands := commands.next, distances, ofLiterals, ofCommands, ofDistances }

/-- `BrotliBuildHistogramsWithContext`: how often each symbol comes up in each block type and context. -/
def histograms (input : ByteArray) (start : Nat) (isText : Bool) (commands : List Command) (ofL ofC ofD : Blocks) : Counts :=
  countCommands input isText commands start { literals := ofL.walk, commands := ofC.walk, distances := ofD.walk, ofLiterals := .replicate (64 * ofL.types) (.empty 256)
                                              ofCommands := .replicate ofC.types (.empty 704), ofDistances := .replicate (4 * ofD.types) (.empty 544) }

/-- The counts while `smoothed` levels them: how many stand side by side since the last time, what they add up to, and what the next one is compared with. -/
structure Level where
  counts : Array Nat
  stride : Nat := 0
  sum : Nat := 0
  limit : Nat

/-- The counts side by side before `i` all become their mean, when there are enough of them, and the next ones begin. -/
def Level.stop (l : Level) (length i : Nat) : Level :=
  let count := if l.sum = 0 then 0 else max 1 ((l.sum + l.stride / 2) / l.stride)
  let counts := if 4 ≤ l.stride || 3 ≤ l.stride && l.sum = 0 then (List.range l.stride).foldl (fun counts k => counts.set! (i - k - 1) count) l.counts else l.counts
  { counts, limit := if i + 2 < length then 256 * (counts[i]! + counts[i + 1]! + counts[i + 2]!) / 3 + 420 else if i < length then 256 * counts[i]! else 0 }

/-- One more count. -/
def Level.more (l : Level) (length i : Nat) : Level :=
  let stride := l.stride + 1
  if i = length then { l with stride }
  else
    let sum := l.sum + l.counts[i]!
    let limit := if 4 ≤ stride then (256 * sum + stride / 2) / stride else l.limit
    { l with stride, sum, limit := if stride = 4 then limit + 120 else limit }

/-- A round of the last loop of `BrotliOptimizeHuffmanCountsForRle`, where a count that is much unlike the ones before it, or one that is well as it is, stops them. A difference below 0 is a very large number in the source. -/
def Level.round (good : Array Bool) (length : Nat) (l : Level) (i : Nat) : Level :=
  let stops := i = length || good[i]! || (i ≠ 0 && good[i - 1]!) || 256 * l.counts[i]! + 1240 < l.limit || l.limit + 1240 ≤ 256 * l.counts[i]!
  (if stops then l.stop length i else l).more length i

/-- `BrotliOptimizeHuffmanCountsForRle`: "Change the population counts in a way that the consequent Huffman tree compression, especially its RLE-part will be more likely to compress this data more efficiently", for the first `size` symbols. -/
def smoothed (counts : Array Nat) (size : Nat) : Array Nat :=
  let own := counts.extract 0 size
  let used := own.foldl (fun n c => if c = 0 then n else n + 1) 0
  if used < 16 then counts
  else
    -- "Let's make the Huffman code more compatible with RLE encoding": without the zeros at the end.
    let length := size - (own.toList.reverse.takeWhile (· = 0)).length
    let least := own.foldl (fun least c => if c ≠ 0 && c < least then c else least) (2 ^ 30)
    let counts := if least < 4 && length - used < 6 then (List.range (length - 2)).foldl fillHole counts else counts
    -- "Replace those population counts that lead to more RLE codes."
    if used < 28 then counts
    else (List.range (length + 1)).foldl (Level.round (repeating counts length) length) { counts, limit := 256 * (counts[0]! + counts[1]! + counts[2]!) / 3 + 420 } |>.counts
where
  /-- A symbol that doesn't come up, between two that do, counts once. -/
  fillHole (counts : Array Nat) (k : Nat) : Array Nat := if counts[k]! ≠ 0 && counts[k + 1]! = 0 && counts[k + 2]! ≠ 0 then counts.set! (k + 1) 1 else counts
  /-- "Mark all population counts that already can be encoded with an RLE code." -/
  repeating (counts : Array Nat) (length : Nat) : Array Bool := Id.run do
    let mut good : Array Bool := .replicate length false
    let mut symbol := counts[0]!
    let mut step := 0
    for i in [0:length + 1] do
      if i = length || counts[i]! ≠ symbol then
        if symbol = 0 && 5 ≤ step || symbol ≠ 0 && 7 ≤ step then
          for k in [0:step] do good := good.set! (i - k - 1) true
        step := 1
        if i ≠ length then symbol := counts[i]!
      else step := step + 1
    return good

/-- `BrotliBuildMetaBlock` with `BrotliOptimizeHistograms`, for commands whose distances have their symbols by `p` already. -/
def plan (input : ByteArray) (start : Nat) (isText : Bool) (p : DistanceParams) (commands : List Command) : Plan :=
  let ofL := split ofLiterals (literalsOf input commands start #[])
  let ofC := split ofCommands (commands.map (·.symbol)).toArray
  let ofD := split ofDistances ((commands.filter (·.hasDistance)).map (·.distance)).toArray
  let counts := histograms input start isText commands ofL ofC ofD
  let (l, literalMap) := cluster counts.ofLiterals
  let (d, distanceMap) := cluster counts.ofDistances
  { literals := ofL, commands := ofC, distances := ofD, literalMap, distanceMap
    ofLiterals := l.map fun h => smoothed h.counts 256
    ofCommands := counts.ofCommands.map fun h => smoothed h.counts 704
    ofDistances := d.map fun h => smoothed h.counts p.alphabet }
where
  /-- `CopyLiteralsToByteArray`: all literals one after the other. -/
  literalsOf (input : ByteArray) : List Command → (pos : Nat) → (all : Array Nat) → Array Nat
    | [], _, all => all
    | c :: rest, pos, all => literalsOf input rest (pos + c.insert + c.copy) ((List.range c.insert).foldl (fun all k => all.push input[pos + k]!.toNat) all)

end Compression.Encoders.Brotli
