import Compression.Encoders.Brotli.Command
import Compression.Encoders.Brotli.Search

/-!
# How Brotli's encoder chooses its commands

`backward_references_hq.c` of Brotli as Firefox has it, for the quality 11: of all strings that came before, those whose commands cost the least, by dynamic programming over the bytes of a block. It goes over them twice: first with what a literal
costs by the bytes around it, and then with what the commands of the first time say. Costs are numbers of binary32, and their operations come in the order of the source.

The files, at the commit of Firefox that `external.toml` has:
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/backward_references_hq.c>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/ringbuffer.h>.
-/

namespace Compression.Encoders.Brotli

/-! ## What something costs (`ZopfliCostModel`) -/

structure Model where
  commands : FloatArray
  distances : FloatArray
  /-- What the literals before each place cost together. -/
  literals : FloatArray
  /-- `min_cost_cmd_` -/
  leastCommand : Float32

@[inline] def Model.between (m : Model) (start stop : Nat) : Float32 := m.literals[stop]!.toFloat32 - m.literals[start]!.toFloat32

/-- Some numbers of binary32, which an array of binary64 holds as they are. -/
def keep (numbers : Array Float32) : FloatArray := ⟨numbers.map (·.toFloat)⟩

@[inline] def log32 (n : Nat) : Float32 := (fastLog2 n).toFloat32

/-- The sums of some costs, where what is lost of each by rounding is carried to the next one. -/
def sums (size : Nat) (cost : Nat → Float32) : FloatArray := Id.run do
  let mut all : FloatArray := (FloatArray.emptyWithCapacity (size + 1)).push 0
  let mut carry : Float32 := 0
  let mut last : Float32 := 0
  for i in [0:size] do
    carry := carry + cost i
    let sum := last + carry
    carry := carry - (sum - last)
    last := sum
    all := all.push sum.toFloat
  return all

/-- `ZopfliCostModelSetFromLiteralCosts` -/
def Model.first (input : ByteArray) (pos size distances : Nat) : Model :=
  let costs := literalCosts input pos size
  { commands := keep (.ofFn fun i : Fin 704 => log32 (11 + i)), distances := keep (.ofFn fun i : Fin distances => log32 (20 + i))
    literals := sums size fun i => costs[i]!.toFloat32, leastCommand := log32 11 }

def one32 : Float32 := 1
/-- `kInfinity` -/
def infinite32 : Float32 := 1.7e38

/-- `SetCost`: a symbol costs one bit at least, and one that did not come up two more than if it had once. -/
def costsOf (counts : Array Nat) (isLiteral : Bool) : Array Float32 :=
  let sum := counts.foldl (· + ·) 0
  let all := log32 sum
  let missing := log32 (if isLiteral then sum else sum + counts.foldl (fun n c => if c = 0 then n + 1 else n) 0) + 2
  counts.map fun c =>
    if c = 0 then missing
    else
      let cost := all - log32 c
      if cost < one32 then one32 else cost

/-- `ZopfliCostModelSetFromCommands`: `pos` is where the block begins, and the first command inserts `before` bytes from before that. -/
def Model.ofCommands (input : ByteArray) (pos size distances before : Nat) (commands : Array Command) (start : Nat) : Model := Id.run do
  let mut ofLiterals : Array Nat := .replicate 256 0
  let mut ofCommands : Array Nat := .replicate 704 0
  let mut ofDistances : Array Nat := .replicate distances 0
  let mut at_ := pos - before
  for h : i in [start:commands.size] do
    let c := commands[i]
    ofCommands := ofCommands.modify c.symbol (· + 1)
    if 128 ≤ c.symbol then ofDistances := ofDistances.modify c.distance (· + 1)
    for j in [0:c.insert] do
      ofLiterals := ofLiterals.modify input[at_ + j]!.toNat (· + 1)
    at_ := at_ + c.insert + c.copy
  let own := keep (costsOf ofLiterals true)
  let costs := costsOf ofCommands false
  return { commands := keep costs, distances := keep (costsOf ofDistances false), literals := sums size fun i => own[input[pos + i]!.toNat]!.toFloat32
           leastCommand := costs.foldl (fun least c => if least < c then least else c) infinite32 }

/-! ## The ways to each byte -/

/-- `ZopfliNode`: the best command that ends behind so many bytes of the block. -/
structure Node where
  /-- The length of its copy and the length that is written for it. -/
  copy : Nat
  code : Nat
  distance : Nat
  /-- One more than the short code that stands for the distance, or 0. -/
  short : Nat
  insert : Nat
  cost : Float32
  /-- `u.shortcut`, once the node has been looked at: the last place on the way to here where a distance was new. -/
  shortcut : Nat
deriving Inhabited

/-- `BrotliInitZopfliNodes`: nothing leads there yet. -/
def Node.none : Node := ⟨1, 1, 0, 0, 0, infinite32, 0⟩

/-- `ZopfliNodeDistanceCode` -/
def Node.distanceCode (n : Node) : Nat := if n.short = 0 then n.distance + shortCodes - 1 else n.short - 1

/-- `PosData`: a place where the insertion of a command could begin. -/
structure Start where
  pos : Nat
  /-- `distance_cache`: the four last distances there. -/
  last : List Nat
  /-- How much more the way to there costs than literals alone. -/
  more : Float32
  cost : Float32
deriving Inhabited

/-- `StartPosQueuePush`: the last eight, those first that cost the least. A new one comes before the others that cost as much. -/
def push (starts : List Start) (s : Start) : List Start :=
  -- It goes past each that costs less. When there are eight, the last one goes out, which costs the most.
  let rec insert : List Start → List Start
    | [] => [s]
    | t :: rest => if t.more < s.more then t :: insert rest else s :: t :: rest
  insert (starts.take 7)

/-- The distances of the last commands on the way to a place (`ComputeDistanceCache`), before those with which the block begins. -/
def lastDistances (nodes : Array Node) (first : List Nat) : (fuel pos : Nat) → List Nat
  | 0, _ => []
  | fuel + 1, pos =>
    let p := nodes[pos]!.shortcut
    if p = 0 then first.take (fuel + 1)
    else
      let n := nodes[p]!
      n.distance :: lastDistances nodes first fuel (p - n.copy - n.insert)

/-- `EvaluateNode` with `ComputeDistanceShortcut`: `start` is where the block begins. -/
def evaluate (start : Nat) (first : List Nat) (m : Model) (pos : Nat) (starts : List Start) (nodes : Array Node) : List Start × Array Node :=
  let n := nodes[pos]!
  let shortcut :=
    if pos = 0 then 0
    else if n.distance + n.copy ≤ start + pos ∧ n.distance ≤ mostBackward ∧ 0 < n.distanceCode then pos
    else nodes[pos - n.copy - n.insert]!.shortcut
  let nodes := nodes.modify pos ({ · with shortcut })
  let literals := m.between 0 pos
  -- The source has only the second condition: a place that nothing leads to costs more than any literals. The first one says the same without what a `log2` gives, which a proof can't see.
  if (pos = 0 ∨ n.copy ≠ 1) ∧ n.cost ≤ literals then (push starts { pos, last := lastDistances nodes first 4 pos, more := n.cost - literals, cost := n.cost }, nodes)
  else (starts, nodes)

/-- `ComputeMinimumCopyLength`: no shorter copy can lead to a better way: what a copy costs grows with its extra bits. -/
def leastCopy (nodes : Array Node) (size pos : Nat) : (fuel : Nat) → (cost : Float32) → (length bucket next : Nat) → Nat
  | 0, _, length, _, _ => length
  | fuel + 1, cost, length, bucket, next =>
    if pos + length ≤ size ∧ nodes[pos + length]!.cost ≤ cost then
      let length := length + 1
      if length = next then leastCopy nodes size pos fuel (cost + one32) length (2 * bucket) (next + bucket)
      else leastCopy nodes size pos fuel cost length bucket next
    else length

/-- `kDistanceCacheIndex` and `kDistanceCacheOffset`: the distances of the short codes are those of RFC 7932 §4. -/
def shortDistance (last : List Nat) (code : Nat) : Int :=
  let (which, more) := Gen.Brotli.specialDistances[code]!
  (last.getD which 0 : Int) + more

/-- `BROTLI_MAX_...`: the largest length for which all shorter ones are tried (`MaxZopfliLen`), and how many places are (`MaxZopfliCandidates`). -/
def longest : Nat := 325
def candidates : Nat := 5

/-- The node that a command leads to, when it costs less than what led there before (`UpdateZopfliNode`); with the largest length for which one did. -/
@[inline] def update (nodes : Array Node) (reached pos length : Nat) (n : Node) : Array Node × Nat :=
  if n.cost < nodes[pos + length]!.cost then (nodes.set! (pos + length) n, max reached length) else (nodes, reached)

/-- How many bytes the ring buffer has (`ringbuffer.h`): `1 << (1 + lgwin)`. -/
def ringSize : Nat := 2 ^ 23

/-- The loops of `UpdateNodes` over the short codes of one place to begin: each length that is longer than what the codes before gave. -/
def tryShort (input : ByteArray) (size start pos : Nat) (m : Model) (s : Start) (inscode : Nat) (base : Float32) :
    (left code best : Nat) → (nodes : Array Node) → (reached : Nat) → Array Node × Nat
  | 0, _, _, nodes, reached => (nodes, reached)
  | left + 1, code, best, nodes, reached =>
    let most := size - pos
    let cur := start + pos
    if most ≤ best then (nodes, reached)
    -- "if (cur_ix_masked + best_len > ringbuffer_mask) break;"
    else if ringSize ≤ cur % ringSize + best then (nodes, reached)
    else
      let backward := shortDistance s.last code
      let distance := backward.toNat
      if backward ≤ 0 ∨ min cur mostBackward < distance then tryShort input size start pos m s inscode base left (code + 1) best nodes reached
      else if ringSize ≤ (cur - distance) % ringSize + best ∨ input[cur + best]! ≠ input[cur - distance + best]! then
        tryShort input size start pos m s inscode base left (code + 1) best nodes reached
      else
        let length := matchLength input (cur - distance) cur most 0
        let cost := base + m.distances[code]!.toFloat32
        let (nodes, reached) := (List.range (length - best)).foldl (init := (nodes, reached)) fun (nodes, reached) k =>
          let l := best + 1 + k
          let copycode := copyCode l
          let symbol := combine inscode copycode (code = 0)
          let cost := (if symbol < 128 then base else cost) + (Gen.Brotli.copyLengths[copycode]!).2.toUInt32.toFloat32 + m.commands[symbol]!.toFloat32
          update nodes reached pos l { copy := l, code := l, distance, short := code + 1, insert := pos - s.pos, cost, shortcut := 0 }
        tryShort input size start pos m s inscode base left (code + 1) (max best length) nodes reached

/-- The loop of `UpdateNodes` over the strings that were found, for one place to begin: each length from `length` on, but only the longest of a word and of a long string. -/
def tryFound (p : DistanceParams) (start pos : Nat) (m : Model) (s : Start) (inscode : Nat) (base : Float32) :
    (found : List Match) → (length : Nat) → (nodes : Array Node) → (reached : Nat) → Array Node × Nat
  | [], _, nodes, reached => (nodes, reached)
  | f :: found, length, nodes, reached =>
    let isWord := min (start + pos) mostBackward < f.distance
    let (symbol, bits, _) := encodeDistance p (f.distance + shortCodes - 1)
    let cost := base + bits.toUInt32.toFloat32 + m.distances[symbol]!.toFloat32
    let length := if length < f.length ∧ (isWord ∨ longest < f.length) then f.length else length
    let (nodes, reached) := (List.range (f.length + 1 - length)).foldl (init := (nodes, reached)) fun (nodes, reached) k =>
      let l := length + k
      let code := if isWord then f.code else l
      let copycode := copyCode code
      let symbol := combine inscode copycode false
      let cost := cost + (Gen.Brotli.copyLengths[copycode]!).2.toUInt32.toFloat32 + m.commands[symbol]!.toFloat32
      update nodes reached pos l { copy := l, code, distance := f.distance, short := 0, insert := pos - s.pos, cost, shortcut := 0 }
    tryFound p start pos m s inscode base found (max length (f.length + 1)) nodes reached

/-- `UpdateNodes`: all commands whose copy begins at a place of the block. It gives the largest length of a copy that is better than what there was. -/
def updateNodes (p : DistanceParams) (input : ByteArray) (size start : Nat) (first : List Nat) (m : Model) (pos : Nat) (found : List Match) (starts : List Start) (nodes : Array Node) :
    Nat × List Start × Array Node :=
  let (starts, nodes) := evaluate start first m pos starts nodes
  let s := starts.headD default
  let least := leastCopy nodes size pos (size + 1) (s.cost + m.leastCommand + m.between s.pos pos) 2 4 10
  let (nodes, reached, _) := (starts.take candidates).foldl (init := (nodes, 0, 0)) fun (nodes, reached, k) s =>
    let inscode := insertCode (pos - s.pos)
    let base := s.more + (Gen.Brotli.insertLengths[inscode]!).2.toUInt32.toFloat32 + m.between 0 pos
    let (nodes, reached) := tryShort input size start pos m s inscode base 16 0 (least - 1) nodes reached
    -- The matches that the table has are tried for the first two starts only: `if (k >= 2) continue;`
    let (nodes, reached) := if k < 2 then tryFound p start pos m s inscode base found least nodes reached else (nodes, reached)
    (nodes, reached, k + 1)
  (reached, starts, nodes)

/-! ## The best way -/

/-- The loop of `ZopfliIterate`: every place of the block but the last three, without those that a long copy goes over. -/
def iterate (p : DistanceParams) (input : ByteArray) (size start : Nat) (first : List Nat) (m : Model) (matches_ : Array (List Match)) :
    (fuel pos skip : Nat) → (starts : List Start) → (nodes : Array Node) → Array Node
  | 0, _, _, _, nodes => nodes
  | fuel + 1, pos, skip, starts, nodes =>
    if size ≤ pos + 3 then nodes
    else match skip with
      | skip + 1 =>
        let (starts, nodes) := evaluate start first m pos starts nodes
        iterate p input size start first m matches_ fuel (pos + 1) skip starts nodes
      | 0 =>
        let found := matches_[pos]!
        let (reached, starts, nodes) := updateNodes p input size start first m pos found starts nodes
        -- `BROTLI_LONG_COPY_QUICK_STEP`
        let skip := if reached < 16384 then 0 else reached
        let skip := match found with
          | [f] => if longest < f.length then max f.length skip else skip
          | _ => skip
        iterate p input size start first m matches_ fuel (pos + 1) (skip - 1) starts nodes

/-- `ComputeShortestPathFromNodes`: the commands of the best way, back from the last place that has one; each with where it ends. -/
def path (nodes : Array Node) : (fuel pos : Nat) → (way : List Node) → List Node
  | 0, _, way => way
  | fuel + 1, pos, way =>
    if pos = 0 then way
    else
      let n := nodes[pos]!
      -- "while ((nodes[index].dcode_insert_length & 0x7FFFFFF) == 0 && nodes[index].length == 1) --index;"
      if way.isEmpty ∧ n.insert = 0 ∧ n.copy = 1 then path nodes fuel (pos - 1) way
      else path nodes fuel (pos - n.copy - n.insert) (n :: way)

/-- What the commands of a block leave: the commands so far, the four last distances, and how many bytes wait for the next command. -/
structure Chosen where
  commands : Array Command
  last : List Nat
  insert : Nat

/-- `BrotliZopfliCreateCommands`: `start` is where the block begins. -/
def create (p : DistanceParams) (size start : Nat) : (way : List Node) → (pos : Nat) → Chosen → Chosen
  | [], pos, c => { c with insert := c.insert + (size - pos) }
  | n :: way, pos, c =>
    let at_ := pos + n.insert
    let isWord := min (start + at_) mostBackward < n.distance
    let command := Command.of p (n.insert + c.insert) n.copy n.code n.distanceCode
    let last := if !isWord && 0 < n.distanceCode then n.distance :: c.last.take 3 else c.last
    create p size start way (at_ + n.copy) { commands := c.commands.push command, last, insert := 0 }

/-- The first loop of `BrotliCreateHqZopfliBackwardReferences`: what came before at each place of the block. Behind a string longer than `longest` nothing is looked for until it ends. -/
def findMatches (d : Dictionary) (input : ByteArray) (size start stop : Nat) (depth : Nat := treeDepth) :
    (fuel pos : Nat) → Trees → (found : Array (List Match)) → Trees × Array (List Match)
  | 0, _, t, found => (t, found)
  | fuel + 1, pos, t, found =>
    if size ≤ pos + 3 then (t, found)
    else
      let (t, own) := findAll t d input (start + pos) (size - pos) depth
      match own.back? with
      | none => findMatches d input size start stop depth fuel (pos + 1) t (found.push [])
      | some f =>
        if longest < f.length then
          let t := t.putRange input (start + pos + 1) (min (start + pos + f.length) stop) depth
          findMatches d input size start stop depth fuel (pos + f.length) t (found.push [f] ++ Array.replicate (f.length - 1) [])
        else findMatches d input size start stop depth fuel (pos + 1) t (found.push own.toList)

/-- `BrotliCreateHqZopfliBackwardReferences`: the commands for the `size` bytes from `start` on, behind those that there are. -/
def choose (d : Dictionary) (p : DistanceParams) (input : ByteArray) (size start : Nat) (t : Trees) (c : Chosen) (depth : Nat := treeDepth) : Trees × Chosen :=
  let stop := if treeLength ≤ size then start + size - treeLength + 1 else start
  let (t, found) := findMatches d input size start stop depth (size + 1) 0 t #[]
  let attempt (m : Model) : Chosen :=
    let nodes := (Array.replicate (size + 1) Node.none).set! 0 { Node.none with copy := 0, code := 0, cost := 0 }
    let nodes := iterate p input size start c.last m found (size + 1) 0 0 [] nodes
    create p size start (path nodes (size + 1) size []) 0 c
  let first := attempt (.first input start size p.alphabet)
  (t, attempt (.ofCommands input start size p.alphabet c.insert first.commands c.commands.size))

end Compression.Encoders.Brotli
