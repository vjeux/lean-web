import Compression.Bytes

/-!
# What Brotli's encoder thinks that something costs

`fast_log.h`, `bit_cost.c`, `literal_cost.c` and `utf8_util.c` of Brotli as Firefox has it. These numbers decide what the encoder writes and never whether it is right, so the theorem about its streams says nothing of them. They are binary64
and binary32 as in the source, whose operations come in the same order, for that decides how they are rounded. `log2` is the one of the system's library there and here.

The files, at the commit of Firefox that `external.toml` has:
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/bit_cost.c>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/fast_log.h>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/literal_cost.c>,
<https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc/utf8_util.c>.
-/

namespace Compression.Encoders.Brotli

/-- `kBrotliLog2Table`: the logarithms below 256, which the source writes as numbers of binary32. -/
def logarithms : FloatArray := ⟨(#[
  0.0, 0.0, 1.0, 1.5849625007211563, 2.0, 2.3219280948873622, 2.5849625007211561, 2.8073549220576042, 3.0, 3.1699250014423126, 3.3219280948873626,
  3.4594316186372978, 3.5849625007211565, 3.7004397181410922, 3.8073549220576037, 3.9068905956085187, 4.0, 4.08746284125034, 4.1699250014423122,
  4.2479275134435852, 4.3219280948873626, 4.3923174227787607, 4.4594316186372973, 4.5235619560570131, 4.584962500721157, 4.6438561897747244,
  4.7004397181410926, 4.7548875021634691, 4.8073549220576037, 4.8579809951275728, 4.9068905956085187, 4.9541963103868758, 5.0, 5.0443941193584534,
  5.08746284125034, 5.1292830169449664, 5.1699250014423122, 5.2094533656289501, 5.2479275134435852, 5.2854022188622487, 5.3219280948873626,
  5.3575520046180838, 5.3923174227787607, 5.4262647547020979, 5.4594316186372973, 5.4918530963296748, 5.5235619560570131, 5.5545888516776376,
  5.584962500721157, 5.6147098441152083, 5.6438561897747244, 5.6724253419714961, 5.7004397181410926, 5.7279204545631996, 5.7548875021634691,
  5.7813597135246599, 5.8073549220576046, 5.8328900141647422, 5.8579809951275719, 5.8826430493618416, 5.9068905956085187, 5.9307373375628867,
  5.9541963103868758, 5.9772799234999168, 6.0, 6.0223678130284544, 6.0443941193584534, 6.0660891904577721, 6.08746284125034, 6.10852445677817,
  6.1292830169449672, 6.1497471195046822, 6.1699250014423122, 6.1898245588800176, 6.209453365628951, 6.2288186904958804, 6.2479275134435861,
  6.2667865406949019, 6.2854022188622487, 6.3037807481771031, 6.3219280948873617, 6.3398500028846252, 6.3575520046180847, 6.3750394313469254,
  6.3923174227787598, 6.4093909361377026, 6.4262647547020979, 6.4429434958487288, 6.4594316186372982, 6.4757334309663976, 6.4918530963296748,
  6.5077946401986964, 6.5235619560570131, 6.5391588111080319, 6.5545888516776376, 6.5698556083309478, 6.5849625007211561, 6.5999128421871278,
  6.6147098441152092, 6.6293566200796095, 6.6438561897747253, 6.6582114827517955, 6.6724253419714952, 6.6865005271832185, 6.7004397181410917,
  6.7142455176661224, 6.7279204545631988, 6.7414669864011465, 6.7548875021634691, 6.768184324776926, 6.7813597135246599, 6.7944158663501062,
  6.8073549220576037, 6.8201789624151887, 6.8328900141647422, 6.8454900509443757, 6.8579809951275719, 6.8703647195834048, 6.8826430493618416,
  6.8948177633079437, 6.9068905956085187, 6.9188632372745955, 6.9307373375628867, 6.9425145053392399, 6.9541963103868758, 6.9657842846620879,
  6.9772799234999168, 6.9886846867721664, 7.0, 7.011227255423254, 7.0223678130284544, 7.0334230015374501, 7.0443941193584534, 7.0552824355011898,
  7.0660891904577721, 7.0768155970508317, 7.08746284125034, 7.0980320829605272, 7.10852445677817, 7.1189410727235076, 7.1292830169449664,
  7.1395513523987937, 7.1497471195046822, 7.1598713367783891, 7.169925001442313, 7.1799090900149345, 7.1898245588800176, 7.1996723448363644,
  7.2094533656289492, 7.2191685204621621, 7.2288186904958804, 7.2384047393250794, 7.2479275134435861, 7.2573878426926521, 7.2667865406949019,
  7.2761244052742384, 7.2854022188622487, 7.294620748891627, 7.3037807481771031, 7.3128829552843557, 7.3219280948873617, 7.3309168781146177,
  7.3398500028846243, 7.3487281542310781, 7.3575520046180847, 7.3663222142458151, 7.3750394313469254, 7.3837042924740528, 7.3923174227787607,
  7.4008794362821844, 7.4093909361377026, 7.4178525148858991, 7.4262647547020979, 7.4346282276367255, 7.4429434958487288, 7.4512111118323299,
  7.4594316186372973, 7.4676055500829976, 7.4757334309663976, 7.4838157772642564, 7.4918530963296748, 7.4998458870832057, 7.5077946401986964,
  7.5156998382840436, 7.5235619560570131, 7.5313814605163119, 7.5391588111080319, 7.5468944598876373, 7.5545888516776376, 7.5622424242210728,
  7.5698556083309478, 7.5774288280357487, 7.5849625007211561, 7.5924570372680806, 7.5999128421871278, 7.6073303137496113, 7.6147098441152075,
  7.6220518194563764, 7.6293566200796095, 7.6366246205436488, 7.6438561897747244, 7.651051691178929, 7.6582114827517955, 7.6653359171851765,
  7.6724253419714952, 7.6794800995054464, 7.6865005271832185, 7.6934869574993252, 7.7004397181410926, 7.7073591320808825, 7.7142455176661224,
  7.7210991887071856, 7.7279204545631996, 7.7347096202258392, 7.7414669864011465, 7.7481928495894596, 7.7548875021634691, 7.7615512324444795,
  7.768184324776926, 7.7747870596011737, 7.7813597135246608, 7.7879025593914317, 7.7944158663501062, 7.8008998999203047, 7.8073549220576037,
  7.8137811912170374, 7.8201789624151887, 7.8265484872909159, 7.8328900141647422, 7.8392037880969445, 7.8454900509443757, 7.8517490414160571,
  7.8579809951275719, 7.8641861446542798, 7.8703647195834048, 7.8765169465650002, 7.8826430493618425, 7.8887432488982601, 7.8948177633079446,
  7.9008668079807496, 7.9068905956085187, 7.9128893362299619, 7.9188632372745955, 7.9248125036057813, 7.9307373375628867, 7.9366379390025719,
  7.9425145053392399, 7.9483672315846778, 7.9541963103868758, 7.9600019320680806, 7.965784284662087, 7.971543553950772, 7.9772799234999168,
  7.9829935746943104, 7.9886846867721664, 7.9943534368588578
  ] : Array Float32).map Float32.toFloat⟩

/-- A number as binary64. All that are turned into one here are far below 2⁵³. -/
@[inline] def float (n : Nat) : Float := n.toUInt64.toFloat

/-- `FastLog2`, for which the logarithm of 0 is 0. -/
@[inline] def fastLog2 (n : Nat) : Float := if h : n < logarithms.size then logarithms[n] else (float n).log2

/-- A number at a place, which has to be one of the array's (spec 005 FR15). -/
@[inline] def _root_.FloatArray.change (a : FloatArray) (i : Nat) (v : Float) : FloatArray := if h : i < a.size then a.set i v h else panic! "a number outside of the array"

/-! Numbers that stand in loops have names, so that they are worked out once. -/

def half : Float := 0.5
def one : Float := 1
def two : Float := 2
def three : Float := 3
/-- What the source takes for more than everything. -/
def infinite : Float := 1e99

/-- `BrotliBitsEntropy`: how many bits some symbols take with a code without rounding, and one for each at least. -/
def bitsEntropy (counts : Array Nat) : Float :=
  let (sum, bits) := counts.foldl (init := (0, (0 : Float))) fun (sum, bits) p => (sum + p, bits - float p * fastLog2 p)
  let bits := if sum = 0 then bits else bits + float sum * fastLog2 sum
  if bits < float sum then float sum else bits

/-- The symbols that come up, up to the fifth. -/
def firstUsed (counts : Array Nat) : List Nat :=
  let rec go : (left i : Nat) → (found : List Nat) → List Nat
    | 0, _, found => found.reverse
    | left + 1, i, found =>
      if counts[i]! = 0 then go left (i + 1) found
      else if found.length = 4 then (i :: found).reverse else go left (i + 1) (i :: found)
  go counts.size 0 []

/-- `BrotliPopulationCost`: about how many bits some symbols take with a code of their own, and with what describes that code. -/
def populationCost (counts : Array Nat) (total : Nat) : Float :=
  if total = 0 then 12
  else match firstUsed counts with
    | [] | [_] => 12
    | [_, _] => 20 + float total
    | [a, b, c] =>
      let (a, b, c) := (counts[a]!, counts[b]!, counts[c]!)
      28 + float (2 * (a + b + c)) - float (max a (max b c))
    | [a, b, c, d] =>
      match ([a, b, c, d].map (counts[·]!)).mergeSort (· ≥ ·) with
      | [a, b, c, d] => 37 + float (3 * (c + d)) + float (2 * (a + b)) - float (max (c + d) a)
      | _ => 0
    | _ =>
      let size := counts.size
      let all := fastLog2 total
      -- What the symbols cost by their entropy, how many of each length a simplified code for them has, and how long the longest one is.
      let rec go : (fuel i : Nat) → (bits : Float) → (lengths : Array Nat) → (most : Nat) → Float × Array Nat × Nat
        | 0, _, bits, lengths, most => (bits, lengths, most)
        | fuel + 1, i, bits, lengths, most =>
          if size ≤ i then (bits, lengths, most)
          else if counts[i]! ≠ 0 then
            let own := all - fastLog2 counts[i]!
            let length := min (own + half).toUInt64.toNat 15
            go fuel (i + 1) (bits + float counts[i]! * own) (lengths.modify length (· + 1)) (max most length)
          else
            let reps := zeros (size - i) i
            let i := i + reps
            if i = size then (bits, lengths, most)
            else if reps < 3 then go fuel i bits (lengths.modify 0 (· + reps)) most
            else
              let (bits, lengths) := eighths reps (reps - 2) bits lengths
              go fuel i bits lengths most
      let (bits, lengths, most) := go size 0 0 (.replicate 18 0) 1
      bits + float (18 + 2 * most) + bitsEntropy lengths
where
  /-- How many symbols from `i` on don't come up. -/
  zeros : (left i : Nat) → Nat
    | 0, _ => 0
    | left + 1, i => if counts[i]! = 0 then zeros left (i + 1) + 1 else 0
  /-- The codes that say so many zeros, with three extra bits each. -/
  eighths : (fuel reps : Nat) → (bits : Float) → (lengths : Array Nat) → Float × Array Nat
    | 0, _, bits, lengths => (bits, lengths)
    | fuel + 1, reps, bits, lengths => if reps = 0 then (bits, lengths) else eighths fuel (reps / 8) (bits + three) (lengths.modify 17 (· + 1))

/-! ## Whether the input is a text -/

/-- `BrotliParseAsUTF8`: how many bytes a character takes that begins at `at`, and whether it is one. There are `left` bytes. -/
def parseAsUtf8 (input : ByteArray) (at_ left : Nat) : Nat × Bool :=
  let a := input[at_]!.toNat
  -- The six bits that each byte behind it adds, as long as these are such bytes, and up to three.
  let more := ((input.extract (at_ + 1) (at_ + min left 4)).data.toList.takeWhile (· / 64 = 2)).map (·.toNat % 64)
  let with_ (first : Nat) (count : Nat) : Nat := (more.take count).foldl (fun n m => n * 64 + m) first
  if 0 < a ∧ a < 0x80 then (1, true)
  else if a / 32 = 6 ∧ 1 ≤ more.length ∧ 0x7F < with_ (a % 32) 1 then (2, true)
  else if a / 16 = 14 ∧ 2 ≤ more.length ∧ 0x7FF < with_ (a % 16) 2 then (3, true)
  else if a / 8 = 30 ∧ more.length = 3 ∧ 0xFFFF < with_ (a % 8) 3 ∧ with_ (a % 8) 3 ≤ 0x10FFFF then (4, true)
  else (1, false)

/-- `BrotliIsMostlyUTF8`, with `kMinUTF8Ratio`. A zero byte counts as no character. -/
def isMostlyUtf8 (input : ByteArray) (pos size : Nat) : Bool :=
  let rec go : (fuel i known : Nat) → Nat
    | 0, _, known => known
    | fuel + 1, i, known =>
      if size ≤ i then known
      else
        let (length, is) := parseAsUtf8 input (pos + i) (size - i)
        go fuel (i + length) (if is then known + length else known)
  0.75 * float size < float (go size 0 0)

/-! ## What a literal costs before there are commands -/

/-- `UTF8Position`: which byte of a character comes next, by the two before it. -/
@[inline] def utf8Position (last c clamp : Nat) : Nat :=
  if c < 128 then 0 else if 192 ≤ c then min 1 clamp else if last < 0xE0 then 0 else min 2 clamp

/-- `DecideMultiByteStatsLevel` -/
def multiByteLevel (input : ByteArray) (pos size : Nat) : Nat :=
  let rec go : (left i last second third : Nat) → Nat
    | 0, _, _, second, third => second + third
    | left + 1, i, last, second, third =>
      let c := input[i]!.toNat
      match utf8Position last c 2 with
      | 0 => go left (i + 1) c second third
      | 1 => go left (i + 1) c (second + 1) third
      | _ => go left (i + 1) c second (third + 1)
  if go size pos 0 0 0 < 25 then 0 else 1

/-- What a literal costs that comes up `own` times among `all`, with a little more; half of what is less than a bit is added. -/
@[inline] def literalCost (own all : Nat) (more : Float) : Float :=
  let cost := fastLog2 all - fastLog2 (max own 1) + more
  if cost < one then cost * half + half else cost

/-- What a literal costs more than its bits, in a text and elsewhere; and what the first 2,000 of a text cost more. -/
def moreInText : Float := 0.02905
def moreElsewhere : Float := 0.029
def moreAtFirst : Float := 0.35
def moreForEach : Float := 0.35 / 2000

/-- `EstimateBitCostsForLiteralsUTF8`: by how often a byte comes up among the 990 around it, at the same place of a character. -/
def literalCostsOfText (input : ByteArray) (pos size : Nat) : FloatArray := Id.run do
  let level := multiByteLevel input pos size
  let around := 495
  let byte (i : Nat) : Nat := input[pos + i]!.toNat
  let mut counts : Array Nat := .replicate (3 * 256) 0
  let mut all : Array Nat := .replicate 3 0
  let mut before := (0, 0)
  for i in [0:min around size] do
    let (last, place) := before
    let c := byte i
    counts := counts.modify (256 * place + c) (· + 1)
    all := all.modify place (· + 1)
    before := (c, utf8Position last c level)
  let mut costs := FloatArray.emptyWithCapacity (size + 2)
  for i in [0:size] do
    if around ≤ i then
      let c := if i < around + 1 then 0 else byte (i - around - 1)
      let last := if i < around + 2 then 0 else byte (i - around - 2)
      let place := utf8Position last c level
      counts := counts.modify (256 * place + byte (i - around)) (· - 1)
      all := all.modify place (· - 1)
    if i + around < size then
      let place := utf8Position (byte (i + around - 2)) (byte (i + around - 1)) level
      counts := counts.modify (256 * place + byte (i + around)) (· + 1)
      all := all.modify place (· + 1)
    let c := if i < 1 then 0 else byte (i - 1)
    let last := if i < 2 then 0 else byte (i - 2)
    let place := utf8Position last c level
    let cost := literalCost counts[256 * place + byte i]! all[place]! moreInText
    -- "Make the first bytes more expensive -- seems to help, not sure why."
    let cost := if i < 2000 then cost + (moreAtFirst + moreForEach * float i) else cost
    costs := costs.push cost.toFloat32.toFloat
  return costs

/-- `BrotliEstimateBitCostsForLiterals`: for what is no text, by how often a byte comes up among the 4,000 around it. Each cost is a number of binary32. -/
def literalCosts (input : ByteArray) (pos size : Nat) : FloatArray :=
  if isMostlyUtf8 input pos size then literalCostsOfText input pos size
  else Id.run do
    let around := 2000
    let byte (i : Nat) : Nat := input[pos + i]!.toNat
    let mut counts : Array Nat := .replicate 256 0
    for i in [0:min around size] do
      counts := counts.modify (byte i) (· + 1)
    let mut all := min around size
    let mut costs := FloatArray.emptyWithCapacity (size + 2)
    for i in [0:size] do
      if around ≤ i then
        counts := counts.modify (byte (i - around)) (· - 1)
        all := all - 1
      if i + around < size then
        counts := counts.modify (byte (i + around)) (· + 1)
        all := all + 1
      costs := costs.push (literalCost counts[byte i]! all moreElsewhere).toFloat32.toFloat
    return costs

end Compression.Encoders.Brotli
