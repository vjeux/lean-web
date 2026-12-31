import Node.Cpp.Memory

/-!
# What the C++ standard leaves to a library

How much memory a container takes when it needs more is open ([vector.capacity], [string.capacity]). So are the values of `std::hash` ([unord.hash]), how many buckets
an `unordered_map` has, and in which order it gives its elements ([unord.req]). A program in Node can see all three: by the sizes in `v8.writeHeapSnapshot`, and by the
order of some lists. The pinned Node is built with GNU's library, so what stands here does as that does: libstdc++ of GCC 14. Each has a row in `docs/open-points.md`.
-/

namespace Node.Cpp.Std.Open

/-- For how many elements a vector takes memory when it has `size` and `more` come to it: twice as many as before, or as many as it needs. -/
def ofVector (size more : Nat) : Nat := size + max size more

/-- For how many characters a string takes memory when it has room for `capacity` and needs `needed`: twice as many as before, or as many as it needs. -/
def ofString (capacity needed : Nat) : Nat := max needed (2 * capacity)

/-- How many bytes a string has for its characters in itself, the zero at the end among them. -/
def inString : Nat := 16

/-! ## Buckets -/

/-- The numbers of buckets that a table can have beside 1: primes, each some 12 of 100 larger than the one before. -/
def buckets : Array Nat := #[
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 103, 109, 113, 127, 137, 139, 149, 157, 167, 179, 193, 199, 211, 227, 241,
  257, 277, 293, 313, 337, 359, 383, 409, 439, 467, 503, 541, 577, 619, 661, 709, 761, 823, 887, 953, 1031, 1109, 1193, 1289, 1381, 1493, 1613, 1741, 1879, 2029, 2179, 2357,
  2549, 2753, 2971, 3209, 3469, 3739, 4027, 4349, 4703, 5087, 5503, 5953, 6427, 6949, 7517, 8123, 8783, 9497, 10273, 11113, 12011, 12983, 14033, 15173, 16411, 17749, 19183,
  20753, 22447, 24281, 26267, 28411, 30727, 33223, 35933, 38873, 42043, 45481, 49201, 53201, 57557, 62233, 67307, 72817, 78779, 85229, 92203, 99733, 107897, 116731, 126271,
  136607, 147793, 159871, 172933, 187091, 202409, 218971, 236897, 256279, 277261, 299951, 324503, 351061, 379787, 410857, 444487, 480881, 520241, 562841, 608903, 658753,
  712697, 771049, 834181, 902483, 976369, 1056323, 1142821, 1236397, 1337629, 1447153, 1565659, 1693859, 1832561, 1982627, 2144977, 2320627, 2510653, 2716249, 2938679,
  3179303, 3439651, 3721303, 4026031, 4355707, 4712381, 5098259, 5515729, 5967347, 6456007, 6984629, 7556579, 8175383, 8844859, 9569143, 10352717, 11200489, 12117689,
  13109983, 14183539, 15345007, 16601593, 17961079, 19431899, 21023161, 22744717, 24607243, 26622317, 28802401, 31160981, 33712729, 36473443, 39460231, 42691603, 46187573,
  49969847, 54061849, 58488943, 63278561, 68460391, 74066549, 80131819, 86693767, 93793069, 101473717, 109783337, 118773397, 128499677, 139022417, 150406843, 162723577,
  176048909, 190465427, 206062531, 222936881, 241193053, 260944219, 282312799, 305431229, 330442829, 357502601, 386778277, 418451333, 452718089, 489790921, 529899637,
  573292817, 620239453, 671030513, 725980837, 785430967, 849749479, 919334987, 994618837, 1076067617, 1164186217, 1259520799, 1362662261, 1474249943, 1594975441, 1725587117,
  1866894511, 2019773507, 2185171673, 2364114217, 2557710269, 2767159799, 2993761039, 3238918481, 3504151727, 3791104843, 4101556399, 4294967291, 6442450933, 8589934583,
  12884901857, 17179869143, 25769803693, 34359738337, 51539607367, 68719476731, 103079215087, 137438953447, 206158430123, 274877906899, 412316860387, 549755813881,
  824633720731, 1099511627689, 1649267441579, 2199023255531, 3298534883309, 4398046511093, 6597069766607, 8796093022151, 13194139533241, 17592186044399, 26388279066581,
  35184372088777, 52776558133177, 70368744177643, 105553116266399, 140737488355213, 211106232532861, 281474976710597, 562949953421231, 1125899906842597, 2251799813685119,
  4503599627370449, 9007199254740881, 18014398509481951, 36028797018963913, 72057594037927931, 144115188075855859, 288230376151711717, 576460752303423433, 1152921504606846883,
  2305843009213693951, 4611686018427387847, 9223372036854775783, 18446744073709551557]

/-- The smallest of them that is at least `n`; one for nothing. -/
def bucketsFor (n : Nat) : Nat := if n = 0 then 1 else (buckets.find? (n ≤ ·)).getD n

/-- How many buckets a table with `now` of them has before `more` elements come to its `size`. An average of one element in each is the most ([unord.map.cnstr]). -/
def bucketsBefore (now size more : Nat) : Nat :=
  if size + more ≤ now ∧ now ≠ 1 then now else bucketsFor (max ((if now = 1 then max (size + more) 11 else size + more) + 1) (2 * now))

/-- Up to how many elements a table with equivalent keys looks at all of them for one that is equivalent, when its keys are texts. A new element goes behind the first one
then, and before it otherwise. -/
def few : Nat := 20

/-! ## Hashes -/

/-- `x ^ (x >> 47)` -/
def mixed (x : UInt64) : UInt64 := x ^^^ (x >>> 47)

/-- The hash of a text by its bytes: MurmurHash64A of Austin Appleby, begun with 0xC70F6907. -/
def ofBytes (all : List UInt8) : UInt64 :=
  let m : UInt64 := 0xC6A4A7935BD1E995
  let h := go m all.length all (0xC70F6907 ^^^ (all.length.toUInt64 * m))
  mixed (mixed h * m)
where
  number (l : List UInt8) : UInt64 := l.foldr (fun b n => n * 256 + b.toUInt64) 0
  go (m : UInt64) : Nat → List UInt8 → UInt64 → UInt64
    | 0, _, h => h
    | left + 1, l, h =>
      if l.isEmpty then h
      else if l.length < 8 then (h ^^^ number l) * m
      else go m left (l.drop 8) ((h ^^^ (mixed (number (l.take 8) * m) * m)) * m)

/-- The hash of a pointer. A release takes the address, which is another one in each run; here it is a number of its own for each place. -/
def ofPointer : Ptr → UInt64
  | .address n => n.toUInt64
  | .to o k => (o.toUInt64 + 1) * 0x10000 + k.toUInt64
  | .code n => 0x4000000000000000 + n.toUInt64
  | .handle n => 0x8000000000000000 + n.toUInt64

end Node.Cpp.Std.Open
