import Compression.Decoders.FirefoxBrotli
import Compression.Encoders.ChromiumTest
import Compression.Encoders.Firefox

/-!
# Tests of what `DecompressionStream("brotli")` gives in Firefox

What is expected here was written by the pinned decoder of Brotli in Firefox's copy, compiled, in the loop of `BrotliDecompressionStreamAlgorithms::Decompress`. `cargo xtask differential compression/firefox`
holds the browser itself to these functions, with streams that nobody wrote.

The small streams have one meta-block of `MLEN` bytes with a window of 16 bits, one literal `a`, and one command of the insert-and-copy code `code`, whose lengths are 1 and 2 for the code 8, 2 and 2 for 16, 3 and 2 for 24, 0 and 2 for 0, and
22 and 2 for 480.
-/

namespace Compression.Decoders.FirefoxBrotliTest

open Firefox (decompressBrotli)

/-- What a stream gives when it comes in chunks of `cut` bytes: the sizes of the pieces of each chunk, and the message if it fails. -/
def shown (stream : ByteArray) (cut : Nat) : List (List Nat) × Option String :=
  let chunks := (List.range ((stream.size + cut - 1) / cut)).map fun i => stream.extract (cut * i) (cut * (i + 1))
  let given := decompressBrotli chunks
  (given.map (·.pieces.map (·.size)), given.getLast?.bind (·.failed))

/-- The small stream with `MLEN` of 1 and the code 16, with 2 and 24, with 1 and 480, and with 1 and 0. -/
def small (name : String) : ByteArray := (hex? name).getD .empty

/-- spec 062 FR5: each chunk gives all that it decodes to, and the end nothing; a stream that isn't done at the end fails then, whatever it gave. -/
def pieces_come_with_their_chunk : Bool :=
  let one := (hex? "0000000044582010000000000000000000").getD .empty
  let words := (hex? "1b1600f88d946ede445586966c206f214f1ce038").getD .empty
  shown one one.size == ([[1], []], some "The input is ended without reaching the stream end") &&
  shown one 7 == ([[], [1], [], []], some "The input is ended without reaching the stream end") &&
  (shown words 1).1.flatten == [1, 22] && shown words words.size == ([[23], []], none)

#guard pieces_come_with_their_chunk

/-- spec 062 FR5: 40,000 bytes come out in pieces of 16,384 bytes and one with the rest, with the chunk that has what they decode to. -/
def full_rooms_give_more_pieces : Bool :=
  let stream := Encoders.Firefox.compressBrotli [Encoders.ChromiumTest.noise] |>.flatten.foldl (· ++ ·) .empty
  shown stream stream.size == ([[16384, 16384, 7232], []], none)

#guard full_rooms_give_more_pieces

/-- spec 062 FR5: a command whose literals go beyond its meta-block is found at the end of the meta-block when all of them are there (`BLOCK_LENGTH_2`), and otherwise when the decoder gives out what it has, since its input ends
(`BLOCK_LENGTH_1`); and so is one that copies too much. Bytes behind the end of a stream, in its chunk or in another one, are an error of their own. -/
def errors_have_the_decoders_names : Bool :=
  let said (stream : ByteArray) (cut : Nat) := (shown stream cut).2
  let behind := ((hex? "1b1600f88d946ede445586966c206f214f1ce038010203").getD .empty)
  said (small "0000000044584010000000000000000000") 100 == some "Brotli decompression error: _ERROR_FORMAT_BLOCK_LENGTH_2" &&
  said (small "1000000044586010000000000000000000") 7 == some "Brotli decompression error: _ERROR_FORMAT_BLOCK_LENGTH_2" &&
  said (small "0000000044588017000000000000000000") 100 == some "Brotli decompression error: _ERROR_FORMAT_BLOCK_LENGTH_1" &&
  said (small "0000000044580010000000000000000000") 1 == some "Brotli decompression error: _ERROR_FORMAT_DICTIONARY" &&
  shown behind behind.size == ([[23]], some "Unexpected input after the end of stream") &&
  shown behind 1 == ([[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1], [22], []], some "Unexpected input after the end of stream")

#guard errors_have_the_decoders_names

/-- spec 062 FR5: streams with something wrong, cut at some places: the sizes of what comes out for each chunk, and the decoder's name for the error, or `behind`. Most are about how large its ring buffer is, for that decides which of its two names it gives
a command that is too long. They are the shortest of some hundred thousand that tell single changes of the functions here from them (`cargo xtask mutate`), and all others agreed as well. -/
def streams_with_something_wrong : Bool :=
  let all : List (String × List Nat × List (List Nat) × String) := [
    ("a148000020396616140205603300", [], [[]], "_ERROR_FORMAT_BLOCK_LENGTH_2"),
    ("514400043798bd89fa3801c39a3d89fa3801c39a3d8903a0", [1, 20, 22], [[], [16], [2], []], "behind"),
    ("17431000c4636caccf710c59e467cbb49303328d9e46a4c91cde12aeb21356fa5638293c", [24], [[35], []], "_ERROR_FORMAT_BLOCK_LENGTH_1"),
    ("b170164023152707b5baf19c039424bab5ac020c1f04df6d6cd692e826d229dfa4259795e99800a27018f2b27efa4b12b955ff42f26e55b7a27cfbf1819df7515e05", [10, 50], [[], [462], []], "_ERROR_FORMAT_BLOCK_LENGTH_2"),
    ("a13820402003c774369b6d5816b4e19a228a368ab2b4685b83548245356d160f907fdc5ce8014b8c96e87051eba2e9bb6ef3a9a343020b9cd3158f71aa9eb65360e5b59de637c7ada883ecb53f88682573cb4000cbf8d0a760e144ce15480493a9bd241288c46b98bbffae8d09778df14a3da2\
      ab59c40b80799893a7cdde57e3c65a834196aa2454ed98e45f6a025e23ea1d493777dfa36d04694194fc1d95aebf812c9a6d16cd0593485661fbaad8216d0fd42b14b48a2c08d203ff253c6acaf2b410d4442102e7f93ffd961e38d56fc53a9b945041f929344a4782158fcaba00",
      [93, 187], [[170], [663], []], "_ERROR_FORMAT_BLOCK_LENGTH_2"),
    ("e27f0080911aa9696e3771cd07a9d0f76a7a7a7adb40a269e7551ed5b499ec86b39dafa76eeaf3b7ce3b5f536c6cb0a5e1a2401627b4295d14c781a40d9e331e884e3785ea575a051ff4aab7752e8ec519489f7a0592d722822ae9a10bdd5f3c1ef776fe10bcdd2fd11842ec6c692c61b7a627\
      2095021b9923bce767cffaa130079720a01a19d847b6b4d4f720c0ab806deb4e3c8ea7ecc954fcec491ffd2987910c17476b3bf42756a76a7b9e988d5cabafdf7ab1db57aa25808edccb5ea32eccf939faf8d208f998aba4b9614ae45d23fc25aa30aa08de4227cbcf6daf3ecaf5e1d799a45e\
      fe0faa899fa6c1491c923504", [112, 211, 221], [[132], [647], [71], []], "_ERROR_FORMAT_BLOCK_LENGTH_1"),
    ("8bfb010080aaaaaaeaff703a8b998aa2a88aa9daff5df5efb9b7ba675497b731dc152f161616363656f532a33af8f0e1c7603018c799acaac16030180c0673a8332215a551382cb493ec3dc174f6ffc463f3482e5644fb2eb9c771afb85a54b62929eac2b8b0d97db3be93ebc6eb6e728c2eff\
      0bd3678e58a7ddd1b2daddc89e9dfea5baa908f3bab8db81259ebb47a84bb3e4f6f93fdfb0b0893342bfb4e07161e3ffa59316ae1bc1b71199f16511b081c9ca26472dc85cb2cd5612bae96663ce79e3e5eba079ac5f566f00be56369374b337f58f5ba38be7c479a9c47e5f77326f65aff9a7\
      ef4beb9b3b15006000086767676767676767676767676703", [31], [[], []], "_ERROR_FORMAT_BLOCK_LENGTH_1"),
    ("83fe010080aaaaaaeaff703aab89aab16ea222c266a2666e9886dbcd6ab6569b2eebbd7c19899048640ac17af45a1ecf1d2cb1da35357d08cd1470f5caa5b5b282ccb7a7cc9c6c11b39a2401565e1369af1842a96b6e81627447894007ec905976cf487672709b4fb8a357e22134ffe1c68c03\
      324c2eb76588e0aeaf9212767d5e4e6d955a50bb9a4c90ea9c7b96b01ebab262fde60b0d1cc90b75522f7e0050f1da9bc7fd603d5c4980435c08897031bbf9189c921bd2ba0072d4744277cedc23c83afe73775506841118ca12e77fca0bdb56b29d86537af6c3bbda037af8eb6d74f3a23b7f\
      5cae8f2ef1d17cded8f8fb6621c403406772727272727267726563697272727203", [243], [[]], "_ERROR_FORMAT_BLOCK_LENGTH_1"),
    ("83ff0100a0c2c4c0b2c5823768d1ceec215f4984dc27a03da003873b4e4c4a65be2df084cfed6f42cf4e811e0fe07bb4b2e0e8cd7b6a19713668ec4c25d758c42e8347a38fbd4c56315ea147eae401141d24bf6c6d2f5c36f308575742e4f9da6db28506e2a106348811691fc36735817d77c0\
      4fe6ff095ed3392879421c38ca327b82003938b09505c8c82ef9fd459ac9ad820b6ede4f4f4c56504f32251e82b950d4892a6810cb492c589b801928d692db28054dfd508e639d06031448a45defced51f0215dd010040858981a5db10dab6b7db4b8cc45812bc009a4d3b8cf81062cf87c002\
      3d6b67b626ad9e3bee0ea37a2f98729134fc32cbb59843dacf33b4700c3618bf33ee420bdb18a1da4216768137a7c67b689890050c5f6b0c43da94ea75a20c62240698fc2ca58428b15b47a91c405c6060bf5b7f21d801", [157, 187], [[793],
      [173], []], "_ERROR_FORMAT_BLOCK_LENGTH_2")]
  all.all fun (stream, cuts, sizes, error) =>
    let stream := (hex? stream).getD .empty
    let given := decompressBrotli (((0 :: cuts).zip (cuts ++ [stream.size])).map fun (start, stop) => stream.extract start stop)
    given.map (·.pieces.map (·.size)) == sizes &&
      (given.getLast?.bind (·.failed)) == some (if error = "behind" then "Unexpected input after the end of stream" else "Brotli decompression error: " ++ error)

#guard streams_with_something_wrong

end Compression.Decoders.FirefoxBrotliTest
