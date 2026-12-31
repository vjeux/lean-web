-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 9.2 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 9.2.1, from its words. -/
def read_code : Function where
  name := "read_code"
  «section» := "9.2.1"
  parameters := ["own", "root"]
  body := [
    .assign (.name "at") .is (.name "root"),
    .whileLoop (.between .ge (.name "at") (.num 0))
      (.block [
        .assign (.name "at") .is (.at (.name "own") (.between .plus (.between .times (.num 2) (.name "at")) (.call "read_bit" []))),
        .require (.between .ne (.name "at") (.num 0))]),
    .give (some (.between .minus (.before .minus (.num 1)) (.name "at")))]

/-- H264 9.2.1, from its words. -/
def ce_coeff_token : Function where
  name := "ce_coeff_token"
  «section» := "9.2.1"
  parameters := []
  body := [
    .step (.call "process_9_2_1" []),
    .give (some (.call "read_code" [.name "CoeffTokens", .choice (.between .eq (.name "nC") (.before .minus (.num 1))) (.num 4) (.choice (.between .eq (.name "nC") (.before .minus (.num 2))) (.num 5) (.choice (.between .lt (.name "nC") (.num 2)) (.num 0) (.choice (.between .lt (.name "nC") (.num 4)) (.num 1) (.choice (.between .lt (.name "nC") (.num 8)) (.num 2) (.num 3)))))]))]

/-- H264 9.2.1, from its words. -/
def IsKeptApart : Function where
  name := "IsKeptApart"
  «section» := "9.2.1"
  parameters := ["address"]
  body := [
    .give (some (.between .and (.between .and (.between .and (.between .and (.before .not (.call "MbIsInter" [.name "CurrMbAddr"])) (.name "constrained_intra_pred_flag")) (.call "MbIsInter" [.name "address"])) (.between .ge (.name "nal_unit_type") (.num 2))) (.between .le (.name "nal_unit_type") (.num 4))))]

/-- H264 9.2.1, from its words. -/
def HasNoLevels : Function where
  name := "HasNoLevels"
  «section» := "9.2.1"
  parameters := ["address"]
  body := [
    .give (some (.between .or (.between .eq (.at (.name "TypeOf") (.name "address")) (.name "P_Skip")) (.between .eq (.at (.name "TypeOf") (.name "address")) (.name "B_Skip"))))]

/-- H264 9.2.1, from its words. -/
def HasOnlyZeros : Function where
  name := "HasOnlyZeros"
  «section» := "9.2.1"
  parameters := ["address", "block"]
  body := [
    .give (some (.between .and (.between .ne (.at (.name "TypeOf") (.name "address")) (.name "I_PCM")) (.between .eq (.at (.at (.at (.name "CountOf") (.name "BlockPlane")) (.name "address")) (.name "block")) (.num 0))))]

/-- H264 9.2.2, from its words. -/
def bits_of_level_suffix : Function where
  name := "bits_of_level_suffix"
  «section» := "9.2.2"
  parameters := []
  body := [
    .give (some (.choice (.between .and (.between .eq (.name "level_prefix") (.num 14)) (.between .eq (.name "suffixLength") (.num 0))) (.num 4) (.choice (.between .ge (.name "level_prefix") (.num 15)) (.between .minus (.name "level_prefix") (.num 3)) (.name "suffixLength"))))]

/-- H264 9.2.2.1, from its words. -/
def ce_level_prefix : Function where
  name := "ce_level_prefix"
  «section» := "9.2.2.1"
  parameters := []
  body := [
    .assign (.name "count") .is (.num 0),
    .whileLoop (.before .not (.call "read_bit" []))
      (.step (.after (.name "count") true)),
    .give (some (.name "count"))]

/-- H264 9.2.3, from its words. -/
def ce_total_zeros : Function where
  name := "ce_total_zeros"
  «section» := "9.2.3"
  parameters := []
  body := [
    .assign (.name "k") .is (.call "TotalCoeff" [.name "coeff_token"]),
    .branch (.between .eq (.name "BlockSize") (.num 4))
      (.give (some (.at (.name "TotalZerosOf4_1") (.call "read_code" [.name "TotalZerosOf4", .between .minus (.name "k") (.num 1)])))) .skip,
    .branch (.between .eq (.name "BlockSize") (.num 8))
      (.give (some (.at (.name "TotalZerosOf8_1") (.call "read_code" [.name "TotalZerosOf8", .between .minus (.name "k") (.num 1)])))) .skip,
    .branch (.between .lt (.name "k") (.num 8))
      (.give (some (.at (.name "TotalZeros_1") (.call "read_code" [.name "TotalZeros", .between .minus (.name "k") (.num 1)])))) .skip,
    .give (some (.at (.name "TotalZerosMore_1") (.call "read_code" [.name "TotalZerosMore", .between .minus (.name "k") (.num 8)])))]

/-- H264 9.2.3, from its words. -/
def ce_run_before : Function where
  name := "ce_run_before"
  «section» := "9.2.3"
  parameters := []
  body := [
    .give (some (.at (.name "RunsBefore_1") (.call "read_code" [.name "RunsBefore", .between .minus (.call "Min" [.name "zerosLeft", .num 7]) (.num 1)])))]

/-- H264 9.2.1, from its words. -/
def process_9_2_1 : Function where
  name := "process_9_2_1"
  «section» := "9.2.1"
  parameters := []
  body := [
    .branch (.between .eq (.name "BlockKind") (.num 3))
      (.block [
        .branch (.between .eq (.name "ChromaArrayType") (.num 1))
          (.block [
            .assign (.name "nC") .is (.before .minus (.num 1))])
          (.block [
            .assign (.name "nC") .is (.before .minus (.num 2))])])
      (.block [
        .branch (.between .and (.between .lt (.name "BlockKind") (.num 3)) (.between .eq (.name "BlockPlane") (.num 0)))
          (.block [
            .invoke "process_6_4_11_4" [.name "BlockIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "luma4x4BlkIdxN", to := .name "luma4x4BlkIdxN", merged := false }]])
          (.branch (.between .and (.between .lt (.name "BlockKind") (.num 3)) (.between .eq (.name "BlockPlane") (.num 1)))
            (.block [
              .invoke "process_6_4_11_6" [.name "BlockIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "luma4x4BlkIdxN", to := .name "luma4x4BlkIdxN", merged := false }]])
            (.branch (.between .and (.between .lt (.name "BlockKind") (.num 3)) (.between .eq (.name "BlockPlane") (.num 2)))
              (.block [
                .invoke "process_6_4_11_6" [.name "BlockIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "luma4x4BlkIdxN", to := .name "luma4x4BlkIdxN", merged := false }]])
              (.block [
                .invoke "process_6_4_11_5" [.name "BlockIdx"] [{ name := some "mbAddrN", to := .name "mbAddrN", merged := false }, { name := some "chroma4x4BlkIdxN", to := .name "chroma4x4BlkIdxN", merged := false }]]))),
        .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
          (.block [
            .branch (.between .or (.before .not (.there (.at (.name "mbAddrN") (.name "N")))) (.between .eq (.call "IsKeptApart" [.at (.name "mbAddrN") (.name "N")]) (.num 1)))
              (.block [
                .assign (.at (.name "availableFlagN") (.name "N")) .is (.num 0)])
              (.block [
                .assign (.at (.name "availableFlagN") (.name "N")) .is (.num 1)])]),
        .forLoop (.assign (.name "N") .is (.num 0)) (.between .le (.name "N") (.num 1)) (.step (.after (.name "N") true))
          (.block [
            .branch (.between .eq (.at (.name "availableFlagN") (.name "N")) (.num 1))
              (.block [
                .branch (.between .or (.between .eq (.call "HasNoLevels" [.at (.name "mbAddrN") (.name "N")]) (.num 1)) (.between .eq (.call "HasOnlyZeros" [.at (.name "mbAddrN") (.name "N"), .choice (.between .eq (.name "BlockKind") (.num 4)) (.at (.name "chroma4x4BlkIdxN") (.name "N")) (.at (.name "luma4x4BlkIdxN") (.name "N"))]) (.num 1)))
                  (.block [
                    .assign (.at (.name "n_N") (.name "N")) .is (.num 0)])
                  (.branch (.between .eq (.call "MbTypeOf" [.at (.name "mbAddrN") (.name "N")]) (.name "I_PCM"))
                    (.block [
                      .assign (.at (.name "n_N") (.name "N")) .is (.num 16)])
                    (.block [
                      .assign (.at (.name "n_N") (.name "N")) .is (.at (.at (.at (.name "CountOf") (.name "BlockPlane")) (.at (.name "mbAddrN") (.name "N"))) (.choice (.between .eq (.name "BlockKind") (.num 4)) (.at (.name "chroma4x4BlkIdxN") (.name "N")) (.at (.name "luma4x4BlkIdxN") (.name "N"))))]))]) .skip]),
        .branch (.between .and (.between .eq (.at (.name "availableFlagN") (.num 0)) (.num 1)) (.between .eq (.at (.name "availableFlagN") (.num 1)) (.num 1)))
          (.block [
            .assign (.name "nC") .is (.between .right (.paren (.between .plus (.between .plus (.at (.name "n_N") (.num 0)) (.at (.name "n_N") (.num 1))) (.num 1))) (.num 1))])
          (.branch (.between .eq (.at (.name "availableFlagN") (.num 0)) (.num 1))
            (.block [
              .assign (.name "nC") .is (.at (.name "n_N") (.num 0))])
            (.branch (.between .eq (.at (.name "availableFlagN") (.num 1)) (.num 1))
              (.block [
                .assign (.name "nC") .is (.at (.name "n_N") (.num 1))])
              (.block [
                .assign (.name "nC") .is (.num 0)])))])]

/-- H264 9.2.1, from the rows of its tables. -/
def CoeffTokens : Table where
  name := "CoeffTokens"
  «section» := "9.2.1"
  sizes := [.num 588]
  values := .numbers [588] 9 (-62) [
    0x1d8f0782a2e334b66f2d274ea591e0d8ae923a158aa6c3c95078391a148a2681c140764f1e9787a3e26174e24b4192966491e8ec8e7a232ac7a3b1e988764d7e1208a582214c7a4e,
    0x3f2ecfa971f0e070341c25872361c8d4ee8d3b28c722c1a0e8723a3d9c87426382087432372a4da7f1d0d8d6a8351f120691e0e8ce7833250ca881c19076631e0e4c27330218705f,
    0x4f390662a4e2c136c3198b932cc4c2b468301a8c52abe1a0d46a281a8b060911b0d51ea5100d86e334629d16b71822868891b8cd0e8e1b0dd268550a104a371b8b902bc402686e32,
    0x160b45a20168905a2e178b972cf5c3245c2f5ead98eb56bad05e1d59318522f178a95edd572fc602c563406031188906228190b46431530c06232522e86433552886622503c13eb1,
    0x128704e266e3b5b6ea1309dbed9743604e226b3bdaae26a3d84e22693845024148905029148705220158a996e065368542b673205627158998ade6234c5626613b982d1603c85828,
    0x8c3fa6afd0f869f71c0f869f30e7c415ef200f879eb0d7a40de71110084421810860421811084463e760f9d63e1108de2e911879cf0f733e9cb0711879c7010e88c4a20120944a1c,
    0xa0542a100a8402c178ec6a4b190b84a2f240a85c2e168a49e271e894ac30190c85032100c850341b884303616854a61316844c4361683454361a8246c381d0e8503c1f8140216ff,
    0x60341a08068201c3ea64e81c0f9ece28b37a94d81e0a074d267439953c1e0e984f01e0a975265b3e964e4201108830220c088302413954981a130984a4728914be43400984a3f3b,
    0xb15780602ae5840203020fab759020140a04028000c07abd52bf530380aad51a85740e060380a9b5a040241208048101405a4538140ba5d181606a55101609a151e83580581a7f55,
    0x40200008000403b1d80063e]

/-- H264 9.2.1, from the rows of its tables. -/
def CoeffTokens_1 : Table where
  name := "CoeffTokens_1"
  «section» := "9.2.1"
  sizes := [.num 62]
  values := .numbers [62] 2 (0) [
    0xe4e4e4e4e4e4e4e4e4e4e4e4e4e4910]

/-- H264 9.2.1, from the rows of its tables. -/
def CoeffTokens_2 : Table where
  name := "CoeffTokens_2"
  «section» := "9.2.1"
  sizes := [.num 62]
  values := .numbers [62] 5 (0) [
    0x210841ef7bdce739ad6b58c6316b5ad4a529294a508420e739cc6318a5294842106318c4210420]

/-- H264 9.2.3, from the rows of its tables. -/
def TotalZeros : Table where
  name := "TotalZeros"
  «section» := "9.2.3"
  sizes := [.num 170]
  values := .numbers [170] 7 (-16) [
    0x60f870d5cf07861cb042b0eaa2291e147270e98325989078e10890b61e14fe0a279a1d1e2c41b352078e30cdd28708dfa062717992f047ad,
    0xa1504079d484881424509141e4d614245098d3458916285c7853c60b812c609182dec51a3053b1a31cc31a1dbd81a303b51a3070b652870d,
    0x100404101c59020308081df080eee3080ede10c102d90c16bde0c16adc0c169da1018407]

/-- H264 9.2.3, from the rows of its tables. -/
def TotalZeros_1 : Table where
  name := "TotalZeros_1"
  «section» := "9.2.3"
  sizes := [.num 16]
  values := .numbers [16] 4 (0) [
    0xfedcba9876543210]

/-- H264 9.2.3, from the rows of its tables. -/
def TotalZerosMore : Table where
  name := "TotalZerosMore"
  «section» := "9.2.3"
  sizes := [.num 72]
  values := .numbers [72] 6 (-9) [
    0x1421c81c81661c81241a31c81a1ae020709e19d0dc20705a1990d80972001951d4053a121c81a71a516211fa9ba56b11,
    0x1030c5144144]

/-- H264 9.2.3, from the rows of its tables. -/
def TotalZerosMore_1 : Table where
  name := "TotalZerosMore_1"
  «section» := "9.2.3"
  sizes := [.num 9]
  values := .numbers [9] 4 (0) [
    0x876543210]

/-- H264 9.2.3, from the rows of its tables. -/
def TotalZerosOf4 : Table where
  name := "TotalZerosOf4"
  «section» := "9.2.3"
  sizes := [.num 12]
  values := .numbers [12] 4 (-4) [
    0x102129323837]

/-- H264 9.2.3, from the rows of its tables. -/
def TotalZerosOf4_1 : Table where
  name := "TotalZerosOf4_1"
  «section» := "9.2.3"
  sizes := [.num 4]
  values := .numbers [4] 2 (0) [
    0xe4]

/-- H264 9.2.3, from the rows of its tables. -/
def TotalZerosOf8 : Table where
  name := "TotalZerosOf8"
  «section» := "9.2.3"
  sizes := [.num 56]
  values := .numbers [56] 6 (-8) [
    0x400420a30838040c489e0c472110514614661b1871870c75041871521471901871566954d97d174f1d7]

/-- H264 9.2.3, from the rows of its tables. -/
def TotalZerosOf8_1 : Table where
  name := "TotalZerosOf8_1"
  «section» := "9.2.3"
  sizes := [.num 8]
  values := .numbers [8] 3 (0) [
    0xfac688]

/-- H264 9.2.3, from the rows of its tables. -/
def RunsBefore : Table where
  name := "RunsBefore"
  «section» := "9.2.3"
  sizes := [.num 72]
  values := .numbers [72] 6 (-15) [
    0x12f16e1ad1ec22b248289a2a2892ca2ca30b30b8a632430b30d95e34c38d6e33a938d38d38d6a765d6215e059f39c38d,
    0xf0720b10f0]

/-- H264 9.2.3, from the rows of its tables. -/
def RunsBefore_1 : Table where
  name := "RunsBefore_1"
  «section» := "9.2.3"
  sizes := [.num 15]
  values := .numbers [15] 4 (0) [
    0xedcba9876543210]

end Codecs.H264
