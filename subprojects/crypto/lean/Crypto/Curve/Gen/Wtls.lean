import Crypto.Curve.Printed

/-!
# The curves of WAP-261-WTLS

Written by `curve-gen` from the text. Not a file to change.
-/

namespace Crypto.Ec.Wtls

/-- wtls1 (see WAP-261-WTLS, annex A) -/
def wtls1 : Printed where
  name := "wtls1"
  domain := {
    field := .binary 113 (BinaryPolynomial.ofExponents [113, 9, 0])
    a := 0x1
    b := 0x1
    gx := 0x1667979a40ba497e5d5c270780617
    gy := 0xf44b4af1ecc2630e08785cebcc15
    n := 0xfffffffffffffffdbf91af6dea73
    h := 0x2 }
  bit := some 0x1

/-- wtls3 (see WAP-261-WTLS, annex A) -/
def wtls3 : Printed where
  name := "wtls3"
  domain := {
    field := .binary 163 (BinaryPolynomial.ofExponents [163, 7, 6, 3, 0])
    a := 0x1
    b := 0x1
    gx := 0x2fe13c0537bbc11acaa07d793de4e6d5e5c94eee8
    gy := 0x289070fb05d38ff58321f2e800536d538ccdaa3d9
    n := 0x4000000000000000000020108a2e0cc0d99f8a5ef
    h := 0x2 }
  bit := some 0x1

/-- wtls4 (see WAP-261-WTLS, annex A) -/
def wtls4 : Printed where
  name := "wtls4"
  domain := {
    field := .binary 113 (BinaryPolynomial.ofExponents [113, 9, 0])
    a := 0x3088250ca6e7c7fe649ce85820f7
    b := 0xe8bee4d3e2260744188be0e9c723
    gx := 0x9d73616f35f4ab1407d73562c10f
    gy := 0xa52830277958ee84d1315ed31886
    n := 0x100000000000000d9ccec8a39e56f
    h := 0x2
    seed := some (ofNatBE 20 0x10e723ab14d696e6768756151756febf8fcb49a9) }
  bit := some 0x1

/-- wtls5 (see WAP-261-WTLS, annex A) -/
def wtls5 : Printed where
  name := "wtls5"
  domain := {
    field := .binary 163 (BinaryPolynomial.ofExponents [163, 8, 2, 1, 0])
    a := 0x72546b5435234a422e0789675f432c89435de5242
    b := 0xc9517d06d5240d3cff38c74b20b6cd4d6f9dd4d9
    gx := 0x7af69989546103d79329fcc3d74880f33bbe803cb
    gy := 0x1ec23211b5966adea1d3f87f7ea5848aef0b7ca9f
    n := 0x400000000000000000001e60fc8821cc74daeafc1
    h := 0x2
    seed := some (ofNatBE 20 0xd2c0fb15760860def1eef4d696e6768756151754) }
  bit := some 0x1

/-- wtls6 (see WAP-261-WTLS, annex A) -/
def wtls6 : Printed where
  name := "wtls6"
  domain := {
    field := .prime 0xdb7c2abf62e35e668076bead208b
    a := 0xdb7c2abf62e35e668076bead2088
    b := 0x659ef8ba043916eede8911702b22
    gx := 0x9487239995a5ee76b55f9c2f098
    gy := 0xa89ce5af8724c0a23e0e0ff77500
    n := 0xdb7c2abf62e35e7628dfac6561c5
    h := 0x1
    seed := some (ofNatBE 20 0x00f50b028e4d696e676875615175290472783fb1) }
  c := some 0x29e49e36f941c1b2dc1fb82b5bce
  bit := some 0

/-- wtls7 (see WAP-261-WTLS, annex A) -/
def wtls7 : Printed where
  name := "wtls7"
  domain := {
    field := .prime 0xffffffffffffffffffffffffffffffff7fffffff
    a := 0xffffffffffffffffffffffffffffffff7ffffffc
    b := 0x1c97befc54bd7a8b65acf89f81d4d4adc565fa45
    gx := 0x4a96b5688ef573284664698968c38bb913cbfc82
    gy := 0x23a628553168947d59dcc912042351377ac5fb32
    n := 0x100000000000000000001f4c8f927aed3ca752257
    h := 0x1
    seed := some (ofNatBE 20 0x1053cde42c14d696e67687561517533bf3f83345) }
  c := some 0x2da6c4d70b90ff912e725e25e90af631c18f0d2f
  bit := some 0

/-- wtls8 (see WAP-261-WTLS, annex A) -/
def wtls8 : Printed where
  name := "wtls8"
  domain := {
    field := .prime 0xfffffffffffffffffffffffffde7
    a := 0
    b := 0x3
    gx := 0x1
    gy := 0x2
    n := 0x100000000000001ecea551ad837e9
    h := 0x1 }

/-- wtls9 (see WAP-261-WTLS, annex A) -/
def wtls9 : Printed where
  name := "wtls9"
  domain := {
    field := .prime 0xfffffffffffffffffffffffffffffffffffc808f
    a := 0
    b := 0x3
    gx := 0x1
    gy := 0x2
    n := 0x100000000000000000001cdc98ae0e2de574abf33
    h := 0x1 }

/-- wtls10 (see WAP-261-WTLS, annex A) -/
def wtls10 : Printed where
  name := "wtls10"
  domain := {
    field := .binary 233 (BinaryPolynomial.ofExponents [233, 74, 0])
    a := 0
    b := 0x1
    gx := 0x17232ba853a7e731af129f22ff4149563a419c26bf50a4c9d6eefad6126
    gy := 0x1db537dece819b7f70f555a67c427a8cd9bf18aeb9b56e0c11056fae6a3
    n := 0x8000000000000000000000000000069d5bb915bcd46efb1ad5f173abdf
    h := 0x4 }
  bit := some 0

/-- wtls11 (see WAP-261-WTLS, annex A) -/
def wtls11 : Printed where
  name := "wtls11"
  domain := {
    field := .binary 233 (BinaryPolynomial.ofExponents [233, 74, 0])
    a := 0x1
    b := 0x66647ede6c332c7f8c0923bb58213b333b20e9ce4281fe115f7d8f90ad
    gx := 0xfac9dfcbac8313bb2139f1bb755fef65bc391f8b36f8f8eb7371fd558b
    gy := 0x1006a08a41903350678e58528bebf8a0beff867a7ca36716f7e01f81052
    n := 0x1000000000000000000000000000013e974e72f8a6922031d2603cfe0d7
    h := 0x2
    seed := some (ofNatBE 20 0x74d59ff07f6b413d0ea14b344b20a2db049b50c3) }
  bit := some 0x1

/-- wtls12 (see WAP-261-WTLS, annex A) -/
def wtls12 : Printed where
  name := "wtls12"
  domain := {
    field := .prime 0xffffffffffffffffffffffffffffffff000000000000000000000001
    a := 0xfffffffffffffffffffffffffffffffefffffffffffffffffffffffe
    b := 0xb4050a850c04b3abf54132565044b0b7d7bfd8ba270b39432355ffb4
    gx := 0xb70e0cbd6bb4bf7f321390b94a03c1d356c21122343280d6115c1d21
    gy := 0xbd376388b5f723fb4c22dfe6cd4375a05a07476444d5819985007e34
    n := 0xffffffffffffffffffffffffffff16a2e0b8f03e13dd29455c5c2a3d
    h := 0x1
    seed := some (ofNatBE 20 0xbd71344799d5c7fcdc45b59fa3b9ab8f6a948bc5) }
  bit := some 0

/-- All of them, in their order. -/
def curves : List Printed := [
  wtls1,
  wtls3,
  wtls4,
  wtls5,
  wtls6,
  wtls7,
  wtls8,
  wtls9,
  wtls10,
  wtls11,
  wtls12]

end Crypto.Ec.Wtls
