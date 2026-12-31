import Crypto.Curve.Printed

/-!
# The curves of SEC 2 version 1.0

Written by `curve-gen` from the text. Not a file to change.
-/

namespace Crypto.Ec.Sec2V1

/-- secp112r1 (SEC 2 version 1.0, 2.2.1) -/
def secp112r1 : Printed where
  name := "secp112r1"
  domain := {
    field := .prime 0xdb7c2abf62e35e668076bead208b
    a := 0xdb7c2abf62e35e668076bead2088
    b := 0x659ef8ba043916eede8911702b22
    gx := 0x9487239995a5ee76b55f9c2f098
    gy := 0xa89ce5af8724c0a23e0e0ff77500
    n := 0xdb7c2abf62e35e7628dfac6561c5
    h := 0x1
    seed := some (ofNatBE 20 0x00f50b028e4d696e676875615175290472783fb1) }
  again := [
    ((2 ^ 128 - 3), 76439 * 0xdb7c2abf62e35e668076bead208b, 0)]
  strings := [
    ofNatBE 15 0x0209487239995a5ee76b55f9c2f098,
    ofNatBE 29 0x0409487239995a5ee76b55f9c2f098a89ce5af8724c0a23e0e0ff77500]

/-- secp112r2 (SEC 2 version 1.0, 2.2.2) -/
def secp112r2 : Printed where
  name := "secp112r2"
  domain := {
    field := .prime 0xdb7c2abf62e35e668076bead208b
    a := 0x6127c24c05f38a0aaaf65c0ef02c
    b := 0x51def1815db5ed74fcc34c85d709
    gx := 0x4ba30ab5e892b4e1649dd0928643
    gy := 0xadcd46f5882e3747def36e956e97
    n := 0x36df0aafd8b8d7597ca10520d04b
    h := 0x4
    seed := some (ofNatBE 20 0x002757a1114d696e6768756151755316c05e0bd4) }
  again := [
    ((2 ^ 128 - 3), 76439 * 0xdb7c2abf62e35e668076bead208b, 0)]
  strings := [
    ofNatBE 15 0x034ba30ab5e892b4e1649dd0928643,
    ofNatBE 29 0x044ba30ab5e892b4e1649dd0928643adcd46f5882e3747def36e956e97]

/-- secp128r1 (SEC 2 version 1.0, 2.3.1) -/
def secp128r1 : Printed where
  name := "secp128r1"
  domain := {
    field := .prime 0xfffffffdffffffffffffffffffffffff
    a := 0xfffffffdfffffffffffffffffffffffc
    b := 0xe87579c11079f43dd824993c2cee5ed3
    gx := 0x161ff7528b899b2d0c28607ca52c5b86
    gy := 0xcf5ac8395bafeb13c02da292dded7a83
    n := 0xfffffffe0000000075a30d1b9038a115
    h := 0x1
    seed := some (ofNatBE 20 0x000e0d4d696e6768756151750cc03a4473d03679) }
  again := [
    (2 ^ 128 - 2 ^ 97 - 1, 0xfffffffdffffffffffffffffffffffff, 0)]
  strings := [
    ofNatBE 17 0x03161ff7528b899b2d0c28607ca52c5b86,
    ofNatBE 33 0x04161ff7528b899b2d0c28607ca52c5b86cf5ac8395bafeb13c02da292dded7a83]

/-- secp128r2 (SEC 2 version 1.0, 2.3.2) -/
def secp128r2 : Printed where
  name := "secp128r2"
  domain := {
    field := .prime 0xfffffffdffffffffffffffffffffffff
    a := 0xd6031998d1b3bbfebf59cc9bbff9aee1
    b := 0x5eeefca380d02919dc2c6558bb6d8a5d
    gx := 0x7b6aa5d85e572983e6fb32a7cdebc140
    gy := 0x27b6916a894d3aee7106fe805fc34b44
    n := 0x3fffffff7fffffffbe0024720613b5a3
    h := 0x4
    seed := some (ofNatBE 20 0x004d696e67687561517512d8f03431fce63b88f4) }
  again := [
    (2 ^ 128 - 2 ^ 97 - 1, 0xfffffffdffffffffffffffffffffffff, 0)]
  strings := [
    ofNatBE 17 0x027b6aa5d85e572983e6fb32a7cdebc140,
    ofNatBE 33 0x047b6aa5d85e572983e6fb32a7cdebc14027b6916a894d3aee7106fe805fc34b44]

/-- secp160k1 (SEC 2 version 1.0, 2.4.1) -/
def secp160k1 : Printed where
  name := "secp160k1"
  domain := {
    field := .prime 0xfffffffffffffffffffffffffffffffeffffac73
    a := 0
    b := 0x7
    gx := 0x3b4c382ce37aa192a4019e763036f4f5dd4d7ebb
    gy := 0x938cf935318fdced6bc28286531733c3f03c4fee
    n := 0x100000000000000000001b8fa16dfab9aca16b6b3
    h := 0x1 }
  again := [
    (2 ^ 160 - 2 ^ 32 - 2 ^ 14 - 2 ^ 12 - 2 ^ 9 - 2 ^ 8 - 2 ^ 7 - 2 ^ 3 - 2 ^ 2 - 1, 0xfffffffffffffffffffffffffffffffeffffac73, 0)]
  strings := [
    ofNatBE 21 0x023b4c382ce37aa192a4019e763036f4f5dd4d7ebb,
    ofNatBE 41 0x043b4c382ce37aa192a4019e763036f4f5dd4d7ebb938cf935318fdced6bc28286531733c3f03c4fee]

/-- secp160r1 (SEC 2 version 1.0, 2.4.2) -/
def secp160r1 : Printed where
  name := "secp160r1"
  domain := {
    field := .prime 0xffffffffffffffffffffffffffffffff7fffffff
    a := 0xffffffffffffffffffffffffffffffff7ffffffc
    b := 0x1c97befc54bd7a8b65acf89f81d4d4adc565fa45
    gx := 0x4a96b5688ef573284664698968c38bb913cbfc82
    gy := 0x23a628553168947d59dcc912042351377ac5fb32
    n := 0x100000000000000000001f4c8f927aed3ca752257
    h := 0x1
    seed := some (ofNatBE 20 0x1053cde42c14d696e67687561517533bf3f83345) }
  again := [
    (2 ^ 160 - 2 ^ 31 - 1, 0xffffffffffffffffffffffffffffffff7fffffff, 0)]
  strings := [
    ofNatBE 21 0x024a96b5688ef573284664698968c38bb913cbfc82,
    ofNatBE 41 0x044a96b5688ef573284664698968c38bb913cbfc8223a628553168947d59dcc912042351377ac5fb32]

/-- secp160r2 (SEC 2 version 1.0, 2.4.3) -/
def secp160r2 : Printed where
  name := "secp160r2"
  domain := {
    field := .prime 0xfffffffffffffffffffffffffffffffeffffac73
    a := 0xfffffffffffffffffffffffffffffffeffffac70
    b := 0xb4e134d3fb59eb8bab57274904664d5af50388ba
    gx := 0x52dcb034293a117e1f4ff11b30f7199d3144ce6d
    gy := 0xfeaffef2e331f296e071fa0df9982cfea7d43f2e
    n := 0x100000000000000000000351ee786a818f3a1a16b
    h := 0x1
    seed := some (ofNatBE 20 0xb99b99b099b323e02709a4d696e6768756151751) }
  again := [
    (2 ^ 160 - 2 ^ 32 - 2 ^ 14 - 2 ^ 12 - 2 ^ 9 - 2 ^ 8 - 2 ^ 7 - 2 ^ 3 - 2 ^ 2 - 1, 0xfffffffffffffffffffffffffffffffeffffac73, 0)]
  strings := [
    ofNatBE 21 0x0252dcb034293a117e1f4ff11b30f7199d3144ce6d,
    ofNatBE 41 0x0452dcb034293a117e1f4ff11b30f7199d3144ce6dfeaffef2e331f296e071fa0df9982cfea7d43f2e]

/-- sect113r1 (SEC 2 version 1.0, 3.2.1) -/
def sect113r1 : Printed where
  name := "sect113r1"
  domain := {
    field := .binary 113 (BinaryPolynomial.ofExponents [113, 9, 0])
    a := 0x3088250ca6e7c7fe649ce85820f7
    b := 0xe8bee4d3e2260744188be0e9c723
    gx := 0x9d73616f35f4ab1407d73562c10f
    gy := 0xa52830277958ee84d1315ed31886
    n := 0x100000000000000d9ccec8a39e56f
    h := 0x2
    seed := some (ofNatBE 20 0x10e723ab14d696e6768756151756febf8fcb49a9) }
  strings := [
    ofNatBE 16 0x03009d73616f35f4ab1407d73562c10f,
    ofNatBE 31 0x04009d73616f35f4ab1407d73562c10f00a52830277958ee84d1315ed31886]

/-- sect113r2 (SEC 2 version 1.0, 3.2.2) -/
def sect113r2 : Printed where
  name := "sect113r2"
  domain := {
    field := .binary 113 (BinaryPolynomial.ofExponents [113, 9, 0])
    a := 0x689918dbec7e5a0dd6dfc0aa55c7
    b := 0x95e9a9ec9b297bd4bf36e059184f
    gx := 0x1a57a6a7b26ca5ef52fcdb8164797
    gy := 0xb3adc94ed1fe674c06e695baba1d
    n := 0x10000000000000108789b2496af93
    h := 0x2
    seed := some (ofNatBE 20 0x10c0fb15760860def1eef4d696e676875615175d) }
  strings := [
    ofNatBE 16 0x0301a57a6a7b26ca5ef52fcdb8164797,
    ofNatBE 31 0x0401a57a6a7b26ca5ef52fcdb816479700b3adc94ed1fe674c06e695baba1d]

/-- sect131r1 (SEC 2 version 1.0, 3.3.1) -/
def sect131r1 : Printed where
  name := "sect131r1"
  domain := {
    field := .binary 131 (BinaryPolynomial.ofExponents [131, 8, 3, 2, 0])
    a := 0x7a11b09a76b562144418ff3ff8c2570b8
    b := 0x217c05610884b63b9c6c7291678f9d341
    gx := 0x81baf91fdf9833c40f9c181343638399
    gy := 0x78c6e7ea38c001f73c8134b1b4ef9e150
    n := 0x400000000000000023123953a9464b54d
    h := 0x2
    seed := some (ofNatBE 20 0x4d696e676875615175985bd3adbada21b43a97e2) }
  strings := [
    ofNatBE 18 0x030081baf91fdf9833c40f9c181343638399,
    ofNatBE 35 0x040081baf91fdf9833c40f9c181343638399078c6e7ea38c001f73c8134b1b4ef9e150]

/-- sect131r2 (SEC 2 version 1.0, 3.3.2) -/
def sect131r2 : Printed where
  name := "sect131r2"
  domain := {
    field := .binary 131 (BinaryPolynomial.ofExponents [131, 8, 3, 2, 0])
    a := 0x3e5a88919d7cafcbf415f07c2176573b2
    b := 0x4b8266a46c55657ac734ce38f018f2192
    gx := 0x356dcd8f2f95031ad652d23951bb366a8
    gy := 0x648f06d867940a5366d9e265de9eb240f
    n := 0x400000000000000016954a233049ba98f
    h := 0x2
    seed := some (ofNatBE 20 0x985bd3adbad4d696e676875615175a21b43a97e3) }
  strings := [
    ofNatBE 18 0x030356dcd8f2f95031ad652d23951bb366a8,
    ofNatBE 35 0x040356dcd8f2f95031ad652d23951bb366a80648f06d867940a5366d9e265de9eb240f]

/-- sect193r1 (SEC 2 version 1.0, 3.5.1) -/
def sect193r1 : Printed where
  name := "sect193r1"
  domain := {
    field := .binary 193 (BinaryPolynomial.ofExponents [193, 15, 0])
    a := 0x17858feb7a98975169e171f77b4087de098ac8a911df7b01
    b := 0xfdfb49bfe6c3a89facadaa7a1e5bbc7cc1c2e5d831478814
    gx := 0x1f481bc5f0ff84a74ad6cdf6fdef4bf6179625372d8c0c5e1
    gy := 0x25e399f2903712ccf3ea9e3a1ad17fb0b3201b6af7ce1b05
    n := 0x1000000000000000000000000c7f34a778f443acc920eba49
    h := 0x2
    seed := some (ofNatBE 20 0x103faec74d696e676875615175777fc5b191ef30) }
  strings := [
    ofNatBE 26 0x0301f481bc5f0ff84a74ad6cdf6fdef4bf6179625372d8c0c5e1,
    ofNatBE 51 0x0401f481bc5f0ff84a74ad6cdf6fdef4bf6179625372d8c0c5e10025e399f2903712ccf3ea9e3a1ad17fb0b3201b6af7ce1b05]

/-- sect193r2 (SEC 2 version 1.0, 3.5.2) -/
def sect193r2 : Printed where
  name := "sect193r2"
  domain := {
    field := .binary 193 (BinaryPolynomial.ofExponents [193, 15, 0])
    a := 0x163f35a5137c2ce3ea6ed8667190b0bc43ecd69977702709b
    b := 0xc9bb9e8927d4d64c377e2ab2856a5b16e3efb7f61d4316ae
    gx := 0xd9b67d192e0367c803f39e1a7e82ca14a651350aae617e8f
    gy := 0x1ce94335607c304ac29e7defbd9ca01f596f927224cdecf6c
    n := 0x10000000000000000000000015aab561b005413ccd4ee99d5
    h := 0x2
    seed := some (ofNatBE 20 0x10b7b4d696e676875615175137c8a16fd0da2211) }
  strings := [
    ofNatBE 26 0x0300d9b67d192e0367c803f39e1a7e82ca14a651350aae617e8f,
    ofNatBE 51 0x0400d9b67d192e0367c803f39e1a7e82ca14a651350aae617e8f01ce94335607c304ac29e7defbd9ca01f596f927224cdecf6c]

/-- All of them, in their order. -/
def curves : List Printed := [
  secp112r1,
  secp112r2,
  secp128r1,
  secp128r2,
  secp160k1,
  secp160r1,
  secp160r2,
  sect113r1,
  sect113r2,
  sect131r1,
  sect131r2,
  sect193r1,
  sect193r2]

end Crypto.Ec.Sec2V1
