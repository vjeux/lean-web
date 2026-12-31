import Crypto.Curve.Printed

/-!
# The curves of SEC 2

Written by `curve-gen` from the text. Not a file to change.
-/

namespace Crypto.Ec.Sec2

/-- secp192k1 (SEC 2, 2.2.1) -/
def secp192k1 : Printed where
  name := "secp192k1"
  domain := {
    field := .prime 0xfffffffffffffffffffffffffffffffffffffffeffffee37
    a := 0
    b := 0x3
    gx := 0xdb4ff10ec057e9ae26b07d0280b7f4341da5d1b1eae06c7d
    gy := 0x9b2f2f6d9c5628a7844163d015be86344082aa88d95e2f9d
    n := 0xfffffffffffffffffffffffe26f2fc170f69466a74defd8d
    h := 0x1 }
  again := [
    (2 ^ 192 - 2 ^ 32 - 2 ^ 12 - 2 ^ 8 - 2 ^ 7 - 2 ^ 6 - 2 ^ 3 - 1, 0xfffffffffffffffffffffffffffffffffffffffeffffee37, 0)]
  strings := [
    ofNatBE 25 0x03db4ff10ec057e9ae26b07d0280b7f4341da5d1b1eae06c7d,
    ofNatBE 49 0x04db4ff10ec057e9ae26b07d0280b7f4341da5d1b1eae06c7d9b2f2f6d9c5628a7844163d015be86344082aa88d95e2f9d]

/-- secp192r1 (SEC 2, 2.2.2) -/
def secp192r1 : Printed where
  name := "secp192r1"
  domain := {
    field := .prime 0xfffffffffffffffffffffffffffffffeffffffffffffffff
    a := 0xfffffffffffffffffffffffffffffffefffffffffffffffc
    b := 0x64210519e59c80e70fa7e9ab72243049feb8deecc146b9b1
    gx := 0x188da80eb03090f67cbf20eb43a18800f4ff0afd82ff1012
    gy := 0x7192b95ffc8da78631011ed6b24cdd573f977a11e794811
    n := 0xffffffffffffffffffffffff99def836146bc9b1b4d22831
    h := 0x1
    seed := some (ofNatBE 20 0x3045ae6fc8422f64ed579528d38120eae12196d5) }
  again := [
    (2 ^ 192 - 2 ^ 64 - 1, 0xfffffffffffffffffffffffffffffffeffffffffffffffff, 0)]
  strings := [
    ofNatBE 25 0x03188da80eb03090f67cbf20eb43a18800f4ff0afd82ff1012,
    ofNatBE 49 0x04188da80eb03090f67cbf20eb43a18800f4ff0afd82ff101207192b95ffc8da78631011ed6b24cdd573f977a11e794811]

/-- secp224k1 (SEC 2, 2.3.1) -/
def secp224k1 : Printed where
  name := "secp224k1"
  domain := {
    field := .prime 0xfffffffffffffffffffffffffffffffffffffffffffffffeffffe56d
    a := 0
    b := 0x5
    gx := 0xa1455b334df099df30fc28a169a467e9e47075a90f7e650eb6b7a45c
    gy := 0x7e089fed7fba344282cafbd6f7e319f7c0b0bd59e2ca4bdb556d61a5
    n := 0x10000000000000000000000000001dce8d2ec6184caf0a971769fb1f7
    h := 0x1 }
  again := [
    (2 ^ 224 - 2 ^ 32 - 2 ^ 12 - 2 ^ 11 - 2 ^ 9 - 2 ^ 7 - 2 ^ 4 - 2 - 1, 0xfffffffffffffffffffffffffffffffffffffffffffffffeffffe56d, 0)]
  strings := [
    ofNatBE 29 0x03a1455b334df099df30fc28a169a467e9e47075a90f7e650eb6b7a45c,
    ofNatBE 57 0x04a1455b334df099df30fc28a169a467e9e47075a90f7e650eb6b7a45c7e089fed7fba344282cafbd6f7e319f7c0b0bd59e2ca4bdb556d61a5]

/-- secp224r1 (SEC 2, 2.3.2) -/
def secp224r1 : Printed where
  name := "secp224r1"
  domain := {
    field := .prime 0xffffffffffffffffffffffffffffffff000000000000000000000001
    a := 0xfffffffffffffffffffffffffffffffefffffffffffffffffffffffe
    b := 0xb4050a850c04b3abf54132565044b0b7d7bfd8ba270b39432355ffb4
    gx := 0xb70e0cbd6bb4bf7f321390b94a03c1d356c21122343280d6115c1d21
    gy := 0xbd376388b5f723fb4c22dfe6cd4375a05a07476444d5819985007e34
    n := 0xffffffffffffffffffffffffffff16a2e0b8f03e13dd29455c5c2a3d
    h := 0x1
    seed := some (ofNatBE 20 0xbd71344799d5c7fcdc45b59fa3b9ab8f6a948bc5) }
  again := [
    (2 ^ 224 - 2 ^ 96 + 1, 0xffffffffffffffffffffffffffffffff000000000000000000000001, 0)]
  strings := [
    ofNatBE 29 0x02b70e0cbd6bb4bf7f321390b94a03c1d356c21122343280d6115c1d21,
    ofNatBE 57 0x04b70e0cbd6bb4bf7f321390b94a03c1d356c21122343280d6115c1d21bd376388b5f723fb4c22dfe6cd4375a05a07476444d5819985007e34]

/-- secp256k1 (SEC 2, 2.4.1) -/
def secp256k1 : Printed where
  name := "secp256k1"
  domain := {
    field := .prime 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f
    a := 0
    b := 0x7
    gx := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
    gy := 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8
    n := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
    h := 0x1 }
  again := [
    (2 ^ 256 - 2 ^ 32 - 2 ^ 9 - 2 ^ 8 - 2 ^ 7 - 2 ^ 6 - 2 ^ 4 - 1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f, 0)]
  strings := [
    ofNatBE 33 0x0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
    ofNatBE 65 0x0479be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8]

/-- secp256r1 (SEC 2, 2.4.2) -/
def secp256r1 : Printed where
  name := "secp256r1"
  domain := {
    field := .prime 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
    a := 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffc
    b := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
    gx := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
    gy := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
    n := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
    h := 0x1
    seed := some (ofNatBE 20 0xc49d360886e704936a6678e1139d26b7819f7e90) }
  again := [
    (2 ^ 224 * (2 ^ 32 - 1) + 2 ^ 192 + 2 ^ 96 - 1, 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff, 0)]
  strings := [
    ofNatBE 33 0x036b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
    ofNatBE 65 0x046b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c2964fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5]

/-- secp384r1 (SEC 2, 2.5.1) -/
def secp384r1 : Printed where
  name := "secp384r1"
  domain := {
    field := .prime 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff
    a := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000fffffffc
    b := 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
    gx := 0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7
    gy := 0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f
    n := 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
    h := 0x1
    seed := some (ofNatBE 20 0xa335926aa319a27a1d00896a6773a4827acdac73) }
  again := [
    (2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff, 0)]
  strings := [
    ofNatBE 49 0x03aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7,
    ofNatBE 97 0x04aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab73617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f]

/-- secp521r1 (SEC 2, 2.6.1) -/
def secp521r1 : Printed where
  name := "secp521r1"
  domain := {
    field := .prime 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    a := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc
    b := 0x51953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00
    gx := 0xc6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66
    gy := 0x11839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650
    n := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409
    h := 0x1
    seed := some (ofNatBE 20 0xd09e8800291cb85396cc6717393284aaa0da64ba) }
  again := [
    (2 ^ 521 - 1, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0)]
  strings := [
    ofNatBE 67 0x0200c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66,
    ofNatBE 133 0x0400c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650]

/-- sect163k1 (SEC 2, 3.2.1) -/
def sect163k1 : Printed where
  name := "sect163k1"
  domain := {
    field := .binary 163 (BinaryPolynomial.ofExponents [163, 7, 6, 3, 0])
    a := 0x1
    b := 0x1
    gx := 0x2fe13c0537bbc11acaa07d793de4e6d5e5c94eee8
    gy := 0x289070fb05d38ff58321f2e800536d538ccdaa3d9
    n := 0x4000000000000000000020108a2e0cc0d99f8a5ef
    h := 0x2 }
  strings := [
    ofNatBE 22 0x0302fe13c0537bbc11acaa07d793de4e6d5e5c94eee8,
    ofNatBE 43 0x0402fe13c0537bbc11acaa07d793de4e6d5e5c94eee80289070fb05d38ff58321f2e800536d538ccdaa3d9]

/-- sect163r1 (SEC 2, 3.2.2) -/
def sect163r1 : Printed where
  name := "sect163r1"
  domain := {
    field := .binary 163 (BinaryPolynomial.ofExponents [163, 7, 6, 3, 0])
    a := 0x7b6882caaefa84f9554ff8428bd88e246d2782ae2
    b := 0x713612dcddcb40aab946bda29ca91f73af958afd9
    gx := 0x369979697ab43897789566789567f787a7876a654
    gy := 0x435edb42efafb2989d51fefce3c80988f41ff883
    n := 0x3ffffffffffffffffffff48aab689c29ca710279b
    h := 0x2
    seed := some (ofNatBE 20 0x24b7b137c8a14d696e6768756151756fd0da2e5c) }
  strings := [
    ofNatBE 22 0x030369979697ab43897789566789567f787a7876a654,
    ofNatBE 43 0x040369979697ab43897789566789567f787a7876a65400435edb42efafb2989d51fefce3c80988f41ff883]

/-- sect163r2 (SEC 2, 3.2.3) -/
def sect163r2 : Printed where
  name := "sect163r2"
  domain := {
    field := .binary 163 (BinaryPolynomial.ofExponents [163, 7, 6, 3, 0])
    a := 0x1
    b := 0x20a601907b8c953ca1481eb10512f78744a3205fd
    gx := 0x3f0eba16286a2d57ea0991168d4994637e8343e36
    gy := 0xd51fbc6c71a0094fa2cdd545b11c5c0c797324f1
    n := 0x40000000000000000000292fe77e70c12a4234c33
    h := 0x2
    seed := some (ofNatBE 20 0x85e25bfe5c86226cdb12016f7553f9d0e693a268) }
  strings := [
    ofNatBE 22 0x0303f0eba16286a2d57ea0991168d4994637e8343e36,
    ofNatBE 43 0x0403f0eba16286a2d57ea0991168d4994637e8343e3600d51fbc6c71a0094fa2cdd545b11c5c0c797324f1]

/-- sect233k1 (SEC 2, 3.3.1) -/
def sect233k1 : Printed where
  name := "sect233k1"
  domain := {
    field := .binary 233 (BinaryPolynomial.ofExponents [233, 74, 0])
    a := 0
    b := 0x1
    gx := 0x17232ba853a7e731af129f22ff4149563a419c26bf50a4c9d6eefad6126
    gy := 0x1db537dece819b7f70f555a67c427a8cd9bf18aeb9b56e0c11056fae6a3
    n := 0x8000000000000000000000000000069d5bb915bcd46efb1ad5f173abdf
    h := 0x4 }
  strings := [
    ofNatBE 31 0x02017232ba853a7e731af129f22ff4149563a419c26bf50a4c9d6eefad6126,
    ofNatBE 61 0x04017232ba853a7e731af129f22ff4149563a419c26bf50a4c9d6eefad612601db537dece819b7f70f555a67c427a8cd9bf18aeb9b56e0c11056fae6a3]

/-- sect233r1 (SEC 2, 3.3.2) -/
def sect233r1 : Printed where
  name := "sect233r1"
  domain := {
    field := .binary 233 (BinaryPolynomial.ofExponents [233, 74, 0])
    a := 0x1
    b := 0x66647ede6c332c7f8c0923bb58213b333b20e9ce4281fe115f7d8f90ad
    gx := 0xfac9dfcbac8313bb2139f1bb755fef65bc391f8b36f8f8eb7371fd558b
    gy := 0x1006a08a41903350678e58528bebf8a0beff867a7ca36716f7e01f81052
    n := 0x1000000000000000000000000000013e974e72f8a6922031d2603cfe0d7
    h := 0x2
    seed := some (ofNatBE 20 0x74d59ff07f6b413d0ea14b344b20a2db049b50c3) }
  strings := [
    ofNatBE 31 0x0300fac9dfcbac8313bb2139f1bb755fef65bc391f8b36f8f8eb7371fd558b,
    ofNatBE 61 0x0400fac9dfcbac8313bb2139f1bb755fef65bc391f8b36f8f8eb7371fd558b01006a08a41903350678e58528bebf8a0beff867a7ca36716f7e01f81052]

/-- sect239k1 (SEC 2, 3.4.1) -/
def sect239k1 : Printed where
  name := "sect239k1"
  domain := {
    field := .binary 239 (BinaryPolynomial.ofExponents [239, 158, 0])
    a := 0
    b := 0x1
    gx := 0x29a0b6a887a983e9730988a68727a8b2d126c44cc2cc7b2a6555193035dc
    gy := 0x76310804f12e549bdb011c103089e73510acb275fc312a5dc6b76553f0ca
    n := 0x2000000000000000000000000000005a79fec67cb6e91f1c1da800e478a5
    h := 0x4 }
  strings := [
    ofNatBE 31 0x0329a0b6a887a983e9730988a68727a8b2d126c44cc2cc7b2a6555193035dc,
    ofNatBE 61 0x0429a0b6a887a983e9730988a68727a8b2d126c44cc2cc7b2a6555193035dc76310804f12e549bdb011c103089e73510acb275fc312a5dc6b76553f0ca]

/-- sect283k1 (SEC 2, 3.5.1) -/
def sect283k1 : Printed where
  name := "sect283k1"
  domain := {
    field := .binary 283 (BinaryPolynomial.ofExponents [283, 12, 7, 5, 0])
    a := 0
    b := 0x1
    gx := 0x503213f78ca44883f1a3b8162f188e553cd265f23c1567a16876913b0c2ac2458492836
    gy := 0x1ccda380f1c9e318d90f95d07e5426fe87e45c0e8184698e45962364e34116177dd2259
    n := 0x1ffffffffffffffffffffffffffffffffffe9ae2ed07577265dff7f94451e061e163c61
    h := 0x4 }
  strings := [
    ofNatBE 37 0x020503213f78ca44883f1a3b8162f188e553cd265f23c1567a16876913b0c2ac2458492836,
    ofNatBE 73 0x040503213f78ca44883f1a3b8162f188e553cd265f23c1567a16876913b0c2ac245849283601ccda380f1c9e318d90f95d07e5426fe87e45c0e8184698e45962364e34116177dd2259]

/-- sect283r1 (SEC 2, 3.5.2) -/
def sect283r1 : Printed where
  name := "sect283r1"
  domain := {
    field := .binary 283 (BinaryPolynomial.ofExponents [283, 12, 7, 5, 0])
    a := 0x1
    b := 0x27b680ac8b8596da5a4af8a19a0303fca97fd7645309fa2a581485af6263e313b79a2f5
    gx := 0x5f939258db7dd90e1934f8c70b0dfec2eed25b8557eac9c80e2e198f8cdbecd86b12053
    gy := 0x3676854fe24141cb98fe6d4b20d02b4516ff702350eddb0826779c813f0df45be8112f4
    n := 0x3ffffffffffffffffffffffffffffffffffef90399660fc938a90165b042a7cefadb307
    h := 0x2
    seed := some (ofNatBE 20 0x77e2b07370eb0f832a6dd5b62dfc88cd06bb84be) }
  strings := [
    ofNatBE 37 0x0305f939258db7dd90e1934f8c70b0dfec2eed25b8557eac9c80e2e198f8cdbecd86b12053,
    ofNatBE 73 0x0405f939258db7dd90e1934f8c70b0dfec2eed25b8557eac9c80e2e198f8cdbecd86b1205303676854fe24141cb98fe6d4b20d02b4516ff702350eddb0826779c813f0df45be8112f4]

/-- sect409k1 (SEC 2, 3.6.1) -/
def sect409k1 : Printed where
  name := "sect409k1"
  domain := {
    field := .binary 409 (BinaryPolynomial.ofExponents [409, 87, 0])
    a := 0
    b := 0x1
    gx := 0x60f05f658f49c1ad3ab1890f7184210efd0987e307c84c27accfb8f9f67cc2c460189eb5aaaa62ee222eb1b35540cfe9023746
    gy := 0x1e369050b7c4e42acba1dacbf04299c3460782f918ea427e6325165e9ea10e3da5f6c42e9c55215aa9ca27a5863ec48d8e0286b
    n := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffe5f83b2d4ea20400ec4557d5ed3e3e7ca5b4b5c83b8e01e5fcf
    h := 0x4 }
  strings := [
    ofNatBE 53 0x030060f05f658f49c1ad3ab1890f7184210efd0987e307c84c27accfb8f9f67cc2c460189eb5aaaa62ee222eb1b35540cfe9023746,
    ofNatBE 105 0x040060f05f658f49c1ad3ab1890f7184210efd0987e307c84c27accfb8f9f67cc2c460189eb5aaaa62ee222eb1b35540cfe902374601e369050b7c4e42acba1dacbf04299c3460782f918ea427e6325165e9ea10e3da5f6c42e9c55215aa9ca27a5863ec48d8e0286b]

/-- sect409r1 (SEC 2, 3.6.2) -/
def sect409r1 : Printed where
  name := "sect409r1"
  domain := {
    field := .binary 409 (BinaryPolynomial.ofExponents [409, 87, 0])
    a := 0x1
    b := 0x21a5c2c8ee9feb5c4b9a753b7b476b7fd6422ef1f3dd674761fa99d6ac27c8a9a197b272822f6cd57a55aa4f50ae317b13545f
    gx := 0x15d4860d088ddb3496b0c6064756260441cde4af1771d4db01ffe5b34e59703dc255a868a1180515603aeab60794e54bb7996a7
    gy := 0x61b1cfab6be5f32bbfa78324ed106a7636b9c5a7bd198d0158aa4f5488d08f38514f1fdf4b4f40d2181b3681c364ba0273c706
    n := 0x10000000000000000000000000000000000000000000000000001e2aad6a612f33307be5fa47c3c9e052f838164cd37d9a21173
    h := 0x2
    seed := some (ofNatBE 20 0x4099b5a457f9d69f79213d094c4bcd4d4262210b) }
  strings := [
    ofNatBE 53 0x03015d4860d088ddb3496b0c6064756260441cde4af1771d4db01ffe5b34e59703dc255a868a1180515603aeab60794e54bb7996a7,
    ofNatBE 105 0x04015d4860d088ddb3496b0c6064756260441cde4af1771d4db01ffe5b34e59703dc255a868a1180515603aeab60794e54bb7996a70061b1cfab6be5f32bbfa78324ed106a7636b9c5a7bd198d0158aa4f5488d08f38514f1fdf4b4f40d2181b3681c364ba0273c706]

/-- sect571k1 (SEC 2, 3.7.1) -/
def sect571k1 : Printed where
  name := "sect571k1"
  domain := {
    field := .binary 571 (BinaryPolynomial.ofExponents [571, 10, 5, 2, 0])
    a := 0
    b := 0x1
    gx := 0x26eb7a859923fbc82189631f8103fe4ac9ca2970012d5d46024804801841ca44370958493b205e647da304db4ceb08cbbd1ba39494776fb988b47174dca88c7e2945283a01c8972
    gy := 0x349dc807f4fbf374f4aeade3bca95314dd58cec9f307a54ffc61efc006d8a2c9d4979c0ac44aea74fbebbb9f772aedcb620b01a7ba7af1b320430c8591984f601cd4c143ef1c7a3
    n := 0x20000000000000000000000000000000000000000000000000000000000000000000000131850e1f19a63e4b391a8db917f4138b630d84be5d639381e91deb45cfe778f637c1001
    h := 0x4 }
  strings := [
    ofNatBE 73 0x02026eb7a859923fbc82189631f8103fe4ac9ca2970012d5d46024804801841ca44370958493b205e647da304db4ceb08cbbd1ba39494776fb988b47174dca88c7e2945283a01c8972,
    ofNatBE 145 0x04026eb7a859923fbc82189631f8103fe4ac9ca2970012d5d46024804801841ca44370958493b205e647da304db4ceb08cbbd1ba39494776fb988b47174dca88c7e2945283a01c89720349dc807f4fbf374f4aeade3bca95314dd58cec9f307a54ffc61efc006d8a2c9d4979c0ac44aea74fbebbb9f772aedcb620b01a7ba7af1b320430c8591984f601cd4c143ef1c7a3]

/-- sect571r1 (SEC 2, 3.7.2) -/
def sect571r1 : Printed where
  name := "sect571r1"
  domain := {
    field := .binary 571 (BinaryPolynomial.ofExponents [571, 10, 5, 2, 0])
    a := 0x1
    b := 0x2f40e7e2221f295de297117b7f3d62f5c6a97ffcb8ceff1cd6ba8ce4a9a18ad84ffabbd8efa59332be7ad6756a66e294afd185a78ff12aa520e4de739baca0c7ffeff7f2955727a
    gx := 0x303001d34b856296c16c0d40d3cd7750a93d1d2955fa80aa5f40fc8db7b2abdbde53950f4c0d293cdd711a35b67fb1499ae60038614f1394abfa3b4c850d927e1e7769c8eec2d19
    gy := 0x37bf27342da639b6dccfffeb73d69d78c6c27a6009cbbca1980f8533921e8a684423e43bab08a576291af8f461bb2a8b3531d2f0485c19b16e2f1516e23dd3c1a4827af1b8ac15b
    n := 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe661ce18ff55987308059b186823851ec7dd9ca1161de93d5174d66e8382e9bb2fe84e47
    h := 0x2
    seed := some (ofNatBE 20 0x2aa058f73a0e33ab486b0f610410c53a7f132310) }
  strings := [
    ofNatBE 73 0x030303001d34b856296c16c0d40d3cd7750a93d1d2955fa80aa5f40fc8db7b2abdbde53950f4c0d293cdd711a35b67fb1499ae60038614f1394abfa3b4c850d927e1e7769c8eec2d19,
    ofNatBE 145 0x040303001d34b856296c16c0d40d3cd7750a93d1d2955fa80aa5f40fc8db7b2abdbde53950f4c0d293cdd711a35b67fb1499ae60038614f1394abfa3b4c850d927e1e7769c8eec2d19037bf27342da639b6dccfffeb73d69d78c6c27a6009cbbca1980f8533921e8a684423e43bab08a576291af8f461bb2a8b3531d2f0485c19b16e2f1516e23dd3c1a4827af1b8ac15b]

/-- All of them, in their order. -/
def curves : List Printed := [
  secp192k1,
  secp192r1,
  secp224k1,
  secp224r1,
  secp256k1,
  secp256r1,
  secp384r1,
  secp521r1,
  sect163k1,
  sect163r1,
  sect163r2,
  sect233k1,
  sect233r1,
  sect239k1,
  sect283k1,
  sect283r1,
  sect409k1,
  sect409r1,
  sect571k1,
  sect571r1]

end Crypto.Ec.Sec2
