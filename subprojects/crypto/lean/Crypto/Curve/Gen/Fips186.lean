import Crypto.Curve.Printed

/-!
# The curves of FIPS 186-4

Written by `curve-gen` from the text. Not a file to change.
-/

namespace Crypto.Ec.Fips186

/-- P-192 (FIPS 186-4, D.1.2.1) -/
def p192 : Printed where
  name := "P-192"
  domain := {
    field := .prime 6277101735386680763835789423207666416083908700390324961279
    a := 6277101735386680763835789423207666416083908700390324961279 - 3
    b := 0x64210519e59c80e70fa7e9ab72243049feb8deecc146b9b1
    gx := 0x188da80eb03090f67cbf20eb43a18800f4ff0afd82ff1012
    gy := 0x7192b95ffc8da78631011ed6b24cdd573f977a11e794811
    n := 6277101735386680763835789423176059013767194773182842284081
    h := 1
    seed := some (ofNatBE 20 0x3045ae6fc8422f64ed579528d38120eae12196d5) }
  c := some 0x3099d2bbbfcb2538542dcd5fb078b6ef5f3d6fe2c745de65

/-- K-163 (FIPS 186-4, D.1.3.1.1) -/
def k163 : Printed where
  name := "K-163"
  domain := {
    field := .binary 163 (BinaryPolynomial.ofExponents [163, 7, 6, 3, 0])
    a := 0x1
    b := 1
    gx := 0x2fe13c0537bbc11acaa07d793de4e6d5e5c94eee8
    gy := 0x289070fb05d38ff58321f2e800536d538ccdaa3d9
    n := 5846006549323611672814741753598448348329118574063
    h := 2 }

/-- B-163 (FIPS 186-4, D.1.3.1.2) -/
def b163 : Printed where
  name := "B-163"
  domain := {
    field := .binary 163 (BinaryPolynomial.ofExponents [163, 7, 6, 3, 0])
    a := 1
    b := 0x20a601907b8c953ca1481eb10512f78744a3205fd
    gx := 0x3f0eba16286a2d57ea0991168d4994637e8343e36
    gy := 0xd51fbc6c71a0094fa2cdd545b11c5c0c797324f1
    n := 5846006549323611672814742442876390689256843201587
    h := 2
    seed := some (ofNatBE 20 0x85e25bfe5c86226cdb12016f7553f9d0e693a268) }

/-- All of them, in their order. -/
def curves : List Printed := [
  p192,
  k163,
  b163]

end Crypto.Ec.Fips186
