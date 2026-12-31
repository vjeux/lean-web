import Crypto.Curve.Printed

/-!
# The curves of GB/T 32918.5

Written by `curve-gen` from the text. Not a file to change.
-/

namespace Crypto.Ec.Sm2

/-- sm2p256v1 (GB/T 32918.5, 2) -/
def sm2p256v1 : Printed where
  name := "sm2p256v1"
  domain := {
    field := .prime 0xfffffffeffffffffffffffffffffffffffffffff00000000ffffffffffffffff
    a := 0xfffffffeffffffffffffffffffffffffffffffff00000000fffffffffffffffc
    b := 0x28e9fa9e9d9f5e344d5a9e4bcf6509a7f39789f515ab8f92ddbcbd414d940e93
    gx := 0x32c4ae2c1f1981195f9904466a39c9948fe30bbff2660be1715a4589334c74c7
    gy := 0xbc3736a2f4f6779c59bdcee36b692153d0a9877cc62a474002df32e52139f0a0
    n := 0xfffffffeffffffffffffffffffffffff7203df6b21c6052b53bbf40939d54123
    h := 1 }

/-- All of them, in their order. -/
def curves : List Printed := [
  sm2p256v1]

end Crypto.Ec.Sm2
