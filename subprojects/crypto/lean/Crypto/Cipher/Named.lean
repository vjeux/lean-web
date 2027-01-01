import Crypto.Cipher.Aes
import Crypto.Cipher.Aria
import Crypto.Cipher.Camellia
import Crypto.Cipher.Des
import Crypto.Cipher.Sm4
import Crypto.Mac.Cmac

/-!
# The block ciphers by name

What Node and the protocols choose among (spec 063 FR19).
-/

namespace Crypto

/-- The block ciphers with blocks of 128 bits. -/
inductive Blocks128 where
  | aes | aria | camellia | sm4
deriving DecidableEq

/-- The cipher under a key; `none` for a key of a size that it does not have. -/
def Blocks128.withKey : Blocks128 → ByteArray → Option BlockCipher
  | .aes => Aes.withKey
  | .aria => Aria.withKey
  | .camellia => Camellia.withKey
  | .sm4 => Sm4.withKey

def Blocks128.named (name : String) : Option Blocks128 := [("aes", .aes), ("aria", .aria), ("camellia", .camellia), ("sm4", .sm4)].lookup name

/-- A block cipher under a key, with blocks of either size: AES, ARIA, Camellia or SM4, or Triple DES with two or three keys. -/
inductive AnyCipher where
  | of128 (cipher : BlockCipher)
  | of64 (cipher : CipherOn UInt64)

/-- The cipher that a name says, without its size of key. -/
def AnyCipher.named (name : String) (key : ByteArray) : Option AnyCipher :=
  match Blocks128.named name with
  | some cipher => (cipher.withKey key).map .of128
  | none => if name = "des-ede" ∨ name = "des-ede3" then (TripleDes.withKey key).map .of64 else none

end Crypto
