/-!
# The constants of SM3

Written by `cipher-tables` from GB/T 32905-2016. Not a file to change.
-/

namespace Crypto.Sm3.Gen

/-- The initial value (GB/T 32905-2016, 4.1). -/
def initial : List UInt32 :=
  [0x7380166f, 0x4914b2b9, 0x172442d7, 0xda8a0600, 0xa96f30bc, 0x163138aa, 0xe38dee4d, 0xb0fb0e4e]

/-- The constants of the first 16 rounds and of the 48 others (GB/T 32905-2016, 4.2). -/
def constants : List UInt32 :=
  [0x79cc4519, 0x7a879d8a]

end Crypto.Sm3.Gen
