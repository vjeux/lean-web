import Crypto.Basic.Bytes

/-!
# The tables of ARIA

Written by `cipher-tables` from RFC 5794. Not a file to change.
-/

namespace Crypto.Aria.Gen

/-- The S-box SB1 (RFC 5794, 2.4.2). -/
def sb1 : ByteArray :=
  ofNatBE 16 0x637c777bf26b6fc53001672bfed7ab76 ++
  ofNatBE 16 0xca82c97dfa5947f0add4a2af9ca472c0 ++
  ofNatBE 16 0xb7fd9326363ff7cc34a5e5f171d83115 ++
  ofNatBE 16 0x04c723c31896059a071280e2eb27b275 ++
  ofNatBE 16 0x09832c1a1b6e5aa0523bd6b329e32f84 ++
  ofNatBE 16 0x53d100ed20fcb15b6acbbe394a4c58cf ++
  ofNatBE 16 0xd0efaafb434d338545f9027f503c9fa8 ++
  ofNatBE 16 0x51a3408f929d38f5bcb6da2110fff3d2 ++
  ofNatBE 16 0xcd0c13ec5f974417c4a77e3d645d1973 ++
  ofNatBE 16 0x60814fdc222a908846eeb814de5e0bdb ++
  ofNatBE 16 0xe0323a0a4906245cc2d3ac629195e479 ++
  ofNatBE 16 0xe7c8376d8dd54ea96c56f4ea657aae08 ++
  ofNatBE 16 0xba78252e1ca6b4c6e8dd741f4bbd8b8a ++
  ofNatBE 16 0x703eb5664803f60e613557b986c11d9e ++
  ofNatBE 16 0xe1f8981169d98e949b1e87e9ce5528df ++
  ofNatBE 16 0x8ca1890dbfe6426841992d0fb054bb16

/-- The S-box SB2 (RFC 5794, 2.4.2). -/
def sb2 : ByteArray :=
  ofNatBE 16 0xe24e54fc94c24acc620d6a463c4d8bd1 ++
  ofNatBE 16 0x5efa64cbb497be2bbc772e03d31959c1 ++
  ofNatBE 16 0x1d06416b55f09969ea9c18ae63dfe7bb ++
  ofNatBE 16 0x007366fb964c85e43a0945aa0fee10eb ++
  ofNatBE 16 0x2d7ff429accfad918d78c895f92fcecd ++
  ofNatBE 16 0x087a88385c832a2847dbb8c793a41253 ++
  ofNatBE 16 0xff870e3136215848018e377432cae9b1 ++
  ofNatBE 16 0xb7ab0cd7c4564226079860d9b6b91140 ++
  ofNatBE 16 0xec208cbda0c984044923f14f501f13dc ++
  ofNatBE 16 0xd8c09e57e3c37b653b028f3ee82592e5 ++
  ofNatBE 16 0x15ddfd17a9bfd49a7ec53967fe769d43 ++
  ofNatBE 16 0xa7e1d0f568f21b347005a38ad57986a8 ++
  ofNatBE 16 0x30c6514b1ea627f635d26e2416825fda ++
  ofNatBE 16 0xe675a2ef2cb21c9f5d6f800a72449b6c ++
  ofNatBE 16 0x900b5b337d5a52f361a1f7b0d63f7c6d ++
  ofNatBE 16 0xed14e0a53d22b3f889de711aafbab581

/-- The S-box SB3 (RFC 5794, 2.4.2). -/
def sb3 : ByteArray :=
  ofNatBE 16 0x52096ad53036a538bf40a39e81f3d7fb ++
  ofNatBE 16 0x7ce339829b2fff87348e4344c4dee9cb ++
  ofNatBE 16 0x547b9432a6c2233dee4c950b42fac34e ++
  ofNatBE 16 0x082ea16628d924b2765ba2496d8bd125 ++
  ofNatBE 16 0x72f8f66486689816d4a45ccc5d65b692 ++
  ofNatBE 16 0x6c704850fdedb9da5e154657a78d9d84 ++
  ofNatBE 16 0x90d8ab008cbcd30af7e45805b8b34506 ++
  ofNatBE 16 0xd02c1e8fca3f0f02c1afbd0301138a6b ++
  ofNatBE 16 0x3a9111414f67dcea97f2cfcef0b4e673 ++
  ofNatBE 16 0x96ac7422e7ad3585e2f937e81c75df6e ++
  ofNatBE 16 0x47f11a711d29c5896fb7620eaa18be1b ++
  ofNatBE 16 0xfc563e4bc6d279209adbc0fe78cd5af4 ++
  ofNatBE 16 0x1fdda8338807c731b11210592780ec5f ++
  ofNatBE 16 0x60517fa919b54a0d2de57a9f93c99cef ++
  ofNatBE 16 0xa0e03b4dae2af5b0c8ebbb3c83539961 ++
  ofNatBE 16 0x172b047eba77d626e169146355210c7d

/-- The S-box SB4 (RFC 5794, 2.4.2). -/
def sb4 : ByteArray :=
  ofNatBE 16 0x3068991b87b921785039dbe17209623c ++
  ofNatBE 16 0x3e7e5e8ef1a0cca32a1dfbb6d620c48d ++
  ofNatBE 16 0x8165f589cb9d77c657435617d4401a4d ++
  ofNatBE 16 0xc0636ce3b7c8646a53aa38980cf49bed ++
  ofNatBE 16 0x7f2276afdd3a0b58678806c3350d018b ++
  ofNatBE 16 0x8cc2e65f02247593661ee5e254d810ce ++
  ofNatBE 16 0x7ae8082c129732abb4270a23dfefcad9 ++
  ofNatBE 16 0xb8fadc316bd1ad1949bd5196eee4a841 ++
  ofNatBE 16 0xdaffcd558636be6152f8bb0e8248699a ++
  ofNatBE 16 0xe0479e5c044b34157926a7de29ae92d7 ++
  ofNatBE 16 0x84e9d2ba5df3c5b0bfa43b7144462bfc ++
  ofNatBE 16 0xeb6fd5f614fe7c705a7dfd2f188316a5 ++
  ofNatBE 16 0x911f059574a9c15b4a856d13074f4e45 ++
  ofNatBE 16 0xb20fc91ca6bcec73907bcf598fa1f92d ++
  ofNatBE 16 0xf2b10094379fd02e9c6e283f80f03dd3 ++
  ofNatBE 16 0x258ab5e742b3c7eaf74c113303a2ac60

end Crypto.Aria.Gen
