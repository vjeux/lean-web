import Pdf.Table

namespace Pdf.Gen

/-- Table 5. -/
def Stream.Length : Entry where
  key := .name "Length"
  kinds := [.integer]
  needs := [.required]
  refers := [.clause "7.3.8.2"]
  prose := [0xe39a939d, 0xafe27a56, 0x4fc1144b]

/-- Table 5. -/
def Stream.Filter : Entry where
  key := .name "Filter"
  kinds := [.name, .array]
  needs := [.optional]
  prose := [0xfbbb5b45, 0x407032dc]

/-- Table 5. -/
def Stream.DecodeParms : Entry where
  key := .name "DecodeParms"
  kinds := [.dictionary, .array]
  needs := [.optional]
  prose := [0xfab57620, 0x5974b5c2, 0xdbcea1d8, 0xfeda8e05]

/-- Table 5. -/
def Stream.F : Entry where
  key := .name "F"
  kinds := [.fileSpecification]
  needs := [.optional, .since ⟨1, 2⟩]
  prose := [0xbcdf43b3, 0x4ef09b59, 0x88182138, 0x5261277b]

/-- Table 5. -/
def Stream.FFilter : Entry where
  key := .name "FFilter"
  kinds := [.name, .array]
  needs := [.optional, .since ⟨1, 2⟩]
  prose := [0x1884607f, 0x9ff41c53]

/-- Table 5. -/
def Stream.FDecodeParms : Entry where
  key := .name "FDecodeParms"
  kinds := [.dictionary, .array]
  needs := [.optional, .since ⟨1, 2⟩]
  prose := [0xa902e759, 0x85377a32]

/-- Table 5. -/
def Stream.DL : Entry where
  key := .name "DL"
  kinds := [.integer]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0xf32cf64d, 0x790a501c]

/-- Table 5. -/
def Stream : Table where
  number := "5"
  clause := "7.3.8.2"
  entries := [Stream.Length, Stream.Filter, Stream.DecodeParms, Stream.F, Stream.FFilter, Stream.FDecodeParms, Stream.DL]

/-- Table 8. -/
def FlateLzwParameters.Predictor : Entry where
  key := .name "Predictor"
  kinds := [.integer]
  default := some (.value (.integer 1))
  refers := [.clause "7.4.4.4"]
  prose := [0x90e18c5e, 0xca6d930a, 0x5210c01a, 0xc2f7bd74]

/-- Table 8. -/
def FlateLzwParameters.Colors : Entry where
  key := .name "Colors"
  kinds := [.integer]
  needs := [.onlyIf (.above "Predictor" 1)]
  default := some (.value (.integer 1))
  prose := [0xf7298bd9, 0xdafe3185]

/-- Table 8. -/
def FlateLzwParameters.BitsPerComponent : Entry where
  key := .name "BitsPerComponent"
  kinds := [.integer]
  needs := [.onlyIf (.above "Predictor" 1)]
  values := [{ object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 4) }, { object := (.integer 8) },
    { object := (.integer 16), since := some ⟨1, 5⟩ }]
  isClosed := true
  default := some (.value (.integer 8))
  prose := [0xbabe0235]

/-- Table 8. -/
def FlateLzwParameters.Columns : Entry where
  key := .name "Columns"
  kinds := [.integer]
  needs := [.onlyIf (.above "Predictor" 1)]
  default := some (.value (.integer 1))
  prose := [0x85e2712d]

/-- Table 8. -/
def FlateLzwParameters.EarlyChange : Entry where
  key := .name "EarlyChange"
  kinds := [.integer]
  needs := [.onlyIf (.fact .isLzw)]
  default := some (.value (.integer 1))
  prose := [0xa2b44441, 0xea0c3385, 0x36a9fd39, 0xdc38c085]

/-- Table 8. -/
def FlateLzwParameters : Table where
  number := "8"
  clause := "7.4.4.3"
  entries := [FlateLzwParameters.Predictor, FlateLzwParameters.Colors, FlateLzwParameters.BitsPerComponent, FlateLzwParameters.Columns,
    FlateLzwParameters.EarlyChange]

/-- Table 11. -/
def FaxParameters.K : Entry where
  key := .name "K"
  kinds := [.integer]
  default := some (.value (.integer 0))
  prose := [0x9d629927, 0xab7056fe, 0x430425a3, 0x11063c68, 0x33e7c418]

/-- Table 11. -/
def FaxParameters.EndOfLine : Entry where
  key := .name "EndOfLine"
  kinds := [.boolean]
  default := some (.value (.boolean false))
  prose := [0xcd3516b5, 0x4960113e, 0x4c160410]

/-- Table 11. -/
def FaxParameters.EncodedByteAlign : Entry where
  key := .name "EncodedByteAlign"
  kinds := [.boolean]
  default := some (.value (.boolean false))
  prose := [0xdb667af8, 0x9e12ac6e, 0x0e581743]

/-- Table 11. -/
def FaxParameters.Columns : Entry where
  key := .name "Columns"
  kinds := [.integer]
  default := some (.value (.integer 1728))
  prose := [0x531a5d1f, 0x285006d6]

/-- Table 11. -/
def FaxParameters.Rows : Entry where
  key := .name "Rows"
  kinds := [.integer]
  default := some (.value (.integer 0))
  prose := [0x54517d6a, 0xb47495e9]

/-- Table 11. -/
def FaxParameters.EndOfBlock : Entry where
  key := .name "EndOfBlock"
  kinds := [.boolean]
  default := some (.value (.boolean true))
  prose := [0xc80ab580, 0xd5b92b64, 0xd8164e4a]

/-- Table 11. -/
def FaxParameters.BlackIs1 : Entry where
  key := .name "BlackIs1"
  kinds := [.boolean]
  default := some (.value (.boolean false))
  prose := [0x22e88828]

/-- Table 11. -/
def FaxParameters.DamagedRowsBeforeError : Entry where
  key := .name "DamagedRowsBeforeError"
  kinds := [.integer]
  default := some (.value (.integer 0))
  prose := [0xaaa15935, 0x4d644a67, 0x3fedcca3]

/-- Table 11. -/
def FaxParameters : Table where
  number := "11"
  clause := "7.4.6"
  entries := [FaxParameters.K, FaxParameters.EndOfLine, FaxParameters.EncodedByteAlign, FaxParameters.Columns, FaxParameters.Rows,
    FaxParameters.EndOfBlock, FaxParameters.BlackIs1, FaxParameters.DamagedRowsBeforeError]

/-- Table 12. -/
def Jbig2Parameters.JBIG2Globals : Entry where
  key := .name "JBIG2Globals"
  kinds := [.stream]
  prose := [0xd799093e, 0x066b59ba]

/-- Table 12. -/
def Jbig2Parameters : Table where
  number := "12"
  clause := "7.4.7"
  entries := [Jbig2Parameters.JBIG2Globals]

/-- Table 13. -/
def DctParameters.ColorTransform : Entry where
  key := .name "ColorTransform"
  kinds := [.integer]
  needs := [.optional]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }]
  prose := [0xdcf59f3c, 0x4322ede1, 0xc3512d7d, 0x1ff26e42, 0x65db6e87, 0xdff5bec7, 0x63fe3e27, 0x8e7757ed, 0xd119ce57, 0x593117cd,
    0x9882f5a3, 0x6677d07f]

/-- Table 13. -/
def DctParameters : Table where
  number := "13"
  clause := "7.4.8"
  entries := [DctParameters.ColorTransform]

/-- Table 14. -/
def CryptParameters.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "CryptFilterDecodeParms") }]
  isClosed := true

/-- Table 14. -/
def CryptParameters.Name : Entry where
  key := .name "Name"
  kinds := [.name]
  needs := [.optional]
  default := some (.value (.name "Identity"))
  refers := [.table "20", .table "26"]
  prose := [0xe37759fc, 0xafccc9d9]

/-- Table 14. -/
def CryptParameters : Table where
  number := "14"
  clause := "7.4.10"
  entries := [CryptParameters.Type, CryptParameters.Name]

/-- Table 15. -/
def Trailer.Size : Entry where
  key := .name "Size"
  kinds := [.integer]
  needs := [.required, .direct]
  prose := [0x245a81e7, 0xda1450eb]

/-- Table 15. -/
def Trailer.Prev : Entry where
  key := .name "Prev"
  kinds := [.integer]
  needs := [.optional, .absentIf (.not (.fact .fileHasEarlierSections)), .direct]
  prose := [0x50a79f99]

/-- Table 15. -/
def Trailer.Root : Entry where
  key := .name "Root"
  kinds := [.dictionary]
  needs := [.required, .indirect]
  refers := [.clause "7.7.2"]
  prose := [0x38e2c4b0]

/-- Table 15. -/
def Trailer.Encrypt : Entry where
  key := .name "Encrypt"
  kinds := [.dictionary]
  needs := [.requiredIf (.fact .documentIsEncrypted), .since ⟨1, 1⟩]
  refers := [.clause "7.6"]
  prose := [0xf267a8af]

/-- Table 15. -/
def Trailer.Info : Entry where
  key := .name "Info"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "14.3.3"]
  prose := [0x45127d23, 0x9d256ce8]

/-- Table 15. -/
def Trailer.ID : Entry where
  key := .name "ID"
  kinds := [.array]
  needs := [.requiredIf (.or (.from ⟨2, 0⟩) (.has "Encrypt")), .optionalIf (.not (.or (.from ⟨2, 0⟩) (.has "Encrypt"))), .since ⟨1, 1⟩]
  items := some { kind := some .byteString, count := some 2 }
  refers := [.clause "14.4"]
  prose := [0x8b59ca3b, 0x9b71178a, 0x6f1e1f4a]

/-- Table 15. -/
def Trailer : Table where
  number := "15"
  clause := "7.5.5"
  entries := [Trailer.Size, Trailer.Prev, Trailer.Root, Trailer.Encrypt, Trailer.Info, Trailer.ID]

/-- Table 16. -/
def ObjectStream.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "ObjStm") }]
  isClosed := true

/-- Table 16. -/
def ObjectStream.N : Entry where
  key := .name "N"
  kinds := [.integer]
  needs := [.required]
  prose := [0x48acdd89]

/-- Table 16. -/
def ObjectStream.First : Entry where
  key := .name "First"
  kinds := [.integer]
  needs := [.required]
  prose := [0xb66438f6]

/-- Table 16. -/
def ObjectStream.Extends : Entry where
  key := .name "Extends"
  kinds := [.stream]
  needs := [.optional]
  prose := [0x72679e9d, 0xcd79b452, 0x673402f2]

/-- Table 16. -/
def ObjectStream : Table where
  number := "16"
  clause := "7.5.7"
  entries := [ObjectStream.Type, ObjectStream.N, ObjectStream.First, ObjectStream.Extends]

/-- Table 17. -/
def CrossReferenceStream.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "XRef") }]
  isClosed := true

/-- Table 17. -/
def CrossReferenceStream.Size : Entry where
  key := .name "Size"
  kinds := [.integer]
  needs := [.required]
  refers := [.table "15"]
  prose := [0x6a495d7f, 0x822199c0]

/-- Table 17. -/
def CrossReferenceStream.Index : Entry where
  key := .name "Index"
  kinds := [.array]
  needs := [.optional]
  default := some (.pair (.integer 0) "Size")
  prose := [0xb16fde97, 0xcca974fa, 0x58b30d6e, 0x6e963f72]

/-- Table 17. -/
def CrossReferenceStream.Prev : Entry where
  key := .name "Prev"
  kinds := [.integer]
  needs := [.requiredIf (.fact .fileHasSeveralCrossReferenceStreams)]
  refers := [.clause "7.5.8.4", .table "15"]
  prose := [0xef8c86ea, 0x5e2b6320, 0x0c551a1c, 0xf3c90697]

/-- Table 17. -/
def CrossReferenceStream.W : Entry where
  key := .name "W"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .integer }
  refers := [.table "18"]
  prose := [0x1e3953aa, 0xa469e2b2, 0xcfaebe39, 0x2b18a2ef, 0xb68dac9e, 0x4fad2043, 0x5e4138ba, 0xfba6ed35]

/-- Table 17. -/
def CrossReferenceStream : Table where
  number := "17"
  clause := "7.5.8.2"
  entries := [CrossReferenceStream.Type, CrossReferenceStream.Size, CrossReferenceStream.Index, CrossReferenceStream.Prev,
    CrossReferenceStream.W]

/-- Table 19. -/
def HybridTrailer.XRefStm : Entry where
  key := .name "XRefStm"
  kinds := [.integer]
  needs := [.optional]
  prose := [0x8500bf3f]

/-- Table 19. -/
def HybridTrailer : Table where
  number := "19"
  clause := "7.5.8.4"
  entries := [HybridTrailer.XRefStm]

/-- Table 20. -/
def Encryption.Filter : Entry where
  key := .name "Filter"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Standard") }]
  prose := [0xe6ad58c9, 0xad93e0cd, 0xfc0d5b3b, 0xf551556b, 0x5921ec73, 0x82335148]

/-- Table 20. -/
def Encryption.SubFilter : Entry where
  key := .name "SubFilter"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 3⟩]
  prose := [0xb46accfe, 0x7c39b476, 0x73aac329]

/-- Table 20. -/
def Encryption.V : Entry where
  key := .name "V"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 0) }, { object := (.integer 1), deprecated := some ⟨2, 0⟩ },
    { object := (.integer 2), since := some ⟨1, 4⟩, deprecated := some ⟨2, 0⟩ },
    { object := (.integer 3), since := some ⟨1, 4⟩, deprecated := some ⟨2, 0⟩ },
    { object := (.integer 4), since := some ⟨1, 5⟩, deprecated := some ⟨2, 0⟩ }, { object := (.integer 5), since := some ⟨2, 0⟩ }]
  refers := [.clause "7.6.3.2", .clause "7.6.3.3"]
  prose := [0x7478150c, 0x881f734d, 0xba471cd2, 0x874f5474, 0xb86095db, 0x33c010fb, 0xd91296e9, 0x3accb3ee, 0xface030c]

/-- Table 20. -/
def Encryption.Length : Entry where
  key := .name "Length"
  kinds := [.integer]
  needs := [.optional, .since ⟨1, 4⟩, .onlyIf (.is "V" [(.integer 2), (.integer 3)]), .deprecated ⟨2, 0⟩]
  default := some (.value (.integer 40))
  prose := [0xc7c608f6, 0xf61527ad]

/-- Table 20. -/
def Encryption.CF : Entry where
  key := .name "CF"
  kinds := [.dictionary]
  needs := [.optional, .onlyIf (.is "V" [(.integer 4), (.integer 5)])]
  refers := [.table "25", .table "26"]
  prose := [0xd4dfc4f0, 0x83900010, 0xc1ff516c, 0x3ee00fe4]

/-- Table 20. -/
def Encryption.StmF : Entry where
  key := .name "StmF"
  kinds := [.name]
  needs := [.optional, .onlyIf (.is "V" [(.integer 4), (.integer 5)])]
  default := some (.value (.name "Identity"))
  refers := [.table "26", .clause "7.5.8", .table "6"]
  prose := [0x0a038b04, 0x1b856403, 0x1eebe760]

/-- Table 20. -/
def Encryption.StrF : Entry where
  key := .name "StrF"
  kinds := [.name]
  needs := [.optional, .onlyIf (.is "V" [(.integer 4), (.integer 5)])]
  default := some (.value (.name "Identity"))
  refers := [.table "26"]
  prose := [0xdb545ea2, 0x1b856403]

/-- Table 20. -/
def Encryption.EFF : Entry where
  key := .name "EFF"
  kinds := [.name]
  needs := [.optional, .onlyIf (.is "V" [(.integer 4), (.integer 5)])]
  refers := [.table "26"]
  prose := [0x9a154e5e, 0x097b79e1, 0xcd8e6d30, 0xf1dab652]

/-- Table 20. -/
def Encryption : Table where
  number := "20"
  clause := "7.6.2"
  entries := [Encryption.Filter, Encryption.SubFilter, Encryption.V, Encryption.Length, Encryption.CF, Encryption.StmF, Encryption.StrF,
    Encryption.EFF]

/-- Table 21. -/
def StandardEncryption.R : Entry where
  key := .name "R"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 2), deprecated := some ⟨2, 0⟩ }, { object := (.integer 3), deprecated := some ⟨2, 0⟩ },
    { object := (.integer 4), deprecated := some ⟨2, 0⟩ }, { object := (.integer 5), since := some ⟨2, 0⟩, deprecated := some ⟨2, 0⟩ },
    { object := (.integer 6), since := some ⟨2, 0⟩ }]
  refers := [.table "20", .table "22"]
  prose := [0x1f56be77, 0xdd439a3e, 0xd55b4fe7, 0x2c0b12f0, 0x8f3f9a88, 0x5307833e, 0x8bd9c6e8]

/-- Table 21. -/
def StandardEncryption.O : Entry where
  key := .name "O"
  kinds := [.byteString]
  needs := [.required]
  refers := [.clause "7.6.4.3", .clause "7.6.4.4"]
  prose := [0xbd2612fb, 0x3fbddb24]

/-- Table 21. -/
def StandardEncryption.U : Entry where
  key := .name "U"
  kinds := [.byteString]
  needs := [.required]
  refers := [.clause "7.6.4.4"]
  prose := [0x4cb97fde, 0x16fe7bf2]

/-- Table 21. -/
def StandardEncryption.OE : Entry where
  key := .name "OE"
  kinds := [.byteString]
  needs := [.requiredIf (.is "R" [(.integer 6)])]
  refers := [.clause "7.6.4.4"]
  prose := [0x4b332b19, 0x16fe7bf2]

/-- Table 21. -/
def StandardEncryption.UE : Entry where
  key := .name "UE"
  kinds := [.byteString]
  needs := [.requiredIf (.is "R" [(.integer 6)])]
  refers := [.clause "7.6.4.4"]
  prose := [0x78ef2e25, 0x16fe7bf2]

/-- Table 21. -/
def StandardEncryption.P : Entry where
  key := .name "P"
  kinds := [.integer]
  needs := [.required]
  refers := [.table "22"]
  prose := [0xdacc591d]

/-- Table 21. -/
def StandardEncryption.Perms : Entry where
  key := .name "Perms"
  kinds := [.byteString]
  needs := [.requiredIf (.is "R" [(.integer 6)])]
  refers := [.clause "7.6.4.4"]
  prose := [0x637b25bd, 0x16fe7bf2]

/-- Table 21. -/
def StandardEncryption.EncryptMetadata : Entry where
  key := .name "EncryptMetadata"
  kinds := [.boolean]
  needs := [.optional, .onlyIf (.is "V" [(.integer 4), (.integer 5)])]
  default := some (.value (.boolean true))
  refers := [.clause "14.3.2"]
  prose := [0x74ec0000]

/-- Table 21. -/
def StandardEncryption : Table where
  number := "21"
  clause := "7.6.4.2"
  entries := [StandardEncryption.R, StandardEncryption.O, StandardEncryption.U, StandardEncryption.OE, StandardEncryption.UE,
    StandardEncryption.P, StandardEncryption.Perms, StandardEncryption.EncryptMetadata]

/-- Table 23. -/
def PublicKeyEncryption.Recipients : Entry where
  key := .name "Recipients"
  kinds := [.array]
  needs := [.requiredIf (.is "SubFilter" [(.name "adbe.pkcs7.s3"), (.name "adbe.pkcs7.s4")]), .since ⟨1, 3⟩]
  items := some { kind := some .byteString }
  refers := [.table "24", .table "27"]
  prose := [0xcc20349f, 0xb22cc648, 0x5d6cdadd, 0x9bab0d16]

/-- Table 23. -/
def PublicKeyEncryption : Table where
  number := "23"
  clause := "7.6.5.2"
  entries := [PublicKeyEncryption.Recipients]

/-- Table 25. -/
def CryptFilter.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "CryptFilter") }]
  isClosed := true

/-- Table 25. -/
def CryptFilter.CFM : Entry where
  key := .name "CFM"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "None") }, { object := (.name "V2"), deprecated := some ⟨2, 0⟩ },
    { object := (.name "AESV2"), since := some ⟨1, 6⟩, deprecated := some ⟨2, 0⟩ }, { object := (.name "AESV3"), since := some ⟨2, 0⟩ }]
  default := some (.value (.name "None"))
  refers := [.clause "7.6.3.2", .clause "7.6.3.3"]
  prose := [0x20e6437e, 0x5e14cc9a, 0x96f6d2aa, 0x2fd16c67, 0xa54e3f09, 0xc58c17ea, 0x5b1f3e8c, 0x55163889, 0xee983cbc, 0x6730a2e8,
    0x82ae6b5e, 0x8addde14]

/-- Table 25. -/
def CryptFilter.AuthEvent : Entry where
  key := .name "AuthEvent"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "DocOpen") }, { object := (.name "EFOpen") }]
  isClosed := true
  default := some (.value (.name "DocOpen"))
  refers := [.table "20"]
  prose := [0x7180e247, 0x1a34c43d, 0xf86962bf, 0xe6c510e0, 0xe0af8b3a]

/-- Table 25. -/
def CryptFilter.Length : Entry where
  key := .name "Length"
  kinds := [.integer]
  needs := [.required, .deprecated ⟨2, 0⟩]
  prose := [0x69f85f5b, 0x0a7ae6c0, 0xe9b99a3d, 0x4a6d527f, 0x8bef62ae]

/-- Table 25. -/
def CryptFilter : Table where
  number := "25"
  clause := "7.6.6"
  entries := [CryptFilter.Type, CryptFilter.CFM, CryptFilter.AuthEvent, CryptFilter.Length]

/-- Table 27. -/
def PublicKeyCryptFilter.Recipients : Entry where
  key := .name "Recipients"
  kinds := [.byteString, .array]
  needs := [.required]
  refers := [.clause "7.6.5.3", .table "24", .table "14"]
  prose := [0x52fa2f5b, 0xf3704580, 0x6231a3f3, 0x43a2525f, 0x64c23b80, 0xa67a5d91]

/-- Table 27. -/
def PublicKeyCryptFilter.EncryptMetadata : Entry where
  key := .name "EncryptMetadata"
  kinds := [.boolean]
  needs := [.optional, .onlyIf (.fact .isStreamFilter)]
  default := some (.value (.boolean true))
  refers := [.clause "14.3.2"]
  prose := [0x74ec0000, 0x52587631, 0xc614ea79]

/-- Table 27. -/
def PublicKeyCryptFilter : Table where
  number := "27"
  clause := "7.6.6"
  entries := [PublicKeyCryptFilter.Recipients, PublicKeyCryptFilter.EncryptMetadata]

/-- Table 28. -/
def EncryptedPayload.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "EncryptedPayload") }]
  isClosed := true

/-- Table 28. -/
def EncryptedPayload.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  prose := [0xdab6b98c, 0x82478e31]

/-- Table 28. -/
def EncryptedPayload.Version : Entry where
  key := .name "Version"
  kinds := [.name]
  needs := [.optional]
  prose := [0x931afac5]

/-- Table 28. -/
def EncryptedPayload : Table where
  number := "28"
  clause := "7.6.7"
  entries := [EncryptedPayload.Type, EncryptedPayload.Subtype, EncryptedPayload.Version]

/-- Table 29. -/
def Catalog.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Catalog") }]
  isClosed := true

/-- Table 29. -/
def Catalog.Version : Entry where
  key := .name "Version"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "7.5.2", .clause "7.5.6"]
  prose := [0x0142ffd0, 0x9184ec25, 0x255d55ff, 0x539d6eeb]

/-- Table 29. -/
def Catalog.Extensions : Entry where
  key := .name "Extensions"
  kinds := [.dictionary]
  needs := [.optional, .direct, .since ⟨1, 7⟩]
  refers := [.clause "7.12"]
  prose := [0x437e26d1, 0x7d3a2c08]

/-- Table 29. -/
def Catalog.Pages : Entry where
  key := .name "Pages"
  kinds := [.dictionary]
  needs := [.required, .indirect]
  refers := [.clause "7.7.3"]
  prose := [0xa7455345]

/-- Table 29. -/
def Catalog.PageLabels : Entry where
  key := .name "PageLabels"
  kinds := [.numberTree]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "7.9.7", .clause "12.4.2"]
  prose := [0x80ed086f, 0x7fd1071e, 0xd3576fca, 0x5be2f15a]

/-- Table 29. -/
def Catalog.Names : Entry where
  key := .name "Names"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.clause "7.7.4", .clause "7.6.7"]
  prose := [0xa896e093, 0xcaf357f1]

/-- Table 29. -/
def Catalog.Dests : Entry where
  key := .name "Dests"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 1⟩]
  refers := [.clause "12.3.2.4"]
  prose := [0x13bce091]

/-- Table 29. -/
def Catalog.ViewerPreferences : Entry where
  key := .name "ViewerPreferences"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.clause "12.2"]
  prose := [0x49a709b0, 0xf063ced6]

/-- Table 29. -/
def Catalog.PageLayout : Entry where
  key := .name "PageLayout"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "SinglePage") }, { object := (.name "OneColumn") }, { object := (.name "TwoColumnLeft") },
    { object := (.name "TwoColumnRight") }, { object := (.name "TwoPageLeft"), since := some ⟨1, 5⟩ },
    { object := (.name "TwoPageRight"), since := some ⟨1, 5⟩ }]
  default := some (.value (.name "SinglePage"))
  prose := [0x673b1fc5, 0x8f831145, 0x7529665d, 0xa06715e1, 0x4deb245d, 0xf702b5ef, 0xfb37ff5e]

/-- Table 29. -/
def Catalog.PageMode : Entry where
  key := .name "PageMode"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "UseNone") }, { object := (.name "UseOutlines") }, { object := (.name "UseThumbs") },
    { object := (.name "FullScreen") }, { object := (.name "UseOC"), since := some ⟨1, 5⟩ },
    { object := (.name "UseAttachments"), since := some ⟨1, 6⟩ }]
  default := some (.value (.name "UseNone"))
  prose := [0xd9fd9074, 0x66b4ca2e, 0x77ba9d3d, 0xc19e469a, 0x28df8f4f, 0x93b08341, 0x3c5a796a]

/-- Table 29. -/
def Catalog.Outlines : Entry where
  key := .name "Outlines"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "12.3.3"]
  prose := [0x93d3bb12]

/-- Table 29. -/
def Catalog.Threads : Entry where
  key := .name "Threads"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 1⟩]
  items := some { kind := some .dictionary }
  refers := [.clause "12.4.3"]
  prose := [0x7bd01fa4]

/-- Table 29. -/
def Catalog.OpenAction : Entry where
  key := .name "OpenAction"
  kinds := [.dictionary, .array]
  needs := [.optional, .since ⟨1, 1⟩]
  refers := [.clause "12.3.2", .clause "12.6.2"]
  prose := [0x0779e66f, 0x8b237f79, 0xbfa4b318]

/-- Table 29. -/
def Catalog.AA : Entry where
  key := .name "AA"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.clause "12.6.3"]
  prose := [0xd4552513]

/-- Table 29. -/
def Catalog.URI : Entry where
  key := .name "URI"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 1⟩]
  refers := [.clause "12.6.4.8"]
  prose := [0x8d97fdb4]

/-- Table 29. -/
def Catalog.AcroForm : Entry where
  key := .name "AcroForm"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.clause "12.7.3"]
  prose := [0x6490d93e]

/-- Table 29. -/
def Catalog.Metadata : Entry where
  key := .name "Metadata"
  kinds := [.stream]
  needs := [.optional, .since ⟨1, 4⟩, .indirect]
  refers := [.clause "14.3.2"]
  prose := [0x47472a79]

/-- Table 29. -/
def Catalog.StructTreeRoot : Entry where
  key := .name "StructTreeRoot"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩, .indirect]
  refers := [.clause "14.7.2"]
  prose := [0x4c7bde33]

/-- Table 29. -/
def Catalog.MarkInfo : Entry where
  key := .name "MarkInfo"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "14.7"]
  prose := [0xb4789340]

/-- Table 29. -/
def Catalog.Lang : Entry where
  key := .name "Lang"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "14.9.2"]
  prose := [0x0754c1a7, 0xddd11856]

/-- Table 29. -/
def Catalog.SpiderInfo : Entry where
  key := .name "SpiderInfo"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩, .deprecated ⟨2, 0⟩]
  refers := [.clause "14.10.2"]
  prose := [0xf2dd1981]

/-- Table 29. -/
def Catalog.OutputIntents : Entry where
  key := .name "OutputIntents"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 4⟩]
  items := some { kind := some .dictionary }
  refers := [.clause "14.11.5"]
  prose := [0xd5663212]

/-- Table 29. -/
def Catalog.PieceInfo : Entry where
  key := .name "PieceInfo"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "14.5"]
  prose := [0x8ed54d9d]

/-- Table 29. -/
def Catalog.OCProperties : Entry where
  key := .name "OCProperties"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 5⟩, .requiredIf (.fact .documentHasOptionalContent)]
  refers := [.clause "8.11.4"]
  prose := [0x796ba3ae]

/-- Table 29. -/
def Catalog.Perms : Entry where
  key := .name "Perms"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 5⟩]
  refers := [.clause "12.8.6"]
  prose := [0x6d0c89ca, 0x15fd142b]

/-- Table 29. -/
def Catalog.Legal : Entry where
  key := .name "Legal"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 5⟩]
  refers := [.clause "12.8.7"]
  prose := [0x81be316e]

/-- Table 29. -/
def Catalog.Requirements : Entry where
  key := .name "Requirements"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 7⟩]
  items := some { kind := some .dictionary }
  refers := [.clause "12.11"]
  prose := [0x7ff6e910, 0xf3c26177]

/-- Table 29. -/
def Catalog.Collection : Entry where
  key := .name "Collection"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 7⟩]
  refers := [.clause "12.3.5", .clause "7.6.7"]
  prose := [0xcbe9d034, 0x1e745cd9, 0xaeb399ae, 0xf230cc43]

/-- Table 29. -/
def Catalog.NeedsRendering : Entry where
  key := .name "NeedsRendering"
  kinds := [.boolean]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  default := some (.value (.boolean false))
  prose := [0x163e7cfa, 0x82e88a40, 0x6ab3d224]

/-- Table 29. -/
def Catalog.DSS : Entry where
  key := .name "DSS"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "12.8.4.3"]
  prose := [0x64cdba92, 0x4431e154]

/-- Table 29. -/
def Catalog.AF : Entry where
  key := .name "AF"
  kinds := [(.arrayOf .dictionary)]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary, isNonEmpty := true }
  refers := [.clause "7.11.3", .clause "14.13", .clause "14.13.3", .clause "7.6.7"]
  prose := [0xa7a9c65f, 0x2cbb47b1, 0x0c116cec]

/-- Table 29. -/
def Catalog.DPartRoot : Entry where
  key := .name "DPartRoot"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩, .indirect]
  refers := [.clause "14.12"]
  prose := [0xe4e63c70, 0xdb0b22d1]

/-- Table 29. -/
def Catalog : Table where
  number := "29"
  clause := "7.7.2"
  entries := [Catalog.Type, Catalog.Version, Catalog.Extensions, Catalog.Pages, Catalog.PageLabels, Catalog.Names, Catalog.Dests,
    Catalog.ViewerPreferences, Catalog.PageLayout, Catalog.PageMode, Catalog.Outlines, Catalog.Threads, Catalog.OpenAction, Catalog.AA,
    Catalog.URI, Catalog.AcroForm, Catalog.Metadata, Catalog.StructTreeRoot, Catalog.MarkInfo, Catalog.Lang, Catalog.SpiderInfo,
    Catalog.OutputIntents, Catalog.PieceInfo, Catalog.OCProperties, Catalog.Perms, Catalog.Legal, Catalog.Requirements, Catalog.Collection,
    Catalog.NeedsRendering, Catalog.DSS, Catalog.AF, Catalog.DPartRoot]

/-- Table 30. -/
def PageTreeNode.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Pages") }]
  isClosed := true

/-- Table 30. -/
def PageTreeNode.Parent : Entry where
  key := .name "Parent"
  kinds := [.dictionary]
  needs := [.requiredIf (.not (.fact .isRoot)), .absentIf (.fact .isRoot), .indirect]
  prose := [0x3e95462a]

/-- Table 30. -/
def PageTreeNode.Kids : Entry where
  key := .name "Kids"
  kinds := [.array]
  needs := [.required]
  items := some { areIndirect := true }
  prose := [0x2db4529c, 0xc9108e40, 0x3221452f]

/-- Table 30. -/
def PageTreeNode.Count : Entry where
  key := .name "Count"
  kinds := [.integer]
  needs := [.required]
  prose := [0x06e62ad2, 0x15153465]

/-- Table 30. -/
def PageTreeNode : Table where
  number := "30"
  clause := "7.7.3.2"
  entries := [PageTreeNode.Type, PageTreeNode.Parent, PageTreeNode.Kids, PageTreeNode.Count]

/-- Table 31. -/
def Page.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Page") }, { object := (.name "Template") }]
  isClosed := true
  refers := [.clause "12.7.7"]

/-- Table 31. -/
def Page.Parent : Entry where
  key := .name "Parent"
  kinds := [.dictionary]
  needs := [.requiredIf (.not (.is "Type" [(.name "Template")])), .indirect, .absentIf (.is "Type" [(.name "Template")])]
  prose := [0x3567d51e, 0xa3fc6493]

/-- Table 31. -/
def Page.LastModified : Entry where
  key := .name "LastModified"
  kinds := [.date]
  needs := [.requiredIf (.has "PieceInfo"), .optionalIf (.lacks "PieceInfo"), .since ⟨1, 3⟩]
  refers := [.clause "7.9.4", .clause "14.5"]
  prose := [0x4b22c876, 0x0b142ebb]

/-- Table 31. -/
def Page.Resources : Entry where
  key := .name "Resources"
  kinds := [.dictionary]
  needs := [.required, .inheritable]
  refers := [.clause "7.8.3"]
  prose := [0x2e480e1d, 0x824b68e1, 0xca03ceb6]

/-- Table 31. -/
def Page.MediaBox : Entry where
  key := .name "MediaBox"
  kinds := [.rectangle]
  needs := [.required, .inheritable]
  refers := [.clause "7.9.5", .clause "14.11.2"]
  prose := [0xd272c0bc]

/-- Table 31. -/
def Page.CropBox : Entry where
  key := .name "CropBox"
  kinds := [.rectangle]
  needs := [.optional, .inheritable]
  default := some (.entry "MediaBox")
  refers := [.clause "14.11.2"]
  prose := [0xb1e74265, 0x0a000429]

/-- Table 31. -/
def Page.BleedBox : Entry where
  key := .name "BleedBox"
  kinds := [.rectangle]
  needs := [.optional, .since ⟨1, 3⟩]
  default := some (.entry "CropBox")
  refers := [.clause "14.11.2"]
  prose := [0x07bb76c0]

/-- Table 31. -/
def Page.TrimBox : Entry where
  key := .name "TrimBox"
  kinds := [.rectangle]
  needs := [.optional, .since ⟨1, 3⟩]
  default := some (.entry "CropBox")
  refers := [.clause "14.11.2"]
  prose := [0x34009f3e]

/-- Table 31. -/
def Page.ArtBox : Entry where
  key := .name "ArtBox"
  kinds := [.rectangle]
  needs := [.optional, .since ⟨1, 3⟩]
  default := some (.entry "CropBox")
  refers := [.clause "14.11.2"]
  prose := [0xfe974060]

/-- Table 31. -/
def Page.BoxColorInfo : Entry where
  key := .name "BoxColorInfo"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "14.11.2.2"]
  prose := [0xef8cee8f, 0xa33aceed]

/-- Table 31. -/
def Page.Contents : Entry where
  key := .name "Contents"
  kinds := [.stream, .array]
  needs := [.optional]
  refers := [.clause "7.8.2", .clause "7.2"]
  prose := [0x13cdda3c, 0x0d485dd8, 0x45308066, 0x175f8429, 0x8433a04a, 0x81090b29, 0x9ee9310f, 0x639bf629]

/-- Table 31. -/
def Page.Rotate : Entry where
  key := .name "Rotate"
  kinds := [.integer]
  needs := [.optional, .inheritable]
  default := some (.value (.integer 0))
  prose := [0x73b2c44e, 0xcfa0255c]

/-- Table 31. -/
def Page.Group : Entry where
  key := .name "Group"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "11.4.7", .clause "11.6.6"]
  prose := [0xb351c942]

/-- Table 31. -/
def Page.Thumb : Entry where
  key := .name "Thumb"
  kinds := [.stream]
  needs := [.optional]
  refers := [.clause "12.3.4"]
  prose := [0x08716d9e]

/-- Table 31. -/
def Page.B : Entry where
  key := .name "B"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 1⟩, .recommendedIf (.fact .pageHasArticleBeads), .absentIf (.is "Type" [(.name "Template")])]
  items := some { areIndirect := true }
  refers := [.clause "12.4.3"]
  prose := [0x209d5fa2, 0xd9ab8749, 0xdf54efaa]

/-- Table 31. -/
def Page.Dur : Entry where
  key := .name "Dur"
  kinds := [.number]
  needs := [.optional, .since ⟨1, 1⟩]
  refers := [.clause "12.4.4"]
  prose := [0x9c002aaf, 0x86e52e62]

/-- Table 31. -/
def Page.Trans : Entry where
  key := .name "Trans"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 1⟩]
  refers := [.clause "12.4.4"]
  prose := [0x201d28da]

/-- Table 31. -/
def Page.Annots : Entry where
  key := .name "Annots"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .dictionary, areIndirect := true }
  refers := [.clause "12.5"]
  prose := [0x14494498]

/-- Table 31. -/
def Page.AA : Entry where
  key := .name "AA"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.clause "12.6.3"]
  prose := [0x9e2183fb, 0x044fc9bc]

/-- Table 31. -/
def Page.Metadata : Entry where
  key := .name "Metadata"
  kinds := [.stream]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "14.3.2"]
  prose := [0xc8178fe9]

/-- Table 31. -/
def Page.PieceInfo : Entry where
  key := .name "PieceInfo"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "14.5"]
  prose := [0x70d655a3]

/-- Table 31. -/
def Page.StructParents : Entry where
  key := .name "StructParents"
  kinds := [.integer]
  needs := [.requiredIf (.fact .contentHasStructuralItems), .since ⟨1, 3⟩]
  refers := [.clause "14.7.5.4"]
  prose := [0xfebb11e7]

/-- Table 31. -/
def Page.ID : Entry where
  key := .name "ID"
  kinds := [.byteString]
  needs := [.optional, .since ⟨1, 3⟩, .deprecated ⟨2, 0⟩]
  refers := [.clause "14.10.6"]
  prose := [0xe5d998a3]

/-- Table 31. -/
def Page.PZ : Entry where
  key := .name "PZ"
  kinds := [.number]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "14.10.6"]
  prose := [0x9d60d89a]

/-- Table 31. -/
def Page.SeparationInfo : Entry where
  key := .name "SeparationInfo"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "14.11.4"]
  prose := [0x4ff5a76a]

/-- Table 31. -/
def Page.Tabs : Entry where
  key := .name "Tabs"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 5⟩]
  values := [{ object := (.name "R") }, { object := (.name "C") }, { object := (.name "S") },
    { object := (.name "A"), since := some ⟨2, 0⟩ }, { object := (.name "W"), since := some ⟨2, 0⟩ }]
  isClosed := true
  refers := [.clause "12.5", .table "31"]
  prose := [0x8cea4ccb, 0xdcb509e4, 0xfc78dea0, 0x5ad4b9d3, 0xe73dbbe2]

/-- Table 31. -/
def Page.TemplateInstantiated : Entry where
  key := .name "TemplateInstantiated"
  kinds := [.name]
  needs := [.requiredIf (.fact .pageIsFromTemplate), .since ⟨1, 5⟩]
  refers := [.clause "12.7.7"]
  prose := [0xb41d3ed3]

/-- Table 31. -/
def Page.PresSteps : Entry where
  key := .name "PresSteps"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 5⟩]
  refers := [.clause "12.4.4.2"]
  prose := [0xbcb10dfa]

/-- Table 31. -/
def Page.UserUnit : Entry where
  key := .name "UserUnit"
  kinds := [.number]
  needs := [.optional, .since ⟨1, 6⟩]
  default := some (.value (.real 1.0))
  prose := [0x21c595e7, 0x863fa783, 0x227c7312]

/-- Table 31. -/
def Page.VP : Entry where
  key := .name "VP"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 6⟩]
  items := some { kind := some .dictionary }
  refers := [.table "265"]
  prose := [0xd94a5ef8]

/-- Table 31. -/
def Page.AF : Entry where
  key := .name "AF"
  kinds := [(.arrayOf .dictionary)]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary, isNonEmpty := true }
  refers := [.clause "7.11.3", .clause "14.13", .clause "14.13.8"]
  prose := [0x57ff5e84, 0xc3dac5c8]

/-- Table 31. -/
def Page.OutputIntents : Entry where
  key := .name "OutputIntents"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary }
  refers := [.clause "14.11.5"]
  prose := [0xaa2e1bd7]

/-- Table 31. -/
def Page.DPart : Entry where
  key := .name "DPart"
  kinds := [.dictionary]
  needs := [.requiredIf (.fact .pageIsInDocumentPart), .absentIf (.not (.fact .pageIsInDocumentPart)), .since ⟨2, 0⟩, .indirect]
  refers := [.clause "14.12.3"]
  prose := [0xf3539fd9]

/-- Table 31. -/
def Page : Table where
  number := "31"
  clause := "7.7.3.3"
  entries := [Page.Type, Page.Parent, Page.LastModified, Page.Resources, Page.MediaBox, Page.CropBox, Page.BleedBox, Page.TrimBox,
    Page.ArtBox, Page.BoxColorInfo, Page.Contents, Page.Rotate, Page.Group, Page.Thumb, Page.B, Page.Dur, Page.Trans, Page.Annots, Page.AA,
    Page.Metadata, Page.PieceInfo, Page.StructParents, Page.ID, Page.PZ, Page.SeparationInfo, Page.Tabs, Page.TemplateInstantiated,
    Page.PresSteps, Page.UserUnit, Page.VP, Page.AF, Page.OutputIntents, Page.DPart]

/-- Table 32. -/
def NameDictionary.Dests : Entry where
  key := .name "Dests"
  kinds := [.nameTree]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.clause "12.3.2.4"]
  prose := [0xa232789a]

/-- Table 32. -/
def NameDictionary.AP : Entry where
  key := .name "AP"
  kinds := [.nameTree]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "12.5.5"]
  prose := [0xa8443a59]

/-- Table 32. -/
def NameDictionary.JavaScript : Entry where
  key := .name "JavaScript"
  kinds := [.nameTree]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "12.6.4.17"]
  prose := [0xc81378ff]

/-- Table 32. -/
def NameDictionary.Pages : Entry where
  key := .name "Pages"
  kinds := [.nameTree]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "12.7.7"]
  prose := [0x2955bfe7]

/-- Table 32. -/
def NameDictionary.Templates : Entry where
  key := .name "Templates"
  kinds := [.nameTree]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "12.7.7"]
  prose := [0xaf7f605a]

/-- Table 32. -/
def NameDictionary.IDS : Entry where
  key := .name "IDS"
  kinds := [.nameTree]
  needs := [.optional, .since ⟨1, 3⟩, .deprecated ⟨2, 0⟩]
  refers := [.clause "14.10.4"]
  prose := [0x9205c4d3, 0x17f36534]

/-- Table 32. -/
def NameDictionary.URLS : Entry where
  key := .name "URLS"
  kinds := [.nameTree]
  needs := [.optional, .since ⟨1, 3⟩, .deprecated ⟨2, 0⟩]
  refers := [.clause "14.10.4"]
  prose := [0xa8512fce, 0x4ddf7d2d]

/-- Table 32. -/
def NameDictionary.EmbeddedFiles : Entry where
  key := .name "EmbeddedFiles"
  kinds := [.nameTree]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "7.11.4", .clause "7.6.7"]
  prose := [0x8dc1726a, 0x8380c754, 0x7126175b, 0xa3f46515, 0xdec90e0d]

/-- Table 32. -/
def NameDictionary.AlternatePresentations : Entry where
  key := .name "AlternatePresentations"
  kinds := [.nameTree]
  needs := [.optional, .since ⟨1, 4⟩, .deprecated ⟨2, 0⟩]
  refers := [.clause "13.5"]
  prose := [0x49a24e01]

/-- Table 32. -/
def NameDictionary.Renditions : Entry where
  key := .name "Renditions"
  kinds := [.nameTree]
  needs := [.optional, .since ⟨1, 5⟩]
  refers := [.clause "13.2.3"]
  prose := [0x1fce8f55]

/-- Table 32. -/
def NameDictionary : Table where
  number := "32"
  clause := "7.7.4"
  entries := [NameDictionary.Dests, NameDictionary.AP, NameDictionary.JavaScript, NameDictionary.Pages, NameDictionary.Templates,
    NameDictionary.IDS, NameDictionary.URLS, NameDictionary.EmbeddedFiles, NameDictionary.AlternatePresentations, NameDictionary.Renditions]

/-- Table 34. -/
def Resources.ExtGState : Entry where
  key := .name "ExtGState"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "8.4.5"]
  prose := [0x0ab6f926]

/-- Table 34. -/
def Resources.ColorSpace : Entry where
  key := .name "ColorSpace"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "8.6"]
  prose := [0xd55189fb]

/-- Table 34. -/
def Resources.Pattern : Entry where
  key := .name "Pattern"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "8.7"]
  prose := [0x54c5e101]

/-- Table 34. -/
def Resources.Shading : Entry where
  key := .name "Shading"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "8.7.4.3"]
  prose := [0x69f7ac34]

/-- Table 34. -/
def Resources.XObject : Entry where
  key := .name "XObject"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "8.8"]
  prose := [0xaeedf2d6]

/-- Table 34. -/
def Resources.Font : Entry where
  key := .name "Font"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0xc0f98746]

/-- Table 34. -/
def Resources.ProcSet : Entry where
  key := .name "ProcSet"
  kinds := [.array]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  refers := [.clause "14.2"]
  prose := [0x6a63fd5c]

/-- Table 34. -/
def Resources.Properties : Entry where
  key := .name "Properties"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.clause "14.6.2"]
  prose := [0x5955140b]

/-- Table 34. -/
def Resources : Table where
  number := "34"
  clause := "7.8.3"
  entries := [Resources.ExtGState, Resources.ColorSpace, Resources.Pattern, Resources.Shading, Resources.XObject, Resources.Font,
    Resources.ProcSet, Resources.Properties]

/-- Table 36. -/
def NameTreeNode.Kids : Entry where
  key := .name "Kids"
  kinds := [.array]
  needs := [.onlyIf (.not (.fact .isLeaf)), .requiredIf (.fact .isIntermediate), .requiredIf (.and (.fact .isRoot) (.lacks "Names")),
    .absentIf (.and (.fact .isRoot) (.has "Names"))]
  items := some { areIndirect := true }
  prose := [0x1931a651, 0x9efe6b6e]

/-- Table 36. -/
def NameTreeNode.Names : Entry where
  key := .name "Names"
  kinds := [.array]
  needs := [.onlyIf (.not (.fact .isIntermediate)), .requiredIf (.fact .isLeaf), .requiredIf (.and (.fact .isRoot) (.lacks "Kids")),
    .absentIf (.and (.fact .isRoot) (.has "Kids"))]
  prose := [0x51759cde, 0x91b617ba, 0x9bcfd1fb, 0xe0643991, 0x6a197d00]

/-- Table 36. -/
def NameTreeNode.Limits : Entry where
  key := .name "Limits"
  kinds := [.array]
  needs := [.requiredIf (.not (.fact .isRoot)), .absentIf (.fact .isRoot)]
  items := some { kind := some .string, count := some 2 }
  prose := [0x7d2ed0f8]

/-- Table 36. -/
def NameTreeNode : Table where
  number := "36"
  clause := "7.9.6"
  entries := [NameTreeNode.Kids, NameTreeNode.Names, NameTreeNode.Limits]

/-- Table 37. -/
def NumberTreeNode.Kids : Entry where
  key := .name "Kids"
  kinds := [.array]
  needs := [.onlyIf (.not (.fact .isLeaf)), .requiredIf (.fact .isIntermediate), .requiredIf (.and (.fact .isRoot) (.lacks "Nums")),
    .absentIf (.and (.fact .isRoot) (.has "Nums"))]
  items := some { areIndirect := true }
  prose := [0x1931a651, 0x9efe6b6e]

/-- Table 37. -/
def NumberTreeNode.Nums : Entry where
  key := .name "Nums"
  kinds := [.array]
  needs := [.onlyIf (.not (.fact .isIntermediate)), .requiredIf (.fact .isLeaf), .requiredIf (.and (.fact .isRoot) (.lacks "Kids")),
    .absentIf (.and (.fact .isRoot) (.has "Kids"))]
  refers := [.clause "7.9.6"]
  prose := [0x69fd846f, 0x91b617ba, 0x1b4d7ee1, 0x290de841, 0x6a197d00]

/-- Table 37. -/
def NumberTreeNode.Limits : Entry where
  key := .name "Limits"
  kinds := [.array]
  needs := [.requiredIf (.not (.fact .isRoot)), .absentIf (.fact .isRoot)]
  items := some { kind := some .integer, count := some 2 }
  prose := [0xc180ae2c]

/-- Table 37. -/
def NumberTreeNode : Table where
  number := "37"
  clause := "7.9.7"
  entries := [NumberTreeNode.Kids, NumberTreeNode.Nums, NumberTreeNode.Limits]

/-- Table 38. -/
def Function.FunctionType : Entry where
  key := .name "FunctionType"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 0) }, { object := (.integer 2) }, { object := (.integer 3) }, { object := (.integer 4) }]
  prose := [0x8a5d0772, 0xff01735f, 0x7340a6be, 0x7042b59d, 0x55af6a86]

/-- Table 38. -/
def Function.Domain : Entry where
  key := .name "Domain"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .number, multipleOf := 2 }
  prose := [0xf86ceee2, 0x4336cd1e, 0xf7ea5968]

/-- Table 38. -/
def Function.Range : Entry where
  key := .name "Range"
  kinds := [.array]
  needs := [.requiredIf (.is "FunctionType" [.integer 0, .integer 4]), .optionalIf (.not (.is "FunctionType" [.integer 0, .integer 4])),
    .seeText]
  items := some { kind := some .number, multipleOf := 2 }
  prose := [0x42a87137, 0xa60ae7d4, 0xc51d19be, 0xb8753dd5]

/-- Table 38. -/
def Function : Table where
  number := "38"
  clause := "7.10.1"
  entries := [Function.FunctionType, Function.Domain, Function.Range]

/-- Table 39. -/
def SampledFunction.Size : Entry where
  key := .name "Size"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .integer }
  prose := [0x616ab5e9]

/-- Table 39. -/
def SampledFunction.BitsPerSample : Entry where
  key := .name "BitsPerSample"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 4) }, { object := (.integer 8) },
    { object := (.integer 12) }, { object := (.integer 16) }, { object := (.integer 24) }, { object := (.integer 32) }]
  isClosed := true
  prose := [0xc3f381dd, 0x2dc382fb]

/-- Table 39. -/
def SampledFunction.Order : Entry where
  key := .name "Order"
  kinds := [.integer]
  needs := [.optional]
  values := [{ object := (.integer 1) }, { object := (.integer 3) }]
  isClosed := true
  default := some (.value (.integer 1))
  prose := [0xf32e0a26, 0xf3eed095]

/-- Table 39. -/
def SampledFunction.Encode : Entry where
  key := .name "Encode"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, multipleOf := 2 }
  prose := [0x605a9491, 0x33bdf11c]

/-- Table 39. -/
def SampledFunction.Decode : Entry where
  key := .name "Decode"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, multipleOf := 2 }
  default := some (.entry "Range")
  prose := [0x866e2ad0]

/-- Table 39. -/
def SampledFunction.streamEntries : Entry where
  key := .every .streamEntries
  kinds := [.any]
  needs := [.optional]
  refers := [.table "5"]
  prose := [0x460e4229]

/-- Table 39. -/
def SampledFunction : Table where
  number := "39"
  clause := "7.10.2"
  entries := [SampledFunction.Size, SampledFunction.BitsPerSample, SampledFunction.Order, SampledFunction.Encode, SampledFunction.Decode,
    SampledFunction.streamEntries]

/-- Table 40. -/
def ExponentialFunction.C0 : Entry where
  key := .name "C0"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number }
  default := some (.value (.array [(.real 0.0)]))
  prose := [0x76619346]

/-- Table 40. -/
def ExponentialFunction.C1 : Entry where
  key := .name "C1"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number }
  default := some (.value (.array [(.real 1.0)]))
  prose := [0xa1986cc7]

/-- Table 40. -/
def ExponentialFunction.N : Entry where
  key := .name "N"
  kinds := [.number]
  needs := [.required]
  prose := [0x683e163d, 0x5d81a31a]

/-- Table 40. -/
def ExponentialFunction : Table where
  number := "40"
  clause := "7.10.3"
  entries := [ExponentialFunction.C0, ExponentialFunction.C1, ExponentialFunction.N]

/-- Table 41. -/
def StitchingFunction.Functions : Entry where
  key := .name "Functions"
  kinds := [.array]
  needs := [.required]
  prose := [0x9c54e208, 0xad1210c8]

/-- Table 41. -/
def StitchingFunction.Bounds : Entry where
  key := .name "Bounds"
  kinds := [.array]
  needs := [.required]
  prose := [0xa2ca1d83, 0x9c835758]

/-- Table 41. -/
def StitchingFunction.Encode : Entry where
  key := .name "Encode"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .number, multipleOf := 2 }
  prose := [0xfaf607ed]

/-- Table 41. -/
def StitchingFunction : Table where
  number := "41"
  clause := "7.10.4"
  entries := [StitchingFunction.Functions, StitchingFunction.Bounds, StitchingFunction.Encode]

/-- Table 43. -/
def FileSpecification.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.requiredIf (.hasAny ["EF", "EP", "RF"]), .recommended, .since ⟨1, 3⟩]
  values := [{ object := (.name "Filespec") }]
  isClosed := true

/-- Table 43. -/
def FileSpecification.FS : Entry where
  key := .name "FS"
  kinds := [.name]
  needs := [.optional]
  refers := [.clause "7.11.5"]
  prose := [0xede4ba4b, 0x853beb27, 0xa0347741, 0xe611e150]

/-- Table 43. -/
def FileSpecification.F : Entry where
  key := .name "F"
  kinds := [.string]
  needs := [.requiredIf (.lacksAll ["DOS", "Mac", "Unix"]), .amended "UF" ⟨1, 7⟩]
  refers := [.clause "7.11.2", .clause "7.11.5", .clause "7.6.7"]
  prose := [0xf7dff231, 0x148bb28a, 0xb8e78705, 0x663e4bb1, 0xebbd19a3, 0xa3f46515, 0xaa18c4c8, 0x7fcbbaa0]

/-- Table 43. -/
def FileSpecification.UF : Entry where
  key := .name "UF"
  kinds := [.textString]
  needs := [.optional, .recommendedIf (.has "F"), .since ⟨1, 7⟩]
  refers := [.clause "7.11.2", .clause "7.9.2.2", .clause "7.6.7"]
  prose := [0x1a2f030f, 0x1db9512a, 0xdedd84d9, 0x663e4bb1, 0xd39b8c43, 0xa3f46515]

/-- Table 43. -/
def FileSpecification.DOS : Entry where
  key := .name "DOS"
  kinds := [.byteString]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  refers := [.clause "7.11.2"]
  prose := [0x3931a854]

/-- Table 43. -/
def FileSpecification.Mac : Entry where
  key := .name "Mac"
  kinds := [.byteString]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  refers := [.clause "7.11.2"]
  prose := [0x3a6459cb]

/-- Table 43. -/
def FileSpecification.Unix : Entry where
  key := .name "Unix"
  kinds := [.byteString]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  refers := [.clause "7.11.2"]
  prose := [0x99aa31d3]

/-- Table 43. -/
def FileSpecification.ID : Entry where
  key := .name "ID"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .byteString, count := some 2 }
  refers := [.clause "14.4"]
  prose := [0x86e9e224]

/-- Table 43. -/
def FileSpecification.V : Entry where
  key := .name "V"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 2⟩]
  default := some (.value (.boolean false))
  prose := [0x9c54cab1, 0xb96e2605, 0x7cfbc04c]

/-- Table 43. -/
def FileSpecification.EF : Entry where
  key := .name "EF"
  kinds := [.dictionary]
  needs := [.requiredIf (.has "RF"), .since ⟨1, 3⟩, .amended "UF" ⟨1, 7⟩]
  refers := [.clause "7.11.4", .clause "7.6.7"]
  prose := [0xca9d0ca4, 0x0b221ba6, 0x91ba69cd, 0xbab03b67]

/-- Table 43. -/
def FileSpecification.RF : Entry where
  key := .name "RF"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "7.11.4.2"]
  prose := [0x2cb08cd3, 0x19b44664, 0xfbaa91c7, 0x91ba69cd]

/-- Table 43. -/
def FileSpecification.Desc : Entry where
  key := .name "Desc"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 6⟩]
  refers := [.clause "7.7.4"]
  prose := [0x07361559, 0xe15e165f]

/-- Table 43. -/
def FileSpecification.CI : Entry where
  key := .name "CI"
  kinds := [.dictionary]
  needs := [.optional, .indirect, .since ⟨1, 7⟩]
  refers := [.clause "7.11.6"]
  prose := [0xaf947a45]

/-- Table 43. -/
def FileSpecification.Thumb : Entry where
  key := .name "Thumb"
  kinds := [.stream]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "12.3.4"]
  prose := [0x64b8270d, 0x23e50cbd]

/-- Table 43. -/
def FileSpecification.EP : Entry where
  key := .name "EP"
  kinds := [.dictionary]
  needs := [.since ⟨2, 0⟩, .requiredIf (.fact .isEncryptedPayload)]
  prose := [0x7e8a887e]

/-- Table 43. -/
def FileSpecification.AFRelationship : Entry where
  key := .name "AFRelationship"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "Source") }, { object := (.name "Data") }, { object := (.name "Alternative") },
    { object := (.name "Supplement") }, { object := (.name "EncryptedPayload") }, { object := (.name "FormData") },
    { object := (.name "Schema") }, { object := (.name "Unspecified") }]
  default := some (.value (.name "Unspecified"))
  refers := [.clause "14.13", .clause "12.7.3"]
  prose := [0xfc55e59f, 0x5bcd0b61, 0x26da2e31, 0x339e696b, 0x4e815c41, 0xe9429cc4, 0xbfa98042, 0x0d186853, 0xf18d82c7, 0x5b0189f0,
    0xfb6dffeb, 0x254ff989]

/-- Table 43. -/
def FileSpecification : Table where
  number := "43"
  clause := "7.11.3"
  entries := [FileSpecification.Type, FileSpecification.FS, FileSpecification.F, FileSpecification.UF, FileSpecification.DOS,
    FileSpecification.Mac, FileSpecification.Unix, FileSpecification.ID, FileSpecification.V, FileSpecification.EF, FileSpecification.RF,
    FileSpecification.Desc, FileSpecification.CI, FileSpecification.Thumb, FileSpecification.EP, FileSpecification.AFRelationship]

/-- Table 44. -/
def EmbeddedFile.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "EmbeddedFile") }]
  isClosed := true

/-- Table 44. -/
def EmbeddedFile.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.optional, .requiredIf (.or (.fact .isAssociatedFile) (.fact .isRichMediaAsset))]
  refers := [.clause "7.3.5"]
  prose := [0x6d5cd010, 0xdd15f81a, 0xdf281209, 0x0d9b459a]

/-- Table 44. -/
def EmbeddedFile.Params : Entry where
  key := .name "Params"
  kinds := [.dictionary]
  needs := [.optional, .requiredIf (.fact .isAssociatedFile)]
  refers := [.table "45"]
  prose := [0xca5f4ab9]

/-- Table 44. -/
def EmbeddedFile : Table where
  number := "44"
  clause := "7.11.4.1"
  entries := [EmbeddedFile.Type, EmbeddedFile.Subtype, EmbeddedFile.Params]

/-- Table 45. -/
def EmbeddedFileParameters.Size : Entry where
  key := .name "Size"
  kinds := [.integer]
  needs := [.optional]
  refers := [.table "155"]
  prose := [0x87f3b352, 0x977cf63a]

/-- Table 45. -/
def EmbeddedFileParameters.CreationDate : Entry where
  key := .name "CreationDate"
  kinds := [.date]
  needs := [.optional]
  refers := [.table "155"]
  prose := [0xf82e035e, 0x977cf63a]

/-- Table 45. -/
def EmbeddedFileParameters.ModDate : Entry where
  key := .name "ModDate"
  kinds := [.date]
  needs := [.optional, .requiredIf (.fact .isAssociatedFile)]
  refers := [.table "155"]
  prose := [0x14a99949, 0x977cf63a]

/-- Table 45. -/
def EmbeddedFileParameters.Mac : Entry where
  key := .name "Mac"
  kinds := [.dictionary]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  prose := [0xe5d0d59e]

/-- Table 45. -/
def EmbeddedFileParameters.CheckSum : Entry where
  key := .name "CheckSum"
  kinds := [.byteString]
  needs := [.optional]
  prose := [0x154e776e, 0xc3add28d]

/-- Table 45. -/
def EmbeddedFileParameters : Table where
  number := "45"
  clause := "7.11.4.1"
  entries := [EmbeddedFileParameters.Size, EmbeddedFileParameters.CreationDate, EmbeddedFileParameters.ModDate, EmbeddedFileParameters.Mac,
    EmbeddedFileParameters.CheckSum]

/-- Table 46. -/
def CollectionItem.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "CollectionItem") }]
  isClosed := true

/-- Table 46. -/
def CollectionItem.others : Entry where
  key := .every .others
  kinds := [.textString, .date, .number, .dictionary]
  needs := [.optional]
  refers := [.table "47", .table "155", .table "154", .clause "12.3.5"]
  prose := [0xae340f26, 0xc60b0ccd, 0xc0669025, 0xc7a3322c]

/-- Table 46. -/
def CollectionItem : Table where
  number := "46"
  clause := "7.11.6"
  entries := [CollectionItem.Type, CollectionItem.others]

/-- Table 47. -/
def CollectionSubitem.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "CollectionSubitem") }]
  isClosed := true

/-- Table 47. -/
def CollectionSubitem.D : Entry where
  key := .name "D"
  kinds := [.textString, .date, .number]
  needs := [.optional]
  refers := [.table "155"]
  prose := [0x9e7013fc, 0x1404465a]

/-- Table 47. -/
def CollectionSubitem.P : Entry where
  key := .name "P"
  kinds := [.textString]
  needs := [.optional]
  prose := [0x54c04180, 0xda7ee6e8]

/-- Table 47. -/
def CollectionSubitem : Table where
  number := "47"
  clause := "7.11.6"
  entries := [CollectionSubitem.Type, CollectionSubitem.D, CollectionSubitem.P]

/-- Table 48. -/
def Extensions.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .direct]
  values := [{ object := (.name "Extensions") }]
  isClosed := true

/-- Table 48. -/
def Extensions.developerPrefixes : Entry where
  key := .every .developerPrefixes
  kinds := [.array, .dictionary]
  needs := [.required, .since ⟨1, 7⟩, .direct]
  refers := [.table "49"]
  prose := [0xc4e0524e, 0x70cecb7f, 0xebcd2d05, 0x7cce60ab, 0x29e00b10]

/-- Table 48. -/
def Extensions : Table where
  number := "48"
  clause := "7.12.2"
  entries := [Extensions.Type, Extensions.developerPrefixes]

/-- Table 49. -/
def DeveloperExtensions.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .direct]
  values := [{ object := (.name "DeveloperExtensions") }]
  isClosed := true

/-- Table 49. -/
def DeveloperExtensions.BaseVersion : Entry where
  key := .name "BaseVersion"
  kinds := [.name]
  needs := [.required, .direct]
  refers := [.clause "7.7.2"]
  prose := [0x081cedb2, 0x4ad509b3]

/-- Table 49. -/
def DeveloperExtensions.ExtensionLevel : Entry where
  key := .name "ExtensionLevel"
  kinds := [.integer]
  needs := [.required, .direct]
  prose := [0x4d128225, 0xebc1d343]

/-- Table 49. -/
def DeveloperExtensions.URL : Entry where
  key := .name "URL"
  kinds := [.string]
  needs := [.required]
  prose := [0xc8395102, 0x4cea79b6]

/-- Table 49. -/
def DeveloperExtensions.ExtensionRevision : Entry where
  key := .name "ExtensionRevision"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩, .direct]
  prose := [0xb56a1b65]

/-- Table 49. -/
def DeveloperExtensions : Table where
  number := "49"
  clause := "7.12.3"
  entries := [DeveloperExtensions.Type, DeveloperExtensions.BaseVersion, DeveloperExtensions.ExtensionLevel, DeveloperExtensions.URL,
    DeveloperExtensions.ExtensionRevision]

end Pdf.Gen
