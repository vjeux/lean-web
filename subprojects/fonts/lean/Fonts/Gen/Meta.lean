-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# `meta`: metadata

How the table is stored (the page `meta` of the OpenType specification).
-/

namespace Fonts.Meta

/-- Some data by its tag. Its offset counts from the start of the table. It can begin at any byte (`meta/DataMap record/4`). -/
record DataMap (table : Bytes) in "meta" "DataMap record" where
  tag : Tag
  dataOffset : Offset32 → "metadata" from table
  dataLength : uint32

/-- The table. -/
record MetaHeader in "meta" "MetaHeader" where
  version : uint32
  flags : uint32
  reserved "(reserved)" : uint32
  dataMapsCount : uint32
  dataMaps : DataMap(here)[dataMapsCount]

end Fonts.Meta
