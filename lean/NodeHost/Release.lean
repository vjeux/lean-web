/-!
# What differs between releases of Node

What the libraries that a release is linked with say of their own versions, which no header in the pinned source has as a whole: `process.versions` shows them (spec 021 FR14). The suite `node` holds each to the release.
-/

namespace NodeHost

/-- What a release has beside its source. -/
structure Release where
  /-- The name of its version, which its sources are called by among the inputs. -/
  name : String
  /-- `BrotliEncoderVersion()`: major, minor and patch, 8 and 12 and 12 bits. -/
  brotli : UInt32
  /-- The time zone data and the locale data of its ICU. -/
  zones : String
  locales : List UInt8
  /-- `OpenSSL_version(OPENSSL_VERSION)`. -/
  openssl : String

/-- The release whose C++ is `NodeProgram`. -/
def release : Release where
  name := "26.15.1"
  brotli := 0x1002001
  zones := "2026e"
  locales := [48, 0, 0, 0]
  openssl := "OpenSSL 3.5.10 1 Dec 2026"

end NodeHost
