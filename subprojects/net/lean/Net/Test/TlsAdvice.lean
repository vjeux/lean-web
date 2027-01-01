import Net.Test.Browsers
import Net.Tls.Advice

/-!
# Offers beside BCP 195

One ClientHello that keeps to all of the advice (`Net.Tls.Offered.departures`), one with each thing changed, and what the browsers
of `Net.Test.BrowserMessages` do against it.
-/

namespace Net.Test.TlsAdvice

open Net.Tls

def extension (type : ExtensionType) (data : String) : Extension :=
  { extension_type := type, extension_data := (Compression.hex? data).getD .empty }

/-- An offer that keeps to everything. Its extensions: versions 1.3 and 1.2, X25519 and P-256, three algorithms with SHA-256, the
format of points, and what version 1.2 needs. -/
def good : Offered where
  version := 0x0303
  suites := [.TLS_AES_128_GCM_SHA256, .TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256, .TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
    .TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384, .TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384]
  compression := ⟨#[0]⟩
  extensions := [
    extension .supported_versions "04 0304 0303", extension .supported_groups "0004 001d 0017",
    extension .signature_algorithms "0006 0403 0804 0401", extension .ec_point_formats "01 00", extension .renegotiation_info "00",
    extension .extended_master_secret ""]

/-- The same with another extension of a type, or without the one that it has. -/
def changed (type : ExtensionType) (data : Option String) : Offered :=
  { good with extensions := good.extensions.filter (fun own => own.extension_type != type) ++ (data.map (extension type)).toList }

/-- What is said of it with these suites behind its own. -/
def behind (suites : List CipherSuite) (own : Offered := good) : List Advice :=
  { own with suites := own.suites ++ suites }.departures

/-- spec 069 FR8, FR10: the versions that one offers (RFC 9325, 3.1; RFC 8996, 4 and 5), compression (RFC 9325, 3.3), and what
version 1.2 needs beside its suites (RFC 9325, 3.5 and 4.6). -/
def advice_on_versions : Bool :=
  let versions (data : String) := changed .supported_versions (some data)
  good.departures == [] && (versions "06 2a2a 0304 0303").departures == [] &&
  (versions "06 0304 0303 0302").departures == [.oldVersion] && { good with version := 0x0301 }.departures == [.oldVersion] &&
  (versions "02 0303").departures == [.withoutNew] && (changed .supported_versions none).departures == [.withoutNew] &&
  (versions "04 0303 0304").departures == [.newestFirst] && (versions "04 0304").departures.contains .withoutNew &&
  -- What only 1.3 has asks for nothing of 1.2; QUIC has no other version.
  (versions "02 0304").departures == [.withoutOld] && (versions "02 0304").departures { hasOld := false } == [] &&
  (versions "04 0304 0303").departures { hasOld := false } == [.oldVersion] &&
  -- DTLS by its own numbers: 1.3, 1.2, and 1.0.
  { versions "04 fefc fefd" with version := 0xfefd }.departures .ofDatagrams == [] &&
  { versions "06 fefc fefd feff" with version := 0xfefd }.departures .ofDatagrams == [.oldVersion] &&
  { good with compression := ⟨#[1, 0]⟩ }.departures == [.compression] &&
  (changed .renegotiation_info none).departures == [.secureRenegotiation] &&
  behind [.TLS_EMPTY_RENEGOTIATION_INFO_SCSV] (changed .renegotiation_info none) == [] &&
  (changed .extended_master_secret none).departures == [.extendedSecret] &&
  (changed .truncated_hmac (some "")).departures == [.truncatedMac]

#guard advice_on_versions

/-- spec 069 FR8, FR10: the suites of version 1.2 (RFC 9325, 4.1 and 4.2). -/
def advice_on_suites : Bool :=
  behind [⟨0x3a3a⟩] == [] && behind [⟨0x1234⟩] == [.unknownSuite ⟨0x1234⟩] &&
  behind [.TLS_ECDHE_RSA_WITH_NULL_SHA] == [.weakSuite] && behind [.TLS_RSA_WITH_RC4_128_SHA] == [.weakSuite, .fixedKeys] &&
  behind [.TLS_ECDHE_RSA_WITH_3DES_EDE_CBC_SHA] == [.shortKey, .blockChaining] &&
  behind [.TLS_RSA_WITH_AES_128_GCM_SHA256] == [.fixedKeys] && behind [.TLS_DH_RSA_WITH_AES_128_GCM_SHA256] == [.fixedKeys] &&
  behind [.TLS_DH_anon_WITH_AES_128_GCM_SHA256] == [.withoutAuthentication] &&
  behind [.TLS_ECDH_anon_WITH_AES_128_CBC_SHA] == [.withoutAuthentication, .blockChaining] &&
  behind [.TLS_RSA_WITH_AES_128_GCM_SHA256, .TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256] ==
    [.fixedKeys, .forwardSecrecyFirst] &&
  behind [.TLS_DHE_RSA_WITH_AES_128_GCM_SHA256] == [.finiteField] &&
  behind [.TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA] == [.blockChaining] &&
  behind [.TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA] (changed encryptThenMac (some "")) == [] &&
  { good with suites := good.suites.eraseIdx 1 }.departures == [.recommended, .firstSuite] &&
  { good with suites := good.suites.eraseIdx 4 }.departures == [.recommended] &&
  -- The first of version 1.2 counts, wherever those of 1.3 stand.
  behind [.TLS_AES_128_GCM_SHA256] { good with suites := good.suites.drop 1 } == [] &&
  -- Without a suite of version 1.2 there is no way to negotiate it.
  { good with suites := [.TLS_AES_128_GCM_SHA256] }.departures == [.forwardSecrecyFirst, .recommended, .firstSuite]

#guard advice_on_suites

/-- spec 069 FR8, FR10: groups, points and signatures (RFC 9325, 4.2.1 and 4.5). -/
def advice_on_keys : Bool :=
  (changed .supported_groups (some "0002 001d")).departures == [.groups] &&
  (changed .supported_groups (some "0002 0017")).departures == [.groups] && (changed .supported_groups none).departures == [.groups] &&
  (changed .supported_groups (some "0006 001d 0017 0013")).departures == [.shortCurve] &&
  -- 224 bits are enough.
  (changed .supported_groups (some "0006 001d 0017 0015")).departures == [] &&
  -- Finite fields: all of them from the smallest one on, with a suite for them or TLS 1.3, and in the order of the suites.
  (changed .supported_groups (some "000e 001d 0017 0100 0101 0102 0103 0104")).departures == [] &&
  (changed .supported_groups (some "000a 001d 0017 0102 0103 0104")).departures == [] &&
  (changed .supported_groups (some "0008 001d 0017 0100 0101")).departures == [.largerFields] &&
  (changed .supported_groups (some "000a 001d 0017 0100 0103 0104")).departures == [.largerFields] &&
  (let fields := some "0006 001d 0017 0104"
   let old (own : Offered) : Offered := { own with extensions := own.extensions.map fun one =>
     if one.extension_type == .supported_versions then extension .supported_versions "02 0303" else one }
   let withSuite (isFirst : Bool) (groups : String) : List Advice :=
     let own := old (changed .supported_groups (some groups))
     let suite : CipherSuite := .TLS_DHE_RSA_WITH_AES_128_GCM_SHA256
     { own with suites := if isFirst then suite :: own.suites else own.suites ++ [suite] }.departures
   (old (changed .supported_groups fields)).departures == [.withoutNew, .fieldWithoutSuite] &&
   withSuite false "0006 001d 0017 0104" == [.withoutNew, .finiteField] &&
   withSuite false "0006 0104 001d 0017" == [.withoutNew, .finiteField, .contradiction] &&
   withSuite true "0006 001d 0017 0104" == [.withoutNew, .finiteField, .firstSuite, .contradiction] &&
   withSuite true "0006 0104 001d 0017" == [.withoutNew, .finiteField, .firstSuite]) &&
  (changed .ec_point_formats none).departures == [] && (changed .ec_point_formats (some "02 00 01")).departures == [.pointFormats] &&
  (changed .ec_point_formats (some "01 01")).departures == [.pointFormats] &&
  (changed .signature_algorithms (some "0002 0503")).departures == [.signatureCurve, .sha256] &&
  (changed .signature_algorithms (some "0004 0503 0403")).departures == [] &&
  -- Without a signature of ECDSA there is no curve of one.
  (changed .signature_algorithms (some "0002 0804")).departures == [] &&
  (changed .signature_algorithms none).departures == [.sha256] &&
  (changed .signature_algorithms (some "0004 0403 0201")).departures == [.oldHash] &&
  (changed .signature_algorithms (some "0004 0403 0101")).departures == [.oldHash] &&
  -- The extension for certificates counts for what may not be there, and not for SHA-256.
  (changed .signature_algorithms_cert (some "0002 0203")).departures == [.oldHash] &&
  { changed .signature_algorithms (some "0002 0503") with
    extensions := (changed .signature_algorithms (some "0002 0503")).extensions ++
      [extension .signature_algorithms_cert "0002 0403"] }.departures == [.signatureCurve, .sha256]

#guard advice_on_keys

/-- What a browser does against the advice when it opens a page over `https:`. -/
def ofBrowser (own : Browsers.Browser) : Option (List Advice) := do
  let record ← (Tls13.TLSPlaintext.codec.parse (Browsers.bytesOf (← own.tls))).toOption
  let .client_hello hello := (← ((Tls13.Handshake.codec 32 .X509).parse record.fragment).toOption).variant | none
  let offered : Offered := {
    version := hello.legacy_version, suites := hello.cipher_suites, compression := hello.legacy_compression_methods
    extensions := hello.extensions }
  return offered.departures

/-- spec 069 FR10: what the ClientHello of each browser does against the advice, by its first messages over TCP. Both still offer
suites with fixed RSA keys and with CBC, and ECDSA in front of RSA, which one only "SHOULD NOT" do. Firefox also accepts signatures
with SHA-1, which "MUST NOT be used" (RFC 9325, 4.5): so for a page what a browser does counts, and not the advice. Neither offers a
finite field, so that all of RFC 7919 is for Node. -/
def advice_and_browsers : Bool :=
  let common : List Advice := [.fixedKeys, .blockChaining, .firstSuite]
  let said := Browsers.browsers.filterMap fun own => (ofBrowser own).map fun said => (own.name, said)
  match said with
  | [(first, chromium), (second, firefox)] =>
    first.startsWith "Chromium " && chromium == common && second.startsWith "Firefox " && firefox == common ++ [.oldHash] &&
      !common.any Advice.isRequired && Advice.oldHash.isRequired
  | _ => false

#guard advice_and_browsers

end Net.Test.TlsAdvice
