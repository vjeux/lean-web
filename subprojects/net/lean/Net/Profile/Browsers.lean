import Net.Tls.Channel
import Net.Tls.Hello12

/-!
# How the browsers' TLS goes

What Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 do where the texts leave it open, or otherwise than they say. What all three do against a text is followed here in general,
and stands beside the text's rule (`Net.Tls.heard`); this module has what one or two of them do. WebKit's build for Linux has the TLS of the system, which is GnuTLS 3.8.3 of Ubuntu 24.04,
pinned as `ubuntu-tls`. Each rule was seen in the browser itself, and no source of a browser was read for it. `cargo xtask differential net/chromium`, `net/firefox` and `net/webkit` hold
them to this, with servers that nobody wrote and with the cases of `tests/profiles/` that have their names.
-/

namespace Net.Profile

open Net.Tls (Heard Known)
open Net.Tls12 (Choices)
open Net.Tls13 (RecordChoices)

/-- What a browser has for its records, and for a server of TLS 1.2. -/
structure Browser where
  records : RecordChoices := {}
  older : Choices := {}

/-- None of them asks for `encrypt_then_mac`, and each takes a suite in CBC mode without it, which RFC 9325, 4.2 has against it. -/
def older : Choices := { encryptsFirst := false, takesMacFirst := true }

/-- Chromium takes one alert in a record, of a level that there is, and in TLS 1.3 it answers a warning that is an error. It does not answer a `close_notify` in TLS 1.2. -/
def chromiumHears (known : Known) (content : Bytes) : List Heard :=
  match Tls.Alert.codec.parse content with
  | .error _ => [.refused .decode_error]
  | .ok alert =>
    if alert.level != .warning && alert.level != .fatal then [.refused .illegal_parameter]
    else if known == .newer && alert.level == .warning && alert.description != .close_notify && alert.description != .user_canceled then [.refused .decode_error]
    else (Tls.heard known content).map fun
      | .ended _ isForgotten => .ended false isForgotten
      | own => own

/-- An alert with every level but the fatal one as that of a warning. -/
def warning (content : Bytes) : Bytes :=
  (if content[0]? == some 2 then ⟨#[2]⟩ else ⟨#[1]⟩) ++ content.extract 1 2

/-- Firefox takes one alert in a record, and every level but the fatal one for a warning. -/
def firefoxHears (known : Known) (content : Bytes) : List Heard :=
  if content.size != 2 then [.refused (if known matches .nothing _ then .illegal_parameter else .decode_error)]
  else Tls.heard known (warning content)

/-- WebKit's library looks at the first two bytes of a record, and takes every level but the fatal one for a warning. In TLS 1.3 every alert ends the connection. Where it has an error to say,
it ends the connection as if it was over. -/
def webkitHears (known : Known) (content : Bytes) : List Heard :=
  if content.size < 2 then [.refused .close_notify]
  else match known, Tls.heard known (warning content) with
    | .newer, [.warned _] => [.refused .close_notify]
    | _, all => all

/-- Chromium's ends at the fifth warning in a row. -/
def chromium : Browser := { records := { hears := chromiumHears, mostWarnings := some 4 }, older }

def firefox : Browser := { records := { hears := firefoxHears }, older }

def webkit : Browser := { records := { hears := webkitHears }, older }

/-- A profile by its name, and for `""` what the texts say. -/
def browser? : String → Option Browser
  | "" => some {}
  | "chromium" => some chromium
  | "firefox" => some firefox
  | "webkit" => some webkit
  | _ => none

end Net.Profile
