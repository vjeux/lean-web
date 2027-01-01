import Compression.Deflate.Negotiation
import Compression.Deflate.Send
import Compression.Gen.Deflate.MessageExamples

/-!
# Tests of how both sides agree on compressed messages (RFC 7692 §7.1)
-/

namespace Compression.Deflate.NegotiationTest

open Gen.Deflate

/-- What some parameters say, or `none`. -/
def said? (side : Side) (p : Parameters) : Option Said := (Said.of side p).toOption

/-- The offer or the response with a number in the examples of §7.1.3, and a number among its extensions. -/
def example? (side : Side) (header extension : Nat) : Option Said := do
  said? side (← (← MessageExamples.headers[header]?)[extension]?)

/-- spec 062 FR12: the values of "Sec-WebSocket-Extensions" of §7.1.3: a response to the simplest offer, one that takes the first extension of
an offer with two, and one that takes the second. -/
theorem examples_of_agreements :
    let supported (offer response : Option Said) : Option Bool := do return supports (← offer) (← response)
    supported (example? .offer 0 0) (example? .response 1 0) = some true ∧
    supported (example? .offer 3 0) (example? .response 4 0) = some true ∧
    supported (example? .offer 3 1) (example? .response 5 0) = some true ∧
    -- The response to the first extension does not fit the second one's place, whose client asked for no window of 2^10.
    supported (example? .offer 2 0) (example? .response 5 0) = some false := by
  decide +kernel

/-- spec 062 FR12: which values a parameter may have. -/
theorem parameters_and_what_is_none :
    let window (side : Side) (value : Option String) := (said? side [("client_max_window_bits", value)]).isSome
    window .offer none = true ∧ window .response none = false ∧
    (["8", "15"].all fun v => window .offer (some v) && window .response (some v)) = true ∧
    (["7", "16", "08", "+8", "8 ", "", "x"].all fun v => !window .offer (some v) && !window .response (some v)) = true ∧
    said? .offer [("server_no_context_takeover", some "1")] = none ∧ said? .offer [("server_max_window_bits", none)] = none ∧
    said? .offer [("client_no_context_takeover", none), ("client_no_context_takeover", none)] = none ∧
    said? .offer [("Client_no_context_takeover", none)] = none ∧ said? .offer [("other", none)] = none := by
  decide +kernel

/-- spec 062 FR12: a client takes "server_no_context_takeover" though it did not offer it (erratum 4982), and a smaller window than it asked
for; it refuses a larger one, one that is not said, and a window for itself that it did not offer. -/
theorem clients_take_what_they_can_read :
    let offer : Said := { serverWindowBits := some 10 }
    supports offer { serverNoTakeover := true, serverWindowBits := some 9 } = true ∧
    supports offer { serverWindowBits := some 11 } = false ∧ supports offer {} = false ∧
    supports offer { serverWindowBits := some 10, clientWindowBits := some (some 9) } = false ∧
    supports { serverNoTakeover := true } {} = false := by
  decide +kernel

/-- spec 062 FR12: what each of the four parameters says (§7.1), and that an offer and a response are written with them as they are read: each of them alone, and all together. Nothing is said of one that is absent: "Absence of this extension parameter in an
extension negotiation offer indicates that the client can decompress a message that the server built using context takeover" (§7.1.1.1). -/
theorem parameters_are_written_as_they_are_read :
    let all : Said := { serverNoTakeover := true, clientNoTakeover := true, serverWindowBits := some 10, clientWindowBits := some (some 9) }
    said? .response [] = some { serverNoTakeover := false, clientNoTakeover := false, serverWindowBits := none, clientWindowBits := none } ∧
    said? .response [("server_no_context_takeover", none), ("client_no_context_takeover", none), ("server_max_window_bits", some "10"), ("client_max_window_bits", some "9")] = some all ∧
    ([{}, { serverNoTakeover := true }, { clientNoTakeover := true }, { serverWindowBits := some 15 }, { clientWindowBits := some (some 8) }, all] : List Said).all (fun said =>
      said? .response said.parameters = some said && said? .offer said.parameters = some said) = true ∧
    said? .offer ({ clientWindowBits := some none } : Said).parameters = some { clientWindowBits := some none } ∧
    (all.parameters.map (·.1)) = ["server_no_context_takeover", "client_no_context_takeover", "server_max_window_bits", "client_max_window_bits"] := by
  decide +kernel

/-- spec 062 FR12: what a server answers: "the same or smaller value as the offer" for its window, its takeover as the client asks, and a window for the client only when the client has said that it takes one, here the value of its hint. It declines "if the server
doesn't support it" (§7.1.2.1), and by itself it supports both. -/
theorem servers_answer_what_they_support :
    let answer (server : Server) (offer : Said) := server.answer offer
    let both : Said := { serverNoTakeover := true, serverWindowBits := some 10 }
    answer {} both = some both ∧ answer {} {} = some {} ∧ answer { noTakeover := false, windowBits := false } {} = some {} ∧
    answer { noTakeover := false } both = none ∧ answer { noTakeover := false } { serverWindowBits := some 10 } = some { serverWindowBits := some 10 } ∧
    answer { windowBits := false } both = none ∧ answer { windowBits := false } { serverNoTakeover := true } = some { serverNoTakeover := true } ∧
    answer {} { clientWindowBits := some (some 12), clientNoTakeover := true } = some { clientWindowBits := some (some 12), clientNoTakeover := true } ∧
    answer {} { clientWindowBits := some none } = some {} := by
  decide +kernel

/-- spec 062 FR12: what both have agreed on, for the messages of the server and for those of the client, when the client takes the response; "Otherwise, the client MUST use a 32,768-byte LZ77 sliding window" (§7.2.2). -/
theorem agreements_are_for_each_side :
    let of (offer response : Said) : Option (Agreement × Agreement) := (agreed offer response).toOption
    of {} {} = some ({ windowBits := 15, noTakeover := false }, { windowBits := 15, noTakeover := false }) ∧
    of { serverWindowBits := some 12, clientWindowBits := some none } { serverWindowBits := some 10, serverNoTakeover := true, clientWindowBits := some (some 9) } =
      some ({ windowBits := 10, noTakeover := true }, { windowBits := 9, noTakeover := false }) ∧
    of {} { clientNoTakeover := true } = some ({}, { noTakeover := true }) ∧ of { serverWindowBits := some 12 } {} = none ∧
    (agreed { serverNoTakeover := true } {}) matches .error .notSupported := by
  decide +kernel

/-! ## Negotiations that are wrong (spec 005 FR13) -/

/-- What `supports_answers` says of a server's answer. -/
def IsTaken (answer : Server → Said → Option Said) : Prop :=
  ∀ server offer response, answer server offer = some response → supports offer response

/-- spec 005 FR13, spec 062 FR12: a server that always says a window for its client, and one that says nothing of its own. -/
theorem wrong_answers_are_refused :
    ¬ IsTaken (fun _ _ => some { clientWindowBits := some (some 9) }) ∧ ¬ IsTaken (fun _ _ => some {}) := by
  constructor
  · intro h; exact absurd (h {} {} _ rfl) (by decide +kernel)
  · intro h; exact absurd (h {} { serverNoTakeover := true } _ rfl) (by decide +kernel)

end Compression.Deflate.NegotiationTest
