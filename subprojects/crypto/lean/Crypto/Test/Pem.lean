import Crypto.Encoding.Pem

/-!
# Bases and textual encodings

RFC 4648's own examples, what its readers refuse and what they let through when somebody asks for it, and a text for each production of the grammars of RFC 7468, 3, right and with one thing changed.
-/

namespace Crypto.Test.Pem

open Crypto.Encoding

def text (own : String) : ByteArray := own.toUTF8

/-- spec 063 FR9: the test vectors of the text, each written and read back (RFC 4648, 10). -/
theorem vectors_of_rfc4648 :
    [(base64, ["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"]), (base32, ["", "MY======", "MZXQ====", "MZXW6===", "MZXW6YQ=", "MZXW6YTB", "MZXW6YTBOI======"]),
      (base32hex, ["", "CO======", "CPNG====", "CPNMU===", "CPNMUOG=", "CPNMUOJ1", "CPNMUOJ1E8======"]), (base16, ["", "66", "666F", "666F6F", "666F6F62", "666F6F6261", "666F6F626172"])].all (fun (base, written) =>
        (["", "f", "fo", "foo", "foob", "fooba", "foobar"].zip written).all fun (own, written) => base.encode (text own) == written && base.decode written == some (text own)) = true := by
  decide +kernel

/-- spec 063 FR9: the examples of how octets become numbers of 6 bits, and these characters (RFC 4648, 9). -/
theorem figures_of_rfc4648 :
    base64.encode (ofNatBE 6 0x14fb9c03d97e) = "FPucA9l+" ∧ base64.encode (ofNatBE 5 0x14fb9c03d9) = "FPucA9k=" ∧ base64.encode (ofNatBE 4 0x14fb9c03) = "FPucAw==" ∧
      ([5, 15, 46, 28, 0, 61, 37, 62].map fun i => base64.alphabet[i]?) = "FPucA9l+".toList.map some := by decide +kernel

/-- spec 063 FR9: the alphabets have a character for each number, and no character twice. -/
theorem alphabets_of_rfc4648 :
    [(base64, 64), (base64url, 64), (base32, 32), (base32hex, 32), (base16, 16)].all (fun (base, n) => base.alphabet.length = n ∧ 2 ^ base.bits = n ∧ base.alphabet.eraseDups.length = n ∧ !base.alphabet.contains '=') = true := by decide +kernel

/-- spec 063 FR9: what a strict reader refuses, and what each leniency lets through. -/
def bases_cases : Bool :=
  let f : Option ByteArray := some (text "f")
  -- A character outside of the alphabet, a NUL among them, and one that another alphabet has (RFC 4648, 3.3 and 12).
  ["Zg=\n=", "Z\u0000==", "Zg==\n", "Z g==", "Z-==", "Zg=x", "=Zg=", "Z=g="].all (fun own => base64.decode own == none) && base64url.decode "-_8=" == some (ofNatBE 2 0xfbff) && base64.decode "-_8=" == none && base64.decode "+/8=" == some (ofNatBE 2 0xfbff) &&
  base64.decode "Zg=\n=" { ignores := (· = '\n') } == f &&
  -- Bits behind the last octet that are not 0 (RFC 4648, 3.5).
  base64.decode "Zh==" == none && base64.decode "Zh==" { takesBits := true } == f && base32.decode "MZ======" == none && base32.decode "MZ======" { takesBits := true } == f &&
  -- Pads that are not there, one too few, and one too many (RFC 4648, 3.2 and 3.3).
  base64.decode "Zg" == none && base64.decode "Zg" { takesMissingPads := true } == f && base64.decode "Zg=" { takesMissingPads := true } == none && base64.decode "Zg===" == none && base64.decode "Zg===" { takesMorePads := true } == f &&
  (base64url false).decode "Zg" == f && (base64url false).decode "Zg==" == none && (base64url false).encode (text "f") == "Zg" &&
  -- A character alone stands for no octet, and so 1, 3 and 6 characters of base 32.
  base64.decode "Z===" == none && base64.decode "Z" { takesMissingPads := true } == none && [1, 3, 6].all (fun n => base32.decode (String.ofList (List.replicate n 'A')) { takesMissingPads := true } == none) &&
  -- The other case, which base 16 has in both and base 64 never (RFC 4648, 8).
  base16.decode "6a" == none && base16.decode "6a" { foldsCase := true } == some (ofNatBE 1 0x6a) && base64.decode "zg==" != f && base32.decode "my======" == none && base32.decode "my======" { foldsCase := true } == f && base16.decode "6" == none

/-- The octets of a block with the label `L`, or nothing, and how many blocks there are. -/
def one (own : String) (grammar : Pem.Grammar := .standard) (takesOtherEnd : Bool := false) : List (String × ByteArray) := (Pem.blocks own grammar takesOtherEnd).map fun block => (block.label, block.octets)

/-- spec 063 FR9: the lines of a block by each grammar (RFC 7468, 2 and 3). -/
def grammars_cases : Bool :=
  let f := [("L", text "f")]
  let line := String.ofList (List.replicate 64 'A')
  let whole := "-----BEGIN L-----\nZg==\n-----END L-----\n"
  let all : List Pem.Grammar := [.strict, .standard, .lax, .loose]
  let by_ (own : String) (takes : List Pem.Grammar) (right : List (String × ByteArray) := f) : Bool := all.all fun grammar => one own grammar == if takes.contains grammar then right else []
  all.all (one whole · == f) &&
  -- "eol = CRLF / CR / LF", and the last one of a text is not needed but in the strict grammar.
  all.all (one (whole.replace "\n" "\r\n") · == f) && all.all (one (whole.replace "\n" "\r") · == f) && by_ "-----BEGIN L-----\nZg==\n-----END L-----" [.standard, .lax, .loose] &&
  -- Blanks behind a boundary and a line, and empty lines before the first one.
  by_ "-----BEGIN L-----  \nZg==\n-----END L-----\n" [.standard, .lax, .loose] && by_ "-----BEGIN L-----\nZg== \t\n-----END L-----\n" [.standard, .lax, .loose] &&
  by_ "-----BEGIN L-----\n\n \n  Zg==\n-----END L-----\n" [.standard, .lax, .loose] &&
  -- Blanks before a boundary and inside of a line, other spaces, and a boundary without a line of its own: the lax grammar alone.
  by_ "  -----BEGIN L-----\nZg==\n-----END L-----\n" [.lax, .loose] && by_ "-----BEGIN L-----\nZ g==\n-----END L-----\n" [.lax, .loose] && by_ "-----BEGIN L-----\nZ\u000bg\u000c==\n-----END L-----\n" [.lax, .loose] &&
  by_ "-----BEGIN L-----Zg==-----END L-----\n" [.lax, .loose] && by_ "-----BEGIN L-----\nZg=\n\n=\n-----END L-----\n" [.lax, .loose] &&
  -- A pad on a line of its own: "...AB= <EOL> = <EOL> is not good, but is valid".
  by_ "-----BEGIN L-----\nZg=\n=\n-----END L-----\n" [.standard, .lax, .loose] && by_ "-----BEGIN L-----\nZg==\n\n-----END L-----\n" [.lax, .loose] &&
  -- No other character, but for who passes them over.
  by_ "-----BEGIN L-----\nZ*g==\n-----END L-----\n" [.loose] && by_ "-----BEGIN L-----\nZ-g==\n-----END L-----\n" [.loose] &&
  -- Lines of 64 characters and a last one of 4 to 64 in the strict grammar, and of any length in the others.
  by_ s!"-----BEGIN L-----\n{line}\nZg==\n-----END L-----\n" all [("L", zeros 48 ++ text "f")] && by_ s!"-----BEGIN L-----\n{line}\n-----END L-----\n" all [("L", zeros 48)] &&
  by_ "-----BEGIN L-----\nAAAA\nZg==\n-----END L-----\n" [.standard, .lax, .loose] [("L", zeros 3 ++ text "f")] && by_ s!"-----BEGIN L-----\n{line}Zg==\n-----END L-----\n" [.standard, .lax, .loose] [("L", zeros 48 ++ text "f")] &&
  by_ s!"-----BEGIN L-----\n{line}\n\n-----END L-----\n" [.standard, .lax, .loose] [("L", zeros 48)] &&
  -- Bits that are not 0 behind the last octet, and pads that are missing.
  by_ "-----BEGIN L-----\nZh==\n-----END L-----\n" [.standard, .lax, .loose] && by_ "-----BEGIN L-----\nZg\n-----END L-----\n" [] && by_ "-----BEGIN L-----\nZg=\n-----END L-----\n" []

/-- spec 063 FR9: labels, boundaries, several blocks and what stands around them (RFC 7468, 2 and 3). -/
def boundaries_cases : Bool :=
  let f := [("L", text "f")]
  let whole := "-----BEGIN L-----\nZg==\n-----END L-----\n"
  let other (label : String) : String := s!"-----BEGIN {label}-----\nZg==\n-----END {label}-----\n"
  ["", "A", "A B", "A-B", "PRIVATE KEY", "A/B.9", "!~"].all (fun label => one (other label) == [(label, text "f")]) &&
  -- "[T]hey do not contain consecutive spaces or hyphen-minuses, nor do they contain spaces or hyphen-minuses at either end".
  [" A", "A ", "A  B", "A--B", "A- B", "-A", "A-", "Ä", "A\tB"].all (fun label => one (other label) == [] && one (other label) .lax == []) &&
  -- "There are exactly five hyphen-minus", and "exactly one space character"; the words have one case (erratum 4508).
  ["----BEGIN L-----", "-----BEGIN L----", "-----BEGIN L------", "------BEGIN L-----", "-----BEGIN  L-----", "-----BEGINL-----", "-----begin L-----"].all (fun line => one (whole.replace "-----BEGIN L-----" line) == [] && one (whole.replace "-----BEGIN L-----" line) .strict == []) &&
  ["----END L-----", "-----END L----", "-----END L------", "------END L-----", "-----End L-----"].all (fun line => one (whole.replace "-----END L-----" line) == []) &&
  -- "Generators MUST put the same label on the "-----END " line", and "Parsers MAY disregard the label" there.
  one "-----BEGIN L-----\nZg==\n-----END M-----\n" == [] && one "-----BEGIN L-----\nZg==\n-----END M-----\n" (takesOtherEnd := true) == f && one "-----BEGIN L-----\nZg==\n-----END M-----\n" .lax (takesOtherEnd := true) == f &&
  -- "Data before the encapsulation boundaries are permitted", and several blocks; one that doesn't end, or has nothing that is base 64, is none and takes none of the others away.
  one ("Subject: CN=L\n" ++ whole ++ "between\n" ++ whole ++ "behind") == f ++ f && one ("x-----BEGIN L-----\n" ++ whole) == f && one ("-----BEGIN L-----\nZg==\n" ++ whole) == f && one ("-----BEGIN L-----\nZg==\n" ++ whole) .lax == f &&
  one ("-----BEGIN L-----\n*\n-----END L-----\n" ++ whole) == f && one ("-----END L-----\n" ++ whole) == f && one "-----BEGIN L-----" == [] && one "-----BEGIN L-----" .lax == [] && one "" == [] && one "" .lax == []

/-- spec 063 FR9: what is written is strict: lines of 64 characters and a last one, one line also for nothing, and the same label at the end (RFC 7468, 2). -/
def written_cases : Bool :=
  let line := String.ofList (List.replicate 64 'A') ++ "\n"
  let block (body : String) : String := "-----BEGIN L-----\n" ++ body ++ "-----END L-----\n"
  Pem.write ⟨"L", text "f"⟩ == block "Zg==\n" && Pem.write ⟨"L", zeros 48⟩ == block line && Pem.write ⟨"L", zeros 49⟩ == block (line ++ "AA==\n") && Pem.write ⟨"L", zeros 96⟩ == block (line ++ line) && Pem.write ⟨"L", .empty⟩ == block "\n" &&
  (List.range 100).all (fun n => one (Pem.write ⟨"L", zeros n⟩) == [("L", zeros n)] && (n = 0 || one (Pem.write ⟨"L", zeros n⟩) .strict == [("L", zeros n)])) &&
  -- The older labels stand for the newer ones only where somebody asks for that (RFC 7468, 5.1, 6 and 8).
  (["X509 CERTIFICATE", "X.509 CERTIFICATE", "CRL", "CERTIFICATE CHAIN", "NEW CERTIFICATE REQUEST"].zip ["CERTIFICATE", "CERTIFICATE", "X509 CRL", "PKCS7", "CERTIFICATE REQUEST"]).all fun (older, newer) =>
    let own := Pem.write ⟨older, text "f"⟩
    Pem.find? own [newer] == none && Pem.find? own [newer] (takesOlder := true) == some ⟨newer, text "f"⟩ && Pem.find? own [older] == some ⟨older, text "f"⟩


#guard bases_cases
#guard grammars_cases
#guard boundaries_cases
#guard written_cases

end Crypto.Test.Pem
