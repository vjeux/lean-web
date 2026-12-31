import Net.Dns.Srv

/-!
# Tests of names, and of where a service is

The names of RFC 1034 and RFC 1035, and the zone that RFC 2782 shows, asked as its procedure says.
-/

namespace Net.Test.Dns

open Net.Dns

def name (own : String) : Name := (Name.read? own.toUTF8).getD ["none".toUTF8]

def hex (own : List UInt8) : Bytes := ⟨own.toArray⟩

/-- spec 069 FR12: a name has labels of 1 to 63 bytes, and 255 with their lengths and the zero at its end (RFC 1035, 3.1 and 2.3.4; RFC 2181,
11). It is written with a dot at its end, and read without one too (RFC 1034, 3.1). Letters of ASCII are the same in both cases, as in the four
pairs of names that the text has (see RFC 4343, 2), and other bytes are not (RFC 4343, 3). -/
def names_of_domains : Bool :=
  let label (n : Nat) : String := "".pushn 'a' n
  let read (own : String) : Option Name := Name.read? own.toUTF8
  let written (own : String) : Option Bytes := (read own).map Name.write
  written "poneria.ISI.EDU." == some "poneria.ISI.EDU.".toUTF8 && written "poneria.ISI.EDU" == some "poneria.ISI.EDU.".toUTF8 &&
    read "." == some root && root.write == ".".toUTF8 &&
  -- "The zero length full name is defined as representing the root of the DNS tree" (RFC 2181, 11).
  read "" == some root && ["..", ".a", "a..b", "a..", label 64].all (fun own => (read own).isNone) && (read (label 63)).isSome &&
  -- 3 times 64 bytes, 62 and the zero are 255.
  (read s!"{label 63}.{label 63}.{label 63}.{label 61}").isSome && (read s!"{label 63}.{label 63}.{label 63}.{label 62}").isNone &&
  (name "a.b").isSame (name "A.B.") && !(name "a.b").isSame (name "a.c") && !(name "a[").isSame (name "a{") &&
    !(name "a.b").isSame (name "a") && !(name "\\221").isSame (name "\\253") &&
  [("foo.example.net.", "Foo.ExamplE.net."), ("aol.com.", "AOL.COM."), ("www.gnu.ai.mit.edu.", "WWW.gnu.AI.mit.EDU."),
      ("69.2.0.192.in-addr.arpa.", "69.2.0.192.in-ADDR.ARPA.")].all (fun (a, b) => (read a).any fun a => (read b).any a.isSame) &&
  -- "A.B.C.D is a subdomain of B.C.D, C.D, D, and " "."
  ["B.C.D", "c.d", "D", "."].all (fun own => (name "A.B.C.D").isIn (name own)) && !(name "B.C.D").isIn (name "A.B.C.D") &&
    !(name "ab.c").isIn (name "b.c")

#guard names_of_domains

/-- spec 069 FR2, FR12: bytes of a label that are no part of it in a text (RFC 4343, 2.1): the names that the text has as examples in 2.2, with a
dot, spaces, a zero and a back-slash; a byte that needs no back-slash and has one; and what stands behind a back-slash and is nothing. -/
def bytes_of_labels : Bool :=
  let read (own : String) : Option Name := Name.read? own.toUTF8
  let donald : Name := ["Donald E. Eastlake 3rd".toUTF8, "example".toUTF8]
  let odd : Name := [hex [0x61, 0, 0x5c, 0xff, 0x7a], "example".toUTF8]
  read "Donald\\032E\\.\\032Eastlake\\0323rd.example." == some donald && donald.write == "Donald\\032E\\.\\032Eastlake\\0323rd.example.".toUTF8 &&
    read "a\\000\\\\\\255z.example." == some odd && odd.write == "a\\000\\\\\\255z.example.".toUTF8 &&
    read "\\046" == some [".".toUTF8] && read "\\a\\092.b" == some ["a\\".toUTF8, "b".toUTF8] && read "a\\." == some ["a.".toUTF8] &&
    (Name.write ["\"$();@~!".toUTF8]) == "\\\"\\$\\(\\)\\;\\@~!.".toUTF8 &&
    ["\\", "a\\", "\\0", "\\04", "\\04a", "\\256", "\\999", "a b", "é"].all fun own => (read own).isNone

#guard bytes_of_labels

/-- spec 069 FR2: the bytes of a name: a length before each label, and a zero (RFC 1035, 3.1). A pointer, whose first two bits are 1, is no
label here, nor is a length with one of these bits. -/
def bytes_of_names : Bool :=
  let parse (own : List UInt8) : Option Name := (Name.codec.parse (hex own)).toOption
  (Name.codec.write (name "ab.c")).toOption == some (hex [2, 0x61, 0x62, 1, 0x63, 0]) && parse [2, 0x61, 0x62, 1, 0x63, 0] == some (name "ab.c") &&
    parse [0] == some root &&
    [[], [1, 0x61], [2, 0x61, 0], [0, 0], [0xc0, 0], [0x40, 0x61, 0], [0x80, 0]].all (fun own => (parse own).isNone) &&
    (Name.codec.write (List.replicate 127 "a".toUTF8)).toOption.isSome && (Name.codec.write (List.replicate 128 "a".toUTF8)).toOption.isNone &&
    (Name.codec.write [.empty]).toOption.isNone

#guard bytes_of_names

/-- A record of the zone. -/
def service (owner : String) (priority weight port : Nat) (target : String) : Record :=
  { name := name owner, type := Type.service, data :=
      ((Srv.codec.write { priority, weight, port, target := name target }).toOption).getD .empty }

def address (owner : String) (own : List UInt8) : Record :=
  { name := name owner, type := Type.address, data := ⟨own.toArray⟩ }

/-- spec 069 FR12: records of one name: the same data count once (RFC 2181, 5), all have the lowest time (RFC 2181, 5.2), and a time with the
first bit is none (RFC 2181, 8). Those of another type, class or name are not among them. An alias has one name only (RFC 2181, 10.1). -/
def records_of_a_name : Bool :=
  let of (ttl : Nat) (last : UInt8) : Record := { address "A.test" [1, 2, 3, last] with ttl }
  let alias (a b : String) : Record := { name := name a, type := Type.alias, data := ((Name.codec.write (name b)).toOption).getD .empty }
  let shown (all : List Record) : List (Nat × Nat) := (recordsOf all (name "a.TEST") Type.address).map fun own => (own.ttl, (own.data.data.back?.getD 0).toNat)
  shown [of 7 1, of 5 2, of 9 1] == [(5, 1), (5, 2)] && shown [of (2 ^ 31 - 1) 1] == [(2147483647, 1)] && shown [of (2 ^ 31) 1, of 5 2] == [(0, 1), (0, 2)] &&
    shown [{ of 1 1 with type := Type.address6 }, { of 1 1 with class_ := 3 }, { of 1 1 with name := name "b.test" }] == [] &&
    canonical? [alias "a" "b", alias "b" "C"] (name "A") == some (name "C") && canonical? [alias "a" "b", alias "a" "B"] (name "a") == some (name "b") &&
    canonical? [alias "a" "b", alias "a" "c"] (name "a") == none && canonical? [alias "a" "a"] (name "a") == none &&
    addressesOf [address "a" [1, 2, 3], address "a" [1, 2, 3, 4], { address "a" [5, 6, 7, 8] with type := Type.address6 }] (name "a") == [hex [1, 2, 3, 4]]

#guard records_of_a_name

/-- Numbers that somebody has drawn, and 0 behind them. -/
def drawn : Nat → List Nat → Nat × List Nat
  | most, one :: more => (min one most, more)
  | _, [] => (0, [])

/-- The answer that RFC 2782 has for its "foobar" (Fictional example), with the addresses that come along. -/
def fictional : Reply := {
  answers := [service "_foobar._tcp.example.com" 0 1 9 "old-slow-box.example.com", service "_foobar._tcp.example.com" 0 3 9 "new-fast-box.example.com",
    service "_foobar._tcp.example.com" 1 0 9 "sysadmins-box.example.com", service "_foobar._tcp.example.com" 1 0 9 "server.example.com"]
  additional := [address "server.example.com" [172, 30, 79, 10], address "old-slow-box.example.com" [172, 30, 79, 11],
    address "sysadmins-box.example.com" [172, 30, 79, 12], address "new-fast-box.example.com" [172, 30, 79, 13]] }

/-- The last bytes of the addresses that are asked, by the numbers that are drawn. -/
def asked (reply : Reply) (numbers : List Nat) (takesOthers : Bool := true) : Option (List (Nat × Nat)) := do
  let question ← Srv.question? "foobar".toUTF8 "tcp".toUTF8 (name "example.com")
  let (found, _) ← reply.locate? drawn numbers question takesOthers
  return (found.attempts (name "example.com") 7 []).map fun (address, port) => ((address.toList.getLast?.getD 0).toNat, port)

/-- spec 069 FR12: the servers of the example in RFC 2782 (Fictional example): of 5 numbers 3 select the fast one, for the sum of the
weights is 4, and 0 is a number too. So it is not "three quarters of the logins" that go there, but between 3/5 and 4/5, by the order in
which the sums are made (erratum 8120). When neither is up, those of the next priority are asked. -/
def servers_of_rfc2782 : Bool :=
  Srv.question? "ldap".toUTF8 "tcp".toUTF8 (name "example.com") == some (name "_ldap._tcp.example.com") &&
    (Srv.question? "389".toUTF8 "tcp".toUTF8 (name "example.com")).isNone && (Srv.question? .empty "tcp".toUTF8 root).isNone &&
  [0, 1].all (fun n => asked fictional [n] == some [(11, 9), (13, 9), (12, 9), (10, 9)]) &&
    [2, 3, 4].all (fun n => asked fictional [n] == some [(13, 9), (11, 9), (12, 9), (10, 9)]) &&
  -- Only those that are asked first.
  asked fictional [0] false == some [(11, 9), (13, 9)] &&
  -- Any case of the letters, and "all of the RR's" have to be ones.
  asked { fictional with answers := fictional.answers.map fun own => { own with name := own.name.map Http.lower } } [0] ==
    some [(11, 9), (13, 9), (12, 9), (10, 9)] &&
  asked { fictional with answers := { name := name "_foobar._tcp.example.com", type := 33, data := "x".toUTF8 } :: fictional.answers } [0] == none &&
  -- One that is there twice counts once.
  asked { fictional with answers := service "_FOOBAR._tcp.example.com" 0 1 9 "OLD-slow-box.example.com" :: fictional.answers } [0] ==
    some [(11, 9), (13, 9), (12, 9), (10, 9)] &&
  -- A name that is an alias (RFC 1034, 3.6.2), and one of itself.
  (let alias (a b : String) : Record := { name := name a, type := 5, data := ((Name.codec.write (name b)).toOption).getD .empty }
   asked { fictional with answers := alias "_foobar._tcp.example.com" "X.test" :: fictional.answers.map fun own => { own with name := name "x.test" } } [0] ==
     some [(11, 9), (13, 9), (12, 9), (10, 9)] &&
   -- The domain can be one too, and then its addresses are those of the other name.
   Srv.Found.domain.attempts (name "a.test") 7 [alias "A.test" "b.test", address "b.test" [1, 2, 3, 4], address "c.test" [5, 6, 7, 8]] ==
     [("\x01\x02\x03\x04".toUTF8, 7)] &&
   Srv.Found.domain.unknown (name "a.test") [alias "a.test" "b.test", alias "b.test" "a.test"] == [name "a.test"] &&
   asked { answers := [alias "_foobar._tcp.example.com" "x.test", alias "x.test" "_foobar._tcp.example.com"] } [0] == none) &&
  -- "NO other services are supported", and a domain that has none of its own.
  asked { answers := [service "_foobar._tcp.example.com" 0 0 0 "."] } [] == some [] &&
    (({ answers := [service "_a._tcp.example.com" 0 0 0 "."] } : Reply).locate? drawn [] (name "_a._tcp.example.com")).map (·.1) == some .nowhere &&
    ({} : Reply).locate? drawn [] (name "_a._tcp.example.com") == some (.domain, []) &&
    ({ fictional with code := 3 } : Reply).locate? drawn [] (name "_foobar._tcp.example.com") == some (.domain, []) &&
    Srv.Found.domain.attempts (name "example.com") 7 [address "example.com" [1, 2, 3, 4]] == [("\x01\x02\x03\x04".toUTF8, 7)] &&
  -- What nobody has said, somebody has to ask for.
  (let less : Reply := { fictional with additional := fictional.additional.take 2 }
   let bare : Option Srv.Found := (less.locate? drawn [0] (name "_foobar._tcp.example.com")).map (·.1)
   bare.map (·.unknown (name "example.com") []) == some [name "new-fast-box.example.com", name "sysadmins-box.example.com"] &&
     -- Two services of one server need its address once.
     (Srv.Found.servers [({ priority := 0, weight := 0, port := 1, target := name "a" }, []),
       ({ priority := 1, weight := 0, port := 2, target := name "A" }, [])]).unknown root [] == [name "a"] &&
     bare.map (·.unknown (name "example.com") fictional.additional) == some []) &&
    Srv.Found.domain.unknown (name "a") [] == [name "a"] &&
  -- An answer that has no room for all of them says nothing.
  (Reply.locate? drawn [] { fictional with isCut := true } (name "_foobar._tcp.example.com")).map (·.1) == some .again

#guard servers_of_rfc2782

/-- spec 069 FR12: how often each of some is the first, among all numbers that can be drawn: as often as its weight, and one with the weight 0
once, or else the first of the others once more (RFC 2782, The format of the SRV RR). -/
def weights_of_rfc2782 : Bool :=
  let firsts (weights : List Nat) : List Nat :=
    let all : List Srv := weights.zipIdx.map fun (weight, i) => { priority := 0, weight, port := i, target := root }
    let chosen := (List.range (Srv.sum all + 1)).filterMap fun n => (Srv.select n 0 (Srv.arranged all)).map (·.1.port)
    weights.zipIdx.map fun (_, i) => chosen.count i
  firsts [3, 0, 5] == [3, 1, 5] && firsts [1, 3] == [2, 3] && firsts [0, 0] == [1, 0] && firsts [0, 0, 2] == [1, 0, 2]

#guard weights_of_rfc2782

end Net.Test.Dns
