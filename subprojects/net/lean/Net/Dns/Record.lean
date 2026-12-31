import Net.Dns.Name

/-!
# Records of the DNS, and what an answer has of them

What a client gets when it has asked for a name: records, each about a name. How they stand in a message comes with the messages; the names in
the data of a record are written here without pointers, as whoever has read the message writes them out.
-/

namespace Net.Dns

/-- The class of the Internet, `IN` (see RFC 1035, 3.2.4): "The only CLASS in global use at this time is the "IN" (Internet) CLASS" (RFC 4343,
3.3). -/
def Class.internet : Nat := 1

/-- The types of records that are named here: that of an address, `A`, and of an alias, `CNAME` (see RFC 1035, 3.2.2), and that of an address of
IPv6, for which "[t]he IANA assigned value of the type is 28 (decimal)" (RFC 3596, 2.1). -/
def Type.address : Nat := 1
@[inherit_doc Type.address] def Type.address6 : Nat := 28
@[inherit_doc Type.address] def Type.alias : Nat := 5

/-- A record: "Each DNS Resource Record (RR) has a label, class, type, and data", and "also […] a time to live (TTL)" (RFC 2181, 5; RFC 2181,
5.2). How it is written is not here (see RFC 1035, 3.2.1). -/
structure Record where
  /-- Whom it is about. -/
  name : Name
  type : Nat
  class_ : Nat := Class.internet
  /-- For how many seconds it can be kept, as it came: `seconds` is what that means. -/
  ttl : Nat := 0
  data : Bytes
deriving DecidableEq, Repr

/-- For how many seconds it can be kept: "a TTL value is an unsigned number, with a minimum value of 0, and a maximum value of 2147483647", and
"Implementations should treat TTL values received with the most significant bit set as if the entire value received was zero" (RFC 2181, 8). -/
def Record.seconds (own : Record) : Nat :=
  if own.ttl < 2 ^ 31 then own.ttl else 0

/-- An answer: what it says of its question, and its records. -/
structure Reply where
  /-- `RCODE`: 0 when nothing is wrong (see RFC 1035, 4.1.1). -/
  code : Nat := 0
  /-- `TC`, that not all has found room (see RFC 1035, 4.1.1). "When a DNS client receives a reply with TC set, it should ignore that response,
  and query again, using a mechanism, such as a TCP connection, that will permit larger replies" (RFC 2181, 9). -/
  isCut : Bool := false
  answers : List Record := []
  /-- Records that nobody has asked for, and that whoever answers thinks are of use. -/
  additional : List Record := []
deriving DecidableEq, Repr

/-- The records about a name of one type and of the class of the Internet, each data once: "It is meaningless for two records to ever have label,
class, type and data all equal" (RFC 2181, 5). "Should a client receive a response containing RRs from an RRSet with differing TTLs", the source
that it asks is one whose word it takes, so it treats them "for all purposes as if all TTLs in the RRSet had been set to the value of the lowest
TTL in the RRSet" (RFC 2181, 5.2). -/
def recordsOf (all : List Record) (name : Name) (type : Nat) : List Record :=
  let own := all.filter fun one => one.type = type && one.class_ = Class.internet && one.name.isSame name
  let lowest := (own.map (·.seconds)).min?.getD 0
  (own.eraseDupsBy (·.data == ·.data)).map fun one => { one with ttl := lowest }

/-- The name that some records are about where one asks for this: "A CNAME RR identifies its owner name as an alias, and specifies the
corresponding canonical name in the RDATA section of the RR", and "CNAME chains should be followed and CNAME loops signalled as an error"
(RFC 1034, 3.6.2). "There may be only one such canonical name for any one alias" (RFC 2181, 10.1), so `none` where there are several, as for a
loop, and where the data are no name. Among `n` records no chain is longer than that. -/
def canonical? (all : List Record) (name : Name) : Option Name :=
  go (all.length + 1) name
where
  go : Nat → Name → Option Name
    | 0, _ => none
    | fuel + 1, name => do
      let own ← (recordsOf all name Type.alias).mapM fun one => (Name.codec.parse one.data).toOption
      match own.eraseDupsBy Name.isSame with
      | [] => some name
      | [one] => go fuel one
      | _ => none

/-- The addresses of a name among some records, of both kinds: "where this document refers to "address records", it means A RR's, AAAA RR's, or
their most modern equivalent" (RFC 2782, Overview and rationale). One has 4 bytes (see RFC 1035, 3.4.1), the other 16: "A 128 bit IPv6 address is
encoded in the data portion of an AAAA resource record in network byte order" (RFC 3596, 2.2). When the name is an alias, they are those of the
name that it stands for. -/
def addressesOf (all : List Record) (name : Name) : List Bytes :=
  match canonical? all name with
  | none => []
  | some name => ((recordsOf all name Type.address).filter (·.data.size = 4) ++
      (recordsOf all name Type.address6).filter (·.data.size = 16)).map (·.data)

end Net.Dns
