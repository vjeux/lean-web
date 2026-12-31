import Net.Run.Dns

/-!
# What the program says of names

The answers of `Net.Run.Dns` to requests, as they are printed.
-/

namespace Net.Run.DnsTest

open Protocol (Json)

/-- What is answered to one of these questions. -/
def said (op : String) (fields : List (String × Json)) : Option String := do
  let run ← ofNames.lookup op
  return toString (← (run (.obj fields)).toOption)

/-- A server of `_a._tcp.example.org`. -/
def server (priority weight port : Nat) (target : String) : Json :=
  .obj [("name", .str "_a._tcp.example.org"), ("service", .arr [.num priority, .num weight, .num port, .str target])]

/-- spec 069 FR12, FR21: a name has both of its forms, and what was found has its name, however long the rest of it is where it is shown: a
list of servers goes over several lines. -/
def answers_about_names : Bool :=
  said "domainName" [("value", .str "a..b")] == some "null" &&
  said "domainName" [("value", .str "A\\.b.c"), ("other", .str "a\\.B.C")] ==
    some "{\"labels\":[\"A.b\",\"c\"],\"written\":\"A\\\\.b.c.\",\"bytes\":\"03412e62016300\",\"isSame\":true,\"isIn\":true}" &&
  said "service" [("service", .str "a"), ("protocol", .str "tcp"), ("domain", .str "example.org")] == some "\"_a._tcp.example.org.\"" &&
  said "service" [("service", .str "80"), ("protocol", .str "tcp"), ("domain", .str "example.org")] == some "null" &&
  (let question := ("question", Json.str "_a._tcp.example.org")
   let found (all : List Json) := said "locate" [question, ("answers", .arr all), ("draws", .arr [.num 1])]
   found [server 1 0 80 "spare.example.org", server 0 9 81 "large.example.org"] == some (
     "{\"found\":\"servers\",\"servers\":[{\"priority\":0,\"weight\":9,\"port\":81,\"target\":\"large.example.org.\",\"addresses\":[]}," ++
     "{\"priority\":1,\"weight\":0,\"port\":80,\"target\":\"spare.example.org.\",\"addresses\":[]}]," ++
     "\"unknown\":[\"large.example.org.\",\"spare.example.org.\"],\"attempts\":[]}") &&
   found [server 0 0 0 "."] == some "{\"found\":\"nowhere\",\"servers\":[],\"unknown\":[],\"attempts\":[]}" &&
   found [] == some "{\"found\":\"domain\",\"servers\":[],\"unknown\":[\".\"],\"attempts\":[]}" &&
   said "locate" [question, ("isCut", .bool true)] == some "{\"found\":\"again\",\"servers\":[],\"unknown\":[],\"attempts\":[]}")

#guard answers_about_names

end Net.Run.DnsTest
