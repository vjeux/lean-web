import Net.Dns.Record

/-!
# Which server offers a service

RFC 2782: a client asks for the `SRV` records of a service in a domain, puts them in order by their priority and their weight, and
connects to the first one that it can reach. What the network answers is handed in, and so is what is random.
-/

namespace Net.Dns

/-- The number of the type: "The IANA has assigned RR type value 33 to the SRV RR" (RFC 2782, IANA Considerations). -/
def Type.service : Nat := 33

/-- What a record says: `_Service._Proto.Name TTL Class SRV Priority Weight Port Target` (RFC 2782, The format of the SRV RR). Whom it is
about and how long it holds is said by the record around it. -/
structure Srv where
  /-- "The priority of this target host." -/
  priority : Nat
  /-- "The weight field specifies a relative weight for entries with the same priority." -/
  weight : Nat
  /-- "The port on this target host of this service." -/
  port : Nat
  /-- "The domain name of the target host." -/
  target : Name
deriving DecidableEq, Repr

/-- Whether two say the same, whatever case the letters of their names have (see RFC 1035, 2.3.3). -/
def Srv.isSame (a b : Srv) : Bool :=
  a.priority = b.priority && a.weight = b.weight && a.port = b.port && a.target.isSame b.target

/-- The data of one: priority, weight and port are each "a 16 bit unsigned integer in network byte order", and of the target "name
compression is not to be used for this field", so that no pointer can stand in it (RFC 2782, The format of the SRV RR). A server that
puts one there all the same is understood by whoever reads the message, for the data of a `Record` have none. -/
def Srv.codec : Codec Srv :=
  (((Codec.number 2).called "priority").and fun _ => ((Codec.number 2).called "weight").and fun _ =>
      ((Codec.number 2).called "port").and fun _ => Name.codec.called "target").as
    (fun (priority, weight, port, target) => { priority, weight, port, target })
    (fun own => (own.priority, own.weight, own.port, own.target))

/-! ## The question -/

/-- The name that is asked for: "Do a lookup for QNAME=_service._protocol.target" (RFC 2782, Usage rules), each with "[a]n underscore (_)"
in front of it "to avoid collisions with DNS labels that occur in nature" (RFC 2782, The format of the SRV RR). `none` when they are no
labels of a name, and for a number, for "[p]ort numbers SHOULD NOT be used in place of the symbolic service or protocol names" (RFC 2782,
Notes). Nothing here asks by itself: whoever does has the name of the service from the text of its protocol, for "[s]ervice SRV records
SHOULD NOT be used in the absence of such specification" (RFC 2782, Applicability Statement), and where "Assigned Numbers names the
service indicated, that name is the only name which is legal for SRV lookups" (RFC 2782, The format of the SRV RR). -/
def Srv.question? (service protocol : Bytes) (domain : Name) : Option Name :=
  let isSymbol (own : Bytes) : Bool := own.toList.any fun b => !(0x30 ≤ b && b ≤ 0x39)
  let name : Name := ("_".toUTF8 ++ service) :: ("_".toUTF8 ++ protocol) :: domain
  if isSymbol service && isSymbol protocol && name.isValid then some name else none

/-! ## The order -/

/-- The sum of some weights. -/
def Srv.sum (all : List Srv) : Nat :=
  (all.map (·.weight)).sum

/-- Those that have not been ordered yet, "in any order, except that all those with weight 0 are placed at the beginning of the list"
(RFC 2782, The format of the SRV RR). -/
def Srv.arranged (all : List Srv) : List Srv :=
  all.filter (·.weight = 0) ++ all.filter (·.weight ≠ 0)

/-- The one that a number selects, with those that are left: "with each RR associate the running sum in the selected order. Then choose a
uniform random number between 0 and the sum computed (inclusive), and select the RR whose running sum value is the first in the selected
order which is greater than or equal to the random number selected" (RFC 2782, The format of the SRV RR). `before` is the sum of those in
front of these. -/
def Srv.select (number : Nat) : (before : Nat) → List Srv → Option (Srv × List Srv)
  | _, [] => none
  | before, own :: more =>
    if number ≤ before + own.weight then some (own, more)
    else (select number (before + own.weight) more).map fun (chosen, others) => (chosen, own :: others)

/-- Those of one priority in the order in which they are asked: "The target host specified in the selected SRV RR is the next one to be
contacted by the client. Remove this SRV RR from the set of the unordered SRV RRs and apply the described algorithm to the unordered SRV
RRs to select the next target host. Continue the ordering process until there are no unordered SRV RRs" (RFC 2782, The format of the SRV
RR). `draw sum` gives a number from 0 to `sum`, each as likely as the others, with what it draws from behind that. -/
def Srv.byWeight {σ : Type} (draw : Nat → σ → Nat × σ) : (fuel : Nat) → σ → List Srv → List Srv × σ
  | 0, state, all => (all, state)
  | fuel + 1, state, all =>
    let (number, next) := draw (sum all) state
    match select number 0 (arranged all) with
    | none => (all, state)
    | some (own, others) =>
      let (more, state) := byWeight draw fuel next others
      (own :: more, state)

/-- The lowest priority among some. -/
def Srv.lowest (all : List Srv) : Option Nat :=
  (all.map (·.priority)).min?

/-- All of them in order: "Sort the list by priority (lowest number first)", and "[f]or each distinct priority level", as long as "there
are still elements left at this priority level", one after the other as `byWeight` selects them (RFC 2782, Usage rules). -/
def Srv.ordered {σ : Type} (draw : Nat → σ → Nat × σ) : (fuel : Nat) → σ → List Srv → List Srv × σ
  | 0, state, _ => ([], state)
  | fuel + 1, state, all => match lowest all with
    | none => ([], state)
    | some priority =>
      let now := all.filter (·.priority = priority)
      let (first, state) := byWeight draw now.length state now
      let (more, state) := ordered draw fuel state (all.filter (·.priority ≠ priority))
      (first ++ more, state)

/-! ## Where the service is -/

/-- What a client knows behind the answer to its question. -/
inductive Srv.Found where
  /-- "If there is precisely one SRV RR, and its Target is "." (the root domain), abort" (RFC 2782, Usage rules): "the service is decidedly
  not available at this domain" (RFC 2782, The format of the SRV RR). -/
  | nowhere
  /-- These servers, to be asked one after the other, for "[a] client MUST attempt to contact the target host with the lowest-numbered
  priority it can reach" (RFC 2782, The format of the SRV RR). Each has the addresses that came along; where there are none, "the client
  MUST look up the address record(s)" (RFC 2782, Notes). -/
  | servers (all : List (Srv × List Bytes))
  /-- The answer has not all of its records, and says nothing: somebody has to ask again in a way that has room for them (see RFC 2181, 9), for
  "[i]f a truncated response comes back from an SRV query, the rules described in [RFC 2181] shall apply" (RFC 2782, Notes). -/
  | again
  /-- Nobody says where it is, and the domain itself is asked for its addresses, at the port that the service has by itself: "Do a lookup
  for QNAME=target, QCLASS=IN, QTYPE=A" (RFC 2782, Usage rules). -/
  | domain
deriving DecidableEq, Repr

/-- The names of which no address is known, so that somebody has to ask for them, once each: "query the DNS for address records for the Target
or use any such records found in the Additional Data section of the earlier SRV response" (RFC 2782, Usage rules). `known` are records that
came since then. Who has asked for one and got no address has done all that there is to do about it. -/
def Srv.Found.unknown (own : Srv.Found) (domain : Name) (known : List Record) : List Name := match own with
  | .nowhere | .again => []
  | .servers all =>
    ((all.filter fun (one, addresses) => addresses.isEmpty && (addressesOf known one.target).isEmpty).map (·.1.target)).eraseDupsBy Name.isSame
  | .domain => if (addressesOf known domain).isEmpty then [domain] else []

/-- Where to connect to, each address with its port, one after the other until one answers: "for each address record found, try to connect
to the (protocol, address, service)" (RFC 2782, Usage rules). `port` is the one that the service has by itself. -/
def Srv.Found.attempts (own : Srv.Found) (domain : Name) (port : Nat) (known : List Record) : List (Bytes × Nat) := match own with
  | .nowhere | .again => []
  | .servers all => all.flatMap fun (one, addresses) =>
    (if addresses.isEmpty then addressesOf known one.target else addresses).map (·, one.port)
  | .domain => (addressesOf known domain).map (·, port)

/-- The records of a service in an answer, each once. "A client MUST parse all of the RR's in the reply" (RFC 2782, Notes): when one of them is
none, nothing is known. -/
def Reply.services? (own : Reply) (question : Name) : Option (List Srv) := do
  let name ← canonical? own.answers question
  let all ← (recordsOf own.answers name Type.service).mapM fun one => (Srv.codec.parse one.data).toOption
  return all.eraseDupsBy Srv.isSame

/-- Where a service is by the answer to `question` (RFC 2782, Usage rules): "If the reply is NOERROR, ANCOUNT>0 and there is at least one
SRV RR which specifies the requested Service and Protocol in the reply", then what it says, in its order, and else the domain. The
addresses of a target are "any such records found in the Additional Data section of the earlier SRV response". Where a protocol has no use
for servers that stand in for others, its clients "may use or ignore SRV RRs with Priority higher than the RR with the lowest Priority for
a domain" (RFC 2782, Domain administrator advice): `takesOthers`. `none` when the answer is none, or has an alias of itself. -/
def Reply.locate? {σ : Type} (draw : Nat → σ → Nat × σ) (state : σ) (own : Reply) (question : Name) (takesOthers : Bool := true) :
    Option (Srv.Found × σ) := do
  if own.isCut then return (.again, state)
  if own.code ≠ 0 then return (.domain, state)
  let all ← own.services? question
  if all.isEmpty then return (.domain, state)
  if all.length = 1 && all.all (·.target == root) then return (.nowhere, state)
  let all := if takesOthers then all else all.filter fun one => Srv.lowest all == some one.priority
  let (all, state) := Srv.ordered draw all.length state all
  return (.servers (all.map fun one => (one, addressesOf own.additional one.target)), state)

/-! ## What holds of every order -/

/-- The record that a number selects is the first one whose running sum is as large, and nobody else is lost. -/
theorem Srv.select_spec {number before : Nat} {all : List Srv} {own : Srv} {others : List Srv}
    (h : select number before all = some (own, others)) :
    ∃ first last, all = first ++ own :: last ∧ others = first ++ last ∧ number ≤ before + sum (first ++ [own]) ∧
      (first ≠ [] → before + sum first < number) := by
  induction all generalizing before others with
  | nil => cases h
  | cons one more step =>
    rw [select] at h
    split at h
    · cases h
      exact ⟨[], more, rfl, rfl, by simpa [sum] using ‹_›, fun h => absurd rfl h⟩
    · obtain ⟨⟨chosen, rest⟩, found, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      obtain ⟨first, last, isAll, isRest, isEnough, isFirst⟩ := step found
      refine ⟨one :: first, last, by simp [isAll], by simp [isRest], ?_, fun _ => ?_⟩
      · simpa [sum, Nat.add_assoc] using isEnough
      · cases first with
        | nil => simp only [sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
        | cons => simpa [sum, Nat.add_assoc] using isFirst (by simp)

/-- Each number from 0 to the sum selects one. -/
theorem Srv.select_isSome {number before : Nat} {all : List Srv} (isSome : all ≠ []) (h : number ≤ before + sum all) :
    (select number before all).isSome := by
  induction all generalizing before with
  | nil => exact absurd rfl isSome
  | cons one more step =>
    rw [select]
    split
    · rfl
    · rw [Option.isSome_map]
      cases more with
      | nil => simp [sum] at h; omega
      | cons => exact step (by simp) (by simpa [sum, Nat.add_assoc] using h)

theorem Srv.arranged_perm (all : List Srv) : (arranged all).Perm all := by
  have := List.filter_append_perm (fun own : Srv => decide (own.weight = 0)) all
  simpa [arranged] using this

theorem Srv.byWeight_perm {σ : Type} (draw : Nat → σ → Nat × σ) (fuel : Nat) (state : σ) (all : List Srv) :
    (byWeight draw fuel state all).1.Perm all := by
  induction fuel generalizing state all with
  | zero => exact .refl _
  | succ fuel step =>
    simp only [byWeight]
    split
    · exact .refl _
    · rename_i own others h
      obtain ⟨first, last, isAll, isRest, _⟩ := select_spec h
      refine List.Perm.trans ?_ (arranged_perm all)
      rw [isAll]
      exact ((step _ others).cons own).trans (isRest ▸ List.perm_middle.symm)

/-- The lowest priority is that of one of them, no other one is lower, and fewer are left without those that have it. -/
theorem Srv.lowest_spec {all : List Srv} {priority : Nat} (h : lowest all = some priority) :
    (∀ one ∈ all, priority ≤ one.priority) ∧ (all.filter (·.priority ≠ priority)).length < all.length := by
  obtain ⟨isThere, isLeast⟩ := List.min?_eq_some_iff.mp h
  obtain ⟨own, isOwn, isSame⟩ := List.mem_map.mp isThere
  refine ⟨fun one isOne => isLeast _ (List.mem_map_of_mem isOne), ?_⟩
  exact List.length_filter_lt_length_iff_exists.mpr ⟨own, isOwn, by simp [isSame]⟩

/-- spec 069 FR12, FR23: whatever is drawn, each server is in the order once, and nobody else. -/
theorem Srv.ordered_perm {σ : Type} (draw : Nat → σ → Nat × σ) (fuel : Nat) (state : σ) (all : List Srv) (h : all.length ≤ fuel) :
    (ordered draw fuel state all).1.Perm all := by
  induction fuel generalizing state all with
  | zero => simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp h), ordered]
  | succ fuel step =>
    simp only [ordered]
    split
    · rename_i isNone
      simp [lowest] at isNone
      simp [isNone]
    · rename_i priority isLowest
      have isLess : (all.filter (·.priority ≠ priority)).length ≤ fuel := by have := (lowest_spec isLowest).2; omega
      refine ((byWeight_perm draw _ state _).append (step _ _ isLess)).trans ?_
      simpa using List.filter_append_perm (fun own : Srv => decide (own.priority = priority)) all

/-- spec 069 FR12, FR23: nobody is asked before one with a lower number: "A client MUST attempt to contact the target host with the
lowest-numbered priority it can reach" (RFC 2782, The format of the SRV RR). -/
theorem Srv.ordered_sorted {σ : Type} (draw : Nat → σ → Nat × σ) (fuel : Nat) (state : σ) (all : List Srv) (h : all.length ≤ fuel) :
    (ordered draw fuel state all).1.Pairwise (·.priority ≤ ·.priority) := by
  induction fuel generalizing state all with
  | zero => simp [ordered]
  | succ fuel step =>
    simp only [ordered]
    split
    · simp
    · rename_i priority isLowest
      have isLess : (all.filter (·.priority ≠ priority)).length ≤ fuel := by have := (lowest_spec isLowest).2; omega
      have first {one : Srv} {n : Nat} (isOne : one ∈ (byWeight draw n state (all.filter (·.priority = priority))).1) :
          one.priority = priority := by
        have := (byWeight_perm draw _ state _).mem_iff.mp isOne
        simpa using (List.mem_filter.mp this).2
      refine List.pairwise_append.mpr ⟨?_, step _ _ isLess, fun a isA b isB => ?_⟩
      · exact List.pairwise_of_forall_mem_list fun a isA b isB => by rw [first isA, first isB]; exact Nat.le_refl _
      · rw [first isA]
        exact (lowest_spec isLowest).1 b (List.mem_filter.mp ((ordered_perm draw fuel _ _ isLess).mem_iff.mp isB)).1

end Net.Dns
