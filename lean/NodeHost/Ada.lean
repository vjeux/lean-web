import NodeHost.Gen.Pieces
import NodeHost.Gen.Stops

/-!
# ada: the URL Standard for Node's C++

The URL Standard is there as algorithms (`spec-data/url`), and what ada's functions are by them stands in `spec-data/node-source/26.15.1/ada.notation`. Here the objects of C++ get what these give: a `url_aggregator`
is its text and the places of its parts, a `url` the parts themselves. A URL goes back into an algorithm as its text, for all that it says is in it.
-/

namespace NodeHost.Ada

open Ecma Ecma.Machine
open Node.Cpp (M Ptr Byte Stop State Answer load store alloc missing undefined writeBytes)
open Node.Cpp.Library (bytesFrom)
open NodeProgram.Gen

variable [Runner]

/-- The bytes of a `std::string_view` as a String. -/
def viewAt (p : Ptr) : M Val := do
  let n := (← load UInt64 (p +ₚ 8)).toNat
  return strOf ((← bytesFrom (← load Ptr p) n).map (·.toNat))

/-- The bytes of a `std::string` as a String. -/
def stringAt (p : Ptr) : M Val := do
  let v ← Node.Cpp.Std.Text.view p
  return strOf ((← bytesFrom v.data v.size).map (·.toNat))

/-- A view or a string that a pointer leads to, or null. -/
def atOrNull (read : Ptr → M Val) (p : Ptr) : M Val := if p == .null then return .null else read p

def unitsOf (v : Val) : M (List UInt8) := match v with
  | .str s => return (Js.strUnits s).map (·.toUInt8)
  | v => notSo v "a text"

/-- A new `std::string`. -/
def putString (place : Ptr) (v : Val) : M Unit := do
  let bytes ← unitsOf v
  let p ← Node.Cpp.allocWith (bytes.map Byte.number).toArray
  Node.Cpp.Std.StringOf.part 1 place p (UInt64.ofNat bytes.length)
  Node.Cpp.free p

/-- A new `std::optional<std::string>`: none for null. -/
def putOptional (place : Ptr) (v : Val) : M Unit := match v with
  | .null => store (place +ₚ 32) false
  | v => do putString place v; store (place +ₚ 32) true

/-- The elements of a List. -/
def partsOf (v : Val) : M (List Val) := do match v with
  | .list r => return Js.elems (← inner).store r
  | v => notSo v "a List"

/-! ## The classes: `url_base` has a table, whether it's valid and whether its path is opaque at 8 and 9, the kind of its host at 10, and its scheme at 11 -/

/-- Where a `url_aggregator` has the places of its parts, and where its text. -/
def atComponents : Nat := 12
def atText : Nat := 48
/-- How many bytes of a `tl::expected` are its value, before the one that says whether it's there. -/
def sizeOfAggregator : Nat := size_of_tl_expected_url_aggregator_errors - 8
def sizeOfUrl : Nat := size_of_ada_url

def putBase (place : Ptr) (type isOpaque : Val) : M Unit := do
  Node.Cpp.zero 8 place
  store (place +ₚ 8) true
  store (place +ₚ 9) (← truth isOpaque)
  store (place +ₚ 10) (0 : UInt8)
  store (place +ₚ at_ada_url_base_type) (← (whole type : M UInt8))

/-- A new `url_aggregator`. -/
def putAggregator (place : Ptr) (url : Val) : M Unit := do
  let type :: isOpaque :: parts :: _ ← partsOf url | notSo url "a URL"
  putBase place type isOpaque
  let text :: places ← partsOf parts | notSo parts "the parts of a URL"
  for (v, i) in places.zipIdx do store (place +ₚ (atComponents + 4 * i)) (← (whole v : M UInt32))
  putString (place +ₚ atText) text

/-- A new `url`. -/
def putUrl (place : Ptr) (url : Val) : M Unit := do
  let [type, isOpaque, _, host, path, query, fragment, port, username, password, scheme] ← partsOf url | notSo url "a URL"
  putBase place type isOpaque
  putOptional (place +ₚ at_ada_url_host) host
  putString (place +ₚ 56) path
  putOptional (place +ₚ at_ada_url_query) query
  putOptional (place +ₚ at_ada_url_hash) fragment
  match port with
  | .null => store (place +ₚ 170) false
  | v => store (place +ₚ 168) (← (whole v : M UInt16)); store (place +ₚ 170) true
  putString (place +ₚ at_ada_url_username) username
  putString (place +ₚ at_ada_url_password) password
  putString (place +ₚ 240) scheme

/-- What a URL has of strings goes with it. -/
def finishAggregator (place : Ptr) : M Unit := Node.Cpp.Std.Text.finish (place +ₚ atText)
def finishUrl (place : Ptr) : M Unit := do
  for k in [at_ada_url_host, at_ada_url_query, at_ada_url_hash] do
    if ← load Bool (place +ₚ (k + 32)) then Node.Cpp.Std.Text.finish (place +ₚ k)
  for k in [56, at_ada_url_username, at_ada_url_password, 240] do Node.Cpp.Std.Text.finish (place +ₚ k)

/-- `ada::result<T>`: a URL, or that there is none. -/
def putResult (size : Nat) (put : Ptr → Val → M Unit) (place : Ptr) (url : Val) : M Unit := do
  let hasValue := place +ₚ size
  if isWord url n%"failure" then
    Node.Cpp.zero 1 place
    store hasValue false
  else
    put place url
    store hasValue true

/-- The text of a `url_aggregator`. -/
def textOf (this : Ptr) : M Val := stringAt (this +ₚ atText)
/-- One of its places. -/
def placeIn (this : Ptr) (i : Nat) : M Nat := return (← load UInt32 (this +ₚ (atComponents + 4 * i))).toNat
/-- A view of its text, from a place up to another one. -/
def viewOf (result this : Ptr) (from_ to_ : Nat) : M Unit := do
  let v ← Node.Cpp.Std.Text.view (this +ₚ atText)
  store result (v.data +ₚ from_)
  store (result +ₚ 8) (UInt64.ofNat (to_ - from_))

/-- A `url` as its text. -/
def serialized (this : Ptr) : M Val := do
  let units (p : Ptr) : M (List Nat) := do match ← stringAt p with | .str s => return Js.strUnits s | _ => return []
  let text (s : String) : List Nat := s.toList.map (·.toNat)
  let optional (k : Nat) (before : String) : M (List Nat) := do
    if ← load Bool (this +ₚ (k + 32)) then return text before ++ (← units (this +ₚ k)) else return []
  let scheme ← units (this +ₚ 240)
  let path ← units (this +ₚ 56)
  let (username, password) := (← units (this +ₚ at_ada_url_username), ← units (this +ₚ at_ada_url_password))
  let credentials := if username.isEmpty && password.isEmpty then [] else username ++ (if password.isEmpty then [] else text ":" ++ password) ++ text "@"
  let port ← if ← load Bool (this +ₚ 170) then pure (text s!":{(← load UInt16 (this +ₚ 168)).toNat}") else pure []
  let isOpaque ← load Bool (this +ₚ 9)
  let host ← if ← load Bool (this +ₚ (at_ada_url_host + 32)) then pure (text "//" ++ credentials ++ (← units (this +ₚ at_ada_url_host)) ++ port)
    else pure (if !isOpaque && path.take 2 == text "//" then text "/." else [])
  return strOf (scheme ++ text ":" ++ host ++ path ++ (← optional at_ada_url_query "?") ++ (← optional at_ada_url_hash "#"))

/-- A setter of a `url_aggregator`: whether it took the value. -/
def setter (kind : Name) (this value : Ptr) : M Bool := do
  let answer ← call n%"ada::set" [.enum kind, ← textOf this, ← viewAt value]
  let [took, url] ← partsOf answer | notSo answer "what a setter gives"
  finishAggregator this
  putAggregator this url
  truth took

def api : OutsideAda :=
  Gen.ada {
    -- A scheme as a number: its characters are the digits, the first one the lowest.
    ada_scheme_details_make_key := fun view => do
      let all ← bytesFrom (← load Ptr view) (← load UInt64 (view +ₚ 8)).toNat
      return UInt64.ofNat (all.foldr (fun b n => 256 * n + b.toNat) 0)
    -- `ignore_case`, and two `std::optional<char>`.
    ada_url_pattern_compile_component_options_url_pattern_compile_component_options := fun this delimiter start => do
      store this false
      Node.Cpp.copy 2 (this +ₚ 1) delimiter
      Node.Cpp.copy 2 (this +ₚ 3) start
    ada_parse := fun result input base => do
      putResult sizeOfAggregator putAggregator result (← call n%"ada::parse" [← viewAt input, ← atOrNull textOf base])
    ada_parse_2 := fun result input base => do
      if base != .null then missing "ada::parse<ada::url> with a base"
      putResult sizeOfUrl putUrl result (← call n%"ada::parse" [← viewAt input, .null])
    ada_can_parse := fun input base => do truth (← call n%"ada::can_parse" [← viewAt input, ← atOrNull viewAt base])
    ada_href_from_file := fun result path => do putString result (← call n%"ada::href_from_file" [← viewAt path])
    ada_idna_to_ascii := fun result text => do putString result (← call n%"ada::idna::to_ascii" [← viewAt text])
    ada_idna_to_unicode := fun result text => do putString result (← call n%"ada::idna::to_unicode" [← viewAt text])
    ada_unicode_percent_decode := fun result text _ => do putString result (← call n%"ada::unicode::percent_decode" [← viewAt text])
    ada_url_aggregator_get_components := fun this => return this +ₚ atComponents
    ada_url_aggregator_get_href := fun result this => do viewOf result this 0 (← Node.Cpp.Std.Text.view (this +ₚ atText)).size
    ada_url_aggregator_get_hostname := fun result this => do
      let (start, stop) := (← placeIn this 2, ← placeIn this 3)
      -- The `@` in front of a host is none of it.
      let v ← Node.Cpp.Std.Text.view (this +ₚ atText)
      let isBehind ← if start < stop then pure ((← load UInt8 (v.data +ₚ start)) == 64) else pure false
      viewOf result this (if isBehind then start + 1 else start) stop
    ada_url_aggregator_get_pathname := fun result this => do
      let (start, search, hash) := (← placeIn this 5, ← placeIn this 6, ← placeIn this 7)
      viewOf result this start (min (min search hash) (← Node.Cpp.Std.Text.view (this +ₚ atText)).size)
    ada_url_aggregator_set_hash := fun this value => do let _ ← setter n%"hash" this value
    ada_url_aggregator_set_search := fun this value => do let _ ← setter n%"search" this value
    ada_url_aggregator_set_host := setter n%"host"
    ada_url_aggregator_set_hostname := setter n%"hostname"
    ada_url_aggregator_set_href := setter n%"href"
    ada_url_aggregator_set_password := setter n%"password"
    ada_url_aggregator_set_pathname := setter n%"pathname"
    ada_url_aggregator_set_port := setter n%"port"
    ada_url_aggregator_set_protocol := setter n%"protocol"
    ada_url_aggregator_set_username := setter n%"username"
    ada_url_get_href := fun result this => do putString result (← serialized this)
    ada_url_has_hostname := fun this => load Bool (this +ₚ (at_ada_url_host + 32))
    ada_url_get_hostname := fun result this => do
      if ← load Bool (this +ₚ (at_ada_url_host + 32)) then putString result (← stringAt (this +ₚ at_ada_url_host)) else Node.Cpp.Std.StringOf.empty 1 result
    ada_url_set_hostname := fun this value => do
      let answer ← call n%"ada::set" [.enum n%"hostname", ← serialized this, ← viewAt value]
      let [took, url] ← partsOf answer | notSo answer "what a setter gives"
      finishUrl this
      putUrl this url
      truth took
    tl_detail_expected_storage_base_expected_storage_base := fun this => do
      -- `result<url_aggregator>()` has a URL without anything in it.
      Node.Cpp.zero size_of_tl_expected_url_aggregator_errors this
      store (this +ₚ 8) true
      Node.Cpp.Std.StringOf.empty 1 (this +ₚ atText)
      store (this +ₚ sizeOfAggregator) true
    tl_detail_expected_storage_base_end_expected_storage_base := fun this => do if ← load Bool (this +ₚ sizeOfAggregator) then finishAggregator this
    tl_detail_expected_storage_base_end_expected_storage_base_2 := fun this => do if ← load Bool (this +ₚ sizeOfUrl) then finishUrl this
    tl_detail_expected_move_assign_base_operatorIs := fun this other => do
      if ← load Bool (this +ₚ sizeOfAggregator) then finishAggregator this
      Node.Cpp.copy size_of_tl_expected_url_aggregator_errors this other
      if ← load Bool (other +ₚ sizeOfAggregator) then
        Node.Cpp.Std.StringOf.ofMoved 1 (this +ₚ atText) (other +ₚ atText)
      return this
    tl_expected_has_value := fun this => load Bool (this +ₚ sizeOfAggregator)
    tl_expected_operator_bool := fun this => load Bool (this +ₚ sizeOfAggregator)
    tl_expected_operator_bool_2 := fun this => load Bool (this +ₚ sizeOfUrl)
    tl_expected_operatorMinusMore := fun this => return this
    tl_expected_operatorMinusMore_2 := fun this => return this
    tl_expected_operatorStar := fun this => return this
    tl_expected_value := fun this => do if ← load Bool (this +ₚ sizeOfAggregator) then return this else Node.Cpp.stop (.check "tl::expected::value of an error") }

end NodeHost.Ada
