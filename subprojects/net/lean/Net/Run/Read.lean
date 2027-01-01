import Net.Http.Client
import Net.Http.Http1
import Protocol.Json

/-!
# What requests have in common

Bytes are strings where they are UTF-8, and lists of numbers where they are not; `hex` fields have digits. Fields of a message
are a list of `[<name>, <value>]`, and an address is a string.
-/

namespace Net.Run

open Protocol (Json)
open Net.Http

/-- An answer, or what is wrong with the request. -/
abbrev Answer := Except String Json

def flag (r : Json) (name : String) (other : Bool := false) : Except String Bool := r.getD name Json.bool? other

/-- Bytes that a request has to have. -/
def bytes (r : Json) (name : String) : Except String Bytes := r.get name Json.bytes?

/-- Bytes that it can have. -/
def bytes? (r : Json) (name : String) : Except String (Option Bytes) := r.getD name (fun own => (Json.bytes? own).map some) none

/-- Bytes in hexadecimal digits. -/
def digits (r : Json) (name : String) : Except String Bytes := r.get name Json.hex?

def digits? (r : Json) (name : String) : Except String (Option Bytes) := r.getD name (fun own => (Json.hex? own).map some) none

def nat (r : Json) (name : String) : Except String Nat := r.get name Json.nat?

def nat? (r : Json) (name : String) : Except String (Option Nat) := r.getD name (fun own => (Json.nat? own).map some) none

/-- A time, in seconds since 1970. -/
def time (r : Json) (name : String) : Except String Time := r.get name Json.int?

def strings (r : Json) (name : String) : Except String (List String) :=
  r.getD name (fun own => (Json.arr? own).bind (·.mapM Json.str?)) []

def uri (r : Json) (name : String) : Except String Uri := return Uri.parse (← bytes r name)

def pair? : Json → Option (Bytes × Bytes)
  | .arr [a, b] => do return (← a.bytes?, ← b.bytes?)
  | _ => none

/-- The fields of a message. -/
def fields (r : Json) (name : String := "fields") : Except String Fields :=
  r.getD name (fun own => (Json.arr? own).bind (·.mapM fun one => (pair? one).map fun (name, value) => { name, value })) []

def ofFields (own : Fields) : Json :=
  .arr (own.map fun one => .arr [.ofBytes one.name, .ofBytes one.value])

def ofOption {α : Type} (write : α → Json) (own : Option α) : Json :=
  own.elim .null write

def ofNat (n : Nat) : Json := .num n

def ofParameters (own : List Parameter) : Json :=
  .arr (own.map fun (name, value) => .arr [.ofBytes name, .ofBytes value])

def ofUri (own : Uri) : Json := .ofBytes own.write

/-- The name of a value without arguments, or of the first word of one that has some. What is long is shown in several lines, and then the
end of one stands behind that word. -/
def nameOf {α : Type} [Repr α] (own : α) : String :=
  let word := ((toString (repr own)).takeWhile (!·.isWhitespace)).toString
  ((word.replace "(" "").splitOn ".").getLastD word

def named {α : Type} [Repr α] (own : α) : Json := .str (nameOf own)

/-- One of these by its name. -/
def oneOf {α : Type} (all : List (String × α)) (r : Json) (name : String) : Except String α :=
  r.get name fun own => own.str?.bind (all.lookup ·)

/-- A response: its `status`, and what else it has. -/
def response (r : Json) : Except String Response := do
  return {
    status := ← nat r "status", reason := (← bytes? r "reason").getD .empty, version := { major := 1, minor := 1 }
    headers := ← fields r, content := (← bytes? r "content").getD .empty, trailers := ← fields r "trailers"
    isComplete := ← flag r "isComplete" true }

def ofResponse (own : Response) : Json :=
  .obj [("status", ofNat own.status), ("reason", .ofBytes own.reason), ("fields", ofFields own.headers),
    ("content", .ofBytes own.content), ("trailers", ofFields own.trailers), ("isComplete", .bool own.isComplete)]

end Net.Run
