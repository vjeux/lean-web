/-!
# The three spaces of packet numbers

"kPacketNumberSpace: An enum to enumerate the three packet number spaces" (RFC 9002, A.2). Which packets are in which one says RFC 9000, 12.3. What is kept for each of them
stands in a `PerSpace`.
-/

namespace Net.Quic

/-- `enum kPacketNumberSpace { Initial, Handshake, ApplicationData, }` (RFC 9002, A.2). -/
inductive NumberSpace where
  /-- "Initial space: All Initial packets (Section 17.2.2) are in this space" (see RFC 9000, 12.3). -/
  | initial
  /-- "Handshake space: All Handshake packets (Section 17.2.4) are in this space" (see RFC 9000, 12.3). -/
  | handshake
  /-- "Application data space: All 0-RTT (Section 17.2.3) and 1-RTT (Section 17.3.1) packets are in this space" (see RFC 9000, 12.3). -/
  | application
deriving DecidableEq, Repr

/-- All of them, in the order in which a handshake comes to them. -/
def NumberSpace.all : List NumberSpace := [.initial, .handshake, .application]

/-- Something for each of them. [RFC 9000: 19.3/9] -/
structure PerSpace (α : Type) where
  initial : α
  handshake : α
  application : α
deriving DecidableEq, Repr

namespace PerSpace

variable {α : Type}

/-- The same for each. -/
def same (own : α) : PerSpace α := { initial := own, handshake := own, application := own }

def get (own : PerSpace α) : NumberSpace → α
  | .initial => own.initial
  | .handshake => own.handshake
  | .application => own.application

def set (own : PerSpace α) (space : NumberSpace) (value : α) : PerSpace α :=
  match space with
  | .initial => { own with initial := value }
  | .handshake => { own with handshake := value }
  | .application => { own with application := value }

/-- With the one of a space changed. -/
def modify (own : PerSpace α) (space : NumberSpace) (next : α → α) : PerSpace α :=
  own.set space (next (own.get space))



/-- All three, in their order, each with its space. -/
def toList (own : PerSpace α) : List (NumberSpace × α) :=
  NumberSpace.all.map fun space => (space, own.get space)

theorem get_set (own : PerSpace α) (space other : NumberSpace) (value : α) :
    (own.set space value).get other = if other = space then value else own.get other := by
  cases space <;> cases other <;> rfl

end PerSpace

end Net.Quic
