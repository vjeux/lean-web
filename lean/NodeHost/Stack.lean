import Node.Cpp.Library

/-!
# Stacks of pointers

The `sk_TYPE_…` functions of OpenSSL by their page `DEFINE_STACK_OF(3)`: a list that a program of C++ asks for by its pointer. In memory it is its length, how many pointers there is room for, and where these are. Nobody reads
that but this file, for the type `OPENSSL_STACK` is only declared in OpenSSL's headers. A stack that is null has no elements, and its length is -1. What a stack does with an element that is null is from
[`crypto/stack/stack.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/stack/stack.c).
-/

namespace NodeHost.Stack

open Node.Cpp (M Ptr load store alloc)

variable [Node.Cpp.Surroundings]

/-- `sk_TYPE_new_null()`, and `sk_TYPE_new()`, whose function to compare elements only those ask that look for one. -/
def new : M Ptr := do
  let p ← alloc 24
  store p (0 : UInt64)
  store (p +ₚ 8) (0 : UInt64)
  store (p +ₚ 16) Ptr.null
  return p

def size (stack : Ptr) : M Nat := return (← load UInt64 stack).toNat
def items (stack : Ptr) : M Ptr := load Ptr (stack +ₚ 16)
def setSize (stack : Ptr) (n : Nat) : M Unit := store stack (UInt64.ofNat n)

/-- `sk_TYPE_num(sk)` -/
def num (stack : Ptr) : M Int32 := do if stack == .null then return -1 else return Int32.ofNat (← size stack)

/-- `sk_TYPE_value(sk, idx)`: null for an index that is not there. -/
def value (stack : Ptr) (i : Int32) : M Ptr := do
  if stack == .null || i < 0 then return .null
  if i.toNatClampNeg ≥ (← size stack) then return .null
  load Ptr ((← items stack) +ₚ 8 * i.toNatClampNeg)

/-- `sk_TYPE_push(sk, ptr)`: an element behind the last one. It gives how many there are then, or 0 when `sk` is null. -/
def push (stack p : Ptr) : M Int32 := do
  if stack == .null then return 0
  let n ← size stack
  let room := (← load UInt64 (stack +ₚ 8)).toNat
  if n ≥ room then
    let more := max 4 (2 * room)
    let (old, all) := (← items stack, ← alloc (8 * more))
    if n > 0 then Node.Cpp.copy (8 * n) all old
    Node.Cpp.free old
    store (stack +ₚ 8) (UInt64.ofNat more)
    store (stack +ₚ 16) all
  store ((← items stack) +ₚ 8 * n) p
  setSize stack (n + 1)
  return Int32.ofNat (n + 1)

/-- `sk_TYPE_delete(sk, i)`: takes an element out, and gives it; null for an index that is not there. -/
def delete (stack : Ptr) (i : Int32) : M Ptr := do
  if stack == .null || i < 0 then return .null
  let (n, i) := (← size stack, i.toNatClampNeg)
  if i ≥ n then return .null
  let all ← items stack
  let p ← load Ptr (all +ₚ 8 * i)
  if i + 1 < n then Node.Cpp.copy (8 * (n - i - 1)) (all +ₚ 8 * i) (all +ₚ 8 * (i + 1))
  setSize stack (n - 1)
  return p

/-- `sk_TYPE_pop(sk)`: the last element. -/
def pop (stack : Ptr) : M Ptr := do
  if stack == .null then return .null
  delete stack (Int32.ofNat (← size stack) - 1)

/-- `sk_TYPE_free(sk)` -/
def free (stack : Ptr) : M Unit := do
  if stack == .null then return
  Node.Cpp.free (← items stack)
  Node.Cpp.free stack

/-- `sk_TYPE_pop_free(sk, freefunc)`: the function for each element, and then the stack. An element that is null has none. -/
def popFree (call : (f p : Ptr) → M Unit) (stack f : Ptr) : M Unit := do
  if stack == .null then return
  for i in List.range (← size stack) do
    let p ← load Ptr ((← items stack) +ₚ 8 * i)
    if p != .null then call f p
  free stack

/-- The functions of the headers that only have the compiler look at a type (`ossl_check_TYPE_type`): they give back what they get. -/
def same (p : Ptr) : M Ptr := return p

end NodeHost.Stack
