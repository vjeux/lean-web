import NodeHost.World

/-!
# What a library calls back

C's library and the others get functions of the program by their pointers and call them: for each element of a list, to compare two, to read and write for a stream of bytes. Here is what they have for that: a function for each type
that such a function of C has.
-/

namespace NodeHost

open Node.Cpp (M Ptr)

structure Asked where
  /-- A function that only does something, as `pthread_once` calls it, and one for an object, as at its end. -/
  run : (f : Ptr) → M Unit
  finish : (f p : Ptr) → M Unit
  /-- A function with one argument, and one with two, that gives a number. -/
  choose : (f a : Ptr) → M Int32
  compare : (f a b : Ptr) → M Int32
  /-- What goes over a list: a function for each element, which gets that and what the caller has given; one for each of OpenSSL's older names, which gets an algorithm and two names as well; and one for each line of a text with its
  length, which says whether to go on. -/
  each : (f own data : Ptr) → M Unit
  eachByName : (f own from_ to_ data : Ptr) → M Unit
  line : (f text : Ptr) → UInt64 → (data : Ptr) → M Int32
  /-- The functions of a kind of stream: one that reads or writes bytes, and one for everything else (`BIO_meth_new(3)`). -/
  bytes : (f bio data : Ptr) → Int32 → M Int32
  control : (f bio : Ptr) → Int32 → Int64 → Ptr → M Int64
  /-- Who asks for a password: where it goes, how many bytes there is room for, whether it is for writing, and what the caller has given (`PEM_read_bio_PrivateKey(3)`, `pem_password_cb`). -/
  password : (f to_ : Ptr) → Int32 → Int32 → (data : Ptr) → M Int32
  /-- Who hears how far the search for a prime is, and says whether to go on (`BN_GENCB_set(3)`). -/
  progress : (f : Ptr) → Int32 → Int32 → (report : Ptr) → M Int32
  /-- `platform->GetForegroundTaskRunner(isolate)` of V8: a `std::shared_ptr` at the first place. -/
  taskRunner : (result platform isolate : Ptr) → M Unit

/-- Whatever is called back does the same. -/
def Asked.all (own : {α : Type} → M α) : Asked where
  run _ := own
  finish _ _ := own
  choose _ _ := own
  compare _ _ _ := own
  each _ _ _ := own
  eachByName _ _ _ _ _ := own
  line _ _ _ _ := own
  bytes _ _ _ _ := own
  control _ _ _ _ _ := own
  password _ _ _ _ _ := own
  progress _ _ _ _ := own
  taskRunner _ _ _ := own

/-- The same functions of somebody who is there only once one is called. -/
def Asked.later (own : Thunk Asked) : Asked where
  run f σ := own.get.run f σ
  finish f p σ := own.get.finish f p σ
  choose f a σ := own.get.choose f a σ
  compare f a b σ := own.get.compare f a b σ
  each f own' data σ := own.get.each f own' data σ
  eachByName f own' from_ to_ data σ := own.get.eachByName f own' from_ to_ data σ
  line f text n data σ := own.get.line f text n data σ
  bytes f bio data n σ := own.get.bytes f bio data n σ
  control f bio command n place σ := own.get.control f bio command n place σ
  password f to_ n isForWriting data σ := own.get.password f to_ n isForWriting data σ
  progress f a b report σ := own.get.progress f a b report σ
  taskRunner result platform isolate σ := own.get.taskRunner result platform isolate σ

end NodeHost
