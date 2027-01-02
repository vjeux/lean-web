// BIO in memory and of a kind of our own: what one says of itself in any order, and when it refuses.
#include <openssl/bio.h>
#include <openssl/buffer.h>
#include <openssl/comp.h>

#include "said.h"

namespace {

// What a BIO says of itself.
void State(BIO* bio) {
  N(BIO_eof(bio));
  N(BIO_pending(bio));
  N(BIO_wpending(bio));
  N(BIO_get_close(bio));
  N(BIO_flush(bio));
  char* data = nullptr;
  const long n = BIO_get_mem_data(bio, &data);
  N(n);
  if (n > 0) Bytes(reinterpret_cast<const unsigned char*>(data), n);
  BUF_MEM* memory = nullptr;
  N(BIO_get_mem_ptr(bio, &memory));
  N(memory->length);
  N(memory->data == data);
}

void Memory() {
  S("memory");
  BIO* bio = BIO_new(BIO_s_mem());
  State(bio);
  N(BIO_write(bio, "abc", 3));
  N(BIO_write(bio, "defg", 4));
  State(bio);
  N(BIO_write(bio, "x", 0));
  N(BIO_write(bio, "x", -1));
  N(BIO_write(nullptr, "x", 1));
  N(BIO_ctrl(nullptr, BIO_CTRL_PENDING, 0, nullptr));
  N(BIO_ctrl(bio, 12345, 0, nullptr));
  N(BIO_reset(bio));
  State(bio);
  N(BIO_write(bio, "hi", 2));
  State(bio);
  N(BIO_set_close(bio, BIO_NOCLOSE));
  N(BIO_get_close(bio));
  N(BIO_set_close(bio, BIO_CLOSE));
  N(BIO_set_mem_eof_return(bio, 0));
  N(BIO_get_init(bio));
  N(BIO_get_shutdown(bio));
  BIO_free_all(bio);
  BIO_free_all(nullptr);
  End();
  S("only to read");
  for (int size : {-1, 0, 3}) {
    bio = BIO_new_mem_buf("text", size);
    N(BIO_write(bio, "abc", 3));
    State(bio);
    N(BIO_reset(bio));
    State(bio);
    BIO_free_all(bio);
    End();
  }
  N(BIO_new_mem_buf(nullptr, 3) == nullptr);
  End();
}

// A kind of our own, which notes what it is asked for.
int Create(BIO* bio) {
  S("create");
  N(BIO_get_init(bio));
  N(BIO_get_shutdown(bio));
  N(BIO_get_data(bio) == nullptr);
  BIO_set_data(bio, bio);
  BIO_set_init(bio, 1);
  return 1;
}
int Refuse(BIO*) { return 0; }
int Destroy(BIO* bio) {
  S("destroy");
  N(BIO_get_data(bio) == bio);
  return 1;
}
int Write(BIO*, const char* data, int size) {
  S("write");
  N(size);
  N(data[0]);
  return size - 1;
}
int Read(BIO* bio, char* to, int size) {
  S("read");
  N(size);
  to[0] = 'a';
  return BIO_get_data(bio) == bio ? 1 : -1;
}
int Gets(BIO*, char* to, int size) {
  S("gets");
  N(size);
  to[0] = 0;
  return 0;
}
int Puts(BIO*, const char*) { return 5; }
long Ctrl(BIO* bio, int command, long number, void* place) {
  S("ctrl");
  N(command);
  N(number);
  N(place == nullptr);
  N(BIO_get_init(bio));
  return 77;
}

void Own() {
  S("own");
  BIO_METHOD* kind = BIO_meth_new(BIO_TYPE_MEM, "ours");
  BIO* bio = BIO_new(kind);
  N(BIO_get_init(bio));
  N(BIO_write(bio, "a", 1));
  N(BIO_pending(bio));
  BIO_set_init(bio, 0);
  N(BIO_write(bio, "a", 1));
  BIO_free_all(bio);
  End();
  N(BIO_meth_set_write(kind, Write));
  N(BIO_meth_set_read(kind, Read));
  N(BIO_meth_set_puts(kind, Puts));
  N(BIO_meth_set_gets(kind, Gets));
  N(BIO_meth_set_ctrl(kind, Ctrl));
  N(BIO_meth_set_destroy(kind, Destroy));
  N(BIO_meth_set_create(kind, Refuse));
  N(BIO_new(kind) == nullptr);
  End();
  N(BIO_meth_set_create(kind, Create));
  bio = BIO_new(kind);
  N(BIO_write(bio, "abc", 3));
  N(BIO_write(bio, "abc", 0));
  N(BIO_pending(bio));
  N(BIO_reset(bio));
  BIO_set_init(bio, 0);
  N(BIO_write(bio, "abc", 3));
  N(BIO_pending(bio));
  BIO_set_init(bio, 1);
  BIO_set_shutdown(bio, 0);
  N(BIO_get_shutdown(bio));
  BIO_free_all(bio);
  End();
}

// What is printed into a BIO, and a BIO over a `FILE` of C.
void Print() {
  S("print");
  BIO* bio = BIO_new(BIO_s_mem());
  N(BIO_printf(bio, "%5d|%-4s|%x", 42, "ab", 255u));
  N(BIO_printf(bio, "%s", ""));
  State(bio);
  BIO_free_all(bio);
  End();
  bio = BIO_new_fp(stdout, BIO_NOCLOSE);
  N(BIO_printf(bio, " to a %s\n", "file"));
  N(BIO_get_close(bio));
  N(BIO_get_init(bio));
  N(BIO_pending(bio));
  N(BIO_eof(bio));
  N(BIO_flush(bio));
  N(BIO_reset(bio) == 0);
  BIO_free_all(bio);
  End();
  S("none");
  N(BIO_new_file("/nowhere/at/all", "r") == nullptr);
  End();
  S("filters");
  N(BIO_f_zlib() == nullptr);
  N(BIO_f_brotli() == nullptr);
  N(BIO_f_zstd() == nullptr);
  N(BIO_f_zlib() == BIO_f_brotli());
  End();
}

}  // namespace

void calls() {
  Memory();
  Own();
  Print();
}
