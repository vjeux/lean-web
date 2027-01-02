// Numbers of any size: what they are, bytes and digits, arithmetic, random ones and primes as far as they say the same each time, and the parameters that are made of them.
#include <openssl/bn.h>
#include <openssl/param_build.h>
#include <openssl/params.h>

#include "said.h"

namespace {

unsigned char text[600];

// The digits of a number, and what it says of itself.
void Number(const BIGNUM* own) {
  char* digits = BN_bn2hex(own);
  S(digits);
  OPENSSL_free(digits);
}
void About(const BIGNUM* own) {
  Number(own);
  N(BN_num_bits(own));
  N(BN_is_zero(own));
  N(BN_is_one(own));
  N(BN_is_odd(own));
  N(BN_is_negative(own));
  printf(" %llu", static_cast<unsigned long long>(BN_get_word(own)));
}

// A number of so many bytes of the text, with a sign.
BIGNUM* Of(int from, int n, bool isNegative) {
  BIGNUM* own = BN_bin2bn(text + from, n, nullptr);
  if (isNegative) {
    BIGNUM* zero = BN_new();
    BN_sub(own, zero, own);
    BN_free(zero);
  }
  return own;
}

void Bytes() {
  for (int n : {0, 1, 2, 7, 8, 9, 16, 33}) {
    for (int from : {0, 1, 300}) {
      BIGNUM* own = BN_bin2bn(text + from, n, nullptr);
      About(own);
      for (int size : {0, 1, 8, 9, 40, -1}) {
        unsigned char out[40];
        memset(out, 0xEE, sizeof out);
        const int done = BN_bn2binpad(own, out, size);
        N(done);
        if (done > 0) Bytes(out, done);
      }
      // Into one that is there.
      N(BN_native2bn(text + from, n, own) == own);
      Number(own);
      BIGNUM* other = BN_dup(own);
      N(BN_cmp(own, other));
      BN_free(other);
      BN_clear_free(own);
      End();
    }
  }
  N(BN_bin2bn(text, -1, nullptr) == nullptr);
  N(BN_dup(nullptr) == nullptr);
  BN_free(nullptr);
  BN_clear_free(nullptr);
  About(BN_value_one());
  BN_free(const_cast<BIGNUM*>(BN_value_one()));
  // A zero in the place of a number below it, of no bytes and of some.
  for (int n : {0, 3}) {
    BIGNUM* own = Of(20, 9, true);
    About(own);
    N(BN_bin2bn(text + 300, n, own) == own);
    About(own);
    N(BN_cmp(own, BN_value_one()));
    N(BN_add_word(own, 0));
    About(own);
    N(BN_add_word(own, 5));
    About(own);
    BN_free(own);
  }
  End();
  // In a stream, and one that takes nothing.
  for (bool isNegative : {false, true}) {
    for (int n : {0, 1, 5, 21}) {
      BIGNUM* own = Of(1, n, isNegative);
      BIO* bio = BIO_new(BIO_s_mem());
      N(BN_print(bio, own));
      char* data = nullptr;
      const long size = BIO_get_mem_data(bio, &data);
      printf(" %.*s", static_cast<int>(size), data);
      BIO_free_all(bio);
      bio = BIO_new_mem_buf("", 0);
      N(BN_print(bio, own));
      BIO_free_all(bio);
      BN_free(own);
      End();
    }
  }
}

void Arithmetic() {
  BIGNUM* all[14];
  int count = 0;
  for (bool isNegative : {false, true}) {
    for (int n : {0, 1, 8, 9, 20, 41}) {
      if (n != 0 || !isNegative) all[count++] = Of(2 + 50 * count, n, isNegative);
    }
  }
  all[count] = BN_new();
  N(BN_set_word(all[count++], 1));
  all[count] = BN_new();
  N(BN_set_word(all[count++], 0xFFFFFFFFFFFFFFFF));
  End();
  BN_CTX* context = BN_CTX_new();
  BIGNUM* one = BN_new();
  BIGNUM* other = BN_secure_new();
  for (int i = 0; i < count; i++) {
    BIGNUM* a = all[i];
    About(a);
    for (int n : {0, 1, 63, 64, 130}) {
      N(BN_lshift(one, a, n));
      Number(one);
    }
    N(BN_lshift(one, a, -1));
    N(BN_rshift1(one, a));
    About(one);
    N(BN_rshift1(one, one));
    Number(one);
    for (BN_ULONG n : {0UL, 1UL, 255UL, 0xFFFFFFFFFFFFFFFFUL}) {
      N(BN_copy(one, a) == one);
      N(BN_add_word(one, n));
      Number(one);
      N(BN_copy(one, a) == one);
      N(BN_sub_word(one, n));
      About(one);
    }
    End();
    for (int k = 0; k < count; k++) {
      BIGNUM* b = all[k];
      N(BN_cmp(a, b));
      N(BN_ucmp(a, b));
      N(BN_sub(one, a, b));
      About(one);
      N(BN_mul(one, a, b, context));
      About(one);
      const int done = BN_div(one, other, a, b, context);
      N(done);
      if (done == 1) {
        About(one);
        About(other);
        N(BN_div(nullptr, other, a, b, context));
        Number(other);
        N(BN_div(one, nullptr, a, b, context));
        Number(one);
      }
      End();
    }
  }
  // Powers, by exponents and modulo numbers of every sign.
  for (int i = 0; i < count; i++) {
    for (int k = 0; k < count; k += 2) {
      for (int m = 0; m < count; m++) {
        if (BN_num_bits(all[i]) > 80 && BN_num_bits(all[m]) > 80 && k > 6) continue;
        int done = BN_mod_exp(one, all[i], all[k], all[m], context);
        N(done);
        if (done == 1) Number(one);
        done = BN_mod_exp_mont_consttime(one, all[i], all[k], all[m], context, nullptr);
        N(done);
        if (done == 1) Number(one);
      }
      End();
    }
  }
  N(BN_cmp(nullptr, one));
  N(BN_cmp(one, nullptr));
  N(BN_cmp(nullptr, nullptr));
  N(BN_ucmp(nullptr, one));
  N(BN_ucmp(one, nullptr));
  N(BN_ucmp(nullptr, nullptr));
  N(BN_copy(one, one) == one);
  BN_CTX_free(context);
  BN_CTX_free(nullptr);
  End();
  for (int i = 0; i < count; i++) BN_free(all[i]);
  BN_free(one);
  BN_clear_free(other);
}

// Random numbers say only how long they are and how they begin and end.
void Random() {
  BIGNUM* own = BN_new();
  for (int bits : {-1, 0, 1, 2, 3, 8, 9, 64, 65, 200}) {
    for (int top : {-1, 0, 1}) {
      for (int bottom : {0, 1}) {
        const int done = BN_priv_rand(own, bits, top, bottom);
        N(done);
        if (done == 1) {
          N(BN_num_bits(own) <= bits);
          if (top >= 0) N(BN_num_bits(own) == bits);
          if (bottom == 1) N(BN_is_odd(own));
          if (top == 1) {
            BIGNUM* half = BN_new();
            N(BN_lshift(half, BN_value_one(), bits - 2));
            N(BN_sub(half, own, half));
            N(BN_num_bits(half) == bits);
            BN_free(half);
          }
        }
      }
    }
    End();
  }
  BIGNUM* range = BN_new();
  for (BN_ULONG most : {0UL, 1UL, 2UL, 3UL, 4UL, 5UL, 8UL, 9UL, 1000UL, 1UL << 40}) {
    N(BN_set_word(range, most));
    for (int i = 0; i < 5; i++) {
      const int done = BN_priv_rand_range(own, range);
      N(done);
      if (done == 1) N(BN_cmp(own, range) < 0);
    }
    End();
  }
  N(BN_sub_word(range, 5000));
  N(BN_sub_word(range, 1UL << 41));
  N(BN_priv_rand_range(own, range));
  N(BN_priv_rand_range(nullptr, range));
  End();
  BN_free(own);
  BN_free(range);
}

// How often somebody hears of each kind of step, and what else it gets. How many numbers are tried before one is a prime differs from run to run.
int calls_[3];
int others = 0;
int most = 1000000;
int Count(int a, int, BN_GENCB* report) {
  calls_[a]++;
  if (BN_GENCB_get_arg(report) != text) others++;
  return --most > 0 ? 1 : 0;
}

void Primes() {
  BN_CTX* context = BN_CTX_new();
  BN_GENCB* report = BN_GENCB_new();
  BN_GENCB_set(report, Count, text);
  BIGNUM* own = BN_new();
  for (BN_ULONG n : {0, 1, 2, 3, 4, 5, 9, 25, 307, 311, 313, 561, 307 * 307, 313 * 313, 317 * 331, 1000003, 2147483647}) {
    N(BN_set_word(own, n));
    N(BN_check_prime(own, context, nullptr));
    N(BN_check_prime(own, nullptr, nullptr));
  }
  N(BN_set_word(own, 7));
  N(BN_sub_word(own, 14));
  N(BN_check_prime(own, context, nullptr));
  End();
  for (BN_ULONG n : {3, 313, 1000003, 99400891}) {
    memset(calls_, 0, sizeof calls_);
    most = 1000;
    N(BN_set_word(own, n));
    const int done = BN_check_prime(own, context, report);
    N(done);
    N(calls_[0]);
    if (done == 1) N(calls_[1]);
    most = 7;
    N(BN_check_prime(own, context, report));
    End();
  }
  // The primes of RFC 2409 and RFC 3526, each in a number that is there and in a new one.
  for (int i = 0; i < 8; i++) {
    BIGNUM* there = nullptr;
    BIGNUM* made = nullptr;
    switch (i) {
      case 0:
        there = BN_get_rfc2409_prime_768(own);
        made = BN_get_rfc2409_prime_768(nullptr);
        break;
      case 1:
        there = BN_get_rfc2409_prime_1024(own);
        made = BN_get_rfc2409_prime_1024(nullptr);
        break;
      case 2:
        there = BN_get_rfc3526_prime_1536(own);
        made = BN_get_rfc3526_prime_1536(nullptr);
        break;
      case 3:
        there = BN_get_rfc3526_prime_2048(own);
        made = BN_get_rfc3526_prime_2048(nullptr);
        break;
      case 4:
        there = BN_get_rfc3526_prime_3072(own);
        made = BN_get_rfc3526_prime_3072(nullptr);
        break;
      case 5:
        there = BN_get_rfc3526_prime_4096(own);
        made = BN_get_rfc3526_prime_4096(nullptr);
        break;
      case 6:
        there = BN_get_rfc3526_prime_6144(own);
        made = BN_get_rfc3526_prime_6144(nullptr);
        break;
      default:
        there = BN_get_rfc3526_prime_8192(own);
        made = BN_get_rfc3526_prime_8192(nullptr);
    }
    N(there == own);
    About(own);
    N(BN_cmp(own, made));
    BN_free(made);
    End();
  }
  N(BN_check_prime(BN_get_rfc2409_prime_768(own), context, nullptr));
  End();
  BIGNUM* add = BN_new();
  BIGNUM* rest = BN_new();
  BIGNUM* left = BN_new();
  most = 1000000;
  for (int bits : {-5, 0, 1, 2, 3, 4, 5, 6, 7, 12, 31, 32, 33, 64, 100}) {
    for (int safe : {0, 1}) {
      for (int step = 0; step < 4; step++) {
        // Small numbers have no safe prime with such a rest, or the same one each time.
        if (step > 0 && bits < 12) continue;
        if (bits < 0 && step > 0) continue;
        N(BN_set_word(add, 40));
        N(BN_set_word(rest, 23));
        const int done = BN_generate_prime_ex(own, bits, safe, step == 0 ? nullptr : add, step < 2 ? nullptr : rest, step == 3 ? report : nullptr);
        if (step != 3) N(done);
        if (done != 1) continue;
        printf(" |");
        N(BN_check_prime(own, context, nullptr));
        N(BN_num_bits(own) >= bits);
        if (step == 0) N(BN_num_bits(own) == bits);
        if (step > 0) {
          N(BN_div(nullptr, left, own, add, context));
          Number(left);
        }
        if (safe == 1) {
          N(BN_rshift1(left, own));
          N(BN_check_prime(left, context, nullptr));
        }
      }
      End();
    }
  }
  // Steps of more than one word, which the library takes for the largest word when it looks further, and steps and rests below zero.
  for (int shift : {30, 58, 59, 64, 90}) {
    for (int kind = 0; kind < 4; kind++) {
      for (int safe : {0, 1}) {
        // No safe prime leaves such a rest: half of it could be divided by 4, and the library looks for one without end.
        if (safe == 1 && kind >= 2) continue;
        N(BN_set_word(add, 40));
        N(BN_lshift(add, add, shift));
        N(BN_set_word(rest, 23));
        BIGNUM* zero = BN_new();
        if (kind == 1) N(BN_sub(add, zero, add));
        if (kind == 2) N(BN_sub(rest, zero, rest));
        if (kind == 3) N(BN_sub(add, zero, add));
        if (kind == 3) N(BN_sub(rest, zero, rest));
        BN_free(zero);
        const int done = BN_generate_prime_ex(own, 200, safe, add, rest, nullptr);
        N(done);
        if (done != 1) continue;
        N(BN_check_prime(own, context, nullptr));
        N(BN_num_bits(own) >= 200);
        N(BN_is_negative(own));
        N(BN_div(nullptr, left, own, add, context));
        Number(left);
        End();
      }
    }
  }
  N(others);
  BN_free(add);
  BN_free(rest);
  BN_free(left);
  BN_free(own);
  BN_GENCB_free(report);
  BN_GENCB_free(nullptr);
  BN_CTX_free(context);
}

void Parameters() {
  OSSL_PARAM_BLD* builder = OSSL_PARAM_BLD_new();
  for (int round = 0; round < 2; round++) {
    BIGNUM* secret = BN_secure_new();
    N(BN_set_word(secret, 0x1234567));
    BIGNUM* numbers[] = {BN_new(), Of(1, 1, false), Of(20, 9, false), Of(20, 9, true), Of(18, 2, true), nullptr, secret};
    for (BIGNUM* own : numbers) N(OSSL_PARAM_BLD_push_BN(builder, "number", own));
    N(OSSL_PARAM_BLD_push_utf8_string(builder, "text", "some text", 0));
    N(OSSL_PARAM_BLD_push_utf8_string(builder, "start", "some text", 4));
    N(OSSL_PARAM_BLD_push_octet_string(builder, "octets", text + 3, 11));
    N(OSSL_PARAM_BLD_push_octet_string(builder, "nothing", nullptr, 0));
    End();
    N(OSSL_PARAM_BLD_push_BN(builder, nullptr, numbers[0]));
    N(OSSL_PARAM_BLD_push_BN(nullptr, "number", numbers[0]));
    N(OSSL_PARAM_BLD_push_utf8_string(builder, "text", nullptr, 0));
    N(OSSL_PARAM_BLD_push_octet_string(builder, "octets", nullptr, 3));
    End();
    // What changes before the parameters are made is in them.
    if (round == 1) N(BN_set_word(numbers[2], 5));
    OSSL_PARAM* all = OSSL_PARAM_BLD_to_param(builder);
    for (const OSSL_PARAM* p = all; p->key != nullptr; p++) {
      S(p->key);
      N(p->data_type);
      N(p->data_size);
      N(p->return_size == OSSL_PARAM_UNMODIFIED);
      Bytes(static_cast<const unsigned char*>(p->data), p->data_size + (p->data_type == OSSL_PARAM_UTF8_STRING ? 1 : 0));
      End();
    }
    OSSL_PARAM_free(all);
    for (BIGNUM* own : numbers) BN_free(own);
  }
  // The builder is empty again.
  OSSL_PARAM* all = OSSL_PARAM_BLD_to_param(builder);
  N(all->key == nullptr);
  OSSL_PARAM_free(all);
  OSSL_PARAM_free(nullptr);
  N(OSSL_PARAM_BLD_to_param(nullptr) == nullptr);
  OSSL_PARAM_BLD_free(builder);
  OSSL_PARAM_BLD_free(nullptr);
  unsigned char place[20];
  const OSSL_PARAM own = OSSL_PARAM_construct_BN("number", place, sizeof place);
  S(own.key);
  N(own.data_type);
  N(own.data_size);
  N(own.data == place);
  End();
}

}  // namespace

void calls() {
  for (int i = 0; i < 300; i++) text[i] = static_cast<unsigned char>(i * 7 + i / 256);
  Bytes();
  Arithmetic();
  Random();
  Primes();
  Parameters();
}
