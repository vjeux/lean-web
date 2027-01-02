// The curves that the library has by name, their points, and points as strings of bytes.
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/ecdsa.h>
#include <openssl/obj_mac.h>

#include "said.h"

namespace {

void Number(const BIGNUM* own) {
  char* digits = BN_bn2hex(own);
  S(digits);
  OPENSSL_free(digits);
}

void Coordinates(const EC_GROUP* group, const EC_POINT* point, BN_CTX* context) {
  BIGNUM* x = BN_new();
  BIGNUM* y = BN_new();
  const int done = EC_POINT_get_affine_coordinates(group, point, x, y, context);
  N(done);
  if (done == 1) {
    Number(x);
    Number(y);
  }
  BN_free(x);
  BN_free(y);
}

const point_conversion_form_t forms[] = {POINT_CONVERSION_COMPRESSED, POINT_CONVERSION_UNCOMPRESSED, POINT_CONVERSION_HYBRID};

void Lists() {
  const size_t all = EC_get_builtin_curves(nullptr, 0);
  N(all);
  EC_builtin_curve curves[100];
  N(EC_get_builtin_curves(curves, 0));
  N(EC_get_builtin_curves(nullptr, 5));
  N(EC_get_builtin_curves(curves, 2));
  N(curves[1].nid);
  N(EC_get_builtin_curves(curves, 100));
  End();
  BN_CTX* context = BN_CTX_new();
  BIGNUM* n = BN_new();
  BIGNUM* m = BN_new();
  for (size_t i = 0; i < all; i++) {
    EC_GROUP* group = EC_GROUP_new_by_curve_name(curves[i].nid);
    N(curves[i].nid);
    S(curves[i].comment);
    S(EC_curve_nid2nist(curves[i].nid));
    N(EC_GROUP_get_curve_name(group));
    N(EC_GROUP_get_degree(group));
    N(EC_GROUP_order_bits(group));
    N(EC_GROUP_get_asn1_flag(group));
    N(EC_GROUP_get_order(group, n, context));
    Number(n);
    End();
    // Small multiples of the base point, their sum, and one of the forms there and back, with some that are wrong.
    EC_POINT* one = EC_POINT_new(group);
    EC_POINT* other = EC_POINT_new(group);
    N(EC_POINT_is_on_curve(group, one, context));
    N(BN_set_word(n, 1));
    N(EC_POINT_mul(group, one, n, nullptr, nullptr, context));
    Coordinates(group, one, context);
    N(BN_set_word(n, 2 + i % 7));
    N(BN_set_word(m, 3));
    N(EC_POINT_mul(group, other, n, one, m, context));
    Coordinates(group, other, context);
    N(EC_POINT_is_on_curve(group, other, context));
    N(EC_POINT_cmp(group, one, other, context));
    End();
    {
      const point_conversion_form_t form = forms[i % 3];
      unsigned char out[200];
      const size_t size = EC_POINT_point2oct(group, other, form, out, sizeof out, context);
      N(EC_POINT_point2oct(group, other, form, nullptr, 0, context) == size);
      Bytes(out, size);
      EC_POINT* back = EC_POINT_new(group);
      N(EC_POINT_oct2point(group, back, out, size, context));
      N(EC_POINT_cmp(group, back, other, context));
      // The other y, one byte less, and another x.
      out[0] ^= 1;
      N(EC_POINT_oct2point(group, back, out, size, context));
      N(EC_POINT_cmp(group, back, other, context));
      out[0] ^= 1;
      N(EC_POINT_oct2point(group, back, out, size - 1, context));
      for (int k = 1; k < 4; k++) {
        out[size / (form == POINT_CONVERSION_COMPRESSED ? 1 : 2) - 1] ^= static_cast<unsigned char>(k);
        N(EC_POINT_oct2point(group, back, out, size, context));
      }
      EC_POINT_free(back);
      End();
    }
    EC_POINT_free(one);
    EC_POINT_free(other);
    EC_GROUP_free(group);
  }
  for (const char* name : {"P-256", "p-256", "P-521", "K-163", "B-571", "secp256k1", ""}) N(EC_curve_nist2nid(name));
  for (int number : {0, 1, 415, -1, 100000}) {
    EC_GROUP* group = EC_GROUP_new_by_curve_name(number);
    N(group == nullptr);
    EC_GROUP_free(group);
    S(EC_curve_nid2nist(number));
  }
  End();
  BN_free(n);
  BN_free(m);
  BN_CTX_free(context);
}

// Large multiples, sums that end at infinity, and multiples by numbers below zero.
void Multiples() {
  BN_CTX* context = BN_CTX_new();
  BIGNUM* n = BN_new();
  BIGNUM* m = BN_new();
  for (int name : {NID_X9_62_prime256v1, NID_secp224r1, NID_secp256k1, NID_sect163k1, NID_secp112r2}) {
    EC_GROUP* group = EC_GROUP_new_by_curve_name(name);
    EC_POINT* one = EC_POINT_new(group);
    EC_POINT* other = EC_POINT_new(group);
    N(EC_GROUP_get_order(group, n, context));
    for (int step = 0; step < 7; step++) {
      N(EC_GROUP_get_order(group, n, context));
      if (step == 1) N(BN_sub_word(n, 1));
      if (step == 2) N(BN_add_word(n, 5));
      if (step == 3) N(BN_rshift1(n, n));
      if (step == 4) N(BN_lshift(n, n, 3));
      if (step == 4) N(BN_sub_word(n, 3));
      if (step == 5) N(BN_set_word(n, 0));
      if (step == 6) N(BN_sub_word(n, 12345));
      if (step == 6) N(BN_sub(n, BN_value_one(), n));
      N(EC_POINT_mul(group, one, n, nullptr, nullptr, context));
      Coordinates(group, one, context);
      End();
    }
    N(BN_set_word(n, 5));
    N(BN_set_word(m, 3));
    N(EC_POINT_mul(group, one, n, nullptr, nullptr, context));
    N(EC_POINT_mul(group, other, nullptr, one, m, context));
    Coordinates(group, other, context);
    N(EC_POINT_mul(group, other, n, one, nullptr, context));
    N(EC_POINT_cmp(group, one, other, context));
    N(EC_POINT_mul(group, other, nullptr, nullptr, nullptr, context));
    Coordinates(group, other, context);
    N(EC_POINT_cmp(group, one, other, context));
    N(EC_POINT_cmp(group, other, other, context));
    N(BN_sub_word(n, 6));
    N(EC_POINT_mul(group, other, n, one, BN_value_one(), context));
    Coordinates(group, other, context);
    EC_POINT* copy = EC_POINT_dup(other, group);
    N(EC_POINT_cmp(group, copy, other, context));
    EC_POINT_free(copy);
    End();
    EC_POINT_free(one);
    EC_POINT_free(other);
    EC_GROUP_free(group);
  }
  BN_free(n);
  BN_free(m);
  BN_CTX_free(context);
}

void Wrong() {
  BN_CTX* context = BN_CTX_new();
  EC_GROUP* group = EC_GROUP_new_by_curve_name(NID_X9_62_prime256v1);
  EC_GROUP* second = EC_GROUP_new_by_curve_name(NID_secp256k1);
  EC_GROUP* third = EC_GROUP_new_by_curve_name(NID_sect163k1);
  EC_GROUP* same = EC_GROUP_dup(group);
  N(EC_GROUP_dup(nullptr) == nullptr);
  EC_POINT* point = EC_POINT_new(group);
  N(EC_POINT_new(nullptr) == nullptr);
  N(EC_POINT_dup(nullptr, group) == nullptr);
  N(EC_POINT_dup(point, second) == nullptr);
  N(EC_POINT_cmp(second, point, point, context));
  N(EC_POINT_is_on_curve(second, point, context));
  N(EC_POINT_is_on_curve(third, point, context));
  N(EC_POINT_is_on_curve(same, point, context));
  N(EC_POINT_mul(second, point, BN_value_one(), nullptr, nullptr, context));
  Coordinates(second, point, context);
  Coordinates(group, point, context);
  End();
  unsigned char out[200];
  memset(out, 0, sizeof out);
  N(EC_POINT_point2oct(group, point, POINT_CONVERSION_COMPRESSED, out, 0, context));
  N(EC_POINT_point2oct(group, point, POINT_CONVERSION_COMPRESSED, out, 1, context));
  N(out[0]);
  N(EC_POINT_point2oct(group, nullptr, POINT_CONVERSION_COMPRESSED, out, 1, context));
  N(EC_POINT_point2oct(group, point, static_cast<point_conversion_form_t>(3), out, 1, context));
  N(EC_POINT_mul(group, point, BN_value_one(), nullptr, nullptr, context));
  N(EC_POINT_point2oct(group, point, POINT_CONVERSION_COMPRESSED, out, 32, context));
  N(EC_POINT_point2oct(group, point, POINT_CONVERSION_UNCOMPRESSED, out, 65, context));
  unsigned char* buffer = nullptr;
  const size_t size = EC_POINT_point2buf(group, point, POINT_CONVERSION_HYBRID, &buffer, context);
  Bytes(buffer, size);
  OPENSSL_free(buffer);
  N(EC_POINT_point2buf(second, point, POINT_CONVERSION_HYBRID, &buffer, context));
  End();
  for (int step = 0; step < 14; step++) {
    memset(out, 0, sizeof out);
    N(EC_POINT_mul(group, point, BN_value_one(), nullptr, nullptr, context));
    size_t length = EC_POINT_point2oct(group, point, POINT_CONVERSION_UNCOMPRESSED, out, 65, context);
    if (step == 1) length = 0;
    if (step == 2) out[0] = 5;
    if (step == 3) out[0] = 1;
    if (step == 4) out[0] = 0;
    if (step == 5) out[0] = 8;
    if (step == 6) memset(out + 1, 0xFF, 32);
    if (step == 7) memset(out + 33, 0xFF, 32);
    if (step == 8) out[64] ^= 1;
    if (step == 9) out[0] = 2;
    if (step == 10) out[0] = 6;
    if (step == 11) out[0] = 7;
    if (step == 12) memset(out, 0, 1);
    if (step == 12) length = 1;
    if (step == 13) length = 66;
    N(EC_POINT_oct2point(group, point, out, length, context));
    // What is there behind a failure is no secret: a point that isn't on the curve is kept.
    N(EC_POINT_is_on_curve(group, point, context));
    Coordinates(group, point, context);
    N(EC_POINT_oct2point(second, point, out, length, context));
    End();
  }
  // The points with x = 0, whose y is the root of b over a binary field, and a y that is 0.
  for (EC_GROUP* own : {group, second, third}) {
    EC_POINT* zero = EC_POINT_new(own);
    const size_t length = 1 + (EC_GROUP_get_degree(own) + 7) / 8;
    for (int first : {2, 3, 6, 7}) {
      memset(out, 0, sizeof out);
      out[0] = static_cast<unsigned char>(first);
      N(EC_POINT_oct2point(own, zero, out, first > 3 ? 2 * length - 1 : length, context));
      Coordinates(own, zero, context);
    }
    EC_POINT_free(zero);
    End();
  }
  ECDSA_SIG* signature = ECDSA_SIG_new();
  const BIGNUM* r = BN_value_one();
  const BIGNUM* s = BN_value_one();
  ECDSA_SIG_get0(signature, &r, &s);
  N(r == nullptr);
  N(s == nullptr);
  BIGNUM* one = BN_new();
  BIGNUM* other = BN_new();
  N(ECDSA_SIG_set0(signature, one, nullptr));
  N(ECDSA_SIG_set0(signature, nullptr, other));
  N(ECDSA_SIG_set0(signature, one, other));
  ECDSA_SIG_get0(signature, &r, nullptr);
  ECDSA_SIG_get0(signature, nullptr, &s);
  N(r == one);
  N(s == other);
  N(ECDSA_SIG_set0(signature, BN_new(), BN_new()));
  ECDSA_SIG_free(signature);
  ECDSA_SIG_free(nullptr);
  EC_POINT_free(point);
  EC_POINT_free(nullptr);
  EC_GROUP_free(group);
  EC_GROUP_free(second);
  EC_GROUP_free(third);
  EC_GROUP_free(same);
  EC_GROUP_free(nullptr);
  BN_CTX_free(context);
  End();
}

}  // namespace

void calls() {
  Lists();
  Multiples();
  Wrong();
}
