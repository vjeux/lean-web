// Keys on curves: those of a group with points, and those that are octets.
#include <openssl/param_build.h>

#include "keys.h"

namespace {

void Curves() {
  Whole(CurveKey("prime256v1", p256_pub, p256_d, pair));
  Whole(CurveKey("P-256", p256_pub, nullptr, shown));
  Whole(CurveKey("secp384r1", p384_pub, p384_d, pair));
  Whole(CurveKey("P-521", p521_pub, p521_d, pair));
  Whole(CurveKey("secp256k1", k256_pub, k256_d, pair));
  // A point on another curve, a private key of another point, and a group that there isn't.
  Whole(CurveKey("prime256v1", k256_pub, nullptr, shown));
  Whole(CurveKey("prime256v1", p256_pub, k256_d, pair));
  Whole(CurveKey("nothing", p256_pub, nullptr, shown));
  // The group alone, in each of its forms, and a point that is pressed together.
  for (const char* encoding : {"named_curve", "explicit", "nothing"}) {
    Begin();
    WithText("group", "secp224r1");
    WithText("encoding", encoding);
    Whole(Made("EC", common));
  }
  for (const char* form : {"uncompressed", "compressed", "hybrid", "nothing"}) {
    Begin();
    WithText("group", "prime256v1");
    WithText("point-format", form);
    WithOctets("pub", p256_pub);
    Whole(Made("EC", shown));
  }
  // A private key without a point, one that is 0, and one that is larger than the order.
  Begin();
  WithText("group", "prime256v1");
  WithNumber("priv", p256_d);
  Whole(Made("EC", pair));
  Begin();
  WithText("group", "prime256v1");
  WithOctets("pub", p256_pub);
  WithNumber("priv", "00");
  Whole(Made("EC", pair));
  Begin();
  WithText("group", "prime256v1");
  WithOctets("pub", p256_pub);
  WithNumber("priv", "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff");
  Whole(Made("EC", pair));
  // Nothing of a group.
  Begin();
  WithOctets("pub", p256_pub);
  Whole(Made("EC", shown));
  Begin();
  WithText("group", "SM2");
  Whole(Made("SM2", common));
}

// A curve by its numbers: one that has a name too, one that has none, and numbers that are wrong.
struct Numbers {
  const char* p;
  const char* a;
  const char* b;
  const char* generator;
  const char* order;
  const char* cofactor;
};

EVP_PKEY* Explicit(const Numbers& own, const char* field, const char* encoding, const char* pub) {
  Begin();
  WithText("field-type", field);
  if (own.p != nullptr) WithNumber("p", own.p);
  if (own.a != nullptr) WithNumber("a", own.a);
  if (own.b != nullptr) WithNumber("b", own.b);
  if (own.generator != nullptr) WithOctets("generator", own.generator);
  if (own.order != nullptr) WithNumber("order", own.order);
  if (own.cofactor != nullptr) WithNumber("cofactor", own.cofactor);
  if (encoding != nullptr) WithText("encoding", encoding);
  if (pub != nullptr) WithOctets("pub", pub);
  return Made("EC", pub == nullptr ? common : shown);
}

const char p256_p[] = "ffffffff00000001000000000000000000000000ffffffffffffffffffffffff";
const char p256_a[] = "ffffffff00000001000000000000000000000000fffffffffffffffffffffffc";
const char p256_b[] = "5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b";
const char p256_g[] = "046b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c2964fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5";
const char p256_n[] = "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551";

void Explicits() {
  const Numbers named = {p256_p, p256_a, p256_b, p256_g, p256_n, "01"};
  Whole(Explicit(named, "prime-field", nullptr, p256_pub));
  Whole(Explicit(named, "prime-field", "explicit", p256_pub));
  Whole(Explicit(named, "prime-field", "named_curve", p256_pub));
  Whole(Explicit({p256_p, p256_a, p256_b, p256_g, p256_n, nullptr}, "PRIME-FIELD", nullptr, p256_pub));
  Whole(Explicit({p256_p, p256_a, p256_b, "036b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296", p256_n, "01"}, "prime-field", nullptr, p256_pub));
  // The same curve with the point of this key for a base.
  const Numbers other = {p256_p, p256_a, p256_b, p256_pub, p256_n, "01"};
  Whole(Explicit(other, "prime-field", nullptr, p256_g));
  Whole(Explicit(other, "prime-field", "explicit", p256_g));
  Whole(Explicit(other, "prime-field", "named_curve", p256_g));
  Whole(Explicit(other, "prime-field", nullptr, nullptr));
  Whole(Explicit({p256_p, p256_a, p256_b, p256_pub, p256_n, "04"}, "prime-field", nullptr, p256_g));
  Whole(Explicit({p256_p, p256_a, p256_b, p256_pub, p256_n, nullptr}, "prime-field", nullptr, p256_g));
  Whole(Explicit({p256_p, p256_a, p256_b, p256_pub, "0b", nullptr}, "prime-field", nullptr, p256_g));
  // One number after the other that isn't there or is wrong.
  Whole(Explicit({nullptr, p256_a, p256_b, p256_g, p256_n, "01"}, "prime-field", nullptr, p256_pub));
  Whole(Explicit({p256_p, nullptr, p256_b, p256_g, p256_n, "01"}, "prime-field", nullptr, p256_pub));
  Whole(Explicit({p256_p, p256_a, nullptr, p256_g, p256_n, "01"}, "prime-field", nullptr, p256_pub));
  Whole(Explicit({p256_p, p256_a, p256_b, nullptr, p256_n, "01"}, "prime-field", nullptr, p256_pub));
  Whole(Explicit({p256_p, p256_a, p256_b, p256_g, nullptr, "01"}, "prime-field", nullptr, p256_pub));
  Whole(Explicit({p256_p, p256_a, p256_b, k256_pub, p256_n, "01"}, "prime-field", nullptr, p256_pub));
  Whole(Explicit({p256_p, p256_a, p256_b, p256_g, "03ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551", "01"}, "prime-field", nullptr, p256_pub));
  Whole(Explicit({p256_p, p256_a, p256_b, p256_g, "00", "01"}, "prime-field", nullptr, p256_pub));
  Whole(Explicit({"00", p256_a, p256_b, p256_g, p256_n, "01"}, "prime-field", nullptr, p256_pub));
  Whole(Explicit({"10", p256_a, p256_b, p256_g, p256_n, "01"}, "prime-field", nullptr, p256_pub));
  Whole(Explicit(named, "nothing", nullptr, p256_pub));
}

// The numbers of a curve over a binary field, as the curve with the name says them, with one of them changed.
void Binary(const char* group, int changed) {
  Begin();
  WithText("group", group);
  EVP_PKEY* key = Made("EC", common);
  const char* const names[] = {"p", "a", "b", "order", "cofactor"};
  OSSL_PARAM_BLD* builder = OSSL_PARAM_BLD_new();
  BIGNUM* own[5];
  for (int i = 0; i < 5; i++) {
    own[i] = nullptr;
    N(EVP_PKEY_get_bn_param(key, names[i], &own[i]));
    if (i == changed) N(BN_add_word(own[i], 2));
    N(OSSL_PARAM_BLD_push_BN(builder, names[i], own[i]));
  }
  unsigned char generator[200];
  size_t size = 0;
  N(EVP_PKEY_get_octet_string_param(key, "generator", generator, sizeof generator, &size));
  if (changed == 5) generator[size - 1] ^= 1;
  N(OSSL_PARAM_BLD_push_octet_string(builder, "generator", generator, size));
  N(OSSL_PARAM_BLD_push_utf8_string(builder, "field-type", "characteristic-two-field", 0));
  OSSL_PARAM* all = OSSL_PARAM_BLD_to_param(builder);
  End();
  EVP_PKEY_CTX* context = EVP_PKEY_CTX_new_from_name(nullptr, "EC", nullptr);
  N(EVP_PKEY_fromdata_init(context));
  EVP_PKEY* made = nullptr;
  N(EVP_PKEY_fromdata(context, &made, common, all));
  if (made != nullptr) N(EVP_PKEY_eq(made, key));
  Whole(made);
  EVP_PKEY_CTX_free(context);
  OSSL_PARAM_free(all);
  OSSL_PARAM_BLD_free(builder);
  for (BIGNUM* number : own) BN_free(number);
  EVP_PKEY_free(key);
}
void Binaries() {
  for (const char* group : {"sect163r2", "sect233k1", "sect571r1", "c2pnb176v1"}) Binary(group, -1);
  for (int changed : {0, 1, 2, 3, 4, 5}) Binary("sect163r2", changed);
}

// X25519 and its like: both halves, one alone, one of a wrong length, and halves that don't belong together.
void Raw(const char* kind, const char* d, const char* x, const char* other) {
  Whole(RawKey(kind, d, x));
  Whole(RawKey(kind, d, nullptr));
  Whole(RawKey(kind, nullptr, x));
  Whole(RawKey(kind, d, other));
  Whole(RawKey(kind, nullptr, nullptr));
  Begin();
  WithOctets("priv", d, 20);
  Whole(Made(kind, pair));
  // By one call.
  static unsigned char own[100];
  const size_t n = Read(d, own, 100);
  EVP_PKEY* key = EVP_PKEY_new_raw_private_key_ex(nullptr, kind, nullptr, own, n);
  Whole(key);
  key = EVP_PKEY_new_raw_public_key_ex(nullptr, kind, nullptr, own, n);
  Whole(key);
  key = EVP_PKEY_new_raw_public_key_ex(nullptr, kind, nullptr, own, n - 1);
  Whole(key);
}

// Which keys are the same.
void Pairs() {
  EVP_PKEY* keys[9];
  keys[0] = CurveKey("prime256v1", p256_pub, p256_d, pair);
  keys[1] = CurveKey("prime256v1", p256_pub, nullptr, shown);
  keys[2] = CurveKey("secp256k1", k256_pub, k256_d, pair);
  keys[3] = RawKey("X25519", x255191_d, x255191_x);
  keys[4] = RawKey("X25519", nullptr, x255191_x);
  keys[5] = RawKey("X25519", x255192_d, x255192_x);
  keys[6] = RawKey("ED25519", x255191_d, x255191_x);
  keys[7] = Rsa512("RSA", pair);
  keys[8] = Rsa512("RSA", shown);
  End();
  for (EVP_PKEY* one : keys) {
    for (EVP_PKEY* other : keys) N(EVP_PKEY_eq(one, other));
    N(EVP_PKEY_eq(one, nullptr));
    End();
  }
  for (const char* name : {"EC", "id-ecPublicKey", "ec", "1.2.840.10045.2.1", "X25519", "1.3.101.110", "RSA", "rsaEncryption", "RSA-PSS", "nothing"}) {
    for (EVP_PKEY* one : keys) N(EVP_PKEY_is_a(one, name));
    End();
  }
  for (EVP_PKEY* one : keys) EVP_PKEY_free(one);
}

}  // namespace

void calls() {
  Count();
  Curves();
  Explicits();
  Binaries();
  Raw("X25519", x255191_d, x255191_x, x255192_x);
  Raw("X448", x4481_d, x4481_x, x4482_x);
  Raw("ED25519", ed255191_d, ed255191_x, ed255192_x);
  Raw("ED448", ed4481_d, ed4481_x, ed4482_x);
  Pairs();
}
