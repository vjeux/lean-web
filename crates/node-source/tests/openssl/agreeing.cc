// Encryption with RSA, agreement, and encapsulation of a secret. What has a random number in it is only taken back by its key; some are here that the pinned release has made.
#include "keys.h"

namespace {

const char pkcs1_20[] = "9f9e7686b55c7086a00b4ef6986bab2d34318925a6ecad9f1c12b25539a7291e701e5902571c5ad829eb0c06c2580dbefa8374f2d9dec8b157d6723611b4f1e5a95937f77b8022756120efa0ab2da89dd14ed54a6fc1408ab1cdc5d824c9ef8bb0d1f08f9d5f7178499450ebe98bd53b503494c2c187080dc446d88a9ea75d4c";
const char pkcs1_0[] = "d415b3f275c031bee0da1e4e4cfb9bcfab5487520409aa4a00de8c4d08e6342e396c1dbee56c0cef27d59cad839d9aa2f6df9d5d5f4158c2b11076e8dd49f13451a8d1995a7b94b55ae4d3a24e42da9cd08448acc07adeef9e30ed019de514d2cb197a22053529a7d9f2d5b6645b424b6730bcc7ed18c9a25cf0434eb5fecba9";
const char oaep_sha1[] = "549d64c318009df07298ee0039d023434e0756e6f6a8f869f7a0ffc0d6dfb65bcd59b70b7eb2c0f85760d2ee9768c130458fefc7316bf123877564285829134f3c25e244471a36318065bcf5815b31540def49289cdc78ab804e5234d40d259ddb42e3b4ef2a14b50a9fe6a2985c9a36a617b8c2f96d98585b0e925aa675095b";
const char oaep_sha256[] = "0ee207df545ca01fcfa30926bcc4b17a2e6d1835faf899a994241f4b65967bcaff1db8d0a5e673f4fd636a1760270fe0060176c334912d601db8c91198499c151e0ca66b751b1fe8677b0ccc45686e3ac2310252af3ec4a1cb4d136cde3476f0b76e423de917dccac28a47752a1aa684b30c2a29c59264c1681566f6d6567b55";
const char rsa1024_ciphertext[] = "11486b86e0ea5e53b2c9b3bcea9afbd9ea20460347321201adc421048ee0840924a5c00d2637535165dd3ca2434ee7fd1ae997bf6598da31813224852c322d4ceb4f8a7ab8b376c370d2d194dc8b98f1ebc845f55c20ed5f46b88ac2cb657fb859b49c79bc8083c3ac5290304c8150d82d01f6c0baa63b7ba1de1ceb37abbd79";
const char p256_ciphertext[] = "04819bf3bc4437e7b91d63e242e590c6dcbd0df42d17b20d0828eb725c11fc6b17a85ecae5ebc9bac1a6a881a92b58ab877792b2bc31a9d485dd1fc9cdceaf0aeb";
const char p384_ciphertext[] = "0410df67867d6fe6a78ad36205a8fec1597711a37c07690e566a467983d37a832395321e65fda115acfac30071bc08f188263c0da2c92fefae44c909ec08842515bbf8cf970c4481e49bf49a01321011a661d06ca14ae359bee962464f22a60020";
const char p521_ciphertext[] = "04010939bac7be6f5632f60d9d0abb3efeaf1c35302e78da4302e97e7a59d540ec92cc84accbed82f5c12c3b8399a6fc0c8f4958dc943e0af85bbf14e24e1b1092904400c57228fd303f2d9dbf8fad7e453101515fb03ebfae813974fd7c448823879f2994684b62962df7b561d13828e4b4ba1f05ed8b59816b6a1b988f435d3863c4ff15";
const char x255191_ciphertext[] = "da951f9cdb8f0ef76634286a2ccc3ecfaf09380315552423294c8b7dadad0f0a";
const char x4481_ciphertext[] = "d851d756e40ebd157d24bfb3c7aaebc595e471938574ff65bd364185b34aa4a052e7b3d5da020406c4309df29b53380ba6ebec80ca5a6ddd";

unsigned char out[9000];
unsigned char back[9000];

// How a context for a cipher is set up: a padding, and for OAEP a digest, a mask and a label.
struct Way {
  int padding;
  const char* digest;
  const char* mask;
  int label;
};

void Prepare(EVP_PKEY_CTX* context, const Way& way) {
  N(EVP_PKEY_CTX_set_rsa_padding(context, way.padding));
  if (way.digest != nullptr) N(EVP_PKEY_CTX_set_rsa_oaep_md(context, EVP_get_digestbyname(way.digest)));
  if (way.mask != nullptr) N(EVP_PKEY_CTX_set_rsa_mgf1_md(context, EVP_get_digestbyname(way.mask)));
  if (way.label < 0) return;
  void* label = OPENSSL_memdup(counted + 3, 6);
  const int done = EVP_PKEY_CTX_set0_rsa_oaep_label(context, label, way.label);
  N(done);
  if (done <= 0) OPENSSL_free(label);
}

// What a key makes of a text that the release has encrypted.
void Opened(EVP_PKEY* key, const Way& way, const char* digits, int changed) {
  const size_t size = Read(digits, out, sizeof out);
  if (changed >= 0) out[changed] ^= 1;
  EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
  N(EVP_PKEY_decrypt_init(context));
  Prepare(context, way);
  End();
  size_t found = 0;
  N(EVP_PKEY_decrypt(context, nullptr, &found, out, size));
  N(found);
  const int opened = EVP_PKEY_decrypt(context, back, &found, out, size);
  N(opened);
  if (opened == 1) {
    N(found);
    Octets(back, found);
  }
  found = 11;
  N(EVP_PKEY_decrypt(context, back, &found, out, size));
  found = sizeof back;
  N(EVP_PKEY_decrypt(context, back, &found, out, size - 1));
  EVP_PKEY_CTX_free(context);
  End();
}

// A text there and back.
void There(EVP_PKEY* key, const Way& way, int n) {
  EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
  N(EVP_PKEY_encrypt_init(context));
  Prepare(context, way);
  size_t size = 0;
  N(EVP_PKEY_encrypt(context, nullptr, &size, counted, n));
  N(size);
  size = 9;
  N(EVP_PKEY_encrypt(context, out, &size, counted, n));
  End();
  size = sizeof out;
  const int done = EVP_PKEY_encrypt(context, out, &size, counted, n);
  N(done);
  if (done == 1 && way.padding == RSA_NO_PADDING) Octets(out, size);
  EVP_PKEY_CTX_free(context);
  End();
  if (done != 1) return;
  context = EVP_PKEY_CTX_new(key, nullptr);
  N(EVP_PKEY_decrypt_init(context));
  Prepare(context, way);
  size_t found = sizeof back;
  const int opened = EVP_PKEY_decrypt(context, back, &found, out, size);
  N(opened);
  if (opened == 1) Octets(back, found);
  EVP_PKEY_CTX_free(context);
  End();
}

void Encryption() {
  EVP_PKEY* key = Rsa1024("RSA", pair);
  End();
  const Way first = {RSA_PKCS1_PADDING, nullptr, nullptr, -1};
  const Way none = {RSA_NO_PADDING, nullptr, nullptr, -1};
  const Way oaep = {RSA_PKCS1_OAEP_PADDING, nullptr, nullptr, -1};
  const Way labelled = {RSA_PKCS1_OAEP_PADDING, "sha256", nullptr, 6};
  const Way shorter = {RSA_PKCS1_OAEP_PADDING, "sha256", nullptr, 5};
  const Way masked = {RSA_PKCS1_OAEP_PADDING, "sha256", "sha1", 6};
  Opened(key, first, pkcs1_20, -1);
  Opened(key, first, pkcs1_0, -1);
  Opened(key, first, pkcs1_20, 60);
  Opened(key, first, oaep_sha1, -1);
  Opened(key, none, pkcs1_20, -1);
  Opened(key, oaep, oaep_sha1, -1);
  Opened(key, oaep, oaep_sha1, 99);
  Opened(key, oaep, pkcs1_20, -1);
  Opened(key, oaep, oaep_sha256, -1);
  Opened(key, labelled, oaep_sha256, -1);
  Opened(key, shorter, oaep_sha256, -1);
  Opened(key, masked, oaep_sha256, -1);
  for (const Way* way : {&first, &none, &oaep, &labelled, &masked}) {
    for (int n : {0, 1, 62, 63, 86, 87, 117, 118, 127, 128, 129}) There(key, *way, n);
  }
  for (const char* digest : {"md5", "sha512", "shake128", "sha3-256", "md5-sha1"}) {
    const Way other = {RSA_PKCS1_OAEP_PADDING, digest, nullptr, -1};
    for (int n : {0, 20}) There(key, other, n);
    Opened(key, other, oaep_sha1, -1);
  }
  const Way without = {RSA_PKCS1_OAEP_PADDING, "sha256", "shake128", -1};
  There(key, without, 20);
  Opened(key, without, oaep_sha1, -1);
  for (int padding : {2, RSA_X931_PADDING, RSA_PKCS1_PSS_PADDING, RSA_PKCS1_WITH_TLS_PADDING, 9}) {
    const Way other = {padding, nullptr, nullptr, -1};
    There(key, other, 128);
    Opened(key, other, pkcs1_20, -1);
  }
  // SM2 has a cipher, and none of RSA's paddings.
  Begin();
  WithText("group", "SM2");
  WithNumber("priv", p256_d);
  EVP_PKEY* sm2 = Made("SM2", pair);
  End();
  for (int padding : {1, 4, 5}) {
    EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(sm2, nullptr);
    N(EVP_PKEY_encrypt_init(context));
    N(EVP_PKEY_CTX_set_rsa_padding(context, padding));
    N(EVP_PKEY_decrypt_init(context));
    N(EVP_PKEY_CTX_set_rsa_padding(context, padding));
    EVP_PKEY_CTX_free(context);
    End();
  }
  EVP_PKEY_free(sm2);
  // Without the answer that a wrong text gets, which depends on the key alone.
  for (const char* value : {"1", "0"}) {
    EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
    N(EVP_PKEY_CTX_ctrl_str(context, "rsa_pkcs1_implicit_rejection", value));
    N(EVP_PKEY_decrypt_init(context));
    N(EVP_PKEY_CTX_set_rsa_padding(context, RSA_PKCS1_PADDING));
    N(EVP_PKEY_CTX_ctrl_str(context, "rsa_pkcs1_implicit_rejection", value));
    const size_t size = Read(oaep_sha1, out, sizeof out);
    size_t found = sizeof back;
    const int opened = EVP_PKEY_decrypt(context, back, &found, out, size);
    N(opened);
    if (opened == 1) Octets(back, found);
    End();
    N(EVP_PKEY_sign_init(context));
    N(EVP_PKEY_CTX_ctrl_str(context, "rsa_pkcs1_implicit_rejection", value));
    EVP_PKEY_CTX_free(context);
    End();
  }
  EVP_PKEY_free(key);
  key = Rsa1024("RSA", shown);
  Opened(key, first, pkcs1_20, -1);
  Opened(key, oaep, oaep_sha1, -1);
  EVP_PKEY_free(key);
  for (EVP_PKEY* other : {Rsa512("RSA-PSS", pair), CurveKey("prime256v1", p256_pub, p256_d, pair), RawKey("X25519", x255191_d, x255191_x)}) {
    EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(other, nullptr);
    N(EVP_PKEY_encrypt_init(context));
    N(EVP_PKEY_CTX_set_rsa_oaep_md(context, EVP_sha1()));
    N(EVP_PKEY_CTX_set0_rsa_oaep_label(context, nullptr, 0));
    N(EVP_PKEY_decrypt_init(context));
    size_t size = sizeof out;
    N(EVP_PKEY_encrypt(context, out, &size, counted, 20));
    N(EVP_PKEY_decrypt(context, out, &size, counted, 20));
    EVP_PKEY_CTX_free(context);
    End();
    EVP_PKEY_free(other);
  }
  N(EVP_PKEY_encrypt_init(nullptr));
  N(EVP_PKEY_decrypt_init(nullptr));
  size_t size = 0;
  N(EVP_PKEY_encrypt(nullptr, out, &size, counted, 20));
  N(EVP_PKEY_decrypt(nullptr, out, &size, counted, 20));
  End();
}

// What two keys agree on.
void Agree(EVP_PKEY* own, EVP_PKEY* other, int pads) {
  EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(own, nullptr);
  size_t size = 0;
  N(EVP_PKEY_derive_set_peer(context, other));
  N(EVP_PKEY_derive(context, nullptr, &size));
  N(EVP_PKEY_derive_init(context));
  if (pads >= 0) N(EVP_PKEY_CTX_set_dh_pad(context, pads));
  End();
  N(EVP_PKEY_derive(context, nullptr, &size));
  N(EVP_PKEY_derive_set_peer(context, other));
  End();
  size = 0;
  N(EVP_PKEY_derive(context, nullptr, &size));
  N(size);
  const int done = EVP_PKEY_derive(context, out, &size);
  N(done);
  N(size);
  if (done == 1) Octets(out, size);
  End();
  size = 7;
  const int shorter = EVP_PKEY_derive(context, out, &size);
  N(shorter);
  N(size);
  if (shorter == 1) Octets(out, size);
  N(EVP_PKEY_derive(context, out, nullptr));
  EVP_PKEY_CTX_free(context);
  End();
}

void Agreement() {
  EVP_PKEY* p256 = CurveKey("prime256v1", p256_pub, p256_d, pair);
  EVP_PKEY* p256Shown = CurveKey("prime256v1", p256_pub, nullptr, shown);
  EVP_PKEY* k256 = CurveKey("secp256k1", k256_pub, k256_d, pair);
  EVP_PKEY* p521 = CurveKey("secp521r1", p521_pub, p521_d, pair);
  EVP_PKEY* x255191 = RawKey("X25519", x255191_d, x255191_x);
  EVP_PKEY* x255192 = RawKey("X25519", nullptr, x255192_x);
  EVP_PKEY* x255190 = RawKey("X25519", nullptr, "0000000000000000000000000000000000000000000000000000000000000000");
  EVP_PKEY* x4481 = RawKey("X448", x4481_d, x4481_x);
  EVP_PKEY* x4482 = RawKey("X448", nullptr, x4482_x);
  EVP_PKEY* dh = FfcKey("DH", pair, dh512_p, nullptr, dh512_g, dh512_x, dh512_y);
  EVP_PKEY* dhOther = FfcKey("DH", shown, dh512_p, nullptr, dh512_g, nullptr, dh512b_y);
  // A public key that makes a secret which begins with zeros: the generator to the power of a small number.
  EVP_PKEY* dhSmall = FfcKey("DH", pair, dh512_p, nullptr, dh512_g, "09", "0200");
  EVP_PKEY* dhTwo = FfcKey("DH", shown, dh512_p, nullptr, dh512_g, nullptr, "02");
  EVP_PKEY* dhOne = FfcKey("DH", shown, dh512_p, nullptr, dh512_g, nullptr, "01");
  EVP_PKEY* dhx = FfcKey("DHX", pair, dsa1024_p, dsa1024_q, dsa1024_g, dsa1024_x, dsa1024_y);
  EVP_PKEY* rsa = Rsa512("RSA", pair);
  EVP_PKEY* ed = RawKey("ED25519", ed255191_d, ed255191_x);
  End();
  Agree(p256, p256Shown, -1);
  Agree(p256Shown, p256, -1);
  Agree(p256, k256, -1);
  Agree(k256, k256, -1);
  Agree(p521, p521, -1);
  Agree(p256, x255191, -1);
  Agree(x255191, x255192, -1);
  Agree(x255191, x255190, -1);
  Agree(x255192, x255191, -1);
  Agree(x255191, x4481, -1);
  Agree(x4481, x4482, 1);
  Agree(dh, dhOther, -1);
  Agree(dh, dhOther, 1);
  Agree(dh, dhOther, 0);
  Agree(dhSmall, dhTwo, -1);
  Agree(dhSmall, dhTwo, 1);
  Agree(dh, dhOne, -1);
  Agree(dhOther, dh, -1);
  Agree(dhx, dhx, -1);
  Agree(dhx, dh, -1);
  Agree(rsa, rsa, -1);
  Agree(ed, ed, -1);
  N(EVP_PKEY_derive_init(nullptr));
  size_t size = 0;
  N(EVP_PKEY_derive(nullptr, out, &size));
  N(EVP_PKEY_derive_set_peer(nullptr, p256));
  End();
  // A context that has only the name of a kind.
  for (const char* kind : {"X25519", "EC", "DH"}) {
    EVP_PKEY_CTX* context = EVP_PKEY_CTX_new_from_name(nullptr, kind, nullptr);
    N(EVP_PKEY_derive_init(context));
    N(EVP_PKEY_derive(context, nullptr, &size));
    EVP_PKEY_CTX_free(context);
    End();
  }
  for (EVP_PKEY* key : {p256, p256Shown, k256, p521, x255191, x255192, x255190, x4481, x4482, dh, dhOther, dhSmall, dhTwo, dhOne, dhx, rsa, ed}) EVP_PKEY_free(key);
}

// Whether the algorithm of a context takes a setting, and what kind of one.
void Takes(EVP_PKEY_CTX* context) {
  const OSSL_PARAM* all = EVP_PKEY_CTX_settable_params(context);
  if (all == nullptr) {
    S("nothing");
    return;
  }
  for (; all->key != nullptr; all++) {
    S(all->key);
    N(all->data_type);
  }
}

// A secret that somebody else has encapsulated, one of our own, and sizes.
void Capsule(EVP_PKEY* key, const char* operation, const char* digits) {
  for (bool isOpening : {true, false}) {
    EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
    if (isOpening) N(EVP_PKEY_decapsulate_init(context, nullptr));
    if (!isOpening) N(EVP_PKEY_encapsulate_init(context, nullptr));
    Takes(context);
    if (operation != nullptr) {
      Begin();
      WithText("operation", operation);
      N(EVP_PKEY_CTX_set_params(context, All()));
    }
    End();
    size_t size = 0;
    size_t secret = 0;
    if (isOpening) {
      size = digits == nullptr ? 0 : Read(digits, out, sizeof out);
      N(EVP_PKEY_decapsulate(context, nullptr, &secret, out, size));
      N(secret);
      End();
      for (int change = 0; change < 3; change++) {
        if (change == 1) out[size / 2] ^= 1;
        secret = sizeof back;
        const int opened = EVP_PKEY_decapsulate(context, back, &secret, out, change == 2 ? size - 1 : size);
        N(opened);
        if (opened == 1) Octets(back, secret);
        End();
      }
      secret = 9;
      N(EVP_PKEY_decapsulate(context, back, &secret, out, size));
      N(EVP_PKEY_encapsulate(context, out, &size, back, &secret));
    } else {
      N(EVP_PKEY_encapsulate(context, nullptr, &size, nullptr, &secret));
      N(size);
      N(secret);
      End();
      size = sizeof out;
      secret = sizeof back;
      const int done = EVP_PKEY_encapsulate(context, out, &size, back, &secret);
      N(done);
      if (done == 1) {
        N(size);
        N(secret);
        EVP_PKEY_CTX* other = EVP_PKEY_CTX_new(key, nullptr);
        N(EVP_PKEY_decapsulate_init(other, nullptr));
        if (operation != nullptr) N(EVP_PKEY_CTX_set_params(other, All()));
        size_t found = sizeof back / 2;
        const int opened = EVP_PKEY_decapsulate(other, back + found, &found, out, size);
        N(opened);
        if (opened == 1) {
          N(found);
          N(memcmp(back, back + sizeof back / 2, found));
        }
        EVP_PKEY_CTX_free(other);
      }
      End();
      size = 5;
      secret = 5;
      N(EVP_PKEY_encapsulate(context, out, &size, back, &secret));
      N(EVP_PKEY_encapsulate(context, out, &size, nullptr, &secret));
      N(EVP_PKEY_decapsulate(context, back, &secret, out, 32));
    }
    EVP_PKEY_CTX_free(context);
    End();
  }
}

void Encapsulation() {
  EVP_PKEY* rsa = Rsa1024("RSA", pair);
  EVP_PKEY* p256 = CurveKey("prime256v1", p256_pub, p256_d, pair);
  EVP_PKEY* p384 = CurveKey("secp384r1", p384_pub, p384_d, pair);
  EVP_PKEY* p521 = CurveKey("secp521r1", p521_pub, p521_d, pair);
  EVP_PKEY* k256 = CurveKey("secp256k1", k256_pub, k256_d, pair);
  EVP_PKEY* x25519 = RawKey("X25519", x255191_d, x255191_x);
  EVP_PKEY* x448 = RawKey("X448", x4481_d, x4481_x);
  EVP_PKEY* shownOnly = RawKey("X25519", nullptr, x255191_x);
  EVP_PKEY* dsa = FfcKey("DSA", pair, dsa1024_p, dsa1024_q, dsa1024_g, dsa1024_x, dsa1024_y);
  EVP_PKEY* pss = Rsa512("RSA-PSS", pair);
  End();
  Capsule(rsa, "RSASVE", rsa1024_ciphertext);
  Capsule(rsa, "rsasve", rsa1024_ciphertext);
  Capsule(rsa, "nothing", rsa1024_ciphertext);
  Capsule(p256, "DHKEM", p256_ciphertext);
  Capsule(p384, "DHKEM", p384_ciphertext);
  Capsule(p521, "DHKEM", p521_ciphertext);
  Capsule(k256, "DHKEM", p256_ciphertext);
  Capsule(p256, "DHKEM", p384_ciphertext);
  Capsule(p256, "nothing", p256_ciphertext);
  Capsule(x25519, "DHKEM", x255191_ciphertext);
  Capsule(x448, "DHKEM", x4481_ciphertext);
  Capsule(shownOnly, "DHKEM", x255191_ciphertext);
  Capsule(dsa, nullptr, x255191_ciphertext);
  Capsule(pss, nullptr, x255191_ciphertext);
  for (EVP_PKEY* key : {rsa, p256, p384, p521, k256, x25519, x448, shownOnly, dsa, pss}) EVP_PKEY_free(key);
  for (const char* kind : {"ML-KEM-512", "ML-KEM-768", "ML-KEM-1024"}) {
    Begin();
    words[count++] = OSSL_PARAM_construct_octet_string("seed", counted, 64);
    EVP_PKEY* key = Made(kind, pair);
    End();
    EVP_PKEY_CTX* context = EVP_PKEY_CTX_new(key, nullptr);
    N(EVP_PKEY_encapsulate_init(context, nullptr));
    Takes(context);
    Begin();
    words[count++] = OSSL_PARAM_construct_octet_string("ikme", counted + 64, 32);
    N(EVP_PKEY_CTX_set_params(context, All()));
    size_t size = sizeof out;
    size_t secret = sizeof back;
    N(EVP_PKEY_encapsulate(context, out, &size, back, &secret));
    Octets(out, size);
    Octets(back, secret);
    EVP_PKEY_CTX_free(context);
    End();
    context = EVP_PKEY_CTX_new(key, nullptr);
    N(EVP_PKEY_decapsulate_init(context, nullptr));
    N(EVP_PKEY_decapsulate(context, nullptr, &secret, out, size));
    N(secret);
    N(EVP_PKEY_decapsulate(context, back, &secret, out, size));
    Octets(back, secret);
    // A text that is none gives a secret that depends on the key and on the text (FIPS 203, 6.3).
    out[77] ^= 1;
    N(EVP_PKEY_decapsulate(context, back, &secret, out, size));
    Octets(back, secret);
    memset(back, 7, 40);
    secret = 40;
    N(EVP_PKEY_decapsulate(context, back, &secret, out, size - 1));
    N(secret);
    // Something else stands there then, and nothing behind it.
    int others = 0;
    for (int i = 0; i < 40; i++) others += back[i] != 7;
    N(others > 20);
    N(others <= 32);
    secret = 31;
    N(EVP_PKEY_decapsulate(context, back, &secret, out, size));
    EVP_PKEY_CTX_free(context);
    End();
    EVP_PKEY_free(key);
  }
  size_t size = 0;
  N(EVP_PKEY_encapsulate_init(nullptr, nullptr));
  N(EVP_PKEY_decapsulate_init(nullptr, nullptr));
  N(EVP_PKEY_encapsulate(nullptr, out, &size, back, &size));
  N(EVP_PKEY_decapsulate(nullptr, out, &size, back, 9));
  End();
}

}  // namespace

void calls() {
  Count();
  Encryption();
  Agreement();
  Encapsulation();
}
