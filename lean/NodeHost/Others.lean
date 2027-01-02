import NodeHost.Ada
import NodeHost.Asked
import NodeHost.Openssl.CertificateKeys
import NodeHost.Openssl.CertificateNames
import NodeHost.Openssl.CertificateParts
import NodeHost.Openssl.Certificates
import NodeHost.Openssl.Pem
import NodeHost.Base64
import NodeHost.C
import NodeHost.Filesystem
import NodeHost.Gen.Pieces
import NodeHost.Gen.Stops
import NodeHost.Json
import NodeHost.Openssl.Bio
import NodeHost.Openssl.Ciphers
import NodeHost.Openssl.Curves
import NodeHost.Openssl.Derivations
import NodeHost.Openssl.Digests
import NodeHost.Openssl.MessageSignatures
import NodeHost.Openssl.Objects
import NodeHost.Release
import NodeHost.Stack
import Unicode.Gen.Editions

/-!
# What others do for Node's C++

Each library that Node uses has an owner in the program (`NodeProgram.Gen.Outside`). Here is what answers: V8 from its algorithms (`NodeHost.Gen.v8Api`), C's library from `NodeHost.C`, and of the other
libraries what a start of Node asks, by what the standards say that they implement. Everything else stops with its name.
-/

namespace NodeHost

open Ecma Ecma.Machine
open Node.Cpp (M Ptr Byte Stop State Answer load store alloc missing undefined writeBytes)
open Node.Cpp.Library (bytesAt bytesFrom)
open NodeProgram.Gen

/-! ## C's library -/

/-- C's functions; those that call a function of the program by its pointer do it by `asked`. -/
def cApi (asked : Asked) : OutsideC :=
  Gen.c {
    scandir := C.scandir asked.choose asked.compare
    Exit := C.quickExit, access := C.access, atexit := C.atexit, atoll := C.atoll, chdir := C.chdir, chmod := C.chmod, chown := C.chown, clock_getres := C.clock_getres, clock_gettime := C.clock_gettime,
    closedir := C.closedir, dup := C.dup, dup2 := C.dup2, dup3 := C.dup3, epoll_create1 := C.epoll_create1, epoll_ctl := C.epoll_ctl, epoll_pwait := C.epoll_pwait, errno_location := C.errno_location,
    eventfd := C.eventfd, exit := C.exit, exit_2 := C.quickExit, fchmod := C.fchmod, fchown := C.fchown, fclose := C.fclose, fcntl := C.fcntl, fcntl_2 := C.fcntl, fdatasync := C.fsync, fdopen := C.fdopen,
    fflush := C.fflush, fgets := C.fgets, fopen := C.fopen, fprintf := C.fprintf, fstat := C.fstat, fstat_2 := C.fstat, fsync := C.fsync, ftruncate := C.ftruncate, fwrite := C.fwrite, getauxval := C.getauxval,
    getcwd := C.getcwd, getegid := C.getegid, getenv := C.getenv, geteuid := C.geteuid, getgid := C.getgid, getgroups := C.getgroups, gethostname := C.gethostname, getpagesize := C.getpagesize,
    getpid := C.getpid, getppid := C.getppid, getrlimit := fun r p => C.getrlimit r.toNat p, getrlimit_2 := fun r p => C.getrlimit r.toNatClampNeg p, getifaddrs := C.getifaddrs, freeifaddrs := C.freeifaddrs, gettimeofday := C.gettimeofday, getuid := C.getuid,
    gnu_dev_makedev := C.makedev, gnu_get_libc_version := C.gnu_get_libc_version, ioctl := C.ioctl, isatty := C.isatty, isxdigit := C.isxdigit, kill := C.kill, lchown := C.lchown, link := C.link, llabs := C.llabs,
    llround := C.llround,
    lstat := C.lstat, memmem := C.memmem, memrchr := C.memrchr, mkdir := C.mkdir, open_ := C.open_, open__2 := C.open_, opendir := C.opendir, pathconf := C.pathconf, pipe2 := C.pipe2,
    place_of_environ := return (← kernel).environ, place_of_in6addr_any := return (← kernel).anyAddress, place_of_stderr := return (← kernel).stderr, place_of_stdout := return (← kernel).stdout,
    poll := C.poll, prctl := C.prctl, pread := C.pread, printf := C.printf, pthread_atfork := fun _ _ _ => return 0, pthread_attr_destroy := C.done1, pthread_attr_init := C.done1,
    pthread_attr_setstacksize := fun _ _ => return 0, pthread_cond_broadcast := C.pthread_cond_broadcast, pthread_cond_destroy := C.done1, pthread_cond_init := C.pthread_cond_init,
    pthread_cond_signal := C.pthread_cond_signal, pthread_cond_timedwait := C.pthread_cond_timedwait, pthread_cond_wait := C.pthread_cond_wait, pthread_condattr_destroy := C.done1,
    pthread_condattr_init := C.pthread_condattr_init, pthread_condattr_setclock := C.pthread_condattr_setclock, pthread_create := C.pthread_create, pthread_join := C.pthread_join,
    pthread_mutex_destroy := C.pthread_mutex_destroy, pthread_mutex_init := C.pthread_mutex_init, pthread_mutex_lock := C.pthread_mutex_lock, pthread_mutex_unlock := C.pthread_mutex_unlock,
    pthread_once := C.pthread_once asked.run, pthread_rwlock_destroy := C.done1, pthread_rwlock_init := C.pthread_rwlock_init, pthread_rwlock_rdlock := C.pthread_rwlock_rdlock,
    pthread_rwlock_unlock := C.pthread_rwlock_unlock, pthread_rwlock_wrlock := C.pthread_rwlock_wrlock, pthread_self := C.pthread_self, pthread_setname_np := C.pthread_setname_np,
    pthread_sigmask := C.pthread_sigmask, pwrite := C.pwrite, read_ := C.read_, readdir := C.readdir, readlink := C.readlink, readv := C.readv, realpath := C.realpath, rename := C.rename, rmdir := C.rmdir,
    sched_cpucount := C.sched_cpucount, sched_getaffinity := C.sched_getaffinity, sched_yield := C.sched_yield, sem_destroy := C.done1, sem_init := C.sem_init, sem_post := C.sem_post, sem_wait := C.sem_wait,
    setenv := C.setenv, setrlimit := fun r p => C.setrlimit r.toNatClampNeg p, setvbuf := C.setvbuf, sigaction := C.sigaction, sigaddset := C.sigaddset, sigdelset := C.sigdelset,
    sigemptyset := C.sigemptyset, sigfillset := C.sigfillset, signal := C.signal, sigprocmask := C.pthread_sigmask, stat := C.stat, strcspn := C.strcspn, strdup := C.strdup, strerror := C.strerror,
    strncpy := C.strncpy, strnlen := C.strnlen, strstr := C.strstr, strtoull := C.strtoull, symlink := C.symlink, syscall := C.syscall, sysconf := C.sysconf, tcgetattr := C.tcgetattr,
    sscanf := C.sscanf, fscanf := C.fscanf, strtod := C.strtod,
    tcsetattr := C.tcsetattr, trunc := C.trunc, tzset := C.tzset, umask := C.umask, uname := C.uname, unlink := C.unlink, unsetenv := C.unsetenv, utimensat := C.utimensat, futimens := C.futimens, write_ := C.write_, writev := C.writev }

/-- C++'s library where it asks the system. -/
def cppApi : OutsideCpp :=
  Gen.cpp {
    std_filesystem_absolute := Filesystem.absolute, std_filesystem_copy_file := Filesystem.copyFile, std_filesystem_copy_symlink := Filesystem.copySymlink,
    std_filesystem_create_directories := Filesystem.createDirectories, std_filesystem_create_directory := Filesystem.createDirectory,
    std_filesystem_create_directory_symlink := Filesystem.createSymlink, std_filesystem_create_symlink := Filesystem.createSymlink, std_filesystem_current_path := Filesystem.currentPath,
    std_filesystem_directory_iterator_dereference := Filesystem.entry, std_filesystem_directory_iterator_directory_iterator := Filesystem.iterate,
    std_filesystem_directory_iterator_increment := Filesystem.next, std_filesystem_equivalent := Filesystem.equivalent, std_filesystem_permissions := Filesystem.permissions,
    std_filesystem_read_symlink := Filesystem.readSymlink, std_filesystem_remove := Filesystem.remove, std_filesystem_remove_all := Filesystem.removeAll, std_filesystem_status := Filesystem.status true,
    std_filesystem_symlink_status := Filesystem.status false, std_filesystem_weakly_canonical := Filesystem.weaklyCanonical }

/-! ## Versions, which the headers and the files of the pinned source say -/

def brotliApi : OutsideBrotli := Gen.brotli { BrotliEncoderVersion := return release.brotli }

/-- The characters of ICU 78, which has Unicode 17. -/
def characters : _root_.Unicode.Database := _root_.Unicode.v17_0_0

/-- The general categories in the order of their numbers in ICU (`UCharCategory`). -/
def categories : List _root_.Unicode.GeneralCategory :=
  [.Cn, .Lu, .Ll, .Lt, .Lm, .Lo, .Mn, .Me, .Mc, .Nd, .Nl, .No, .Zs, .Zl, .Zp, .Cc, .Cf, .Co, .Cs, .Pd, .Ps, .Pe, .Pc, .Po, .Sm, .Sc, .Sk, .So, .Pi, .Pf]

def icuApi : OutsideIcu :=
  Gen.icu {
    icu_78_TimeZone_getTZDataVersion := fun _ => C.newText release.zones
    ulocdata_getCLDRVersion_78 := fun to_ _ => writeBytes to_ (release.locales.map .number)
    -- `u_versionToString`: the numbers with points between them, without zeros at the end beyond the second.
    u_versionToString_78 := fun version to_ => do
      let all ← bytesFrom version 4
      let n := max 2 (4 - (all.reverse.takeWhile (· == 0)).length)
      C.putText to_ (".".intercalate ((all.take n).map fun b => toString b.toNat))
    -- `uchar.h`: what Unicode says of a character, by the numbers that ICU has for it.
    u_getIntPropertyValue_78 := fun c property => do
      if property != 0x1004 then missing s!"u_getIntPropertyValue of the property {property}"
      return match characters.eastAsianWidth c.toNatClampNeg with | .N => 0 | .A => 1 | .H => 2 | .F => 3 | .Na => 4 | .W => 5
    u_hasBinaryProperty_78 := fun c property => do
      if property == 58 then return if characters.isEmojiPresentation c.toNatClampNeg then 1 else 0
      if property == 59 then return if characters.isEmojiModifier c.toNatClampNeg then 1 else 0
      missing s!"u_hasBinaryProperty of the property {property}"
    u_charType_78 := fun c => return Int8.ofNat (categories.findIdx (· == characters.generalCategory c.toNatClampNeg))
    u_init_78 := fun _ => return ()
    U_SUCCESS := fun n => return if n ≤ 0 then 1 else 0
    U_FAILURE := fun n => return if n > 0 then 1 else 0 }

/-- OpenSSL, whose functions are in `NodeHost.Openssl`. -/
def opensslApi (asked : Asked) : OutsideOpenssl :=
  Gen.openssl {
    -- OSSL_PROVIDER(3): one provider is there. Legacy algorithms and FIPS are others, which a program of Node only has when an option or the system's configuration loads them.
    OSSL_PROVIDER_do_all := fun _ f data => do return if (← asked.compare f Openssl.provider data) == 0 then 0 else 1
    OSSL_PROVIDER_available := fun _ name => return if (← C.pathAt name) == "default" then 1 else 0
    -- It gives how a key is written in PKCS #8 (`ml-kem.output_formats`). The functions that write one say what they take from it.
    OSSL_PROVIDER_add_conf_parameter := fun provider name value => do
      if provider != Openssl.provider then undefined "a parameter of a provider that isn't there"
      let (name, value) := (← C.pathAt name, ← C.pathAt value)
      Openssl.modifyLibrary fun l => { l with settings := (name, value) :: l.settings }
      return 1
    OpenSSL_version := fun _ => C.newText release.openssl
    -- EVP_DigestInit(3), HMAC(3)
    EVP_md5 := return Openssl.Digests.named "md5", EVP_sha1 := return Openssl.Digests.named "sha1", EVP_sha256 := return Openssl.Digests.named "sha256"
    EVP_sha384 := return Openssl.Digests.named "sha384", EVP_sha512 := return Openssl.Digests.named "sha512", EVP_md_null := return Openssl.Digests.named ""
    EVP_get_digestbyname := Openssl.Digests.byName, EVP_MD_do_all_sorted := Openssl.Digests.allByName asked.eachByName
    EVP_MD_fetch := Openssl.Digests.fetch, EVP_MD_up_ref := fun _ => return 1, EVP_MD_free := fun _ => return ()
    EVP_MD_do_all_provided := Openssl.Digests.allProvided asked.each, EVP_MD_names_do_all := Openssl.Digests.allNames asked.each
    EVP_MD_get_size := Openssl.Digests.size, EVP_MD_get_type := Openssl.Digests.type, EVP_MD_get_flags := Openssl.Digests.flags, EVP_MD_get0_name := Openssl.Digests.name
    EVP_MD_get0_provider := Openssl.Digests.providerOf, EVP_MD_is_a := Openssl.Digests.isA
    EVP_MD_CTX_new := Openssl.Digests.newContext, EVP_MD_CTX_free := Openssl.MessageSignatures.free, EVP_MD_CTX_copy := Openssl.MessageSignatures.copy, EVP_MD_CTX_get0_md := Openssl.Digests.given
    EVP_MD_CTX_get_size_ex := Openssl.Digests.contextSize, EVP_DigestInit_ex := Openssl.MessageSignatures.beginDigest, EVP_DigestUpdate := Openssl.MessageSignatures.moreOfDigest
    EVP_DigestFinal_ex := Openssl.Digests.final, EVP_DigestFinalXOF := Openssl.Digests.finalOf, EVP_Digest := Openssl.Digests.whole
    -- EVP_MAC(3), HMAC(3)
    EVP_MAC_fetch := Openssl.Codes.fetch_, EVP_MAC_free := fun _ => return (), EVP_MAC_do_all_provided := Openssl.Codes.allProvided asked.each, EVP_MAC_names_do_all := Openssl.Codes.allNames asked.each
    EVP_MAC_get0_name := Openssl.Codes.name, EVP_MAC_get0_provider := Openssl.Codes.providerOf, EVP_MAC_is_a := Openssl.Codes.isA
    EVP_MAC_CTX_new := Openssl.Codes.newContext, EVP_MAC_CTX_free := Openssl.freeItem, EVP_MAC_CTX_dup := Openssl.Codes.copyContext, EVP_MAC_CTX_get_mac_size := Openssl.Codes.size
    EVP_MAC_CTX_set_params := Openssl.Codes.setParameters, EVP_MAC_CTX_settable_params := Openssl.Codes.settable
    EVP_MAC_init := Openssl.Codes.beginContext, EVP_MAC_update := Openssl.Codes.updateContext, EVP_MAC_final := Openssl.Codes.finalContext, HMAC := Openssl.Codes.hmac
    -- BN_new(3), BN_add(3), BN_bn2bin(3), BN_rand(3), BN_generate_prime(3)
    BN_new := Openssl.Numbers.new, BN_secure_new := Openssl.Numbers.newSecret, BN_free := Openssl.Numbers.free, BN_clear_free := Openssl.Numbers.free, BN_copy := Openssl.Numbers.copy, BN_dup := Openssl.Numbers.dup
    BN_value_one := return Openssl.Numbers.one, BN_num_bits := Openssl.Numbers.bits, BN_cmp := Openssl.Numbers.compare, BN_ucmp := Openssl.Numbers.compareSizes
    BN_is_zero := Openssl.Numbers.isZero, BN_is_one := Openssl.Numbers.isOne, BN_is_odd := Openssl.Numbers.isOdd, BN_is_negative := Openssl.Numbers.isNegative, BN_get_word := Openssl.Numbers.word, BN_set_word := Openssl.Numbers.setWord
    BN_bin2bn := Openssl.Numbers.ofBytes false, BN_native2bn := Openssl.Numbers.ofBytes true, BN_bn2binpad := Openssl.Numbers.toBytes, BN_bn2hex := Openssl.Numbers.digits, BN_print := Openssl.Numbers.print asked
    BN_add_word := Openssl.Numbers.addWord, BN_sub_word := Openssl.Numbers.subWord, BN_sub := Openssl.Numbers.sub, BN_mul := Openssl.Numbers.mul, BN_div := Openssl.Numbers.div, BN_lshift := Openssl.Numbers.shiftLeft
    BN_rshift1 := Openssl.Numbers.halve, BN_mod_exp := Openssl.Numbers.powerModulo, BN_mod_exp_mont_consttime := Openssl.Numbers.powerModuloOdd, BN_CTX_new := Openssl.Numbers.newWorkspace, BN_CTX_free := Openssl.freeItem
    BN_priv_rand := Openssl.Numbers.putRandom, BN_priv_rand_range := Openssl.Numbers.putRandomBelow, BN_check_prime := Openssl.Numbers.checkPrime asked, BN_generate_prime_ex := Openssl.Numbers.generatePrime asked
    BN_GENCB_new := Openssl.Numbers.newReport, BN_GENCB_free := Openssl.freeItem, BN_GENCB_set := Openssl.Numbers.setReport, BN_GENCB_get_arg := Openssl.Numbers.dataOf
    BN_get_rfc2409_prime_768 := Openssl.Numbers.putGroup Crypto.Group.modp1, BN_get_rfc2409_prime_1024 := Openssl.Numbers.putGroup Crypto.Group.modp2
    BN_get_rfc3526_prime_1536 := Openssl.Numbers.putGroup Crypto.Group.modp5, BN_get_rfc3526_prime_2048 := Openssl.Numbers.putGroup Crypto.Group.modp14, BN_get_rfc3526_prime_3072 := Openssl.Numbers.putGroup Crypto.Group.modp15
    BN_get_rfc3526_prime_4096 := Openssl.Numbers.putGroup Crypto.Group.modp16, BN_get_rfc3526_prime_6144 := Openssl.Numbers.putGroup Crypto.Group.modp17, BN_get_rfc3526_prime_8192 := Openssl.Numbers.putGroup Crypto.Group.modp18
    -- OSSL_PARAM_BLD(3)
    OSSL_PARAM_BLD_new := Openssl.Numbers.newBuilder, OSSL_PARAM_BLD_free := Openssl.freeItem, OSSL_PARAM_BLD_push_BN := Openssl.Numbers.pushNumber, OSSL_PARAM_BLD_push_utf8_string := Openssl.Numbers.pushText
    OSSL_PARAM_BLD_push_octet_string := Openssl.Numbers.pushOctets, OSSL_PARAM_BLD_to_param := Openssl.Numbers.toParameters, OSSL_PARAM_free := Openssl.Numbers.freeParameters, OSSL_PARAM_construct_BN := Openssl.construct Openssl.typeOfUnsigned
    -- EC_GROUP_new(3), EC_GROUP_copy(3), EC_POINT_new(3), EC_POINT_add(3), ECDSA_SIG_new(3)
    EC_get_builtin_curves := Openssl.Curves.putAll, EC_curve_nid2nist := Openssl.Curves.nistName, EC_curve_nist2nid := Openssl.Curves.ofNistName, EC_GROUP_new_by_curve_name := Openssl.Curves.ofName
    EC_GROUP_dup := Openssl.Curves.copyGroup, EC_GROUP_free := Openssl.freeItem, EC_GROUP_get_curve_name := Openssl.Curves.nameOf, EC_GROUP_get_degree := Openssl.Curves.degree, EC_GROUP_order_bits := Openssl.Curves.orderBits
    EC_GROUP_get_asn1_flag := Openssl.Curves.isNamed, EC_GROUP_get_order := Openssl.Curves.order, EC_POINT_new := Openssl.Curves.newPoint, EC_POINT_dup := Openssl.Curves.copyPoint, EC_POINT_free := Openssl.freeItem
    EC_POINT_cmp := Openssl.Curves.comparePoints, EC_POINT_is_on_curve := Openssl.Curves.isOnCurve, EC_POINT_get_affine_coordinates := Openssl.Curves.coordinates, EC_POINT_mul := Openssl.Curves.multiply
    EC_POINT_point2oct := Openssl.Curves.putPoint, EC_POINT_point2buf := Openssl.Curves.newBytes, EC_POINT_oct2point := Openssl.Curves.readPoint
    ECDSA_SIG_new := Openssl.Curves.newSignature, ECDSA_SIG_free := Openssl.Curves.freeSignature, ECDSA_SIG_get0 := Openssl.Curves.numbersOf, ECDSA_SIG_set0 := Openssl.Curves.setNumbers
    d2i_ECDSA_SIG := Openssl.Pairs.ofDer, i2d_ECDSA_SIG := Openssl.Pairs.toDer
    -- EVP_PKEY_new(3), EVP_PKEY_get_size(3), EVP_PKEY_gettable_params(3), EVP_PKEY_is_a(3), EVP_PKEY_eq(3)
    EVP_PKEY_new := Openssl.KeyItems.new, EVP_PKEY_free := Openssl.freeItem, EVP_PKEY_dup := Openssl.KeyItems.copy, EVP_PKEY_eq := Openssl.KeyItems.areSame, EVP_PKEY_is_a := Openssl.KeyItems.isA
    EVP_PKEY_get0_type_name := Openssl.KeyItems.typeName, EVP_PKEY_get0_provider := Openssl.KeyItems.providerOf, EVP_PKEY_get_bits := Openssl.KeyItems.bits, EVP_PKEY_get_size := Openssl.KeyItems.size
    EVP_PKEY_get_params := Openssl.KeyItems.getParameters, EVP_PKEY_get_bn_param := Openssl.KeyItems.numberFor, EVP_PKEY_get_int_param := Openssl.KeyItems.integerFor
    EVP_PKEY_get_octet_string_param := Openssl.KeyItems.octetsFor, EVP_PKEY_get_utf8_string_param := Openssl.KeyItems.textFor, EVP_PKEY_get_group_name := Openssl.KeyItems.groupName
    EVP_PKEY_get_raw_private_key := Openssl.KeyItems.rawHalf true, EVP_PKEY_get_raw_public_key := Openssl.KeyItems.rawHalf false
    EVP_PKEY_new_raw_private_key_ex := Openssl.KeyItems.ofRaw true, EVP_PKEY_new_raw_public_key_ex := Openssl.KeyItems.ofRaw false
    -- EVP_PKEY_CTX_new(3), EVP_PKEY_keygen(3), EVP_PKEY_fromdata(3), EVP_PKEY_check(3)
    EVP_PKEY_CTX_new := Openssl.KeyContexts.new, EVP_PKEY_CTX_new_from_name := Openssl.KeyContexts.ofName, EVP_PKEY_CTX_free := Openssl.KeyContexts.free
    EVP_PKEY_paramgen_init := Openssl.KeyContexts.beginMaking Openssl.KeyContexts.toMakeDomain, EVP_PKEY_keygen_init := Openssl.KeyContexts.beginMaking Openssl.KeyContexts.toMakeKey
    EVP_PKEY_paramgen := Openssl.KeyContexts.make Openssl.KeyContexts.toMakeDomain, EVP_PKEY_keygen := Openssl.KeyContexts.make Openssl.KeyContexts.toMakeKey
    EVP_PKEY_fromdata_init := Openssl.KeyContexts.beginFromData, EVP_PKEY_fromdata := Openssl.KeyContexts.ofData, EVP_PKEY_check := Openssl.KeyContexts.check Openssl.Keys.bothParts false
    EVP_PKEY_private_check := Openssl.KeyContexts.check Openssl.Keys.secretPart false, EVP_PKEY_public_check := Openssl.KeyContexts.check Openssl.Keys.publicPart false
    EVP_PKEY_public_check_quick := Openssl.KeyContexts.check Openssl.Keys.publicPart true
    -- EVP_PKEY_CTX_set_params(3), EVP_PKEY_CTX_ctrl(3)
    EVP_PKEY_CTX_set_params := Openssl.KeySettings.setParameters, EVP_PKEY_CTX_settable_params := Openssl.KeySettings.settable, EVP_PKEY_CTX_ctrl_str := Openssl.KeySettings.controlByName
    EVP_PKEY_CTX_set_rsa_padding := Openssl.KeySettings.setPadding, EVP_PKEY_CTX_set_rsa_pss_saltlen := Openssl.KeySettings.setSaltLength, EVP_PKEY_CTX_set_rsa_mgf1_md := Openssl.KeySettings.setMask
    EVP_PKEY_CTX_set_rsa_oaep_md := Openssl.KeySettings.setOaepDigest, EVP_PKEY_CTX_set0_rsa_oaep_label := Openssl.KeySettings.setLabel, EVP_PKEY_CTX_set_signature_md := Openssl.KeySettings.setSignatureDigest
    EVP_PKEY_CTX_set_rsa_keygen_bits := Openssl.KeySettings.setBits, EVP_PKEY_CTX_set1_rsa_keygen_pubexp := Openssl.KeySettings.setExponent
    EVP_PKEY_CTX_set_rsa_pss_keygen_md := Openssl.KeySettings.setRestriction "digest", EVP_PKEY_CTX_set_rsa_pss_keygen_mgf1_md := Openssl.KeySettings.setRestriction "mgf1-digest"
    EVP_PKEY_CTX_set_rsa_pss_keygen_saltlen := Openssl.KeySettings.setLeastSalt, EVP_PKEY_CTX_set_dh_pad := Openssl.KeySettings.setDhPadding
    EVP_PKEY_CTX_set_dh_paramgen_prime_len := Openssl.KeySettings.setPrimeLength, EVP_PKEY_CTX_set_dh_paramgen_generator := Openssl.KeySettings.setGenerator
    EVP_PKEY_CTX_set_dsa_paramgen_bits := Openssl.KeySettings.setDsaBits "pbits", EVP_PKEY_CTX_set_dsa_paramgen_q_bits := Openssl.KeySettings.setDsaBits "qbits"
    EVP_SIGNATURE_fetch := Openssl.KeySettings.signature, EVP_SIGNATURE_free := fun _ => return (), EVP_SIGNATURE_settable_ctx_params := Openssl.KeySettings.signatureTakes
    -- EVP_PKEY_sign(3), EVP_PKEY_verify(3), EVP_PKEY_encrypt(3), EVP_PKEY_decrypt(3), EVP_PKEY_derive(3), EVP_PKEY_encapsulate(3)
    EVP_PKEY_sign_init := Openssl.KeyContexts.beginSignature Openssl.Signing.toSign, EVP_PKEY_verify_init := Openssl.KeyContexts.beginSignature Openssl.Signing.toVerify
    EVP_PKEY_verify_recover_init := Openssl.KeyContexts.beginSignature Openssl.Signing.toRecover, EVP_PKEY_sign := Openssl.KeyContexts.sign, EVP_PKEY_verify := Openssl.KeyContexts.verify
    EVP_PKEY_verify_recover := Openssl.KeyContexts.recover, EVP_PKEY_encrypt_init := Openssl.KeyContexts.beginCipher Openssl.Agreeing.toEncrypt, EVP_PKEY_decrypt_init := Openssl.KeyContexts.beginCipher Openssl.Agreeing.toDecrypt
    EVP_PKEY_encrypt := Openssl.KeyContexts.cipher Openssl.Agreeing.toEncrypt, EVP_PKEY_decrypt := Openssl.KeyContexts.cipher Openssl.Agreeing.toDecrypt
    EVP_PKEY_derive_init := Openssl.KeyContexts.beginDerivation, EVP_PKEY_derive_set_peer := Openssl.KeyContexts.setPeer, EVP_PKEY_derive := Openssl.KeyContexts.derive
    EVP_PKEY_encapsulate_init := Openssl.KeyContexts.beginEncapsulation Openssl.Agreeing.toEncapsulate, EVP_PKEY_decapsulate_init := Openssl.KeyContexts.beginEncapsulation Openssl.Agreeing.toDecapsulate
    EVP_PKEY_encapsulate := Openssl.KeyContexts.encapsulate, EVP_PKEY_decapsulate := Openssl.KeyContexts.decapsulate
    -- EVP_DigestSignInit(3), EVP_DigestVerifyInit(3)
    EVP_DigestSignInit := Openssl.MessageSignatures.beginWith false, EVP_DigestSignInit_ex := Openssl.MessageSignatures.beginByName false, EVP_DigestSignUpdate := Openssl.MessageSignatures.more
    EVP_DigestSignFinal := Openssl.MessageSignatures.signEnd, EVP_DigestSign := Openssl.MessageSignatures.sign, EVP_DigestVerifyInit := Openssl.MessageSignatures.beginWith true
    EVP_DigestVerifyInit_ex := Openssl.MessageSignatures.beginByName true, EVP_DigestVerify := Openssl.MessageSignatures.verify
    -- EVP_KDF(3), OSSL_set_max_threads(3)
    EVP_KDF_fetch := Openssl.Derivations.fetch_, EVP_KDF_free := fun _ => return (), EVP_KDF_CTX_new := Openssl.Derivations.newContext, EVP_KDF_CTX_free := Openssl.freeItem, EVP_KDF_derive := Openssl.Derivations.deriveContext
    OSSL_set_max_threads := Openssl.setMostThreads
    -- EVP_EncryptInit(3)
    EVP_get_cipherbyname := Openssl.Ciphers.byName, EVP_enc_null := return Openssl.Ciphers.null, EVP_CIPHER_do_all_sorted := Openssl.Ciphers.allByName asked.eachByName
    EVP_CIPHER_fetch := Openssl.Ciphers.fetch, EVP_CIPHER_up_ref := fun _ => return 1, EVP_CIPHER_free := fun _ => return ()
    EVP_CIPHER_do_all_provided := Openssl.Ciphers.allProvided asked.each, EVP_CIPHER_names_do_all := Openssl.Ciphers.allNames asked.each
    EVP_CIPHER_get_block_size := Openssl.Ciphers.blockSize, EVP_CIPHER_get_iv_length := Openssl.Ciphers.vectorSize, EVP_CIPHER_get_key_length := Openssl.Ciphers.keySize, EVP_CIPHER_get_flags := Openssl.Ciphers.flags
    EVP_CIPHER_get_mode := Openssl.Ciphers.mode, EVP_CIPHER_get_nid := Openssl.Ciphers.type, EVP_CIPHER_get0_name := Openssl.Ciphers.name, EVP_CIPHER_get0_provider := Openssl.Ciphers.providerOf, EVP_CIPHER_is_a := Openssl.Ciphers.isA
    EVP_CIPHER_CTX_new := Openssl.Ciphers.newContext, EVP_CIPHER_CTX_free := Openssl.freeItem, EVP_CIPHER_CTX_reset := Openssl.Ciphers.reset, EVP_CIPHER_CTX_get0_cipher := Openssl.Ciphers.cipherOf
    EVP_CIPHER_CTX_get_block_size := Openssl.Ciphers.contextBlockSize, EVP_CIPHER_CTX_get_nid := Openssl.Ciphers.contextType, EVP_CIPHER_CTX_set_padding := Openssl.Ciphers.setPadding
    EVP_CIPHER_CTX_set_flags := Openssl.Ciphers.setFlags, EVP_CIPHER_CTX_set_key_length := Openssl.Ciphers.setKeyLength, EVP_CIPHER_CTX_ctrl := Openssl.Ciphers.control
    EVP_CIPHER_CTX_set_params := Openssl.Ciphers.setParameters, EVP_CIPHER_CTX_settable_params := Openssl.Ciphers.settable, EVP_CipherInit_ex := Openssl.Ciphers.begin_
    EVP_EncryptInit_ex := fun context cipher engine key vector => Openssl.Ciphers.begin_ context cipher engine key vector 1, EVP_DecryptInit_ex := fun context cipher engine key vector => Openssl.Ciphers.begin_ context cipher engine key vector 0
    EVP_CipherUpdate := Openssl.Ciphers.update, EVP_CipherFinal_ex := Openssl.Ciphers.final
    -- OBJ_nid2obj(3)
    OBJ_nid2obj := Openssl.Objects.ofNumber, OBJ_nid2sn := Openssl.Objects.shortName, OBJ_nid2ln := Openssl.Objects.longName, OBJ_sn2nid := Openssl.Objects.ofShortName
    OBJ_obj2nid := Openssl.Objects.number, OBJ_length := Openssl.Objects.length, OBJ_obj2txt := Openssl.Objects.text
    -- OSSL_PARAM_int(3)
    OSSL_PARAM_construct_int := fun to_ name p => Openssl.construct Openssl.typeOfInteger to_ name p 4
    OSSL_PARAM_construct_uint32 := fun to_ name p => Openssl.construct Openssl.typeOfUnsigned to_ name p 4
    OSSL_PARAM_construct_uint64 := fun to_ name p => Openssl.construct Openssl.typeOfUnsigned to_ name p 8
    OSSL_PARAM_construct_size_t := fun to_ name p => Openssl.construct Openssl.typeOfUnsigned to_ name p 8
    OSSL_PARAM_construct_octet_string := fun to_ name p n => Openssl.construct Openssl.typeOfOctets to_ name p n
    OSSL_PARAM_construct_utf8_string := Openssl.constructText, OSSL_PARAM_construct_end := Openssl.constructEnd
    OSSL_PARAM_locate_const := Openssl.locate, OSSL_PARAM_modified := Openssl.isModified
    -- OPENSSL_init_crypto(3): settings of its own form, and a library that needs no beginning. There is no file with a configuration, and FIPS is off.
    OPENSSL_INIT_new := alloc 24
    OPENSSL_INIT_free := fun p => Node.Cpp.free p
    OPENSSL_INIT_set_config_filename := fun _ name => if name == .null then return 1 else missing "a configuration for OpenSSL"
    OPENSSL_INIT_set_config_appname := fun _ _ => return 1
    OPENSSL_INIT_set_config_file_flags := fun _ _ => return ()
    OPENSSL_init_crypto := fun _ _ => return 1
    OPENSSL_init_ssl := fun _ _ => return 1
    EVP_default_properties_is_fips_enabled := Openssl.isFipsEnabled, EVP_default_properties_enable_fips := Openssl.enableFips
    -- OSSL_LIB_CTX(3)
    OSSL_LIB_CTX_new := Openssl.newItem (.context {}), OSSL_LIB_CTX_free := Openssl.freeItem
    OSSL_INDICATOR_set_callback := fun _ _ => return ()
    -- ERR_get_error(3) and the pages beside it
    ERR_peek_error := Openssl.peek, ERR_peek_last_error := Openssl.peekLast, ERR_get_error := Openssl.next, ERR_clear_error := Openssl.clear, ERR_set_mark := Openssl.mark
    ERR_pop_to_mark := Openssl.popToMark, ERR_new := Openssl.newFault {}, ERR_set_debug := Openssl.setDebug, ERR_set_error := Openssl.setError
    ERR_GET_LIB := fun e => return Int32.ofNat (Openssl.partOf e), ERR_GET_REASON := fun e => return Int32.ofNat (Openssl.reasonOf e), ERR_error_string_n := Openssl.putWhole
    ERR_lib_error_string := fun e => do match Openssl.partText e with | some s => Openssl.textOf s | none => return .null
    ERR_reason_error_string := fun e => do match Openssl.reasonText e with | some s => Openssl.textOf s | none => return .null
    ERR_print_errors_cb := Openssl.printAll asked.line
    ERR_print_errors := fun bio => Openssl.printAll (fun _ text n bio => Openssl.Bio.write asked bio text (Int32.ofNat n.toNat)) .null bio
    PEM_bytes_read_bio := Openssl.Pem.bytes asked, PEM_read_bio_X509 := Openssl.Certificates.ofPem asked "CERTIFICATE" Openssl.Certificates.read
    PEM_read_bio_X509_AUX := Openssl.Certificates.ofPem asked "TRUSTED CERTIFICATE" Openssl.Certificates.readTrusted
    ASN1_STRING_type := Openssl.Asn1.kind, ASN1_STRING_length := Openssl.Asn1.length, ASN1_STRING_get0_data := Openssl.Asn1.data, ASN1_STRING_to_UTF8 := Openssl.Asn1.toUtf8, ASN1_STRING_free := Openssl.Asn1.freeString
    ASN1_INTEGER_to_BN := Openssl.Asn1.toNumber, ASN1_TIME_check := Openssl.Asn1.check, ASN1_TIME_to_tm := Openssl.Asn1.toParts, ASN1_TIME_print := Openssl.Asn1.print asked, ASN1_OBJECT_free := Openssl.Objects.free
    X509_ALGOR_get0 := Openssl.Certificates.algorithmParts, X509_ALGOR_free := Openssl.Certificates.freeAlgorithm, X509_PUBKEY_free := Openssl.Certificates.freeKeyInfo
    X509_NAME_entry_count := Openssl.Certificates.entryCount, X509_NAME_get_entry := Openssl.Certificates.entry, X509_NAME_get0_der := Openssl.Certificates.nameOctets
    X509_NAME_ENTRY_get_object := Openssl.Certificates.entryObject, X509_NAME_ENTRY_get_data := Openssl.Certificates.entryValue, X509_NAME_ENTRY_set := Openssl.Certificates.entrySet
    X509_EXTENSION_get_object := Openssl.Certificates.extensionObject, X509_EXTENSION_get_critical := Openssl.Certificates.extensionIsCritical, X509_EXTENSION_get_data := Openssl.Certificates.extensionValue
    d2i_X509 := Openssl.Certificates.ofOctets, i2d_X509 := Openssl.Certificates.toOctets, X509_dup := Openssl.Certificates.copy, X509_free := Openssl.Certificates.free, X509_up_ref := Openssl.shareItem
    X509_get_version := Openssl.Certificates.version, X509_get_signature_nid := Openssl.Certificates.signatureNumber, X509_get0_signature := Openssl.Certificates.signature
    X509_get_serialNumber := fun p => return (← Openssl.Certificates.at_ p).serial, X509_get0_notBefore := fun p => return (← Openssl.Certificates.at_ p).notBefore
    X509_get0_notAfter := fun p => return (← Openssl.Certificates.at_ p).notAfter, X509_get_issuer_name := fun p => return (← Openssl.Certificates.at_ p).issuer
    X509_get_subject_name := fun p => return (← Openssl.Certificates.at_ p).subject, X509_get_X509_PUBKEY := fun p => return (← Openssl.Certificates.at_ p).key
    X509_get_ext_count := Openssl.Certificates.extensionCount, X509_get_ext := Openssl.Certificates.extension, X509_get_ext_by_NID := Openssl.Certificates.extensionBy
    X509_digest := Openssl.Certificates.digest, X509_cmp := Openssl.Certificates.compare
    X509_check_host := Openssl.CertificateNames.checkHost, X509_check_email := Openssl.CertificateNames.checkMail, X509_check_ip := Openssl.CertificateNames.checkAddress
    X509_NAME_print_ex := Openssl.CertificateNames.print asked
    X509_get_pubkey := Openssl.CertificateKeys.sharedOfCertificate, X509_get0_pubkey := Openssl.CertificateKeys.ofCertificate, X509_check_private_key := Openssl.CertificateKeys.check, X509_verify := Openssl.CertificateKeys.verify
    X509_PUBKEY_get := Openssl.CertificateKeys.shared, X509_PUBKEY_set := Openssl.CertificateKeys.setInfo, X509_PUBKEY_set0_param := Openssl.CertificateKeys.setInfoParts
    i2d_X509_PUBKEY := Openssl.CertificateKeys.infoToOctets, i2d_X509_PUBKEY_bio := Openssl.CertificateKeys.infoToBio asked, PEM_write_bio_X509_PUBKEY := Openssl.CertificateParts.infoToPem asked
    d2i_PUBKEY := Openssl.CertificateKeys.ofInfoOctets, i2d_PUBKEY_bio := Openssl.CertificateKeys.keyToBio asked
    X509_ALGOR_new := Openssl.Certificates.newEmptyAlgorithm, X509_ALGOR_set0 := Openssl.Certificates.setAlgorithm, X509_ALGOR_set_md := Openssl.Certificates.setDigest, X509_ALGOR_it := return Openssl.CertificateParts.algorithmItem
    RSA_PSS_PARAMS_new := Openssl.CertificateParts.newLimits, RSA_PSS_PARAMS_free := Openssl.CertificateParts.freeLimits, RSA_PSS_PARAMS_it := return Openssl.CertificateParts.limitsItem, ASN1_item_pack := Openssl.CertificateParts.pack
    ASN1_INTEGER_new := Openssl.CertificateParts.newNumber, ASN1_INTEGER_set_int64 := Openssl.CertificateParts.setNumber, ASN1_get_object := Openssl.CertificateParts.header
    ASN1_TYPE_new := Openssl.CertificateParts.newAny, ASN1_TYPE_free := Openssl.CertificateParts.freeAnyAt, ASN1_TYPE_get := Openssl.CertificateParts.anyKind, ASN1_TYPE_set1 := Openssl.CertificateParts.setAny
    i2d_ASN1_TYPE := Openssl.CertificateParts.anyToOctets, d2i_ASN1_SEQUENCE_ANY := Openssl.CertificateParts.anyOfRow, GENERAL_NAME_free := Openssl.CertificateParts.freeGeneral
    ACCESS_DESCRIPTION_free := Openssl.CertificateParts.freeAccess, X509V3_EXT_d2i := Openssl.CertificateParts.structure_, X509_get_ext_d2i := Openssl.CertificateParts.structureBy
    X509_check_ca := Openssl.CertificateParts.checkCa, X509_check_issued := Openssl.CertificateParts.checkIssued, X509_verify_cert_error_string := Openssl.CertificateParts.resultText
    d2i_X509_bio := Openssl.CertificateParts.ofBio asked, i2d_X509_bio := Openssl.CertificateParts.certificateToBio asked, PEM_write_bio_X509 := Openssl.CertificateParts.certificateToPem asked
    X509_get_default_cert_file := Openssl.CertificateParts.defaultFile, X509_get_default_cert_dir := Openssl.CertificateParts.defaultDirectory
    X509_get_default_cert_file_env := Openssl.CertificateParts.fileVariable, X509_get_default_cert_dir_env := Openssl.CertificateParts.directoryVariable
    BIO_meth_new := Openssl.Bio.newKind, BIO_meth_set_write := Openssl.Bio.setFunction 0, BIO_meth_set_read := Openssl.Bio.setFunction 1, BIO_meth_set_puts := Openssl.Bio.setFunction 2, BIO_meth_set_gets := Openssl.Bio.setFunction 3
    BIO_meth_set_ctrl := Openssl.Bio.setFunction 4, BIO_meth_set_create := Openssl.Bio.setFunction 5, BIO_meth_set_destroy := Openssl.Bio.setFunction 6
    BIO_s_mem := return Openssl.Bio.memory, BIO_s_secmem := return Openssl.Bio.secureMemory, BIO_new := Openssl.Bio.new asked, BIO_new_mem_buf := Openssl.Bio.newOn, BIO_free_all := Openssl.Bio.free asked
    BIO_write := Openssl.Bio.write asked, BIO_ctrl := Openssl.Bio.control asked, BIO_get_data := Openssl.Bio.data, BIO_set_data := Openssl.Bio.setData, BIO_get_init := Openssl.Bio.isReady, BIO_set_init := Openssl.Bio.setReady
    BIO_get_shutdown := Openssl.Bio.closes, BIO_set_shutdown := Openssl.Bio.setCloses, BIO_set_flags := Openssl.Bio.setFlags, BIO_clear_flags := Openssl.Bio.clearFlags
    BIO_new_file := Openssl.Bio.newFile, BIO_new_fp := Openssl.Bio.newOnFile, BIO_printf := Openssl.Bio.print asked
    BIO_f_zlib := return Openssl.Bio.filter 0, BIO_f_brotli := return Openssl.Bio.filter 1, BIO_f_zstd := return Openssl.Bio.filter 2
    -- RAND_bytes(3): the random numbers of the run.
    RAND_status := return 1
    RAND_poll := return 1
    RAND_bytes_ex := fun _ p n _ => do C.randomBytes p n.toNat; return 1
    -- OPENSSL_malloc(3)
    CRYPTO_malloc := fun n _ _ => Openssl.newMemory n, CRYPTO_zalloc := fun n _ _ => Openssl.newZeros n, CRYPTO_memdup := fun p n _ _ => Openssl.newCopy p n
    CRYPTO_realloc := fun p n _ _ => Openssl.changeMemory p n, CRYPTO_free := fun p _ _ => Node.Cpp.free p, CRYPTO_clear_free := fun p n _ _ => Openssl.clearFree p n
    CRYPTO_memcmp := Openssl.compare
    -- OPENSSL_secure_malloc(3)
    CRYPTO_secure_malloc_init := Openssl.initSecureHeap, CRYPTO_secure_malloc_initialized := Openssl.hasSecureHeap, CRYPTO_secure_allocated := Openssl.isSecure
    CRYPTO_secure_zalloc := fun n _ _ => Openssl.newSecure n, CRYPTO_secure_clear_free := fun p n _ _ => Openssl.secureClearFree p n, CRYPTO_secure_used := Openssl.secureUsed
    OPENSSL_cleanse := fun p n => Node.Cpp.zero n.toNat p
    -- SSL_COMP_get_compression_methods(3): none.
    SSL_COMP_get_compression_methods := Stack.new
    OPENSSL_sk_new_null := Stack.new, OPENSSL_sk_new := fun _ => Stack.new, OPENSSL_sk_num := Stack.num, OPENSSL_sk_value := Stack.value, OPENSSL_sk_push := Stack.push, OPENSSL_sk_delete := Stack.delete, OPENSSL_sk_pop := Stack.pop
    OPENSSL_sk_pop_free := Stack.popFree asked.finish
    ossl_check_ACCESS_DESCRIPTION_freefunc_type := Stack.same, ossl_check_ACCESS_DESCRIPTION_sk_type := Stack.same, ossl_check_ASN1_OBJECT_freefunc_type := Stack.same, ossl_check_ASN1_OBJECT_sk_type := Stack.same
    ossl_check_ASN1_TYPE_freefunc_type := Stack.same, ossl_check_ASN1_TYPE_sk_type := Stack.same, ossl_check_GENERAL_NAME_freefunc_type := Stack.same, ossl_check_GENERAL_NAME_sk_type := Stack.same
    ossl_check_SSL_COMP_sk_type := Stack.same, ossl_check_X509_CRL_sk_type := Stack.same, ossl_check_X509_CRL_type := Stack.same, ossl_check_X509_OBJECT_freefunc_type := Stack.same
    ossl_check_X509_OBJECT_sk_type := Stack.same, ossl_check_X509_compfunc_type := Stack.same, ossl_check_X509_freefunc_type := Stack.same, ossl_check_X509_sk_type := Stack.same
    ossl_check_X509_type := Stack.same, ossl_check_const_ACCESS_DESCRIPTION_sk_type := Stack.same, ossl_check_const_ASN1_OBJECT_sk_type := Stack.same, ossl_check_const_ASN1_TYPE_sk_type := Stack.same
    ossl_check_const_GENERAL_NAME_sk_type := Stack.same, ossl_check_const_SSL_CIPHER_sk_type := Stack.same, ossl_check_const_SSL_COMP_sk_type := Stack.same
    ossl_check_const_X509_OBJECT_sk_type := Stack.same, ossl_check_const_X509_sk_type := Stack.same
    ENGINE_load_builtin_engines := return ()
    ENGINE_register_all_complete := return 1 }

/-! ## nghttp2: a table of functions that a session gets. Its form is ours: a word for each function that Node sets, in their order here. -/

/-- Puts a function into the table. -/
def setCallback (i : Nat) (table f : Ptr) : M Unit := store (table +ₚ 8 * i) f

def nghttp2Api : OutsideNghttp2 :=
  Gen.nghttp2 {
    nghttp2_session_callbacks_new := fun place => do
      let p ← alloc 104
      Node.Cpp.zero 104 p
      store place p
      return 0
    nghttp2_session_callbacks_del := fun p => Node.Cpp.free p
    nghttp2_session_callbacks_set_on_begin_headers_callback := setCallback 0
    nghttp2_session_callbacks_set_on_header_callback2 := setCallback 1
    nghttp2_session_callbacks_set_on_frame_recv_callback := setCallback 2
    nghttp2_session_callbacks_set_on_stream_close_callback := setCallback 3
    nghttp2_session_callbacks_set_on_data_chunk_recv_callback := setCallback 4
    nghttp2_session_callbacks_set_on_frame_not_send_callback := setCallback 5
    nghttp2_session_callbacks_set_on_invalid_header_callback2 := setCallback 6
    nghttp2_session_callbacks_set_error_callback2 := setCallback 7
    nghttp2_session_callbacks_set_send_data_callback := setCallback 8
    nghttp2_session_callbacks_set_on_invalid_frame_recv_callback := setCallback 9
    nghttp2_session_callbacks_set_on_frame_send_callback := setCallback 10
    nghttp2_session_callbacks_set_select_padding_callback := setCallback 11
    nghttp2_session_callbacks_set_on_begin_frame_callback := setCallback 12 }

open Base64 (putResult)

/-! ## simdutf: Unicode's encoding forms (§3.9 of the Unicode Standard)

A `simdutf::result` is a code at 0 and a count at 8: the count is where the first error is, or how many units there are. -/

/-- The errors that Node asks for by their numbers here. -/
inductive Wrong where
  | headerBits | tooShort | tooLong | overlong | tooLarge | surrogate
def Wrong.code : Wrong → Int32
  | .headerBits => 1 | .tooShort => 2 | .tooLong => 3 | .overlong => 4 | .tooLarge => 5 | .surrogate => 6

/-- The code points of UTF-8 (table 3-7), or the first error with its place. -/
def decoded (at_ : Nat) : List UInt8 → Except (Wrong × Nat) (List Nat)
  | [] => .ok []
  | b :: rest =>
    let b := b.toNat
    if b < 0x80 then (decoded (at_ + 1) rest).map (b :: ·)
    else if b < 0xC0 then .error (.tooLong, at_)
    else if b < 0xE0 then match rest with
      | c :: rest => if c.toNat / 64 != 2 then .error (.tooShort, at_) else
        if b < 0xC2 then .error (.overlong, at_) else (decoded (at_ + 2) rest).map ((b % 32 * 64 + c.toNat % 64) :: ·)
      | _ => .error (.tooShort, at_)
    else if b < 0xF0 then match rest with
      | c :: d :: rest => if c.toNat / 64 != 2 || d.toNat / 64 != 2 then .error (.tooShort, at_) else
        let n := b % 16 * 4096 + c.toNat % 64 * 64 + d.toNat % 64
        if n < 0x800 then .error (.overlong, at_) else if 0xD800 ≤ n && n < 0xE000 then .error (.surrogate, at_) else (decoded (at_ + 3) rest).map (n :: ·)
      | _ => .error (.tooShort, at_)
    else if b < 0xF8 then match rest with
      | c :: d :: e :: rest => if c.toNat / 64 != 2 || d.toNat / 64 != 2 || e.toNat / 64 != 2 then .error (.tooShort, at_) else
        let n := b % 8 * 262144 + c.toNat % 64 * 4096 + d.toNat % 64 * 64 + e.toNat % 64
        if n < 0x10000 then .error (.overlong, at_) else if n > 0x10FFFF then .error (.tooLarge, at_) else (decoded (at_ + 4) rest).map (n :: ·)
      | _ => .error (.tooShort, at_)
    else .error (.headerBits, at_)

/-- The bytes of UTF-8 of a code point (table 3-6). -/
def encoded (n : Nat) : List UInt8 :=
  if n < 0x80 then [n.toUInt8]
  else if n < 0x800 then [(0xC0 + n / 64).toUInt8, (0x80 + n % 64).toUInt8]
  else if n < 0x10000 then [(0xE0 + n / 4096).toUInt8, (0x80 + n / 64 % 64).toUInt8, (0x80 + n % 64).toUInt8]
  else [(0xF0 + n / 262144).toUInt8, (0x80 + n / 4096 % 64).toUInt8, (0x80 + n / 64 % 64).toUInt8, (0x80 + n % 64).toUInt8]

/-- The code points of UTF-16 units, where a surrogate that stands alone is itself; each with the place of its first unit. -/
def points (at_ : Nat) : List Nat → List (Nat × Nat)
  | u :: v :: rest =>
    if 0xD800 ≤ u && u < 0xDC00 && 0xDC00 ≤ v && v < 0xE000 then (at_, 0x10000 + (u - 0xD800) * 1024 + (v - 0xDC00)) :: points (at_ + 2) rest
    else (at_, u) :: points (at_ + 1) (v :: rest)
  | [u] => [(at_, u)]
  | [] => []
def isAlone (n : Nat) : Bool := 0xD800 ≤ n && n < 0xE000
def unitsOf (n : Nat) : List Nat := if n < 0x10000 then [n] else [0xD800 + (n - 0x10000) / 1024, 0xDC00 + (n - 0x10000) % 1024]
def wideAt (p : Ptr) (n : UInt64) : M (List Nat) := return wide (← bytesFrom p (2 * n.toNat))
def putWide (p : Ptr) (units : List Nat) : M Unit := writeBytes p (units.flatMap fun u => [.number u.toUInt8, .number (u / 256).toUInt8])
def putBytes (to_ : Ptr) (all : List UInt8) : M UInt64 := do
  writeBytes to_ (all.map .number)
  return UInt64.ofNat all.length

/-- UTF-16 as UTF-8, when it's well-formed: nothing is written otherwise. -/
def toUtf8 (p : Ptr) (n : UInt64) (to_ : Ptr) : M UInt64 := do
  let all := points 0 (← wideAt p n)
  if all.any (isAlone ·.2) then return 0
  putBytes to_ (all.flatMap (encoded ·.2))
/-- How many bytes of UTF-8 some units of UTF-16 are: 3 for a surrogate that stands alone, as for U+FFFD. -/
def utf8Length (p : Ptr) (n : UInt64) : M UInt64 := return UInt64.ofNat ((points 0 (← wideAt p n)).foldl (fun n x => n + (encoded x.2).length) 0)
/-- Latin-1 as UTF-8, at most so many bytes, and no character in part. -/
def latin1ToUtf8 (p : Ptr) (n : UInt64) (to_ : Ptr) (most : Nat) : M UInt64 := do
  let rec go : Nat → List UInt8 → List UInt8
    | _, [] => []
    | left, b :: rest => let e := encoded b.toNat; if e.length ≤ left then e ++ go (left - e.length) rest else []
  putBytes to_ (go most (← bytesFrom p n.toNat))

def simdutfApi : OutsideSimdutf :=
  Gen.simdutf {
    simdutf_result_result := fun p => putResult p 0 0
    simdutf_validate_ascii := fun p n => return (← bytesFrom p n.toNat).all (· < 128)
    simdutf_validate_ascii_with_errors := fun to_ p n => do
      let all ← bytesFrom p n.toNat
      match all.findIdx? (· ≥ 128) with
      | some i => putResult to_ Wrong.tooLarge.code i
      | none => putResult to_ 0 all.length
    simdutf_validate_utf8 := fun p n => return (decoded 0 (← bytesFrom p n.toNat)) matches .ok _
    simdutf_validate_utf8_with_errors := fun to_ p n => do
      match decoded 0 (← bytesFrom p n.toNat) with
      | .ok _ => putResult to_ 0 n.toNat
      | .error (why, i) => putResult to_ why.code i
    simdutf_validate_utf16 := fun p n => return !(points 0 (← wideAt p n)).any (isAlone ·.2)
    simdutf_validate_utf16_with_errors := fun to_ p n => do
      match (points 0 (← wideAt p n)).find? (isAlone ·.2) with
      | some (i, _) => putResult to_ Wrong.surrogate.code i
      | none => putResult to_ 0 n.toNat
    simdutf_to_well_formed_utf16 := fun p n to_ => do putWide to_ ((points 0 (← wideAt p n)).flatMap fun x => unitsOf (if isAlone x.2 then 0xFFFD else x.2))
    simdutf_utf16_length_from_utf8 := fun p n => do
      -- A unit for each byte that isn't a continuation, and one more for each of the four-byte sequences.
      return UInt64.ofNat ((← bytesFrom p n.toNat).foldl (fun n b => n + (if b.toNat / 64 == 2 then 0 else if b ≥ 0xF0 then 2 else 1)) 0)
    simdutf_utf8_length_from_latin1 := fun p n => return UInt64.ofNat ((← bytesFrom p n.toNat).foldl (fun n b => n + (if b < 128 then 1 else 2)) 0)
    simdutf_utf8_length_from_utf16 := utf8Length
    simdutf_utf8_length_from_utf16le := utf8Length
    simdutf_utf8_length_from_utf16_with_replacement := fun to_ p n => do
      let all := points 0 (← wideAt p n)
      putResult to_ (if all.any fun x => isAlone x.2 || x.2 ≥ 0x10000 then Wrong.surrogate.code else 0) (← utf8Length p n).toNat
    simdutf_convert_latin1_to_utf8 := fun p n to_ => latin1ToUtf8 p n to_ (2 * n.toNat)
    simdutf_convert_latin1_to_utf8_safe := fun p n to_ most => latin1ToUtf8 p n to_ most.toNat
    simdutf_convert_latin1_to_utf16le := fun p n to_ => do putWide to_ ((← bytesFrom p n.toNat).map (·.toNat)); return n
    simdutf_convert_utf16_to_latin1 := fun p n to_ => do
      let all ← wideAt p n
      if all.any (· > 255) then return 0
      putBytes to_ (all.map (·.toUInt8))
    simdutf_convert_utf16_to_utf8 := toUtf8
    simdutf_convert_utf16le_to_utf8 := toUtf8
    simdutf_convert_utf8_to_latin1_with_errors := fun to_ p n out => do
      match decoded 0 (← bytesFrom p n.toNat) with
      | .error (why, i) => putResult to_ why.code i
      | .ok all =>
        let rec place (i : Nat) : List Nat → Option Nat
          | [] => none
          | x :: rest => if x > 255 then some i else place (i + (encoded x).length) rest
        match place 0 all with
        | some i => putResult to_ Wrong.tooLarge.code i
        | none => putResult to_ 0 (← putBytes out (all.map (·.toUInt8))).toNat
    simdutf_convert_utf8_to_utf16_with_errors := fun to_ p n out => do
      match decoded 0 (← bytesFrom p n.toNat) with
      | .error (why, i) => putResult to_ why.code i
      | .ok all => putWide out (all.flatMap unitsOf); putResult to_ 0 (all.flatMap unitsOf).length
    simdutf_base64_length_from_binary := fun length options => return Base64.length length options
    simdutf_maximal_binary_length_from_base64 := fun p n => return UInt64.ofNat (Base64.most ((← bytesFrom p n.toNat).map (·.toNat)))
    simdutf_maximal_binary_length_from_base64_2 := fun p n => return UInt64.ofNat (Base64.most (← wideAt p n))
    simdutf_binary_to_base64 := Base64.write
    simdutf_base64_to_binary := fun result p n to_ options last => do Base64.read result ((← bytesFrom p n.toNat).map (·.toNat)) to_ options last
    simdutf_base64_to_binary_2 := fun result p n to_ options last => do Base64.read result (← wideAt p n) to_ options last
    simdutf_base64_to_binary_safe := fun result p n to_ room options last upToBad => do
      Base64.readSafe result ((← bytesFrom p n.toNat).map (·.toNat)) to_ room options last upToBad
    simdutf_base64_to_binary_safe_2 := fun result p n to_ room options last upToBad => do Base64.readSafe result (← wideAt p n) to_ room options last upToBad
    simdutf_convert_utf8_to_utf16le := ofUtf8
    simdutf_convert_valid_utf8_to_utf16 := ofUtf8 }
where
  ofUtf8 (p : Ptr) (n : UInt64) (to_ : Ptr) : M UInt64 := do
    match decoded 0 (← bytesFrom p n.toNat) with
    | .error _ => return 0
    | .ok all => putWide to_ (all.flatMap unitsOf); return UInt64.ofNat (all.flatMap unitsOf).length

/-! ## The inspector: nobody looks into a program (spec 021 DEC-7). It is there, and what it is told changes nothing. -/

def inspectorApi : OutsideInspector :=
  Gen.inspector {
    node_inspector_Agent_Agent := fun this _ => Node.Cpp.zero size_of_node_inspector_Agent this
    node_inspector_Agent_ContextCreated := fun _ _ _ => return ()
    node_inspector_Agent_PauseOnNextJavascriptStatement := fun _ _ => return ()
    node_inspector_Agent_ReportUncaughtException := fun _ _ _ => return ()
    node_inspector_Agent_SetParentHandle := fun _ _ => return ()
    node_inspector_Agent_Start := fun _ _ _ _ _ => return true
    node_inspector_Agent_Stop := fun _ => return ()
    node_inspector_Agent_StopIfWaitingForConnect := fun _ => return ()
    node_inspector_Agent_WaitForConnectByOptions := fun _ => return false
    -- Nobody listens, and nobody is connected.
    node_inspector_Agent_IsActive := fun _ => return false
    -- The two functions are for a debugger that asks for what happens later, and none will.
    node_inspector_Agent_RegisterAsyncHook := fun _ _ _ _ => return ()
    node_inspector_Agent_end_Agent := fun _ => return () }

/-! ## Node's own JavaScript, which the build puts into the program (`tools/js2c.cc`) -/

/-- Where the text of a file is: the address of a resource that only V8 looks at, by the number of the file among the sources. The first one is `config`. -/
def sourceAddress (i : Nat) : Ptr := .address (2 ^ 60 + i)

/-- `GetBuiltinSourceType`: what kind of text a file is, by its id and by whether it ends in `.mjs`. -/
def sourceType (id : String) (isModule : Bool) : Int32 :=
  if isModule then 5
  else if id.startsWith "internal/bootstrap/realm" then 0
  else if id.startsWith "internal/bootstrap/" then 1
  else if id.startsWith "internal/per_context/" then 2
  else if id.startsWith "internal/main/" then 3
  else if id.startsWith "internal/deps/v8/tools/" then 5
  else 4

/-- `UnionBytes` of a text whose units are 16 bits wide. -/
def unionBytes (to_ : Ptr) (i : Nat) : M Unit := do
  store (to_ +ₚ at_node_UnionBytes_one_byte_resource) Ptr.null
  store (to_ +ₚ at_node_UnionBytes_two_byte_resource) (sourceAddress i)

/-- `BuiltinLoader::LoadJavaScriptSource`: the map that the loader shares with its copies gets all files. -/
def loadSources (loader : Ptr) : M Unit := do
  let impl ← load Ptr (loader +ₚ at_builtins_BuiltinLoader_source)
  let map := impl +ₚ at_ThreadsafeCopyOnWrite_Impl_data
  for (line, i) in (← kernel).sources.zipIdx do
    let isModule := line.endsWith ".mjs"
    let id := if isModule then (line.dropEnd 4).toString else line
    let pair ← alloc size_of_std_pair_string_BuiltinSource
    let source := pair +ₚ at_std_pair_string_BuiltinSource_second
    Hand.newString (pair +ₚ at_std_pair_string_BuiltinSource_first) id
    Hand.newString (source +ₚ at_builtins_BuiltinSource_id) id
    unionBytes (source +ₚ at_builtins_BuiltinSource_source) (i + 1)
    store (source +ₚ at_builtins_BuiltinSource_type) (sourceType id isModule)
    let told ← alloc 16
    Node.Cpp.Std.Sorted.insertMoved element_std_pair_string_BuiltinSource (Node.Cpp.Std.StringOf.less 1) told map pair

def sourcesApi : OutsideNodesjavascript :=
  Gen.nodesjavascript {
    node_builtins_BuiltinLoader_GetConfig := fun result _ => unionBytes result 0
    node_builtins_BuiltinLoader_LoadJavaScriptSource := loadSources
    node_builtins_RegisterExternalReferencesForInternalizedBuiltinCode := fun _ => return () }

/-! ## All together -/

variable [Runner]

/-- V8 with what the host gives it: a text of Node's own JavaScript comes from there. And an isolate has the one that runs its tasks from its beginning on up to its end, as V8 does (`Isolate::Init`, and
the end of its heap): with it ends what Node has for the isolate. -/
def v8Whole (asked : Asked) : OutsideV8 :=
  { Gen.v8Api with
    v8_V8_InitializePlatform := fun platform => modifyKernel fun k => { k with platform }
    v8_V8_DisposePlatform := modifyKernel fun k => { k with platform := .null }
    v8_Isolate_Initialize := fun isolate parameters => do
      Gen.v8Api.v8_Isolate_Initialize isolate parameters
      -- The heap that comes with the parameters is the isolate's from now on.
      let heap ← load Ptr (parameters +ₚ at_Isolate_CreateParams_cpp_heap)
      Hand.changeHeap heap fun h => { h with isolate }
      let platform := (← kernel).platform
      if platform == .null then undefined "an isolate without a platform"
      let runner ← alloc 16
      asked.taskRunner runner platform isolate
      modifyKernel fun k => { k with taskRunners := (isolate, runner) :: k.taskRunners }
    v8_Isolate_Deinitialize := fun isolate => do
      Gen.v8Api.v8_Isolate_Deinitialize isolate
      for h in (← kernel).heaps.filter (·.isolate == isolate) do Hand.endHeap asked.finish h.place
      for (_, runner) in (← kernel).taskRunners.filter (·.1 == isolate) do Node.Cpp.Std.Shared.finish asked.finish runner
      modifyKernel fun k => { k with taskRunners := k.taskRunners.filter (·.1 != isolate) }
    v8_CppHeap_end_CppHeap := Hand.endHeap asked.finish
    v8_String_NewExternalTwoByte := fun result isolate resource => match resource with
      | .address n => if n ≥ 2 ^ 60 then do putLocal result (← ask ⟨n%"cpp::source", [num (n - 2 ^ 60 : Nat)]⟩) else Gen.v8Api.v8_String_NewExternalTwoByte result isolate resource
      | _ => Gen.v8Api.v8_String_NewExternalTwoByte result isolate resource }

/-- Abseil: whether its mutexes look for a deadlock. Nobody here has one of them. -/
def abseilApi : OutsideAbseil := Gen.abseil { absl_SetMutexDeadlockDetectionMode := fun _ => return () }

/-- All that Node's C++ calls of others. -/
def outside (asked : Asked) : Outside where
  abseil := abseilApi
  ada := Ada.api
  brotli := brotliApi
  c := cApi asked
  cares := Gen.cares
  cpp := cppApi
  given := Gen.given
  icu := icuApi
  inspector := inspectorApi
  llhttp := Gen.llhttp
  nghttp2 := nghttp2Api
  nodesjavascript := sourcesApi
  nodessingleexecutables := Gen.nodessingleexecutables { node_sea_IsSingleExecutable := return false }
  nodessnapshot := Gen.nodessnapshot { node_SnapshotBuilder_GetEmbeddedSnapshotData := return .null }
  openssl := opensslApi asked
  simdjson := Json.api
  simdutf := simdutfApi
  sqlite := Gen.sqlite
  uvwasi := Gen.uvwasi
  v8 := v8Whole asked
  zlib := Gen.zlib
  zstandard := Gen.zstandard

end NodeHost
