import Crypto.Gen.Modules.Rfc2630
import Crypto.Gen.Modules.Rfc2985
import Crypto.Gen.Modules.Rfc3161
import Crypto.Gen.Modules.Rfc3279
import Crypto.Gen.Modules.Rfc3281
import Crypto.Gen.Modules.Rfc3739
import Crypto.Gen.Modules.Rfc4055
import Crypto.Gen.Modules.Rfc5035
import Crypto.Gen.Modules.Rfc5208
import Crypto.Gen.Modules.Rfc5280
import Crypto.Gen.Modules.Rfc5480
import Crypto.Gen.Modules.Rfc5649
import Crypto.Gen.Modules.Rfc5652
import Crypto.Gen.Modules.Rfc5794
import Crypto.Gen.Modules.Rfc5911
import Crypto.Gen.Modules.Rfc5912
import Crypto.Gen.Modules.Rfc5915
import Crypto.Gen.Modules.Rfc5940
import Crypto.Gen.Modules.Rfc5958
import Crypto.Gen.Modules.Rfc6211
import Crypto.Gen.Modules.Rfc6960
import Crypto.Gen.Modules.Rfc7292
import Crypto.Gen.Modules.Rfc7633
import Crypto.Gen.Modules.Rfc7914
import Crypto.Gen.Modules.Rfc8017
import Crypto.Gen.Modules.Rfc8018
import Crypto.Gen.Modules.Rfc8410
import Crypto.Gen.Modules.Rfc9345
import Crypto.Gen.Modules.Rfc9598
import Crypto.Gen.Modules.Rfc9608
import Crypto.Gen.Modules.Rfc9629
import Crypto.Gen.Modules.Rfc9654
import Crypto.Gen.Modules.Rfc9814
import Crypto.Gen.Modules.Rfc9879
import Crypto.Gen.Modules.Rfc9881
import Crypto.Gen.Modules.Rfc9909
import Crypto.Gen.Modules.Rfc9925
import Crypto.Gen.Modules.Rfc9935
import Crypto.Gen.Modules.En319122
import Crypto.Gen.Modules.Sec1
import Crypto.Gen.Modules.X501
import Crypto.Gen.Modules.X509
import Crypto.Gen.Modules.X520

/-!
# The modules of all texts

Written by `asn1-gen`. Not a file to change.
-/

namespace Crypto.Modules

/-- Each module with its text and its name, and whether it is in the notation of 1988. -/
def all : List (String × String × Bool × String) := [
  ("rfc2630", "CryptographicMessageSyntax", true, Rfc2630.CryptographicMessageSyntax),
  ("rfc2985", "PKCS-9", false, Rfc2985.PKCS_9),
  ("rfc3161", "PKIXTSP", true, Rfc3161.PKIXTSP),
  ("rfc3279", "PKIX1Algorithms88", true, Rfc3279.PKIX1Algorithms88),
  ("rfc3281", "PKIXAttributeCertificate", true, Rfc3281.PKIXAttributeCertificate),
  ("rfc3739", "PKIXqualified88", true, Rfc3739.PKIXqualified88),
  ("rfc3739", "PKIXqualified97", false, Rfc3739.PKIXqualified97),
  ("rfc4055", "PKIX1-PSS-OAEP-Algorithms", false, Rfc4055.PKIX1_PSS_OAEP_Algorithms),
  ("rfc5035", "ExtendedSecurityServices-2006", true, Rfc5035.ExtendedSecurityServices_2006),
  ("rfc5208", "PKCS-8", false, Rfc5208.PKCS_8),
  ("rfc5280", "PKIX1Explicit88", true, Rfc5280.PKIX1Explicit88),
  ("rfc5280", "PKIX1Implicit88", true, Rfc5280.PKIX1Implicit88),
  ("rfc5480", "PKIX1Algorithms2008", false, Rfc5480.PKIX1Algorithms2008),
  ("rfc5649", "AESKeyWrapWithPad-88", true, Rfc5649.AESKeyWrapWithPad_88),
  ("rfc5649", "AESKeyWrapWithPad-02", false, Rfc5649.AESKeyWrapWithPad_02),
  ("rfc5652", "CryptographicMessageSyntax2004", true, Rfc5652.CryptographicMessageSyntax2004),
  ("rfc5652", "AttributeCertificateVersion1", false, Rfc5652.AttributeCertificateVersion1),
  ("rfc5794", "AriaModesOfOperation", false, Rfc5794.AriaModesOfOperation),
  ("rfc5911", "AlgorithmInformation-2009", false, Rfc5911.AlgorithmInformation_2009),
  ("rfc5911", "CryptographicMessageSyntaxAlgorithms-2009", false, Rfc5911.CryptographicMessageSyntaxAlgorithms_2009),
  ("rfc5911", "CMSAesRsaesOaep-2009", false, Rfc5911.CMSAesRsaesOaep_2009),
  ("rfc5911", "SecureMimeMessageV3dot1-2009", false, Rfc5911.SecureMimeMessageV3dot1_2009),
  ("rfc5911", "CryptographicMessageSyntax-2009", false, Rfc5911.CryptographicMessageSyntax_2009),
  ("rfc5911", "CMSFirmwareWrapper-2009", false, Rfc5911.CMSFirmwareWrapper_2009),
  ("rfc5911", "ERS", false, Rfc5911.ERS),
  ("rfc5911", "ExtendedSecurityServices-2009", false, Rfc5911.ExtendedSecurityServices_2009),
  ("rfc5911", "CMS-AuthEnvelopedData-2009", false, Rfc5911.CMS_AuthEnvelopedData_2009),
  ("rfc5911", "CMS-AES-CCM-and-AES-GCM-2009", false, Rfc5911.CMS_AES_CCM_and_AES_GCM_2009),
  ("rfc5911", "SMIMESymmetricKeyDistribution-2009", false, Rfc5911.SMIMESymmetricKeyDistribution_2009),
  ("rfc5912", "PKIX-CommonTypes-2009", false, Rfc5912.PKIX_CommonTypes_2009),
  ("rfc5912", "AlgorithmInformation-2009", false, Rfc5912.AlgorithmInformation_2009),
  ("rfc5912", "OCSP-2009", false, Rfc5912.OCSP_2009),
  ("rfc5912", "PKCS-10", false, Rfc5912.PKCS_10),
  ("rfc5912", "PKIXAlgs-2009", false, Rfc5912.PKIXAlgs_2009),
  ("rfc5912", "AttributeCertificateVersion1-2009", false, Rfc5912.AttributeCertificateVersion1_2009),
  ("rfc5912", "PKIX1-PSS-OAEP-Algorithms-2009", false, Rfc5912.PKIX1_PSS_OAEP_Algorithms_2009),
  ("rfc5912", "PKIXCMP-2009", false, Rfc5912.PKIXCMP_2009),
  ("rfc5912", "PKIXCRMF-2009", false, Rfc5912.PKIXCRMF_2009),
  ("rfc5912", "SCVP-2009", false, Rfc5912.SCVP_2009),
  ("rfc5912", "EnrollmentMessageSyntax-2009", false, Rfc5912.EnrollmentMessageSyntax_2009),
  ("rfc5912", "PKIXAttributeCertificate-2009", false, Rfc5912.PKIXAttributeCertificate_2009),
  ("rfc5912", "PKIX1Explicit-2009", false, Rfc5912.PKIX1Explicit_2009),
  ("rfc5912", "PKIX1Implicit-2009", false, Rfc5912.PKIX1Implicit_2009),
  ("rfc5912", "PKIX-X400Address-2009", false, Rfc5912.PKIX_X400Address_2009),
  ("rfc5915", "ECPrivateKey", false, Rfc5915.ECPrivateKey),
  ("rfc5940", "CMS-Other-RIs-2009-88", false, Rfc5940.CMS_Other_RIs_2009_88),
  ("rfc5940", "CMS-Other-RIs-2009-02", false, Rfc5940.CMS_Other_RIs_2009_02),
  ("rfc5958", "AsymmetricKeyPackageModuleV1", false, Rfc5958.AsymmetricKeyPackageModuleV1),
  ("rfc6211", "CMSAlgorithmProtectionAttribute", false, Rfc6211.CMSAlgorithmProtectionAttribute),
  ("rfc6960", "OCSP-2013-88", true, Rfc6960.OCSP_2013_88),
  ("rfc6960", "OCSP-2013-08", false, Rfc6960.OCSP_2013_08),
  ("rfc7292", "PKCS-12", false, Rfc7292.PKCS_12),
  ("rfc7633", "TLS-Feature-Module-2015", false, Rfc7633.TLS_Feature_Module_2015),
  ("rfc7914", "Module-scrypt-0", false, Rfc7914.Module_scrypt_0),
  ("rfc8017", "PKCS-1", false, Rfc8017.PKCS_1),
  ("rfc8018", "PKCS5v2-1", false, Rfc8018.PKCS5v2_1),
  ("rfc8410", "Safecurves-pkix-18", false, Rfc8410.Safecurves_pkix_18),
  ("rfc9345", "DelegatedCredentialExtn", false, Rfc9345.DelegatedCredentialExtn),
  ("rfc9598", "LAMPS-EaiAddresses-2016", false, Rfc9598.LAMPS_EaiAddresses_2016),
  ("rfc9608", "NoRevAvailExtn", false, Rfc9608.NoRevAvailExtn),
  ("rfc9629", "KEMAlgorithmInformation-2023", false, Rfc9629.KEMAlgorithmInformation_2023),
  ("rfc9629", "CMS-KEMRecipientInfo-2023", false, Rfc9629.CMS_KEMRecipientInfo_2023),
  ("rfc9654", "OCSP-2024-88", true, Rfc9654.OCSP_2024_88),
  ("rfc9654", "OCSP-2024-08", false, Rfc9654.OCSP_2024_08),
  ("rfc9814", "SLH-DSA-Module-2024", false, Rfc9814.SLH_DSA_Module_2024),
  ("rfc9879", "PKCS12-PBMAC1-2023", false, Rfc9879.PKCS12_PBMAC1_2023),
  ("rfc9881", "X509-ML-DSA-2025", false, Rfc9881.X509_ML_DSA_2025),
  ("rfc9909", "X509-SLH-DSA-Module-2025", false, Rfc9909.X509_SLH_DSA_Module_2025),
  ("rfc9925", "SignatureAlgorithmNone", false, Rfc9925.SignatureAlgorithmNone),
  ("rfc9935", "X509-ML-KEM-2025", false, Rfc9935.X509_ML_KEM_2025),
  ("etsi-en-319122-1", "ETSI-CAdES-ExplicitSyntax97", false, En319122.ETSI_CAdES_ExplicitSyntax97),
  ("etsi-en-319122-1", "ETSI-CAdES-19122v121", false, En319122.ETSI_CAdES_19122v121),
  ("sec1", "SEC1-v1-9", false, Sec1.SEC1_v1_9),
  ("x501", "UsefulDefinitions", false, X501.UsefulDefinitions),
  ("x501", "InformationFramework", false, X501.InformationFramework),
  ("x509", "AuthenticationFramework", false, X509.AuthenticationFramework),
  ("x509", "CertificateExtensions", false, X509.CertificateExtensions),
  ("x509", "AttributeCertificateDefinitions", false, X509.AttributeCertificateDefinitions),
  ("x520", "SelectedAttributeTypes", false, X520.SelectedAttributeTypes),
  ("x520", "UpperBounds", false, X520.UpperBounds)]

end Crypto.Modules
