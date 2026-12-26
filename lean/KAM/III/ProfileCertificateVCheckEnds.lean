import KAM.III.ProfileCertificateVBlock42

/-! The first and last reciprocal convolution steps. -/
namespace KAM.III.Profile.Certificate

theorem reciprocal_first_row_valid :
    reciprocalPairValid 0 reciprocalRow00 reciprocalRow01 = true := reciprocal_row_checked_0

theorem reciprocal_last_row_valid :
    reciprocalPairValid 43 reciprocalRow43 reciprocalRow44 = true := reciprocal_row_checked_43

end KAM.III.Profile.Certificate
