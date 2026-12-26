import KAM.III.ProfileCertificateVerify

/-! Kernel checks for rows twenty through twenty-nine. -/
namespace KAM.III.Profile.Certificate

theorem rows_valid_twenty : ((List.range 10).all fun i => rowValid (20+i)) = true := by decide +kernel

end KAM.III.Profile.Certificate
