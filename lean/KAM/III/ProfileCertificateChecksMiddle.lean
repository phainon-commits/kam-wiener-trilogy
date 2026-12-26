import KAM.III.ProfileCertificateVerify

/-! Kernel checks for rows ten through nineteen. -/
namespace KAM.III.Profile.Certificate

theorem rows_valid_ten : ((List.range 10).all fun i => rowValid (10+i)) = true := by decide +kernel

end KAM.III.Profile.Certificate
