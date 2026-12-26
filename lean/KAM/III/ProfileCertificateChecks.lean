import KAM.III.ProfileCertificateVerify

/-! Kernel checks for the first ten rows and all thirty pivot thresholds. -/
namespace KAM.III.Profile.Certificate

theorem rows_valid_zero : ((List.range 10).all rowValid) = true := by decide +kernel

theorem all_pivot_checks : ((List.range 30).all pivotValid) = true := by decide +kernel

theorem pivots_valid (i : ℕ) (hi : i < 30) : pivotValid i = true :=
  List.all_eq_true.mp all_pivot_checks i (List.mem_range.mpr hi)

end KAM.III.Profile.Certificate
