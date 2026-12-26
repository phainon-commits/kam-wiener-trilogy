import KAM.III.Profile
import KAM.III.PairHistoryRatio

/-! Matching the two golden-ratio conventions in the two quantitative statements. -/
noncomputable section
namespace KAM.III.Profile
open KAM.III.History

theorem golden_eq : Profile.golden = 1/phi := by
  rw [eq_div_iff (zero_lt_one.trans phi_bounds.1).ne']
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  unfold Profile.golden phi
  nlinarith only [hs]

theorem W_eq_phi : W = phi^4 := by
  have hp := zero_lt_one.trans phi_bounds.1
  have he : phi^2=phi+1 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    unfold phi
    nlinarith only [hs]
  have h₁ : 1-Profile.golden = 1/phi^2 := by
    rw [golden_eq]
    field_simp
    <;> linarith only [he]
  rw [W,w,Int.cast_one,h₁,div_pow,one_pow,one_div,inv_inv]
  ring

end KAM.III.Profile
