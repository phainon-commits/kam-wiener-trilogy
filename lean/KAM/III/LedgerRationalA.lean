import KAM.III.Params

noncomputable section
namespace KAM.III
def rationalA : ℝ := alpha-1.5+b₀

theorem rationalA_range : 0.0145 ≤ rationalA ∧ rationalA ≤ 0.01458 := by
  norm_num [rationalA,alpha,b₀]

theorem rational_layer_scale {P w : ℝ} (hP : 1 ≤ P) :
    (P^(2-b₀)/kStar P)*P^w = P^(0.5-rationalA+w) := by
  have hp := zero_lt_one.trans_le hP
  rw [kStar,← Real.rpow_sub hp,← Real.rpow_add hp,
    show 2-b₀-alpha+w = 0.5-rationalA+w by unfold rationalA; ring]

end KAM.III

