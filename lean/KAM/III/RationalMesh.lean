import KAM.III.FlowPowers
import KAM.III.LedgerSignedScale
import KAM.III.FlowUniform

noncomputable section
namespace KAM.III
open Filter

theorem rational_scaled_mesh {P U : ℝ} (hP : 1 ≤ P)
    (hU : P^(0.5:ℝ) ≤ 2*U) (hLarge : 2 ≤ P^(0.0049499:ℝ)) :
    P^(0.4950501:ℝ) ≤ U := by
  have hp := zero_lt_one.trans_le hP
  have H := mul_le_mul_of_nonneg_left hLarge (show 0 ≤ P^(0.4950501:ℝ) by positivity)
  have he : P^(0.4950501:ℝ)*P^(0.0049499:ℝ)=P^(0.5:ℝ) := by
    rw [← Real.rpow_add hp,show (0.4950501:ℝ)+0.0049499=0.5 by norm_num]
  rw [he] at H
  linarith only [H,hU]

theorem rational_mesh_eventually {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) :
    ∀ᶠ j : ℕ in atTop, (h.P (j+1):ℝ)^(0.4950501:ℝ) ≤ (h.U (j+1):ℝ) := by
  have hh := (Flow.Under.late (x := (2:ℝ)) (a := (0.0049499:ℝ))
    (by norm_num) (by norm_num))
  filter_upwards [(Flow.next_top h).eventually hh] with j hj
  exact rational_scaled_mesh hj.one (h.U_square_comparison (j+1)).2 hj.le

end KAM.III
