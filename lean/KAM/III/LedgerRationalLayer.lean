import KAM.III.RationalActualCenter
import KAM.III.LedgerRationalBands
import KAM.III.LedgerRationalA

noncomputable section
namespace KAM.III

theorem rational_center_scale {P U T a w k M : ℝ} (hP : 1 ≤ P) (hU : 0 < U)
    (hU' : P^(0.5:ℝ) ≤ 2*U) (hM : 0 < M) (hT : T=P^(0.5-a+w))
    (hk : T/(2*M) ≤ |k|) :
    k ≠ 0 ∧ P/U/|k| ≤ (4*M)*P^(a-w) := by
  have hp := zero_lt_one.trans_le hP
  have hT₀ : 0 < T := by rw [hT]; positivity
  have hk₀ := (div_pos hT₀ (show 0 < 2*M by positivity)).trans_le hk
  have hu : P/U ≤ 2*P^(0.5:ℝ) := by
    apply (div_le_iff₀ hU).2
    calc
      P = P^(0.5:ℝ)*P^(0.5:ℝ) := by rw [← Real.rpow_add hp,show (0.5:ℝ)+0.5=1 by norm_num,Real.rpow_one]
      _ ≤ (2*U)*P^(0.5:ℝ) := mul_le_mul_of_nonneg_right hU' (by positivity)
      _ = _ := by ring
  refine ⟨abs_pos.mp hk₀,?_⟩
  calc
    _ ≤ (2*P^(0.5:ℝ))/(T/(2*M)) :=
      div_le_div₀ (by positivity) hu (by positivity) hk
    _ = (4*M)*(P^(0.5:ℝ)/T) := by rw [div_div_eq_mul_div]; ring
    _ = _ := by rw [hT,← Real.rpow_sub hp,show (0.5:ℝ)-(0.5-a+w)=a-w by ring]

end KAM.III
