import KAM.II.FixedStar
import KAM.II.EnvelopeOld

/-! Elementary endpoint bounds for the fixed-rotation test.
The possible repeated first denominator is treated separately. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A : ℝ} {N i j n : ℕ}

namespace Fixed
variable (hw : Irrational ω)

def growth (γ : ℝ) := max 1 ((2*Real.pi)^2*(γ⁻¹)^2)
theorem growth_ge (γ : ℝ) : 1 ≤ growth γ := le_max_left _ _
theorem growth_pos (γ : ℝ) : 0 < growth γ := zero_lt_one.trans_le (growth_ge γ)

theorem D_growth (a : Assumptions ω τ γ r s) (n : ℕ) {d : ℝ} (_hd : 0 ≤ d)
    (he : 2+2*τ-r ≤ d) : D hw r n ≤ growth γ * P hw n ^ d := by
  let u := CF.pair hw n
  have hp := Ppos hw n
  rcases u.hQ.eq_or_lt with h|h
  · have hv : P hw n = Q hw n := congrArg (fun k : ℕ => (k:ℝ)) h
    rw [D,← hv,← Real.rpow_two,← Real.rpow_add hp]
    exact (Real.rpow_le_rpow_of_exponent_le (Pge hw n) (by linarith [a.tau])).trans
      (le_mul_of_one_le_left (by positivity) (growth_ge γ))
  have hv : D hw r n = (u.q:ℝ)^2*u.W r := by
    rw [D,sub_eq_add_neg,Real.rpow_add hp,Real.rpow_two,mul_assoc]
    rfl
  rw [hv]
  apply (mul_le_mul_of_nonneg_left (u.W_le_K h r) (sq_nonneg _)).trans
  rw [mul_left_comm,curvature_identity ω r u.hq]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (a.inv_sq u.hq) (by positivity)) (sq_nonneg _)).trans
  rw [mul_assoc ((γ⁻¹)^2),← Real.rpow_add u.qpos,← mul_assoc]
  exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le
    (Pge hw n) (by linarith)) (by positivity) (growth_pos γ).le

theorem cap_growth (a : Assumptions ω τ γ r s) (n : ℕ) :
    cap hw r n ≤ growth γ * P hw n := by
  obtain ⟨i,hi,hv⟩ := cap_attained hw r n
  rw [hv]
  have hh := D_growth hw a i zero_le_one (by linarith [a.regular])
  rw [Real.rpow_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (P_mono hw hi) (growth_pos _).le)

theorem T_growth (a : Assumptions ω τ γ r s) (n : ℕ) :
    T hw r n ≤ growth γ * P hw n :=
  (T_le_cap hw r n).trans (cap_growth hw a n)

theorem cap_smooth (a : Assumptions ω τ γ r s) (hr : 2*τ+2 ≤ r) (n : ℕ) :
    cap hw r n ≤ growth γ := by
  obtain ⟨i,_,hv⟩ := cap_attained hw r n
  rw [hv]
  simpa only [Real.rpow_zero,mul_one] using D_growth hw a i
    (show (0:ℝ) ≤ 0 from le_rfl) (by linarith)

theorem D_successor (r : ℝ) (n : ℕ) :
    D hw r n * P hw n ^ (r-2) = Q hw n ^ 2 := by
  rw [D,mul_right_comm,← Real.rpow_add (Ppos hw n),show 2-r+(r-2) = 0 by ring,
    Real.rpow_zero,one_mul]

end Fixed
end KAM.II
