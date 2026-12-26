import KAM.II.EffectivePlan

/-! Elementary scalar bounds. No transcendental operation on a variable
is needed to choose a truncation order in the algorithm. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Strip Newton Filter

def tiny (x : ℝ) (m : ℕ) := (x^m)⁻¹

theorem spend {x : ℝ} {n m : ℕ} (hx : 1 ≤ x) (hn : n ≤ m) :
    x^n * tiny x m ≤ 1 := by
  have hp := zero_lt_one.trans_le hx
  rw [tiny,← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < x^m),one_mul]
  exact pow_le_pow_right₀ hx hn

theorem tiny_pos {x : ℝ} (h : 0 < x) (m : ℕ) : 0 < tiny x m := by
  unfold tiny;positivity

theorem tiny_mono {x : ℝ} (h : 1 ≤ x) {n m : ℕ} (hn : n ≤ m) :
    tiny x m ≤ tiny x n :=
  inv_anti₀ (pow_pos (zero_lt_one.trans_le h) _) (pow_le_pow_right₀ h hn)

theorem exp_tiny (m : ℕ) :
    ∀ᶠ W : ℕ in atTop, Real.exp (-(W:ℝ)/64) ≤ tiny W m := by
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((64:ℝ)^(m+1)*(m+1).factorial))] with W hW hw
  have hx : 0 < (W:ℝ)/64 := by positivity
  have hh := NormedSpace.expSeries_div_hasSum_exp ((W:ℝ)/64)
  have hu := hh.summable.le_tsum (m+1) (fun _ _ => by positivity)
  rw [hh.tsum_eq,← Real.exp_eq_exp_ℝ] at hu
  rw [neg_div,Real.exp_neg,tiny]
  apply inv_anti₀ (by positivity)
  refine le_trans ?_ hu
  rw [div_pow,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  rw [pow_succ (W:ℝ) m]
  linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ (W:ℝ)^m by positivity)]

theorem geotail (W : ℕ) :
    (1/2:ℝ)^(W^2) ≤ Real.exp (-(W:ℝ)^2/2) := by
  have he : (1/2:ℝ) ≤ Real.exp (-1/2) := by linarith [Real.add_one_le_exp (-1/2)]
  refine (pow_le_pow_left₀ (by norm_num) he (W^2)).trans_eq ?_
  rw [← Real.exp_nat_mul,Nat.cast_pow]
  congr 1;ring

theorem exp_cost_small (m : ℕ) :
    ∀ᶠ W : ℕ in atTop, Real.exp (4*Real.pi) * expCost W (W^2) ≤ tiny W m * tiny W m := by
  filter_upwards [exp_tiny (m+m),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (32*Real.pi+2))] with W hh hw
  rw [tiny,pow_add,mul_inv] at hh
  unfold expCost
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (geotail W)
    (Real.exp_pos _).le) (Real.exp_pos _).le) (le_trans ?_ hh)
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have h₀ := Real.pi_pos
  nlinarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ (W:ℝ) by positivity)]

end KAM.II.Effective
