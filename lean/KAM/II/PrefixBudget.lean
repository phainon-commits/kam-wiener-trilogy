import KAM.II.PrefixSum

/-! The power and the fixed-tail majorants can be minimized before
passing to a strip estimate, with constants independent of the cutoff. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s L A : ℝ} {N B : ℕ}

def maxDivisor (γ : ℝ) := max 1 ((γ⁻¹)^2)
def prefixCost (γ : ℝ) := Real.sqrt (spacingConstant * maxDivisor γ)

theorem maxDivisor_ge (γ : ℝ) : 1 ≤ maxDivisor γ := le_max_left _ _
theorem maxDivisor_pos (γ : ℝ) : 0 < maxDivisor γ := zero_lt_one.trans_le (maxDivisor_ge _)
theorem prefixCost_pos (γ : ℝ) : 0 < prefixCost γ :=
  Real.sqrt_pos_of_pos (mul_pos spacingConstant_pos (maxDivisor_pos γ))

theorem profile_power (hL : 0 < L) {a : ℝ} (ha : 0 ≤ a) (hA : a ≤ A)
    {j : ℕ} (hj : j ≤ B) :
    (j:ℝ)^a ≤ L^a * (1+B/L)^A := by
  have hx : 1 ≤ 1+(B:ℝ)/L := le_add_of_nonneg_right (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx hA) (Real.rpow_nonneg hL.le _))
  rw [← Real.mul_rpow hL.le (zero_le_one.trans hx),mul_add,mul_one,mul_div_cancel₀ _ hL.ne']
  exact Real.rpow_le_rpow (by positivity) (by linarith [show (j:ℝ) ≤ B by exact_mod_cast hj]) ha

namespace Window
variable (w : Window ω N)

theorem prefix_row (h : Assumptions ω τ γ r s) (hL : 0 < L) {j : ℕ} (hp : 0 < j) (hj : j ≤ B) :
    ((chord ω j)⁻¹)^2 ≤ maxDivisor γ * w.budget τ (r-s) L * (1+B/L)^(r-s) := by
  have ha : 0 ≤ r-s := by linarith [h.weight]
  have ht : 0 ≤ 2*τ := by linarith [h.tau]
  have hc := maxDivisor_pos γ
  have hr := h.rho_pos N
  have hx : 1 ≤ (1+(B:ℝ)/L)^(r-s) :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) ha
  unfold budget
  rcases le_total (L^(2*τ)) ((w.Q:ℝ)^2 + rho ω (r-s) N*L^(r-s)) with hu|hu
  · rw [min_eq_left hu,mul_assoc]
    exact (h.inv_sq hp).trans (mul_le_mul (le_max_right _ _)
      (profile_power hL ht h.gap hj) (by positivity) hc.le)
  · rw [min_eq_right hu,mul_assoc]
    apply (w.inv_sq h hp).trans
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (maxDivisor_ge _))
    rw [add_mul,mul_assoc (rho _ _ _)]
    exact add_le_add (le_mul_of_one_le_right (sq_nonneg _) hx)
      (mul_le_mul_of_nonneg_left (profile_power hL ha le_rfl hj) hr.le)

theorem prefix_budget (h : Assumptions ω τ γ r s) (hL : 0 < L) (B : ℕ) :
    (∑ k ∈ Wiener.indices B, ((chord ω k)⁻¹)^2) ≤
      (prefixCost γ * Real.sqrt (w.budget τ (r-s) L))^2 * (1+B/L)^(r-s) := by
  have hh := w.budget_pos h hL
  have hc := maxDivisor_pos γ
  refine (prefix_sum h.irr (by positivity) (fun _ hi hu => w.prefix_row h hL hi hu)).trans_eq ?_
  unfold prefixCost
  rw [mul_pow,Real.sq_sqrt (mul_pos spacingConstant_pos hc).le,Real.sq_sqrt hh.le]
  ring

end Window
end KAM.II
