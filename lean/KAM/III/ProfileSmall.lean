import KAM.III.ProfileLocalization
import Mathlib.Analysis.Real.Pi.Bounds

/-! Localization to the first harmonic at budgets through forty. -/
noncomputable section
namespace KAM.III.Profile

theorem small_budget_harmonics {T : ℝ} (hT : 0 < T) (hT' : T ≤ 40)
    (b : ℤ) (p : Phase) (hmax : C T = objective T b p) :
    b = 1 ∧ p.cost < 1/2 ∧ ∀ n : ℤ, 2 ≤ n.natAbs → p.seq n = 0 := by
  have hW : 0 < W := (by norm_num : (0:ℝ) < 6.85).trans_le peak_lower
  have hπ : 3.14 < Real.pi := Real.pi_gt_d2
  have hobj : W ≤ objective T b p := hmax ▸ W_le_C hT.le
  have hB : W ≤ B b p := hobj.trans ((mul_le_mul_of_nonneg_right
    (penalty_le_one hT p.cost_nonneg) (B_nonneg _ _)).trans_eq (one_mul _))
  have hz : p.cost < (1/2:ℝ) := by
    by_contra hz
    have h₁ := mul_le_mul_of_nonneg_left (le_of_not_gt hz) (show 0 ≤ 2*Real.pi by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hT' (by norm_num : (0:ℝ) ≤ 0.0785)
    have hδ : (0.0785:ℝ) ≤ 2*Real.pi*p.cost/T := (le_div_iff₀ hT).2 (by linarith)
    have hp : penalty T p.cost ≤ 0.9215 := by unfold penalty; exact max_le (by linarith) (by norm_num)
    have h₃ := hobj.trans (mul_le_mul_of_nonneg_right hp (B_nonneg _ _))
    have h₄ := pow_le_pow_left₀ hW.le h₃ 2
    have h₅ := mul_le_mul_of_nonneg_left (B_energy p b) (show 0 ≤ (0.9215:ℝ)^2 by positivity)
    have h₆ := pow_le_pow_left₀ (by norm_num : 0 ≤ (6.85:ℝ)) peak_lower 2
    rw [mul_pow] at h₄
    linarith only [h₄,h₅,h₆]
  refine ⟨?_,hz,?_⟩
  · rcases shift_restriction p b hB with hb|hb
    · exact hb
    have hi : |(b:ℝ)-1| < 1 := by linarith only [hb,hz]
    have hi' : |b-1| < (1:ℤ) := by exact_mod_cast hi
    have he : |b-1| = 0 := le_antisymm (by omega) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp he)
  intro n hn
  by_contra hne
  have hcoarse := optimizer_degree_coarse hT b p hmax n hne
  have hweight : (128:ℝ) ≤ KAM.I.Wiener.weight s n := by
    have hn' : (2:ℝ) ≤ |(n:ℝ)| := by
      rw [← Int.cast_abs,Int.abs_eq_natAbs]
      exact_mod_cast hn
    have hs : (7:ℝ) ≤ s := by norm_num [s,r]
    calc
      (128:ℝ) = (2:ℝ)^(7:ℝ) := by norm_num [Real.rpow_natCast]
      _ ≤ (2:ℝ)^s := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (hn'.trans (le_max_right _ _)) (by linarith)
  have hF : 0 < 2*Real.pi*W := by positivity
  have hlim : (T*mass)/(2*Real.pi*W) < 128 := by
    apply (div_lt_iff₀ hF).2
    have hm := mul_le_mul hT' mass_lt.le mass_nonneg (by norm_num : (0:ℝ) ≤ 40)
    have hw := mul_le_mul hπ.le peak_lower (by norm_num : (0:ℝ) ≤ 6.85) Real.pi_pos.le
    linarith only [hm,hw]
  exact (not_lt_of_ge (hweight.trans hcoarse)) hlim

end KAM.III.Profile

