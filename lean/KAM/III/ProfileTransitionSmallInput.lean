import KAM.III.ProfileTransitionLift
import KAM.I.StripLoss

/-! The exponentially damped small-input part of the resonant column. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip

theorem damped_power_three {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    x^r*Real.exp (-c*x) ≤ rate (r+3) c*x^(-3:ℝ) := by
  have hq : 0 ≤ r+3 := by norm_num [r]
  have he := power_exp hq (mul_nonneg hc.le hx.le)
  rw [Real.mul_rpow hc.le hx.le] at he
  have hp : x^(r+3) ≤ rate (r+3) c*Real.exp (c*x) := by
    unfold rate
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' (Real.rpow_pos_of_pos hc _)).2 he
  have hh := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-c*x)).le
  have heq : (rate (r+3) c*Real.exp (c*x))*Real.exp (-c*x) = rate (r+3) c := by
    rw [mul_assoc,← Real.exp_add,show c*x+ -c*x = 0 by ring,Real.exp_zero,mul_one]
  rw [heq,Real.rpow_add hx] at hh
  rw [Real.rpow_neg hx.le,← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hx (3:ℝ))).2
  simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hh

theorem small_input_resonant_bound (S : Finset ℤ) (a : ℤ → ℂ)
    {P J A c : ℝ} (hP : 1 ≤ P) (hJ : 0 < J) (hJ' : J ≤ P^(0.995:ℝ))
    (hA : 0 ≤ A) (hc : 0 < c) (hcard : (S.card:ℝ) ≤ 3*P^(0.001:ℝ))
    (hn : ∀ n ∈ S, n ≠ 0)
    (hdec : ∀ n ∈ S, ‖a n‖ ≤ A*Real.exp (-c*(|(n:ℝ)*P|/J))) :
    (∑ n ∈ S, (|(n:ℝ)*P|/J)^r*‖a n‖) ≤
      (3*A*rate (r+3) c)*P^(-0.005:ℝ) := by
  have hP' := zero_lt_one.trans_le hP
  have hR : 0 ≤ rate (r+3) c := by unfold rate; exact div_nonneg (Real.rpow_nonneg (by norm_num [r]) _) (Real.rpow_nonneg hc.le _)
  have hp (n) (hn' : n ∈ S) : P^(0.005:ℝ) ≤ |(n:ℝ)*P|/J := by
    have h₁ : (1:ℝ) ≤ |(n:ℝ)| := by
      have ht := abs_pos.mpr (hn n hn')
      have ht' : (1:ℤ) ≤ |n| := by omega
      exact_mod_cast ht'
    apply (le_div_iff₀ hJ).2
    rw [abs_mul,abs_of_pos hP']
    have h₂ := mul_le_mul_of_nonneg_left hJ' (Real.rpow_nonneg hP'.le (0.005:ℝ))
    rw [← Real.rpow_add hP',show (0.005:ℝ)+0.995=1 by norm_num,Real.rpow_one] at h₂
    exact h₂.trans (le_mul_of_one_le_left hP'.le h₁)
  have hs (n) (hn' : n ∈ S) :
      (|(n:ℝ)*P|/J)^r*‖a n‖ ≤ A*rate (r+3) c*P^(-0.015:ℝ) := by
    let x := |(n:ℝ)*P|/J
    have hx : 0 < x := (Real.rpow_pos_of_pos hP' _).trans_le (hp n hn')
    have h₁ := mul_le_mul_of_nonneg_left (hdec n hn') (Real.rpow_nonneg hx.le r)
    have h₂ := mul_le_mul_of_nonneg_left (damped_power_three hx hc) hA
    have h₃ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hP' (0.005:ℝ))
        (hp n hn') (by norm_num : (-3:ℝ) ≤ 0)) (mul_nonneg hA hR)
    rw [← Real.rpow_mul hP'.le,show (0.005:ℝ)*(-3) = -0.015 by norm_num] at h₃
    exact (h₁.trans_eq (by ring)).trans (h₂.trans_eq (by ring)) |>.trans h₃
  have ht := Finset.sum_le_sum hs
  rw [Finset.sum_const,nsmul_eq_mul] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_)
  have he : 3*P^(0.001:ℝ)*(A*rate (r+3) c*P^(-0.015:ℝ)) =
      (3*A*rate (r+3) c)*P^(-0.014:ℝ) := by
    rw [show (-0.014:ℝ) = 0.001 + -0.015 from by norm_num,Real.rpow_add hP']
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP (by norm_num)) (by positivity)

end KAM.III.Profile
