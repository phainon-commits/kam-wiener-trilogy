import KAM.III.ProfileTransitionHigh
import KAM.III.ProfileTransitionSmallInput

/-! The common cost estimate for every retained signed input. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip

theorem all_input_resonant_bound (S : Finset ℤ) (h h' : ℝ → ℝ)
    (hh : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') (hper : h 1 = h 0+1)
    {P : ℕ} (hP : 0 < P) (hlarge : (2:ℝ) < (P:ℝ)^(0.004:ℝ))
    {j : ℤ} (hj : j ≠ 0) (hj' : |(j:ℝ)| ≤ (P:ℝ)^(1.001:ℝ))
    (hS : ∀ n ∈ S, |(n:ℝ)| ≤ (P:ℝ)^(0.001:ℝ))
    (hSn : ∀ n ∈ S, n ≠ 0) (hcard : (S.card:ℝ) ≤ 3*(P:ℝ)^(0.001:ℝ))
    {F A c : ℝ} (hF : 0 ≤ F) (hA : 0 ≤ A) (hc' : 0 < c)
    (hder : ∀ x, |h' x-1| ≤ F*(P:ℝ)^(-0.1499:ℝ))
    (hdec : ∀ n ∈ S, ‖unitCoeff (fun x => wave j (h x)) (n*P)‖ ≤
      A*Real.exp (-c*(|(n:ℝ)*(P:ℝ)|/|(j:ℝ)|))) :
    (∑ n ∈ S, (|(n:ℝ)*(P:ℝ)|/|(j:ℝ)|)^r *
      ‖unitCoeff (fun x => wave j (h x)) (n*P)‖) ≤
      1+(63+3*F+3*A*rate (r+3) c)*(P:ℝ)^(-0.005:ℝ) := by
  have hP' : 1 ≤ (P:ℝ) := by exact_mod_cast hP
  have hj₀ : 0 < |(j:ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  have hR : 0 ≤ rate (r+3) c := by
    unfold rate
    exact div_nonneg (Real.rpow_nonneg (by norm_num [r]) _) (Real.rpow_nonneg hc'.le _)
  have hpow : 0 ≤ (P:ℝ)^(-0.005:ℝ) :=
    Real.rpow_nonneg ((zero_le_one:0 ≤ (1:ℝ)).trans hP') _
  by_cases hjh : (P:ℝ)^(0.995:ℝ) ≤ |(j:ℝ)|
  · refine (high_input_resonant_bound S h h' hh hc hper hP hlarge hjh hj' hS hcard hF hder).trans ?_
    have hm : 0 ≤ 3*A*rate (r+3) c*(P:ℝ)^(-0.005:ℝ) := by positivity
    linarith only [hm]
  · refine (small_input_resonant_bound S (fun n => unitCoeff (fun x => wave j (h x)) (n*P))
      hP' hj₀ (le_of_not_ge hjh) hA hc' hcard hSn hdec).trans ?_
    have ht : 0 ≤ (63+3*F)*(P:ℝ)^(-0.005:ℝ) :=
      mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) hF)) hpow
    linarith only [ht]

end KAM.III.Profile
