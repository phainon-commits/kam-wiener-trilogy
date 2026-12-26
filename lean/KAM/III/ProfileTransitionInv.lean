import KAM.III.ProfileTransitionLift
import KAM.III.ProfileTransitionBudget

/-! Convert the weighted column estimate into resonant Wiener cost. -/
noncomputable section
namespace KAM.III.Profile

theorem weighted_inverse_budget (S : Finset ℤ) (a b : ℤ → ℂ)
    {P J Q L E M : ℝ} (hP : 0 < P) (hJ : 0 < J) (hL : 0 ≤ L)
    (hE : 0 ≤ E) (hS : ∀ n ∈ S, n ≠ 0)
    (hInv : ∀ n ∈ S, ‖b n‖ ≤ (1+E)*Q^2/(4*Real.pi^2*(n:ℝ)^2))
    (hMass : (∑ n ∈ S, (|(n:ℝ)*P|/J)^r*‖a n‖) ≤ M) :
    2*Real.pi*(∑ n ∈ S, KAM.I.Wiener.weight s n * ‖(2*Real.pi*L:ℝ)*b n*a n‖) ≤
      (1+E)*L*Q^2/P^r*J^r*M := by
  have hπ := Real.pi_pos
  have hC : 0 ≤ (1+E)*L*Q^2/P^r*J^r := by positivity
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun n : ℤ => (1+E)*L*Q^2/P^r*J^r *
    ((|(n:ℝ)*P|/J)^r*‖a n‖)) (fun n hn => ?_)).trans ?_
  · have hn₀ : 0 < |(n:ℝ)| := abs_pos.mpr (by exact_mod_cast hS n hn)
    have hn₁ : 1 ≤ |(n:ℝ)| := by
      have hh := abs_pos.mpr (hS n hn)
      have hh' : 1 ≤ |n| := by omega
      exact_mod_cast hh'
    have hweight : KAM.I.Wiener.weight s n = |(n:ℝ)|^r*(n:ℝ)^2 := by
      unfold KAM.I.Wiener.weight s
      rw [max_eq_right hn₁,Real.rpow_add hn₀,Real.rpow_two,sq_abs]
    have hnInv := mul_le_mul_of_nonneg_left (hInv n hn)
      (show 0 ≤ 2*Real.pi*(|(n:ℝ)|^r*(n:ℝ)^2)*(2*Real.pi*L)*‖a n‖ by positivity)
    rw [hweight,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ 2*Real.pi*L by positivity)]
    have he₁ :
        2*Real.pi*(|(n:ℝ)|^r*(n:ℝ)^2*((2*Real.pi*L)*‖b n‖*‖a n‖)) =
          (2*Real.pi*(|(n:ℝ)|^r*(n:ℝ)^2)*(2*Real.pi*L)*‖a n‖)*‖b n‖ := by ring
    rw [he₁]
    refine hnInv.trans_eq ?_
    have hR : (|(n:ℝ)*P|/J)^r = |(n:ℝ)|^r*P^r/J^r := by
      rw [abs_mul,abs_of_pos hP,Real.div_rpow (by positivity) hJ.le,
        Real.mul_rpow (abs_nonneg _) hP.le]
    rw [hR]
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hS n hn
    have hP' := Real.rpow_pos_of_pos hP r
    have hJ' := Real.rpow_pos_of_pos hJ r
    field_simp [hn',hP'.ne',hJ'.ne',hπ.ne']
    ring
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hMass hC

end KAM.III.Profile

