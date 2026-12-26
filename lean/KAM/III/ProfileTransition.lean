import KAM.III.ProfileBudget

/-! Budgeted convolution on the short output progression. -/
noncomputable section
namespace KAM.III.Profile

theorem band_convolution (p : Phase) (a : ℤ → ℂ) (I J V : Finset ℤ)
    (hs : ∀ l ∈ I, ∀ n ∈ J, l-n ∈ V) :
    (∑ l ∈ I, w l*‖∑ n ∈ J, unitCoeff (phaseExp p) n * a (l-n)‖) ≤
      ∑ j ∈ V, ‖a j‖ * B j p := by
  let F := fun l j => w l*‖unitCoeff (phaseExp p) (l-j)‖*‖a j‖
  have hn (l j : ℤ) : 0 ≤ F l j := by
    exact mul_nonneg (mul_nonneg (weight_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hrow (l : ℤ) (hl : l ∈ I) :
      w l*‖∑ n ∈ J, unitCoeff (phaseExp p) n * a (l-n)‖ ≤ ∑ j ∈ V, F l j := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_nonneg l)).trans ?_
    calc
      _ = ∑ n ∈ J, F l (l-n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [F,norm_mul,sub_sub_cancel]
        ring
      _ = ∑ j ∈ J.image (fun n => l-n), F l j := by
        rw [Finset.sum_image (fun i _ j _ h => by omega)]
      _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hn l j)
        intro j hj
        obtain ⟨n,hn,h⟩ := Finset.mem_image.mp hj
        exact h ▸ hs l hl n hn
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have hS (l : ℤ) : w l*‖unitCoeff (phaseExp p) (l-j)‖ ≤ w l := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (coeff_bound (f:=phaseExp p) (fun x => (phaseExp_norm p x).le) (l-j)) (weight_nonneg l)
  have hSm := weight_summable.of_nonneg_of_le
    (fun l => mul_nonneg (weight_nonneg l) (norm_nonneg _)) hS
  have hfin := hSm.sum_le_tsum I (fun l _ => mul_nonneg (weight_nonneg l) (norm_nonneg _))
  simp only [F,← Finset.sum_mul]
  rw [mul_comm (‖a j‖)]
  exact mul_le_mul_of_nonneg_right hfin (norm_nonneg _)

theorem budgeted_convolution (p : Phase) (a : ℤ → ℂ) (I J V : Finset ℤ)
    (hs : ∀ l ∈ I, ∀ n ∈ J, l-n ∈ V)
    {T x ε δ : ℝ} (hT : 0 < T) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (he : 0 ≤ ε) (hp : 2*Real.pi*p.cost/T ≤ (1+ε)*x)
    (ha : ∑ j ∈ V, ‖a j‖ ≤ 1+δ) :
    (1-x)*(∑ l ∈ I, w l*‖∑ n ∈ J, unitCoeff (phaseExp p) n * a (l-n)‖) ≤
      (1+δ)*(C T + ε*mass) := by
  refine (mul_le_mul_of_nonneg_left (band_convolution p a I J V hs) (sub_nonneg.mpr hx')).trans ?_
  have hC : 0 ≤ C T + ε*mass :=
    add_nonneg ((weight_nonneg 1).trans (W_le_C hT.le)) (mul_nonneg he mass_nonneg)
  rw [Finset.mul_sum]
  calc
    _ = ∑ j ∈ V, ‖a j‖*((1-x)*B j p) := by
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j ∈ V, ‖a j‖*(C T + ε*mass) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (retain_budget hT hx hx' he p hp j) (norm_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha hC

end KAM.III.Profile
