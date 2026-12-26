import KAM.I.FormalKernelWeights

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

noncomputable def kernelLabelWeight (τ γ : ℝ) {n : ℕ} (k : Fin n → ℤ) (d : ℕ) (i : Fin n) : ℝ :=
    γ⁻¹^2 * |(k i : ℝ)|^(labelExponent τ d)

theorem kernelLabelWeight_nonneg (τ γ : ℝ) {n : ℕ} (k : Fin n → ℤ) (d : ℕ) (i : Fin n) :
    0 ≤ kernelLabelWeight τ γ k d i := by unfold kernelLabelWeight; positivity

theorem kernelLabelWeight_raise (τ γ : ℝ) {n : ℕ} (k : Fin n → ℤ) (hk : ∀ i, k i ≠ 0)
    {p d : ℕ} (hpd : p<d) (i : Fin n) :
    kernelLabelWeight τ γ k p i * |(k i : ℝ)| ≤ kernelLabelWeight τ γ k d i := by
  unfold kernelLabelWeight
  rw [mul_assoc]
  have hpos : 0 < |(k i : ℝ)| := lt_of_lt_of_le zero_lt_one (mode_abs_one (hk i))
  calc
    _ = γ⁻¹^2 * (|(k i : ℝ)|^(labelExponent τ p) * |(k i : ℝ)|^(1 : ℝ)) := by rw [Real.rpow_one]
    _ = γ⁻¹^2 * |(k i : ℝ)|^(labelExponent τ p+1) := by rw [Real.rpow_add hpos]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (unmarked_label_weight τ _ (mode_abs_one (hk i)) hpd 1 le_rfl) (sq_nonneg _)

theorem kernelLabelWeight_mask_raise (τ γ : ℝ) {n : ℕ} (k : Fin n → ℤ) (hk : ∀ i, k i ≠ 0)
    {p d : ℕ} (hpd : p<d) (S : Mask n) :
    S.productWeight (kernelLabelWeight τ γ k p) * (S.inputProduct k : ℝ) ≤
      S.productWeight (kernelLabelWeight τ γ k d) := by
  rw [S.productWeight_labelset,S.productWeight_labelset,S.inputProduct_labelset,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun i _ => mul_nonneg (kernelLabelWeight_nonneg τ γ k p i)
    (abs_nonneg _)) (fun i _ => kernelLabelWeight_raise τ γ k hk hpd i)

theorem FormalSolution.old_rows {z : ℂˣ} {a : ℂ} {n : ℕ} {k : Fin n → ℤ}
    (hrot : ∀ j : ℤ, j ≠ 0 → (↑(z^j) : ℂ) ≠ 1) (u : FormalSolution z a n k)
    (hk : ∀ i, k i ≠ 0) (τ γ B : ℝ) (hB : 0 ≤ B)
    (hsmall : ∀ d ≤ n, ∀ (l : Fin d → ℤ) (v : FormalSolution z a d l),
      (∀ i, l i ≠ 0) → ∀ j,
      ‖(Mask.all d).coefficient (v.u.coeff j)‖ ≤
        B * ∏ i : Fin d, kernelLabelWeight τ γ l d i) :
    WeightedRows (kernelLabelWeight τ γ k (n+1)) B u.u ∧
    WeightedRows (kernelLabelWeight τ γ k (n+1)) (‖a‖*n*B) (derivative (embedScalar n a) u.u) := by
  have hp (S : Mask n) (j : ℤ) :
      ‖S.coefficient (u.u.coeff j)‖ ≤ B*S.productWeight (kernelLabelWeight τ γ k S.weight) := by
    rw [S.productWeight_select]
    have he := hsmall S.weight S.weight_le (k ∘ S.select) (u.restrict S) (fun i => hk _) j
    change ‖(Mask.all S.weight).coefficient
      ((scalarMap (restrictLabels S) u.u).coeff j)‖ ≤ _ at he
    rw [scalarMap_coeff, restrictLabels_top] at he
    exact he
  constructor
  · intro S j
    apply (hp S j).trans
    apply mul_le_mul_of_nonneg_left _ hB
    have hi : (1 : ℝ) ≤ (S.inputProduct k : ℝ) := by
      exact_mod_cast (show 1 ≤ S.inputProduct k by have := S.inputProduct_pos k hk; omega)
    exact (le_mul_of_one_le_right (S.productWeight_nonneg _ (kernelLabelWeight_nonneg τ γ k _)) hi).trans
      (kernelLabelWeight_mask_raise τ γ k hk (Nat.lt_succ_of_le S.weight_le) S)
  · intro S j
    have hh := (u.hasMomentum hrot).derivative_row_norm hk a S j
    have hw : (S.weight : ℝ) ≤ n := by exact_mod_cast S.weight_le
    have hp0 : (0 : ℝ) ≤ (S.inputProduct k : ℝ) := by
      exact_mod_cast (S.inputProduct_pos k hk).le
    refine hh.trans ?_
    calc
      _ ≤ (‖a‖*(n : ℝ)*(S.inputProduct k : ℝ))*
          (B*S.productWeight (kernelLabelWeight τ γ k S.weight)) := by
        gcongr
        exact hp S j
      _ = (‖a‖*(n : ℝ)*B)*(S.productWeight (kernelLabelWeight τ γ k S.weight) *
          (S.inputProduct k : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (kernelLabelWeight_mask_raise τ γ k hk (Nat.lt_succ_of_le S.weight_le) S) (by positivity)

end KAM.I.Coeff.Laurent
