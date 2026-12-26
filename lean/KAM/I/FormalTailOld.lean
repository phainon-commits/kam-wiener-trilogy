import KAM.I.FormalTailWeights

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

def RotationKernelBound (z : ℂˣ) (a : ℂ) (τ : ℝ) (n : ℕ) (C : ℝ) : Prop :=
  ∀ (k : Fin n → ℤ) (u : FormalSolution z a n k), (∀ i, k i ≠ 0) → ∀ j,
    ‖(Mask.all n).coefficient (u.u.coeff j)‖ ≤ C*∏ i, plainLabelWeight τ k n i

def TailKernelBound (z : ℂˣ) (a : ℂ) (τ : ℝ) (P : DivisorProfile z τ) (n : ℕ) (C : ℝ) : Prop :=
  ∀ (k : Fin n → ℤ) (u : FormalSolution z a n k), (∀ i, k i ≠ 0) → ∀ j,
    ‖(Mask.all n).coefficient (u.u.coeff j)‖ ≤
      C*P.H (largestMode k)*∏ i, plainLabelWeight τ k n i

theorem exists_rotation_kernel_bounds {z : ℂˣ} {a : ℂ} {τ γ : ℝ}
    (hrot : ∀ j : ℤ, j ≠ 0 → (↑(z^j) : ℂ) ≠ 1) (hz : ‖(z : ℂ)‖=1)
    (hγ : 0 < γ) (hτ : 0 ≤ τ) (ha : a ≠ 0) (hd : FirstDivisorBounds z τ γ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d≤n, RotationKernelBound z a τ d C := by
  have ht (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ RotationKernelBound z a τ d C := by
    obtain ⟨C,hC,h⟩ := uniform_kernel ha hτ d
    refine ⟨C*γ⁻¹^(2*d),by positivity,?_⟩
    intro k u hk j
    have hh := h z γ hrot hz hγ hd k u hk j
    rw [kernelLabelWeight_product] at hh
    simpa only [plainLabelWeight,mul_assoc] using hh
  choose D hD h using ht
  refine ⟨∑ i ∈ Finset.range (n+1), D i, Finset.sum_nonneg (fun i _ => hD i),?_⟩
  intro d hd k u hk j
  exact (h d k u hk j).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := D) (fun i _ => hD i) (Finset.mem_range.mpr (by omega)))
    (Finset.prod_nonneg (fun i _ => plainLabelWeight_nonneg τ k d i)))

theorem Mask_charge {z : ℂˣ} {a : ℂ} {τ : ℝ} {n : ℕ} {k : Fin n → ℤ}
    (u : FormalSolution z a n k) (hk : ∀ i, k i ≠ 0)
    (S : Mask n) (j : ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hh : ‖(Mask.all S.weight).coefficient ((u.restrict S).u.coeff j)‖ ≤
        B*∏ i : Fin S.weight, plainLabelWeight τ (k ∘ S.select) S.weight i) :
    ‖S.coefficient (u.u.coeff j)‖ * (S.inputProduct k : ℝ) ≤
      B*S.productWeight (plainLabelWeight τ k (n+1)) := by
  change ‖(Mask.all S.weight).coefficient
    ((scalarMap (restrictLabels S) u.u).coeff j)‖ ≤ _ at hh
  rw [scalarMap_coeff,restrictLabels_top] at hh
  have he : (∏ i : Fin S.weight, plainLabelWeight τ (k ∘ S.select) S.weight i) =
      S.productWeight (plainLabelWeight τ k S.weight) := by
    simpa only [plainLabelWeight,Function.comp_apply] using
      (S.productWeight_select (plainLabelWeight τ k S.weight)).symm
  rw [he] at hh
  calc
    _ ≤ (B*S.productWeight (plainLabelWeight τ k S.weight))*(S.inputProduct k : ℝ) :=
      mul_le_mul_of_nonneg_right hh (by exact_mod_cast (S.inputProduct_pos k hk).le)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (plainLabelWeight_mask_raise τ k hk (Nat.lt_succ_of_le S.weight_le) S) hB

theorem FormalSolution.coarse_old_rows {z : ℂˣ} {a : ℂ} {τ : ℝ} {n : ℕ} {k : Fin n → ℤ}
    (hr : ∀ j : ℤ, j ≠ 0 → (↑(z^j) : ℂ) ≠ 1) (u : FormalSolution z a n k)
    (hk : ∀ i, k i ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ d ≤ n, RotationKernelBound z a τ d C) :
    WeightedRows (plainLabelWeight τ k (n+1)) C u.u ∧
      WeightedRows (plainLabelWeight τ k (n+1)) (‖a‖*n*C) (derivative (embedScalar n a) u.u) := by
  apply u.old_rows_mask_payment hr hk
  intro S j
  exact Mask_charge u hk S j C hC
    (hc S.weight S.weight_le (k ∘ S.select) (u.restrict S) (fun i => hk _) j)

/-- A single distinguished older label pays the profile factor.
Terms which retain that label use the refined earlier kernel; all others
use its uniform counterpart. -/
theorem FormalSolution.refined_old_rows {z : ℂˣ} {a : ℂ} {τ : ℝ} {n : ℕ} {k : Fin n → ℤ}
    (hr : ∀ j : ℤ, j ≠ 0 → (↑(z^j) : ℂ) ≠ 1) (u : FormalSolution z a n k)
    (hk : ∀ i, k i ≠ 0) (P : DivisorProfile z τ) (C A B L : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hBC : C ≤ B) (hBA : A*L ≤ B)
    (hc : ∀ d ≤ n, RotationKernelBound z a τ d C)
    (hrf : ∀ d ≤ n, TailKernelBound z a τ P d A)
    (q : Fin n) (M R : ℝ) (hM : 1 ≤ M) (hR : 0 ≤ R)
    (hMR : M ≤ R*|(k q : ℝ)|)
    (hL : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → x ≤ R*y → P.H y ≤ L*P.H x) :
    let w := fun i => (if i=q then P.H M else 1)*plainLabelWeight τ k (n+1) i
    WeightedRows w B u.u ∧ WeightedRows w (‖a‖*n*B) (derivative (embedScalar n a) u.u) := by
  let w := fun i => (if i=q then P.H M else 1)*plainLabelWeight τ k (n+1) i
  apply u.old_rows_mask_payment hr hk B w
  intro S j
  have hbase : 0 ≤ S.productWeight (plainLabelWeight τ k (n+1)) :=
    S.productWeight_nonneg _ (plainLabelWeight_nonneg τ k _)
  change _ ≤ B*S.productWeight w
  rw [S.productWeight_one_rescale]
  by_cases hs : q ∈ S.labelset
  · rw [if_pos hs]
    obtain ⟨l,hl⟩ := S.exists_select_of_mem q hs
    let m := largestMode (k ∘ S.select)
    have hkm : |(k q : ℝ)| ≤ m := by
      rw [← hl]
      exact label_le_largestMode (k ∘ S.select) l
    have hm : 1 ≤ m := (mode_abs_one (hk q)).trans hkm
    have hMr : M ≤ R*m := hMR.trans (mul_le_mul_of_nonneg_left hkm hR)
    have hcoef := Mask_charge u hk S j (A*P.H m) (mul_nonneg hA (P.nonneg _))
      (hrf S.weight S.weight_le (k ∘ S.select) (u.restrict S) (fun i => hk _) j)
    have hC' : A*P.H m ≤ B*P.H M :=
      (mul_le_mul_of_nonneg_left (hL M m hM hm hMr) hA).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBA (P.nonneg _))
    exact hcoef.trans ((mul_le_mul_of_nonneg_right hC' hbase).trans_eq (by ring))
  · rw [if_neg hs,one_mul]
    exact (Mask_charge u hk S j C hC
      (hc S.weight S.weight_le (k ∘ S.select) (u.restrict S) (fun i => hk _) j)).trans
      (mul_le_mul_of_nonneg_right hBC hbase)

end KAM.I.Coeff.Laurent
