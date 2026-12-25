import KAM.I.CoeffKernel
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped BigOperators
namespace KAM.I.Coeff

/-- The target Fourier weight can be charged entirely to a marked maximal
input. This is the precise lifting step from the coefficient kernel
weight to the weighted Wiener norm. -/
theorem absorb_output_weight {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (m : ι) (hm : m ∈ I)
    (a : ι → ℝ) (ha : ∀ j ∈ I, 1 ≤ a j)
    (q B t s r : ℝ) (hq : 0 ≤ q) (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hqm : q ≤ (I.card : ℝ)*a m)
    (ht : |t| ≤ B * ∏ i ∈ I, (a i)^r) :
    q^s * |t| ≤ (I.card : ℝ)^s*B *
      ∏ i ∈ I, (a i)^(r+s) := by
  have hpower : q^s ≤ ((I.card : ℝ)*a m)^s :=
    Real.rpow_le_rpow hq hqm hs
  have ha0 : ∀ j ∈ I, 0 ≤ a j := fun j hj => by linarith [ha j hj]
  have hcard : 0 ≤ (I.card : ℝ) := Nat.cast_nonneg _
  rw [Real.mul_rpow hcard (ha0 m hm)] at hpower
  calc
    _ ≤ ((I.card : ℝ)^s*(a m)^s)*(B*∏ i ∈ I, (a i)^r) :=
      mul_le_mul hpower ht (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg hcard _) (Real.rpow_nonneg (ha0 m hm) _))
    _ = (I.card : ℝ)^s*B*((a m)^s*∏ i ∈ I, (a i)^r) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.rpow_nonneg hcard _) hB)
      rw [← Finset.prod_erase_mul I _ hm, ← Finset.prod_erase_mul I _ hm]
      rw [mul_left_comm, ← Real.rpow_add (by linarith [ha m hm])]
      have he : s + r = r + s := add_comm _ _
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (ha0 m hm) _)
      apply Finset.prod_le_prod
      · intro i hi
        exact Real.rpow_nonneg (ha0 i (Finset.mem_of_mem_erase hi)) _
      · intro i hi
        exact Real.rpow_le_rpow_of_exponent_le (ha i (Finset.mem_of_mem_erase hi)) (by linarith)

end KAM.I.Coeff
