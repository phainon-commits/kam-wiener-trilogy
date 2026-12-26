import KAM.III.RationalPartTransmission
import KAM.III.LedgerRationalInsertion

noncomputable section
namespace KAM.III
open Finset

theorem rational_fine_patch_sum {ι κ : Type*} (J : Finset ι) (T : Finset κ)
    (F : ι → κ → ℂ) (R : κ → ℝ)
    (hR : ∀ k ∈ T, 0 ≤ R k)
    (hB : ∀ j ∈ J, ∀ k ∈ T, ‖F j k‖ ≤ R k)
    (hUnique : ∀ k ∈ T, ∀ j ∈ J, ∀ i ∈ J, F j k ≠ 0 → F i k ≠ 0 → j=i) :
    (∑ j ∈ J, ‖∑ k ∈ T, F j k‖) ≤ ∑ k ∈ T, R k := by
  classical
  refine (sum_le_sum (fun j (_hj : j∈J) => norm_sum_le T (F j))).trans ?_
  rw [sum_comm]
  refine sum_le_sum (fun k hk => ?_)
  by_cases h : ∃ j ∈ J, F j k ≠ 0
  · obtain ⟨j,hj,hj₀⟩ := h
    rw [sum_eq_single_of_mem j hj]
    · exact hB j hj k hk
    · intro i hi hij
      have he : F i k = 0 := by
        by_contra hne
        exact hij (hUnique k hk i hi j hj hne hj₀)
      simp only [he,norm_zero]
  · rw [sum_eq_zero (fun i hi => by
      have he : F i k = 0 := by
        by_contra hn
        exact h ⟨i,hi,hn⟩
      simp [he])]
    exact hR k hk

theorem rational_fine_arc_charge {ι : Type*} {P A B : ℝ} {z : Ledger.Point}
    (hP : 1 ≤ P) (hz : Ledger.Domain z) (T : Finset ι) (hB : 0 ≤ B)
    (hN : (T.card:ℝ) ≤ A*P^(0.00193:ℝ)) (f : ι → ℝ)
    (hf : ∀ i ∈ T, f i ≤ B*P^(z.betaExp+z.grid/100000-z.loExp)) :
    ∑ i ∈ T, f i ≤ A*B*P^(-z.wExp-0.00027) := by
  refine (sum_le_sum (s:=T) hf).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hN (by positivity)).trans_eq
    (rational_fine_insert_budget hz hP)

end KAM.III
