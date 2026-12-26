import KAM.III.RationalPlanLarge

noncomputable section
namespace KAM.III
open Classical Finset

theorem rational_block_exception_charge {P U ν : ℕ} (cls : ℤ → Fin 8) (i : Fin 8)
    (J E : Finset ℤ) (hU : 0 < U) (K : ℕ → ℤ → ℤ → ℂ)
    (hB : ∀ b j n, ‖K b j n‖ ≤ 1/(U:ℝ))
    (hZero : ∀ b j n, n∉E → K b j n=0)
    (hSingle : ∀ b n, ∀ j ∈ J, ∀ k ∈ J, K b j n ≠ 0 → K b k n ≠ 0 → j=k) :
    (∑ b ∈ Cells.blocks P U, ‖∑ j ∈ J,
      ∑ n ∈ Cells.pairs (Cells.mask P U b cls i) ν, K b j n‖) ≤
      (E.card:ℝ)/(U:ℝ) := by
  let g n := if n∈E then 1/(U:ℝ) else 0
  have hg (n : ℤ) : 0 ≤ g n := by dsimp [g]; split <;> positivity
  have hSite b n : ‖∑ j ∈ J, K b j n‖ ≤ g n := by
    by_cases h : n∈E
    · rw [show g n=1/(U:ℝ) from if_pos h]
      exact rational_mask_unique_sum J (fun j => K b j n) _ (by positivity)
        (fun j _ => hB b j n) (hSingle b n)
    · simp [g,h,hZero b _ n h]
  have hBlock (b : ℕ) : ‖∑ j ∈ J, ∑ n ∈ Cells.pairs (Cells.mask P U b cls i) ν, K b j n‖ ≤
      ∑ n ∈ Cells.pairs (Cells.mask P U b cls i) ν, g n := by
    rw [sum_comm]
    exact (norm_sum_le ..).trans (sum_le_sum (fun n _ => hSite b n))
  refine ((sum_le_sum (s:=Cells.blocks P U) (fun b _ => hBlock b)).trans
    (rational_sum_sites_over_blocks cls i g hg)).trans ?_
  have hN : (Cells.cells U ∩ E).card ≤ E.card := card_le_card (inter_subset_right ..)
  unfold g
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hN) (Nat.cast_nonneg _)

end KAM.III
