import KAM.III.RationalPlanMass
import KAM.III.RationalLargeGrid

noncomputable section
namespace KAM.III
open Classical Finset KAM.I.Strip

theorem rational_sum_sites_over_blocks {P U ν : ℕ}
    (cls : ℤ → Fin 8) (c : Fin 8) (g : ℤ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    (∑ b ∈ Cells.blocks P U, ∑ n ∈ Cells.pairs (Cells.mask P U b cls c) ν, g n) ≤
      ∑ n ∈ Cells.cells U, g n := by
  let S b := Cells.pairs (Cells.mask P U b cls c) ν
  have hS (b : ℕ) : S b ⊆ Cells.portion P U b := fun _ hn => (mem_filter.mp (mem_filter.mp hn).1).1
  have hDisj (b : ℕ) (_hb : b∈Cells.blocks P U) (k : ℕ) (_hk : k∈Cells.blocks P U)
      (h : b≠k) : Disjoint (S b) (S k) := (Cells.portion_disjoint h).mono (hS b) (hS k)
  have hCover : (Cells.blocks P U).biUnion S ⊆ Cells.cells U := by
    intro n hn
    obtain ⟨b,_,hn'⟩ := mem_biUnion.mp hn
    exact Cells.portion_subset P U b (hS b hn')
  rw [← sum_biUnion hDisj]
  exact sum_le_sum_of_subset_of_nonneg hCover (fun n _ _ => hg n)

theorem rational_large_lags_one_arc {U P D : ℕ} {w R C : ℝ}
    (cls : ℤ → Fin 8) (c : Fin 8)
    (lags : ℤ → Finset ℕ) (label : ℤ → ℕ → ℚ) (center : ℤ → ℝ)
    (F : ℕ → ℕ → ℤ → ℤ → ℂ)
    (hP : 1 ≤ (P:ℝ)) (hU : 0 < U) (hD : 0 < D)
    (hw : 0 ≤ w) (hw' : w ≤ 0.00958)
    (hC : 1 ≤ C) (hD' : (D:ℝ) ≤ C*(P:ℝ)^(0.156:ℝ))
    (hν : ∀ n ∈ Cells.cells U, ∀ ν ∈ lags n, 1 ≤ ν ∧ ν ≤ D ∧ (label n ν).den ∣ ν)
    (hden : ∀ n ∈ Cells.cells U, ∀ ν ∈ lags n, (P:ℝ)^(w+0.00012) ≤ ((label n ν).den:ℝ))
    (hnear : ∀ n ∈ Cells.cells U, ∀ ν ∈ lags n, |((label n ν):ℝ)-center n| ≤ C*(P:ℝ)^(-(0.189:ℝ)))
    (hB : ∀ ν b j n, ‖F ν b j n‖ ≤ 1/(U:ℝ))
    (hZero : ∀ ν b j n, ν∉lags n → F ν b j n=0)
    (hSingle : ∀ ν b n, ∀ j ∈ Cells.nearby P U ν R w, ∀ k ∈ Cells.nearby P U ν R w,
      F ν b j n ≠ 0 → F ν b k n ≠ 0 → j=k) :
    (∑ ν ∈ Finset.Ico 1 D, ∑ b ∈ Cells.blocks P U, ‖∑ j ∈ Cells.nearby P U ν R w,
      ∑ n ∈ Cells.pairs (Cells.mask P U b cls c) ν, F ν b j n‖)/(D:ℝ) ≤
      (4+16*C^2)*(P:ℝ)^(-w-0.00012) := by
  let G (ν : ℕ) n : ℝ := if ν∈lags n then 1/(U:ℝ) else 0
  have hG ν n : 0 ≤ G ν n := by dsimp [G]; split <;> positivity
  have hSite ν n b :
      ‖∑ j ∈ Cells.nearby P U ν R w, F ν b j n‖ ≤ G ν n := by
    by_cases hv : ν∈lags n
    · rw [show G ν n=1/(U:ℝ) from if_pos hv]
      exact rational_mask_unique_sum _ _ _ (by positivity) (fun j _ => hB ν b j n) (hSingle ν b n)
    · simp [G,hv,hZero ν b _ n hv]
  have hRow ν :
      (∑ b ∈ Cells.blocks P U, ‖∑ j ∈ Cells.nearby P U ν R w,
        ∑ n ∈ Cells.pairs (Cells.mask P U b cls c) ν, F ν b j n‖) ≤
        ∑ n ∈ Cells.cells U, G ν n := by
    refine (sum_le_sum (fun b (_ : b∈Cells.blocks P U) => ?_)).trans
      (rational_sum_sites_over_blocks cls c (G ν) (hG ν))
    rw [sum_comm]
    exact (norm_sum_le ..).trans (sum_le_sum (fun n _ => hSite ν n b))
  refine (div_le_div_of_nonneg_right (sum_le_sum (s := Finset.Ico 1 D) (fun ν _ => hRow ν))
    (Nat.cast_nonneg _)).trans ?_
  rw [sum_comm]
  have hCt (n : ℤ) : (∑ ν ∈ Finset.Ico 1 D, G ν n) ≤ ((lags n).card:ℝ)/(U:ℝ) := by
    simp only [G,← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (fun _ h => (mem_filter.mp h).2))) (Nat.cast_nonneg _)
  refine (div_le_div_of_nonneg_right (sum_le_sum (s:=Cells.cells U) (fun n _ => hCt n))
    (Nat.cast_nonneg _)).trans ?_
  rw [← sum_div,div_div_eq_div_mul, mul_comm (U:ℝ),← div_div_eq_div_mul]
  apply rational_large_labels_grid_average lags label center hP (Nat.cast_pos.mpr hU) hD hw hw' _ hC hD' hν hden hnear
  simp [Cells.cells,Int.card_Ico]

end KAM.III
