import KAM.III.RationalPairedGoal

noncomputable section
namespace KAM.III
open Finset

theorem paper_pointwise_grouped {ι κ : Type*} {D : ℕ} {P w C res : ℝ}
    (hD : 0 < D) (hP : 1 ≤ P) (hC : 0 ≤ C)
    (νs : Finset ℕ) (blocks : Finset ι) (groups : Finset κ)
    (part : κ → ℕ → ι → ℂ) (f : ℕ → ι → ℂ)
    (discard : ℕ → ι → ℝ)
    (hDec : ∀ ν ∈ νs, ∀ i ∈ blocks,
      ‖f ν i‖ ≤ discard ν i+‖∑ g ∈ groups, part g ν i‖)
    (hDiscard : (∑ ν ∈ νs, ∑ i ∈ blocks, discard ν i)/(D:ℝ) ≤ res)
    (hRes : res ≤ C*P^(-w-0.00012))
    (hGroups : (groups.card:ℝ) ≤ C*(1+Real.log P)^2)
    (hGroup : ∀ g ∈ groups,
      (∑ ν ∈ νs, ∑ i ∈ blocks, ‖part g ν i‖)/(D:ℝ) ≤ C*P^(-w-0.00020)) :
    (∑ ν ∈ νs, ∑ i ∈ blocks, ‖f ν i‖)/(D:ℝ) ≤
      (C+C^2*(1+4/(0.00020:ℝ))^2)*P^(-w-0.00008) := by
  have hD₀ : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have H (ν : ℕ) (hν : ν ∈ νs) :
      ∑ i ∈ blocks, ‖f ν i‖ ≤ (∑ i ∈ blocks, discard ν i)+
        ∑ g ∈ groups, ∑ i ∈ blocks, ‖part g ν i‖ := by
    refine (sum_le_sum (s := blocks) (fun i hi => hDec ν hν i hi)).trans ?_
    rw [sum_add_distrib]
    apply add_le_add le_rfl
    rw [sum_comm]
    exact sum_le_sum (fun i _ => norm_sum_le _ _)
  have H' := div_le_div_of_nonneg_right (sum_le_sum (s := νs) H) hD₀.le
  rw [sum_add_distrib,sum_comm (s := νs) (t := groups),add_div] at H'
  have Hfin := paper_goal_average_budget hP hC hGroups hGroup hRes
  rw [← sum_div] at Hfin
  exact H'.trans ((add_le_add hDiscard le_rfl).trans Hfin)
end KAM.III
