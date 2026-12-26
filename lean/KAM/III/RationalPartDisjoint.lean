import KAM.III.RationalPartTransmission

noncomputable section
namespace KAM.III
open KAM.I.Strip MeasureTheory Set Finset

theorem rational_sum_block_card {ι : Type*} (T : Finset ι) (S : ι → Finset ℤ)
    (U : ℕ) (hS : ∀ i ∈ T, S i ⊆ Cells.cells U)
    (hDisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i) (S j)) :
    (∑ i ∈ T, (S i).card) ≤ U := by
  classical
  have hSub : T.biUnion S ⊆ Cells.cells U := by
    intro n hn
    obtain ⟨i,hi,hn⟩ := mem_biUnion.mp hn
    exact hS i hi hn
  have H := Finset.card_le_card hSub
  rwa [card_biUnion (fun i hi j hj h => hDisj i hi j hj h),Cells.cells,Int.card_Ico,
    sub_zero,Int.toNat_natCast] at H

theorem rational_sum_disjoint_arcs {ι : Type*} {U : ℕ}
    (T : Finset ι) (I : ι → Cells.Arc U) (z : ℝ)
    (f : ι → ℝ) {E : ℝ} (hE : 0 ≤ E) (hB : ∀ i ∈ T, f i ≤ E)
    (hZero : ∀ i ∈ T, z ∉ Ioc (I i).left (I i).right → f i=0)
    (hDisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      Disjoint (Ioc (I i).left (I i).right) (Ioc (I j).left (I j).right)) :
    ∑ i ∈ T, f i ≤ E := by
  classical
  by_cases hz : ∃ i ∈ T, z ∈ Ioc (I i).left (I i).right
  · obtain ⟨i,hi,hzi⟩ := hz
    rw [sum_eq_single_of_mem i hi]
    · exact hB i hi
    · intro j hj hji
      exact hZero j hj fun hzj => Set.disjoint_left.mp (hDisj j hj i hi hji) hzj hzi
  · rw [sum_eq_zero (fun i hi => hZero i hi (fun h => hz ⟨i,hi,h⟩))]
    exact hE

end KAM.III
