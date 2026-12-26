import KAM.III.RationalPartDisjoint

noncomputable section
namespace KAM.III
open Classical Finset Set

theorem rational_select_arc_total {ι κ : Type*} {U D : ℕ}
    (T : Finset ι) (I : ι → Cells.Arc U) (S : Finset κ)
    (lags : Finset ℕ) (z : ℝ) (F : ℕ → ι → κ → ℝ)
    {E : ℝ} (hE : 0 ≤ E)
    (hDisj : ∀ i ∈ T, ∀ j ∈ T, i≠j →
      Disjoint (Ioc (I i).left (I i).right) (Ioc (I j).left (I j).right))
    (hOut : ∀ i ∈ T, z∉Ioc (I i).left (I i).right → ∀ ν ∈ lags, ∀ k ∈ S, F ν i k=0)
    (hOne : ∀ i ∈ T, z∈Ioc (I i).left (I i).right →
      (∑ ν ∈ lags, ∑ k ∈ S, F ν i k)/(D:ℝ) ≤ E) :
    (∑ ν ∈ lags, ∑ p ∈ T ×ˢ S, F ν p.1 p.2)/(D:ℝ) ≤ E := by
  simp only [sum_product]
  by_cases h : ∃ i ∈ T, z∈Ioc (I i).left (I i).right
  · obtain ⟨i,hi,hz⟩ := h
    have H (ν : ℕ) (hν : ν∈lags) : (∑ j ∈ T, ∑ k ∈ S, F ν j k)=∑ k ∈ S, F ν i k := by
      refine sum_eq_single_of_mem i hi (fun j hj hji => ?_)
      apply sum_eq_zero
      intro k hk
      exact hOut j hj (fun hzj => Set.disjoint_left.mp (hDisj j hj i hi hji) hzj hz) ν hν k hk
    rw [sum_congr rfl H]
    exact hOne i hi hz
  · have H (ν : ℕ) (hν : ν∈lags) : (∑ j ∈ T, ∑ k ∈ S, F ν j k)=0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun k hk => hOut i hi (fun hz => h ⟨i,hi,hz⟩) ν hν k hk
    rw [sum_congr rfl H,sum_const_zero,zero_div]
    exact hE

end KAM.III
