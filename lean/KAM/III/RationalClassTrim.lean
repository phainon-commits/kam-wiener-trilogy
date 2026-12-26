import KAM.III.RationalClassGrid
import KAM.III.RationalBandPartitionSum

noncomputable section
namespace KAM.III
open Finset Set

theorem physicalGrid_intervals {U X l r a b : ℝ} (hU : 0 < U) :
    physicalGrid U X l r ∩ physicalGrid U X a b = physicalGrid U X (max l a) (min r b) := by
  ext i
  rw [Finset.mem_inter,mem_physicalGrid hU,mem_physicalGrid hU,mem_physicalGrid hU]
  simp only [Set.mem_Icc,max_le_iff,le_min_iff]
  tauto

theorem physicalGrid_trim_end_sum {U X l r b : ℝ} (hU : 0 < U) (F : ℤ → ℂ)
    (hzero : ∀ i ∈ physicalGrid U X l r, b < (i:ℝ)/U+X → F i=0) :
    ∑ i ∈ physicalGrid U X l r, F i =
      ∑ i ∈ physicalGrid U X l (min r b), F i := by
  symm
  apply sum_subset
  · intro i hi
    have H := (mem_physicalGrid hU i).mp hi
    exact (mem_physicalGrid hU i).mpr ⟨H.1,H.2.trans (min_le_left _ _)⟩
  · intro i hi hi'
    have H := (mem_physicalGrid hU i).mp hi
    apply hzero i hi
    by_contra! H'
    exact hi' ((mem_physicalGrid hU i).mpr ⟨H.1,le_min H.2 H'⟩)

theorem physicalGrid_class_trim {U X l r a b : ℝ} (hU : 0 < U) (ν : ℕ) (F : ℤ → ℂ)
    (hleft : a ≤ l) (_hright : r ≤ b) :
    let S := physicalGrid U X l r
    (∑ i ∈ S.filter (fun i => i+(ν:ℤ) ∈ physicalGrid U X a b), F i) =
      ∑ i ∈ physicalGrid U X l (min r (b-(ν:ℝ)/U)), F i := by
  dsimp only
  apply sum_congr ?_ (fun _ _ => rfl)
  ext i
  rw [mem_filter,mem_physicalGrid hU,mem_physicalGrid hU,mem_physicalGrid hU,
    show ((i+(ν:ℤ):ℤ):ℝ)/U+X = (i:ℝ)/U+X+(ν:ℝ)/U by push_cast; ring]
  simp only [Set.mem_Icc,le_min_iff]
  have hν : 0 ≤ (ν:ℝ)/U := by positivity
  constructor
  · intro H
    exact ⟨H.1.1,H.1.2,by linarith [H.2.2]⟩
  · intro H
    exact ⟨⟨H.1,H.2.1⟩,by linarith [H.1],by linarith [H.2.2]⟩

end KAM.III
