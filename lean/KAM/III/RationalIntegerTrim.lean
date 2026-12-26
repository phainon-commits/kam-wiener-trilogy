import KAM.III.RationalClassTrim

noncomputable section
namespace KAM.III
open Finset

theorem rational_grid_integer_interval {U X : ℝ} (hU : 0 < U) (a b : ℤ) :
    physicalGrid U X ((a:ℝ)/U+X) ((b:ℝ)/U+X) = Finset.Icc a b := by
  ext n
  rw [mem_physicalGrid hU,Set.mem_Icc,Finset.mem_Icc,add_le_add_iff_right,
    add_le_add_iff_right,div_le_div_iff_of_pos_right hU,div_le_div_iff_of_pos_right hU,
    Int.cast_le,Int.cast_le]

theorem rational_integer_trim_end {a b lo hi : ℤ} (hlo : a ≤ lo) (_hhi : hi ≤ b) (ν : ℕ) :
    (Finset.Icc lo hi).filter (fun n => n+(ν:ℤ) ∈ Finset.Icc a b) =
      Finset.Icc lo (min hi (b-(ν:ℤ))) := by
  ext n
  simp only [mem_filter,Finset.mem_Icc,le_min_iff]
  have hn : 0 ≤ (ν:ℤ) := Nat.cast_nonneg _
  omega

theorem rational_integer_trim_to_physical {U : ℝ} (hU : 0 < U)
    {a b lo hi : ℤ} (hlo : a ≤ lo) (hhi : hi ≤ b) (ν : ℕ) :
    (Finset.Icc lo hi).filter (fun n => n+(ν:ℤ) ∈ Finset.Icc a b) =
      physicalGrid U 0 ((lo:ℝ)/U) ((min hi (b-(ν:ℤ)):ℤ)/U) := by
  simpa only [add_zero] using
    ((rational_integer_trim_end hlo hhi ν).trans
      (rational_grid_integer_interval hU (X:=0) lo (min hi (b-(ν:ℤ)))).symm)

theorem rational_trimmed_sum_empty {U : ℝ} (hU : 0 < U) {a b : ℝ} (h : b < a)
    (F : ℤ → ℂ) :
    ∑ n ∈ physicalGrid U 0 a b, F n = 0 := by
  rw [show physicalGrid U 0 a b=∅ from by
    ext n
    rw [mem_physicalGrid hU,Set.mem_Icc]
    simp only [Finset.notMem_empty]
    exact iff_false_intro (fun hn => h.not_ge (hn.1.trans hn.2))]
  exact sum_empty

end KAM.III
