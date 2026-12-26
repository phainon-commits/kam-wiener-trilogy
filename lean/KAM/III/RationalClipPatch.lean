import KAM.III.CellFar
import KAM.III.RationalFineCarrier

noncomputable section
namespace KAM.III
open Set MeasureTheory

theorem rational_clip_patch_inside {U : ℕ} (I : Cells.Arc U) (hU : 0 < (U:ℝ))
    {s l r : ℝ} :
    let a := max l ((U:ℝ)*I.lo s)
    let b := max a (min r ((U:ℝ)*I.hi s))
    a < b →
      l ≤ a ∧ b ≤ r ∧ (U:ℝ)*I.lo s ≤ a ∧ b ≤ (U:ℝ)*I.hi s ∧
      I.lo s < I.hi s ∧
      ∀ z ∈ Icc a b, z∈Icc l r ∧ z/(U:ℝ) ∈ Icc I.left I.right := by
  let a := max l ((U:ℝ)*I.lo s)
  let b := max a (min r ((U:ℝ)*I.hi s))
  dsimp only
  change a < b → _
  intro h
  have h₀ : l ≤ a := le_max_left .. 
  have h₁ : (U:ℝ)*I.lo s ≤ a := le_max_right ..
  have h₂ : b=min r ((U:ℝ)*I.hi s) := max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le
  have h₂₀ : b ≤ r := h₂.le.trans (min_le_left ..)
  have h₂₁ : b ≤ (U:ℝ)*I.hi s := h₂.le.trans (min_le_right ..)
  have h₃ : I.lo s<I.hi s :=
    lt_of_mul_lt_mul_left (h₁.trans_lt (h.trans_le h₂₁)) hU.le
  refine ⟨h₀,h₂₀,h₁,h₂₁,h₃,?_⟩
  intro z hz
  have hz₀ : z/(U:ℝ)∈Icc (I.lo s) (I.hi s) :=
    ⟨(le_div_iff₀ hU).2 (by simpa only [mul_comm] using h₁.trans hz.1),
    (div_le_iff₀ hU).2 (by simpa only [mul_comm] using hz.2.trans h₂₁)⟩
  exact ⟨⟨h₀.trans hz.1,hz.2.trans h₂₀⟩,(I.mutual h₃ hz₀).1⟩

end KAM.III
