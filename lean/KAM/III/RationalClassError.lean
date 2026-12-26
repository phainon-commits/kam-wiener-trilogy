import KAM.III.RationalClassGrid
import KAM.III.RationalDiscards

noncomputable section
namespace KAM.III
open Set Finset

theorem cutRank_shift_hit {C : Finset ℝ} {x y : ℝ} (hxy : x ≤ y)
    (h : cutRank C x ≠ cutRank C y) :
    ∃ c ∈ C, x ≤ c ∧ c < y := by
  by_contra! hn
  have hsub : C.filter (· < y) ⊆ C.filter (· < x) := by
    intro c hc
    have H := mem_filter.mp hc
    exact mem_filter.mpr ⟨H.1,lt_of_not_ge (fun hcx => (not_lt_of_ge (hn c H.1 hcx)) H.2)⟩
  exact h (le_antisymm (cutRank_mono C hxy) (Finset.card_le_card hsub))

theorem shifted_class_boundary_charge {U X : ℝ} {ν : ℕ} {S : Finset ℤ} (C : Finset ℝ)
    (hU : 0 < U)
    (hs : ∀ i ∈ S, cutRank C ((i:ℝ)/U+X) ≠ cutRank C (((i+(ν:ℤ):ℤ):ℝ)/U+X)) :
    (S.card:ℝ) ≤ (C.card:ℝ)*(2*ν+1) := by
  apply rational_boundary_points C hU (X := X) (T := ν) (Nat.cast_nonneg _) ?_
  intro i hi
  let x := (i:ℝ)/U+X
  have he : (((i+(ν:ℤ):ℤ):ℝ)/U+X)=x+(ν:ℝ)/U := by dsimp [x]; push_cast; ring
  have h := hs i hi
  rw [he] at h
  obtain ⟨c,hc,h₁,h₂⟩ := cutRank_shift_hit (show x ≤ x+(ν:ℝ)/U by
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ν) hU.le]) h
  refine ⟨c,hc,?_⟩
  change |x-c| ≤ (ν:ℝ)/U
  rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
  linarith

end KAM.III
