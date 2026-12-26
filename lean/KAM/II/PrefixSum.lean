import KAM.II.WindowProfile
import KAM.I.WienerProject

/-! Both signs cost a fixed multiple of the largest squared
reciprocal chord. The estimate includes the zero row by convention. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip
open Wiener (indices)

variable {ω D : ℝ} {B : ℕ}

def spacingConstant : ℝ := 8 * (2*Real.pi)^2

theorem spacingConstant_pos : 0 < spacingConstant := by unfold spacingConstant; positivity

theorem prefix_sum (hw : Irrational ω) (hd : 0 < D)
    (h : ∀ i : ℕ, 0 < i → i ≤ B → ((chord ω i)⁻¹)^2 ≤ D) :
    (∑ k ∈ indices B, ((chord ω k)⁻¹)^2) ≤ spacingConstant * D := by
  have hp := Real.sqrt_pos_of_pos hd
  have hh (k : ℤ) (hk : k ≠ 0) (hB : k.natAbs ≤ B) :
      1 ≤ Real.sqrt D * chord ω k := by
    have he := h k.natAbs (Int.natAbs_pos.mpr hk) hB
    rw [chord_abs] at he
    apply (inv_le_iff_one_le_mul₀ (chord_pos hw hk)).mp
    apply le_of_sq_le_sq _ hp.le
    rwa [Real.sq_sqrt hd.le]
  have half (s : Finset ℤ) (hs : ∀ i ∈ s, i.natAbs ≤ B)
      (hwid : ∀ i ∈ s, ∀ j ∈ s, (i-j).natAbs ≤ B) :
      (∑ i ∈ s, ((chord ω i)⁻¹)^2) ≤ 4*(Real.sqrt D * (2*Real.pi))^2 := by
    have he : (∑ i ∈ s, ((chord ω i)⁻¹)^2) = ∑ i ∈ s.erase 0, ((chord ω i)⁻¹)^2 := by
      by_cases h₀ : 0 ∈ s
      · rw [← Finset.add_sum_erase s _ h₀]
        simp [chord,symbol,wave,mode]
      · rw [Finset.erase_eq_of_notMem h₀]
    rw [he]
    refine spaced_chords ω _ hp ?_ ?_
    · intro i hi
      obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hi
      exact hh i h₁ (hs i h₂)
    · intro i hi j hj hij
      exact hh _ (sub_ne_zero.mpr hij) (hwid i (Finset.mem_erase.mp hi).2 j (Finset.mem_erase.mp hj).2)
  let f := fun i : ℤ => ((chord ω i)⁻¹)^2
  rw [← Finset.sum_filter_add_sum_filter_not (indices B) (fun i => 0 < i) f]
  refine (add_le_add (half _ ?_ ?_) (half _ ?_ ?_)).trans_eq ?_
  all_goals
    first
    | (simp only [Finset.mem_filter,Wiener.mem_indices]; intros; omega)
    | (rw [mul_pow,Real.sq_sqrt hd.le,spacingConstant]; ring)

end KAM.II
