import KAM.III.RationalOwnedPairs

noncomputable section
namespace KAM.III
open Classical Finset

theorem rational_routed_paired_average {ι κ : Type*} {D : ℕ}
    (lags : Finset ℕ) (blocks : Finset ι) (labels : Finset (ℕ×ℚ)) (pieces : Finset κ)
    (owner : κ → ι) (label : κ → ℚ)
    (F : ℕ → κ → ℂ) (A : ℕ×ℚ → ℂ) (keep : ℕ → κ → Prop)
    (hA : ∀ q∈labels, ‖A q‖ ≤ 1) {E : ℝ}
    (H : (∑ q ∈ labels, ∑ k ∈ pieces.filter (fun k => label k=q.2), ‖F q.1 k‖)/(D:ℝ) ≤ E)
    (G : ℕ → ι → ℂ)
    (hEq : ∀ ν∈lags, ∀ b∈blocks, G ν b =
      ∑ q ∈ labels.filter (fun q => q.1=ν), ∑ k ∈ pieces.filter
        (fun k => owner k=b ∧ label k=q.2 ∧ keep ν k), A q*F ν k) :
    (∑ ν ∈ lags, ∑ b ∈ blocks, ‖G ν b‖)/(D:ℝ) ≤ E := by
  refine (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans H
  refine le_trans ?_ (rational_paired_owned_sum lags blocks labels pieces owner label F A keep hA)
  exact le_of_eq (sum_congr rfl
    (fun ν hν => sum_congr rfl (fun b hb => congrArg norm (hEq ν hν b hb))))

end KAM.III
