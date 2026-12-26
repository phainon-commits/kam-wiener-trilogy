import KAM.III.PairEnvelopeLinear

/-! Removing the repeated first denominator from the nonlinear envelope. -/
noncomputable section
namespace KAM.III.SparsePairs
open KAM.I KAM.II

variable {ω : ℝ} {hw : Irrational ω}

/-- The convention that drops the initial repetition of one has the same value
even when the square-root amplification is active. -/
theorem drop_initial (h : SparsePairs hw) {k t : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ t) :
    envelope hw k t = ⨆ i : ℕ, term hw k t (i+1) := by
  have h₁ : (CF.pair hw 0).q = (CF.pair hw 1).q := by
    change CF.den hw 0 = CF.den hw 1
    rw [CF.den_zero,h.initial]
  have hq : (CF.pair hw 0).Q ≤ (CF.pair hw 1).Q :=
    KAM.II.den_mono hw (by decide : (1:ℕ) ≤ 2)
  have hw₀ : (CF.pair hw 0).W r ≤ (CF.pair hw 1).W r := by
    unfold CF.Pair.W
    rw [h₁]
    gcongr
  have hd : term hw k t 0 ≤ term hw k t 1 := by
    have hp : Fixed.P hw 0 ≤ k := by simpa only [Fixed.P,CF.den_zero,Nat.cast_one] using hk
    have hp' : Fixed.P hw 1 ≤ k := by simpa only [Fixed.P,h.initial,Nat.cast_one] using hk
    have hk' := zero_lt_one.trans_le hk
    unfold term
    rw [max_eq_left hp,max_eq_left hp']
    refine mul_le_mul ?_ (max_le_max le_rfl (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hw₀ (mul_nonneg ht hk'.le)))) (zero_le_one.trans (le_max_left _ _))
      (CF.tailTerm_nonneg r hk' _)
    unfold CF.tailTerm
    rw [h₁]
    exact mul_le_mul_of_nonneg_right hw₀ (Real.rpow_nonneg
      (le_min zero_le_one (by positivity)) _)
  change sSup (Set.range (term hw k t)) = sSup (Set.range (fun i : ℕ => term hw k t (i+1)))
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro _ ⟨i,rfl⟩
    cases i with
    | zero => exact ⟨_,⟨0,rfl⟩,hd⟩
    | succ i => exact ⟨_,⟨i,rfl⟩,le_rfl⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i+1,rfl⟩,le_rfl⟩

end KAM.III.SparsePairs
