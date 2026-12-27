import KAM.Supplement.JetPath

/-! A finite strip bootstrap with an explicit remainder. -/
noncomputable section
namespace KAM.Supplement

theorem jet_recurrence (Pred : ℝ → ℝ → Prop) {A B b c d : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hhalf : b ≤ 1/2)
    (hmono : ∀ ⦃α x y⦄, x ≤ y → Pred α x → Pred α y)
    (hstart : Pred c B)
    (hstep : ∀ k < N, ∀ x, Pred (c-(k:ℝ)*d) x →
      Pred (c-((k+1:ℕ):ℝ)*d) (A+b*x)) :
    Pred (c-(N:ℝ)*d) (2*A+b^N*B) := by
  have hmain : ∀ k ≤ N, Pred (c-(k:ℝ)*d) (2*A+b^k*B) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [Nat.cast_zero,zero_mul,sub_zero,pow_zero,one_mul] using
        hmono (show B ≤ 2*A+B by linarith) hstart
    | succ k ih =>
      intro hk
      refine hmono ?_ (hstep k (Nat.lt_of_succ_le hk) _ (ih (Nat.le_of_succ_le hk)))
      rw [pow_succ]
      have hba := mul_le_mul_of_nonneg_right hhalf hA
      nlinarith only [hba]
  exact hmain N le_rfl

end KAM.Supplement
