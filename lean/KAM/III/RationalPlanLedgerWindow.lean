import KAM.III.RationalPlanLedger

noncomputable section
namespace KAM.III
namespace Ledger

theorem Domain.exponent_window {k : Point} (hk : Domain k) :
    -(0.02447:ℝ) ≤ k.sExp ∧ k.sExp ≤ 0.04855 ∧
      0 ≤ max 0 (k.sExp+0.01458-k.wExp+2*k.gExp) ∧
      max 0 (k.sExp+0.01458-k.wExp+2*k.gExp) ≤ 0.083 := by
  unfold Domain at hk
  rcases hk with h|h|h|h|h|h|h|h <;>
    unfold Point.sExp Point.wExp Point.gExp <;>
    refine ⟨?_,?_,le_max_left _ _,max_le (by norm_num) ?_⟩ <;>
    linarith only [h.cut,h.g1,h.w1,h.s1]

end Ledger

theorem rationalPlanLedger_lam (P w ell : ℝ) (g : ℤ×ℤ) (ν : ℕ) :
    (rationalPlanLedger P w ell g ν).lam/100000 = rationalBinExp P g.2+0.00965-w := by
  unfold rationalPlanLedger rationalLedgerPoint Ledger.Point.lam
  simp only
  ring

end KAM.III
