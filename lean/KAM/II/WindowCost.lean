import KAM.II.RenamePrefix
import KAM.II.PrefixBudget

/-! The analytic prefix estimate with the cost at the current length. -/
noncomputable section
namespace KAM.II.Window
variable {ω τ γ r s L : ℝ} {N : ℕ}

theorem majorant (w : Window ω N) (h : Assumptions ω τ γ r s) (hL : 0 < L) :
    PrefixMajorant ω L (prefixCost γ * Real.sqrt (w.budget τ (r-s) L)) (r-s) :=
  fun B _ => w.prefix_budget h hL B

end KAM.II.Window
