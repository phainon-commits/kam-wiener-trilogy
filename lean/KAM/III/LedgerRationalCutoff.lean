import KAM.III.LedgerSigned
import KAM.III.Params

noncomputable section
namespace KAM.III

theorem rational_initial_error_exponents :
    (0.19:ℝ)+max ((0.059+0.19)/5) 0.216+0.01458+0.0484+0.00193-0.505+b₀ ≤ -0.034 ∧
    (0.27:ℝ)+max ((0.059+0.27)/5) 0.011+0.01458+0.0484+0.00193-0.505+b₀ ≤ -0.104 ∧
    (0.120:ℝ)+0.156-0.5 < -0.22 := by
  norm_num [b₀,max_def]

theorem rational_fine_grid_spread {z : Ledger.Point} (hz : Ledger.Domain z) :
    0.059-z.grid/100000 < -0.025 ∧
    (z.lam/100000+z.betaExp)/5=z.grid/100000 ∧
    z.betaExp+z.grid/100000+0.00193-z.loExp = -z.wExp-0.00027 := by
  have h₀ : (0.059:ℝ)-z.grid/100000 < -0.025 := by
    have H := (Ledger.all_bounds hz).grid.1
    linarith
  refine ⟨h₀,?_,?_⟩
  · unfold Ledger.Point.betaExp Ledger.Point.grid
    ring
  · have hId := z.beta_identity
    unfold Ledger.Point.betaExp Ledger.Point.loExp Ledger.Point.wExp
    linarith

end KAM.III
