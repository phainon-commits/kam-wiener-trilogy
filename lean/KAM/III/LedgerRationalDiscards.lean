import KAM.III.LedgerRationalEnergy

noncomputable section
namespace KAM.III

theorem paper_ungrouped_discard_cost {P w C E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ : ℝ}
    (hP : 1 ≤ P) (hC : 0 ≤ C) (hw : w ≤ 0.00958)
    (h₁ : E₁ ≤ C*P^(-(0.47:ℝ)))
    (h₂ : E₂ ≤ C*P^(-w-0.034))
    (h₃ : E₃ ≤ C*P^(-(0.06:ℝ)))
    (h₄ : E₄ ≤ C*P^(-w-0.104))
    (h₅ : E₅ ≤ C*P^(-w-0.00020))
    (h₆ : E₆ ≤ C*P^(-w-0.00012))
    (h₇ : E₇ ≤ C*P^(-(0.22:ℝ)))
    (h₈ : E₈ ≤ C*P^(-(0.29:ℝ))) :
    E₁+E₂+E₃+E₄+E₅+E₆+E₇+E₈ ≤ 8*C*P^(-w-0.00012) := by
  have aux (t : ℝ) (ht : t ≤ -w-0.00012) : C*P^t ≤ C*P^(-w-0.00012) :=
    mul_le_mul_of_nonneg_left (pow_order hP ht) hC
  linarith only [h₁.trans (aux _ (by linarith)), h₂.trans (aux _ (by linarith)),
    h₃.trans (aux _ (by linarith)), h₄.trans (aux _ (by linarith)),
    h₅.trans (aux _ (by linarith)),h₆,h₇.trans (aux _ (by linarith)),h₈.trans (aux _ (by linarith))]

end KAM.III
