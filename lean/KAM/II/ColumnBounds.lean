import KAM.II.ColumnCost

/-! One constant for each and cmp in the column comparisons. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {N : ℕ} {g : X} {z : ℂ}

namespace Window
variable (w : Window ω N)

theorem columns (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, 0 < L → ∀ f g : X, ‖f‖ ≤ Shell.small τ C r →
      proj L f = f → ‖g‖ ≤ Shell.small τ C r → proj L g = g →
      ∀ z : ℂ, ∀ hz : ‖z‖ = 1,
      let v := column ω r s f (cosine L z hz)
      let u := column ω r s g (cosine L z hz)
      let ρ := (1/64:ℝ)/L
      Mem ρ (Jet.unpack s v) ∧ size ρ (Jet.unpack s v) ≤
        B * (L:ℝ)^(-r) * w.budget τ (r-s) L ∧
      ‖v‖ ≤ B * (L:ℝ)^(-(r-s)) * w.budget τ (r-s) L ∧
      ‖v-u‖ ≤ B * (L:ℝ)^(-(r-s)) * w.budget τ (r-s) L * L *
        size ρ (axis ω r s f - axis ω r s g) := by
  refine ⟨_,columnFactor_pos r s γ,?_⟩
  intro L hL f g hf hp hg hq z hz
  obtain ⟨hm,ht⟩ := w.strip_each a h hL hf hp hz
  have hb := w.budget_pos a (show (0:ℝ) < L by positivity)
  have ht' := size_nonneg ((1/64:ℝ)/L) (axis ω r s f - axis ω r s g)
  dsimp only
  refine ⟨hm,ht.trans ?_,(w.weighted_each a h hL hf hp hz).trans ?_,
    (w.weighted_gap a h hL hf hp hg hq hz).trans ?_⟩
  · gcongr
    exact le_max_of_le_right (le_max_left _ _)
  · gcongr
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · gcongr
    exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

end Window
end KAM.II
