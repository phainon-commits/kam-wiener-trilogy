import KAM.I.NewtonStep

/-! Turning a uniform bound for each inverse into the constants for a full step. -/
noncomputable section
namespace KAM.I.Newton
open Strip

/-- All inversions here are the explicit Fourier formulas. -/
def SingleCost (ω σ J : ℝ) : Prop :=
  ∀ {ρ M : ℝ} {f : Strip.Seq}, σ < ρ → ρ ≤ 1 → Mem ρ f → SupBound ρ M f →
    size (ρ-σ) (solvePlus ω f) ≤ J*M ∧ size (ρ-σ) (solveMinus ω f) ≤ J*M

theorem costs_of_single {ω ρ σ J : ℝ}
    (hs : 0 < σ) (hw : 2 * σ < ρ) (hρ : ρ ≤ 1)
    (hj : 0 ≤ J) (hb : SingleCost ω σ J) :
    Costs ω ρ σ J := by
  refine ⟨hj, ?_, ?_⟩
  · intro f M hf hm
    exact (hb (by linarith) hρ hf hm).2
  · intro f hf
    exact (hb (by linarith) (by linarith) hf
      (fun z hz => hf.eval_bound hz.le)).1

def scale (τ C σ : ℝ) := C * σ^(-τ)

theorem scale_pos {τ C σ : ℝ} (hc : 0 < C) (hs : 0 < σ) :
    0 < scale τ C σ := by unfold scale; positivity

theorem scaled_step {ω τ γ C r σ e : ℝ} {F u : Strip.Seq}
    (hτ : 0 ≤ τ) (hg : 0 < γ) (hd : dioph ω τ γ) (hc : 0 < C)
    (hcost : ∀ δ : ℝ, 0 < δ → SingleCost ω δ (scale τ C δ))
    (hF : Force F) (hr : 0 ≤ r) (hs : 0 < σ) (hρ : inputWidth r σ ≤ 1)
    (h : Approx ω (inputWidth r σ) e F u)
    (hsmall : 40 * (scale τ C σ)^2 * e ≤ σ) :
    ∃ U, Trace ω r σ F u U ∧ U 0 = 0 ∧ Mem r U ∧ Mem r (D U) ∧
      size r (U-u) ≤ 120 * (scale τ C σ)^2 * e ∧
      size r (D U - D u) ≤ σ⁻¹ * (120 * (scale τ C σ)^2 * e) ∧
      (∀ V, Costs ω (inputWidth r σ) σ V → size r (U-u) ≤ 120 * V^2 * e) ∧
      ∀ z ∈ tube r, ‖Flux.defect (ω:ℂ) (eval F) (lift U) z‖ ≤
        16040 * σ⁻¹ * (scale τ C σ)^2 * e^2 := by
  have hw : 2*σ < inputWidth r σ := by rw [inputWidth_eq]; linarith
  have ht := costs_of_single hs hw hρ (scale_pos hc hs).le (hcost σ hs)
  obtain ⟨U,htrace,h₁,h₂,h₃,h₄,h₅⟩ := step hr hs hτ hg hd hF h ht hsmall
  exact ⟨U,htrace,h₁,h₂,h₃,(h₄ _ ht).1,(h₄ _ ht).2,fun V hV => (h₄ V hV).1,h₅⟩

end KAM.I.Newton
