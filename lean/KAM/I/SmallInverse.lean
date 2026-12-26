import KAM.I.BlockInverse

/-! The standard Diophantine estimate in the first assertion of Paper I,
Lemma "Two estimates for a difference inverse". -/
noncomputable section
namespace KAM.I.Strip

variable {τ ω γ ρ σ M : ℝ} {f : Seq}

theorem dioph.chord_pos (hd : dioph ω τ γ) (hg : 0 < γ) {k : ℤ} (hk : k ≠ 0) :
    0 < chord ω k :=
  pos_of_mul_pos_left (hg.trans_le (hd k hk)) (by positivity)

theorem dioph.separated (hd : dioph ω τ γ) (hτ : 0 ≤ τ) (hg : 0 < γ) (hs : 0 < σ) :
    Separated ω (2*τ) (1/σ) (2^τ * σ^(-τ) / γ) {k | k ≠ 0} := by
  intro j _ _ _ k hk hr
  have hj : 0 < (j:ℝ)+1 := by positivity
  have he : |(k:ℝ)|^τ ≤ 2^τ * σ^(-τ) * ((j:ℝ)+1)^τ := by
    apply (Real.rpow_le_rpow (abs_nonneg _) hr hτ).trans_eq
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hj.le (by positivity),
      one_div, Real.inv_rpow hs.le, Real.rpow_neg hs.le]
    ring
  rw [show 2*τ/2 = τ by ring, div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div hg]
  apply (hd k hk).trans
  rw [mul_comm (‖symbol _ _‖)]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

def diophCost (τ : ℝ) : ℝ := blockFactor (2*τ) 1 * 2^τ

theorem diophCost_pos (hτ : 0 ≤ τ) : 0 < diophCost τ :=
  mul_pos (blockFactor_pos (by positivity) zero_lt_one) (by positivity)

theorem dioph.inverse_bound (hd : dioph ω τ γ) (hτ : 0 ≤ τ) (hg : 0 < γ) (hs : 0 < σ)
    (hf : Energy ρ f M) (back : Bool) :
    Mem (ρ-σ) (inverse back ω f) ∧
    size (ρ-σ) (inverse back ω f) ≤ diophCost τ * σ^(-τ) / γ * M := by
  have hb := (hd.separated hτ hg hs).inverse_all (by positivity) zero_lt_one
    (by positivity) (by positivity) (by simp : 1 / (1/σ) ≤ σ) hf back
  apply And.intro hb.1 (hb.2.trans_eq _)
  unfold diophCost
  ring

theorem sup_inverse_open (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ω γ ρ σ M : ℝ} {f : Seq}, 0 < γ → dioph ω τ γ →
      0 < σ → σ < ρ → ρ ≤ 1 →
      (∀ r : ℝ, 0 ≤ r → r < ρ → Mem r f) →
      (∀ z : ℂ, |z.im| < ρ → ‖eval f z‖ ≤ M) →
      Mem (ρ-σ) (solvePlus ω f) ∧ size (ρ-σ) (solvePlus ω f) ≤ C * σ^(-τ) / γ * M ∧
      Mem (ρ-σ) (solveMinus ω f) ∧ size (ρ-σ) (solveMinus ω f) ≤ C * σ^(-τ) / γ * M := by
  refine ⟨diophCost τ, diophCost_pos hτ, ?_⟩
  intro ω γ ρ σ M f hg hd hs hρ _ hf hb
  have he := energy_open (hs.trans hρ) hf hb
  have hp := hd.inverse_bound hτ hg hs he false
  exact ⟨hp.1,hp.2, hd.inverse_bound hτ hg hs he true⟩

theorem sup_inverse (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ω γ ρ σ M : ℝ} {f : Seq}, 0 < γ → dioph ω τ γ →
      0 < σ → σ < ρ → ρ ≤ 1 → Mem ρ f →
      (∀ z : ℂ, |z.im| < ρ → ‖eval f z‖ ≤ M) →
      Mem (ρ-σ) (solvePlus ω f) ∧ size (ρ-σ) (solvePlus ω f) ≤ C * σ^(-τ) / γ * M ∧
      Mem (ρ-σ) (solveMinus ω f) ∧ size (ρ-σ) (solveMinus ω f) ≤ C * σ^(-τ) / γ * M := by
  obtain ⟨C,hC,h⟩ := sup_inverse_open τ hτ
  refine ⟨C,hC,?_⟩
  intro ω γ ρ σ M f hg hd hs hρ h1 hf hb
  exact h hg hd hs hρ h1 (fun _ _ hr => (hf.restrict hr.le).1) hb

end KAM.I.Strip
