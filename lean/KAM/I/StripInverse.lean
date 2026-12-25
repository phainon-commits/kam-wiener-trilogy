import KAM.I.StripLoss

/-! Cohomological inverses in analytic Wiener norm. -/
noncomputable section
namespace KAM.I.Strip

open KAM.I.Coeff

variable {ρ σ : ℝ} {f m : Seq}

theorem Mem.inverse_bound {C : ℝ} (hf : Mem ρ f) (hc : 0 ≤ C)
    (hm : ∀ k ≠ 0, m k ≠ 0) (hb : ∀ k ≠ 0, ‖m k‖⁻¹ ≤ C * weight σ k) :
    let u := invertOffZero m f
    Mem (ρ-σ) u ∧ size (ρ-σ) u ≤ C * size ρ f ∧
      Coeff.diagonal m u = removeMean f ∧ u 0 = 0 := by
  have h (k : ℤ) : ‖if k = 0 then (0:ℂ) else (m k)⁻¹‖ ≤ C * weight σ k := by
    split
    · rw [norm_zero]
      exact mul_nonneg hc (weight_pos _ _).le
    · rw [norm_inv]
      exact hb k ‹k ≠ 0›
  have ht := hf.multiplier (m := fun k => if k = 0 then 0 else (m k)⁻¹) h
  exact ⟨ht.1, ht.2, diagonal_invertOffZero m hm f, by simp [invertOffZero]⟩

theorem Mem.diophantine {τ γ : ℝ} (hf : Mem ρ f) (hs : 0 < σ) (hτ : 0 ≤ τ)
    (hg : 0 < γ) (hd : ∀ k ≠ 0, γ ≤ ‖m k‖ * |(k:ℝ)| ^ τ) :
    let u := invertOffZero m f
    Mem (ρ-σ) u ∧ size (ρ-σ) u ≤ (rate τ σ / γ) * size ρ f ∧
      Coeff.diagonal m u = removeMean f ∧ u 0 = 0 := by
  have hm (k) (hk : k ≠ 0) : m k ≠ 0 := by
    intro h
    have ht := hd k hk
    rw [h, norm_zero, zero_mul] at ht
    exact hg.not_ge ht
  refine hf.inverse_bound (by unfold rate; positivity) hm ?_
  intro k hk
  have ht : ‖m k‖⁻¹ ≤ |(k:ℝ)| ^ τ / γ := by
    rw [← one_div, div_le_div_iff₀ (norm_pos_iff.mpr (hm k hk)) hg, one_mul, mul_comm]
    exact hd k hk
  rw [div_mul_eq_mul_div]
  exact ht.trans (div_le_div_of_nonneg_right (power_loss hτ hs k) hg.le)

def refined (V a b T σ : ℝ) : ℝ :=
  Real.sqrt (V * (rate a (σ + σ) + T * rate (a-b) (σ + σ)))

/-- In the two-term majorant, T may be set to t^(-b).
This includes a=b, since Real.rpow takes 0^0=1. -/
theorem Mem.refined_inverse {V a b T : ℝ} (hf : Mem ρ f) (hs : 0 < σ)
    (hV : 0 ≤ V) (hb : 0 ≤ b) (ha : b ≤ a) (hT : 0 ≤ T)
    (hm : ∀ k ≠ 0, m k ≠ 0)
    (hd : ∀ k ≠ 0, (‖m k‖⁻¹)^2 ≤ V * (|(k:ℝ)| ^ a + T * |(k:ℝ)| ^ (a-b))) :
    let u := invertOffZero m f
    Mem (ρ-σ) u ∧ size (ρ-σ) u ≤ refined V a b T σ * size ρ f ∧
      Coeff.diagonal m u = removeMean f ∧ u 0 = 0 := by
  have hr : 0 ≤ refined V a b T σ := Real.sqrt_nonneg _
  refine hf.inverse_bound hr hm ?_
  intro k hk
  apply le_of_sq_le_sq _ (mul_nonneg hr (weight_pos σ k).le)
  refine (hd k hk).trans ?_
  have ht := add_le_add (power_loss (hb.trans ha) (add_pos hs hs) k)
    (mul_le_mul_of_nonneg_left (power_loss (sub_nonneg.mpr ha) (add_pos hs hs) k) hT)
  have hnn : 0 ≤ V * (rate a (σ+σ) + T * rate (a-b) (σ+σ)) := by
    have h₁ := hb.trans ha
    have h₂ := sub_nonneg.mpr ha
    unfold rate
    positivity
  refine (mul_le_mul_of_nonneg_left ht hV).trans_eq ?_
  unfold refined
  rw [mul_pow, Real.sq_sqrt hnn, weight_split]
  ring

end KAM.I.Strip
