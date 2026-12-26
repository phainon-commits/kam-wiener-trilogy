import KAM.III.PairLoudGaussianLocal

noncomputable section
namespace KAM.III.History.LoudPhase
open MeasureTheory

/-- Uniform stationary bound from bounds on the amplitude and its first two derivatives. -/
theorem stationary_of_budgets {A A' A'' : ℝ → ℂ} {R a M N : ℝ}
    (hR : 1 ≤ R) (ha : a ≤ ‖A 0‖)
    (hA : Integrable A) (hA' : Integrable A')
    (h₁ : ∀ x, HasDerivAt A (A' x) x) (h₂ : ∀ x, HasDerivAt A' (A'' x) x)
    (hC : Continuous A'') (hM : ‖A 0‖ ≤ M)
    (hM₁ : ∀ x, ‖A' x‖ ≤ M) (hM₂ : ∀ x, ‖A'' x‖ ≤ M)
    (hN : (∫ x, ‖A x‖) + (∫ x, ‖A' x‖) ≤ N)
    (hlarge : 4*(14*M+N+M*((∫ x, ‖gaussianBump x‖)+(∫ x, ‖gaussianBumpD x‖))) ≤
      a*Real.sqrt R) :
    a/(4*Real.sqrt R) ≤ ‖∫ x, A x*quadraticWave R x‖ := by
  let F x := A x-A 0*gaussianBump x
  let F' x := A' x-A 0*gaussianBumpD x
  let F'' x := A'' x-A 0*gaussianBumpDD x
  have hF : Integrable F := hA.sub (gaussianBump_integrable.const_mul _)
  have hF' : Integrable F' := hA'.sub (gaussianBumpD_integrable.const_mul _)
  have hF₀ : F 0=0 := by simp [F,gaussianBump]
  have hder₁ x : HasDerivAt F (F' x) x :=
    (h₁ x).sub ((gaussianBump_deriv x).const_mul _)
  have hder₂ x : HasDerivAt F' (F'' x) x :=
    (h₂ x).sub ((gaussianBump_second x).const_mul _)
  have hg : Continuous gaussianBump := continuous_iff_continuousAt.mpr fun x =>
    (gaussianBump_deriv x).continuousAt
  have hid : Continuous (fun x : ℝ => (x:ℂ)) := Complex.continuous_ofReal
  have hG₂ : Continuous gaussianBumpDD := ((continuous_const.mul (hid.pow 2)).sub continuous_const).mul hg
  have hF₂ : Continuous F'' := hC.sub (continuous_const.mul hG₂)
  have hFM₁ x : ‖F' x‖ ≤ 3*M := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have hh := mul_le_mul hM (gaussianBump_bounds x).2.1 (norm_nonneg _) ((norm_nonneg _).trans hM)
    linarith [hM₁ x]
  have hFM₂ x : ‖F'' x‖ ≤ 7*M := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have hh := mul_le_mul hM (gaussianBump_bounds x).2.2 (norm_nonneg _) ((norm_nonneg _).trans hM)
    linarith [hM₂ x]
  have hAux {C G : ℝ → ℂ} (hC : Integrable C) (hG : Integrable G) :
      (∫ x, ‖C x-A 0*G x‖) ≤ (∫ x, ‖C x‖) + M*(∫ x, ‖G x‖) := by
    have hbd (x : ℝ) : ‖C x-A 0*G x‖ ≤ ‖C x‖+M*‖G x‖ := by
      refine (norm_sub_le ..).trans (add_le_add le_rfl ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)
    have h := integral_mono (hC.sub (hG.const_mul _)).norm
      (hC.norm.add (hG.norm.const_mul M)) hbd
    change _ ≤ (∫ x, ‖C x‖+M*‖G x‖) at h
    rw [integral_add hC.norm (hG.norm.const_mul M),integral_const_mul] at h
    exact h
  have hFN := hAux hA gaussianBump_integrable
  have hFN' := hAux hA' gaussianBumpD_integrable
  change (∫ x, ‖F x‖) ≤ _ at hFN
  change (∫ x, ‖F' x‖) ≤ _ at hFN'
  obtain ⟨hB,hB',hder,he,hD⟩ := dividedProfile_L1 hF₀ hF hF' hder₁ hder₂ hF₂ hFM₁ hFM₂
  apply quadratic_stationary_lower hR ha hB hB' hder hA
    (fun x => (he x).symm) _ hlarge
  linarith only [hFN,hFN',hN,hD,mul_add M (∫ x, ‖gaussianBump x‖) (∫ x, ‖gaussianBumpD x‖)]

end KAM.III.History.LoudPhase
