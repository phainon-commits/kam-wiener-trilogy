import KAM.III.PairLoudDividedProfile
import Mathlib.Analysis.Calculus.FDeriv.Measurable

noncomputable section
namespace KAM.III.History.LoudPhase
open Set MeasureTheory

theorem dividedProfile_L1 {F F' F'' : ℝ → ℂ} {M₁ M₂ : ℝ}
    (hF₀ : F 0=0) (hF : Integrable F) (hF' : Integrable F')
    (h₁ : ∀ x, HasDerivAt F (F' x) x)
    (h₂ : ∀ x, HasDerivAt F' (F'' x) x)
    (hC₂ : Continuous F'') (hM₁ : ∀ x, ‖F' x‖ ≤ M₁) (hM₂ : ∀ x, ‖F'' x‖ ≤ M₂) :
    let B := dividedProfile F'
    let B' := dividedProfileDeriv F''
    Integrable B ∧ Integrable B' ∧ (∀ x, HasDerivAt B (B' x) x) ∧
      (∀ x : ℝ, (x:ℂ)*B x=F x) ∧
      (∫ x, ‖B' x‖) ≤ 2*M₂+(∫ x, ‖F x‖)+(∫ x, ‖F' x‖) := by
  intro B B'
  have hC₁ : Continuous F' := continuous_iff_continuousAt.mpr fun x => (h₂ x).continuousAt
  have hd := dividedProfile_differentiable h₂ hC₂ hM₂
  change ∀ x, HasDerivAt B (B' x) x at hd
  have he (x : ℝ) : (x:ℂ)*B x=F x := by rw [dividedProfile_eq h₁ hC₁,hF₀,sub_zero]
  have hdep (x : ℝ) : B x+(x:ℂ)*B' x=F' x := by
    have hx := (KAM.II.Packet.ofReal_deriv (hasDerivAt_id x)).mul (hd x)
    have hp : HasDerivAt F ((1:ℂ)*B x+(x:ℂ)*B' x) x := by
      rw [← funext he]
      exact hx
    simpa only [one_mul] using hp.unique (h₁ x)
  have hBd (x : ℝ) : ‖B x‖ ≤ M₁ := by
    change ‖∫ t in (0:ℝ)..1, F' (t*x)‖ ≤ M₁
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=1) (C:=M₁) (fun _ _ => hM₁ _)
  have hB'd (x : ℝ) : ‖B' x‖ ≤ M₂ := by
    change ‖∫ t in (0:ℝ)..1, t • F'' (t*x)‖ ≤ M₂
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=1) (C:=M₂) (fun t ht => ?_)) (by simp)
    have h : t ∈ Ioc (0:ℝ) 1 := by simpa using ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans (hM₂ _)
  have hfar (x : ℝ) (hx : x ∉ Icc (-1:ℝ) 1) : ‖B x‖ ≤ ‖F x‖ ∧ ‖B' x‖ ≤ ‖F x‖+‖F' x‖ := by
    have habs : 1 ≤ |x| := le_of_not_ge fun hh => hx (abs_le.mp hh)
    have hNorm : 1 ≤ ‖(x:ℂ)‖ := by simpa only [Complex.norm_real,Real.norm_eq_abs] using habs
    have hB₀ := mul_le_mul_of_nonneg_right hNorm (norm_nonneg (B x))
    rw [one_mul,← norm_mul,he] at hB₀
    have hB₁ := mul_le_mul_of_nonneg_right hNorm (norm_nonneg (B' x))
    rw [one_mul,← norm_mul,show (x:ℂ)*B' x=F' x-B x by rw [← hdep]; ring] at hB₁
    exact ⟨hB₀,hB₁.trans ((norm_sub_le ..).trans (by linarith only [hB₀]))⟩
  let K : Set ℝ := Icc (-1:ℝ) 1
  have hK : MeasurableSet K := measurableSet_Icc
  have hI (D : ℝ) : Integrable (K.indicator (fun _ => D)) := by
    rw [integrable_indicator_iff hK]
    exact integrableOn_const (measure_Icc_lt_top.ne)
  have hi : Continuous B := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hi' : Measurable B' := by
    rw [show B'=deriv B from funext fun x => (hd x).deriv.symm]
    exact measurable_deriv B
  have hMb : ∀ x, ‖B x‖ ≤ K.indicator (fun _ => M₁) x+‖F x‖ := by
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact (hBd x).trans (le_add_of_nonneg_right (norm_nonneg _))
    · simpa [indicator_of_notMem hx] using (hfar x hx).1
  have hMb' : ∀ x, ‖B' x‖ ≤ K.indicator (fun _ => M₂) x+‖F x‖+‖F' x‖ := by
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact ((hB'd x).trans (le_add_of_nonneg_right (norm_nonneg _))).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    · simpa [indicator_of_notMem hx] using (hfar x hx).2
  have hInt := ((hI M₁).add hF.norm).mono' hi.aestronglyMeasurable (ae_of_all _ hMb)
  have hInt' := (((hI M₂).add hF.norm).add hF'.norm).mono' hi'.aestronglyMeasurable (ae_of_all _ hMb')
  refine ⟨hInt,hInt',hd,he,?_⟩
  have H := integral_mono hInt'.norm (((hI M₂).add hF.norm).add hF'.norm) hMb'
  change (∫ x, ‖B' x‖) ≤ ∫ x, (K.indicator (fun _ => M₂) x+‖F x‖)+‖F' x‖ at H
  have hAdd := integral_add ((hI M₂).add hF.norm) hF'.norm
  have hAdd' := integral_add (hI M₂) hF.norm
  simp only [Pi.add_apply] at hAdd hAdd'
  rw [hAdd,hAdd',integral_indicator hK,setIntegral_const] at H
  have hVol : (volume : Measure ℝ).real K=2 := by unfold Measure.real K; rw [Real.volume_Icc]; norm_num
  rw [hVol,smul_eq_mul] at H
  exact H

end KAM.III.History.LoudPhase
