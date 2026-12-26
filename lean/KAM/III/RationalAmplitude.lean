import KAM.III.RationalFineCutoff
import KAM.III.SignedCorrelation

noncomputable section
namespace KAM.III
open Set KAM.I KAM.I.Strip MeasureTheory intervalIntegral

def rationalAmplitude (a g : ℝ → ℝ) (z : ℝ) : ℂ := (a z:ℂ)*KAM.II.Packet.waveR (g z)

def rationalAmplitudeDeriv (a a' g g' : ℝ → ℝ) (z : ℝ) : ℂ :=
  (a' z:ℂ)*KAM.II.Packet.waveR (g z)+
    (a z:ℂ)*(mode 1*(g' z:ℂ)*KAM.II.Packet.waveR (g z))

theorem rationalAmplitude_hasDeriv {a a' g g' : ℝ → ℝ} {z : ℝ}
    (ha : HasDerivAt a (a' z) z) (hg : HasDerivAt g (g' z) z) :
    HasDerivAt (rationalAmplitude a g) (rationalAmplitudeDeriv a a' g g' z) z :=
  ha.ofReal_comp.mul (KAM.II.Packet.waveR_deriv hg)

theorem rationalAmplitude_norm (a g : ℝ → ℝ) (z : ℝ) : ‖rationalAmplitude a g z‖=|a z| := by
  rw [rationalAmplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs,KAM.II.Packet.waveR_norm,mul_one]

theorem rationalAmplitude_deriv_norm {a a' g g' : ℝ → ℝ} {z : ℝ} {E : ℝ}
    (ha : |a z| ≤ 1) (hg : |g' z| ≤ E) :
    ‖rationalAmplitudeDeriv a a' g g' z‖ ≤ |a' z| + ‖mode 1‖*E := by
  unfold rationalAmplitudeDeriv
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,KAM.II.Packet.waveR_norm,mul_one]
  exact add_le_add le_rfl
    ((mul_le_of_le_one_left (by positivity) ha).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _)))

theorem rationalAmplitude_integrated_deriv {a a' g g' : ℝ → ℝ} {l r E V : ℝ}
    (hlr : l ≤ r) (ha : ∀ z ∈ Icc l r, |a z| ≤ 1) (hg : ∀ z ∈ Icc l r, |g' z| ≤ E)
    (hc : Continuous (rationalAmplitudeDeriv a a' g g'))
    (ha' : Continuous a') (hV : (∫ z in l..r, |a' z|) ≤ V) :
    (∫ z in l..r, ‖rationalAmplitudeDeriv a a' g g' z‖) ≤
      V+(r-l)*(‖mode 1‖*E) := by
  have H := intervalIntegral.integral_mono_on hlr (hc.norm.intervalIntegrable (μ := volume) _ _)
    ((ha'.abs.add continuous_const).intervalIntegrable _ _)
    (fun z hz => rationalAmplitude_deriv_norm (g := g) (a' := a') (ha z hz) (hg z hz))
  refine H.trans ?_
  change (∫ z in l..r, |a' z|+‖mode 1‖*E) ≤ _
  rw [intervalIntegral.integral_add (ha'.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul]
  exact add_le_add hV le_rfl

theorem rational_phase_factor_removal {a : ℂ} {f e E : ℝ}
    (ha : ‖a‖ ≤ 1) (he : |e| ≤ E) :
    ‖a*signedWave (f+e)-a*signedWave f‖ ≤ KAM.II.Packet.unitSlope*E := by
  have H := Positive.waveR_lipschitz f (f+e)
  change ‖signedWave (f+e)-signedWave f‖ ≤ _ at H
  rw [add_sub_cancel_left] at H
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans
    (H.trans (mul_le_mul_of_nonneg_left he (norm_nonneg _)))

end KAM.III
