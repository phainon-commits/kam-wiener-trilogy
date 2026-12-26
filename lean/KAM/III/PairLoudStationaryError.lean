import KAM.III.PairLoudGaussian
import KAM.III.PositiveFourier
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace KAM.III.History.LoudPhase
open KAM.I.Strip KAM.II.Packet MeasureTheory

def quadraticWave (R x : ℝ) : ℂ := waveR (R*x^2/2)

theorem quadraticWave_deriv (R x : ℝ) :
    HasDerivAt (quadraticWave R) (mode 1*(R*x:ℝ)*quadraticWave R x) x := by
  have hx : HasDerivAt (fun y : ℝ => R*y^2/2) (R*x) x := by
    have hh : HasDerivAt (fun y : ℝ => R*y^2/2) (R*(2*x)/2) x := by
      simpa only [id_eq,Pi.pow_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,mul_one] using!
        (((hasDerivAt_id x).pow 2).const_mul R).div_const 2
    rw [show R*(2*x)/2=R*x by ring] at hh
    exact hh
  exact waveR_deriv hx

theorem quadraticWave_norm (R x : ℝ) : ‖quadraticWave R x‖=1 := waveR_norm _

theorem mul_quadraticWave_integrable {f : ℝ → ℂ} (hf : Integrable f) (R : ℝ) :
    Integrable (fun x => f x*quadraticWave R x) := by
  have hc : Continuous (quadraticWave R) := (wave_continuous 1).comp (by fun_prop)
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  exact ae_of_all _ (fun x => by rw [norm_mul,quadraticWave_norm,mul_one])

theorem quadratic_stationary_error {R : ℝ} {A B B' : ℝ → ℂ} (hR : 0 < R)
    (hB : Integrable B) (hB' : Integrable B')
    (hder : ∀ x, HasDerivAt B (B' x) x)
    (hA : Integrable A)
    (he : ∀ x, A x-A 0*(Real.exp (-x^2):ℂ)=(x:ℂ)*B x) :
    ‖(∫ x, A x*quadraticWave R x)-A 0*(∫ x, gaussianPhase R x)‖ ≤
      (∫ x, ‖B' x‖)/(unitSlope*R) := by
  let V := quadraticWave R
  let c : ℂ := mode 1*(R:ℂ)
  let G : ℝ → ℂ := fun x => (A x*V x)-A 0*gaussianPhase R x
  have hG : Integrable G := (mul_quadraticWave_integrable hA R).sub
    ((gaussianPhase_integrable R).const_mul _)
  have hg (x : ℝ) : G x = (x:ℂ)*B x*V x := by
    unfold G
    rw [gaussianPhase_factor]
    change A x*V x-A 0*((Real.exp (-x^2):ℂ)*V x)=_
    rw [← mul_assoc,← sub_mul,he]
  have hD (x : ℝ) : HasDerivAt (fun t => B t*V t)
      (B' x*V x+c*G x) x := by
    have H := (hder x).mul (quadraticWave_deriv R x)
    have hEq : B' x*V x+B x*(mode 1*(R*x:ℝ)*V x)=B' x*V x+c*G x := by
      rw [hg]
      unfold c
      push_cast
      ring
    rw [← hEq]
    exact H
  have h₁ := mul_quadraticWave_integrable hB' R
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hD
    (h₁.add (hG.const_mul c)) (mul_quadraticWave_integrable hB R)
  rw [integral_add h₁ (hG.const_mul c),integral_const_mul] at hzero
  have hnormc : ‖c‖=unitSlope*R := by
    simp [c,unitSlope,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  have hc : 0 < ‖c‖ := by rw [hnormc]; exact mul_pos (zero_lt_one.trans_le Positive.unitSlope_one) hR
  rw [← integral_const_mul,← integral_sub (mul_quadraticWave_integrable hA R)
    ((gaussianPhase_integrable R).const_mul _)]
  change ‖∫ x, G x‖ ≤ _
  apply (le_div_iff₀ (by rwa [← hnormc])).mpr
  have hnorm := norm_integral_le_integral_norm (μ:=volume) (fun x => B' x*V x)
  have hEq : c*(∫ x, G x)=-(∫ x, B' x*V x) := eq_neg_of_add_eq_zero_right hzero
  rw [← hnormc,mul_comm,← norm_mul,hEq,norm_neg]
  simpa only [norm_mul,quadraticWave_norm,mul_one,V] using hnorm

end KAM.III.History.LoudPhase
