import KAM.III.PairLoudNormalMap
import KAM.III.PairLoudStationaryUniform
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section
namespace KAM.III.History.LoudPhase
open KAM.III.History.Loud MeasureTheory Set

def pullAmplitude (v : ℝ → ℝ) (A : ℝ → ℂ) (x : ℝ) : ℂ := deriv v x • A (v x)

theorem normalMap_inverse_deriv {η : ℝ} {v : ℝ → ℝ}
    (hv : Differentiable ℝ v) (hm : Differentiable ℝ (normalMap η))
    (hR : Function.RightInverse v (normalMap η)) (x : ℝ) :
    deriv (normalMap η) (v x)*deriv v x=1 := by
  have H := (hm (v x)).hasDerivAt.comp x (hv x).hasDerivAt
  have hE : normalMap η ∘ v=id := funext hR
  rw [hE] at H
  exact H.unique (hasDerivAt_id x)

theorem normalMap_integral {η R : ℝ} {A : ℝ → ℂ} {v : ℝ → ℝ}
    (hv : Differentiable ℝ v) (hm : StrictMono (normalMap η))
    (hR : Function.RightInverse v (normalMap η))
    (hL : Function.LeftInverse v (normalMap η))
    (hS : ∀ x, A x ≠ 0 → |x| ≤ 1) :
    (∫ x, A x*quadraticWave R (stationaryCoordinate η 0 x)) =
      ∫ x, pullAmplitude v A x*quadraticWave R x := by
  have hvm : StrictMono v := by
    intro x y hxy
    by_contra! h
    have hh := hm.monotone h
    rw [hR,hR] at hh
    exact hxy.not_ge hh
  have hIm : v '' (univ : Set ℝ)=univ := Set.image_univ_of_surjective hL.surjective
  let g (x : ℝ) := A x*quadraticWave R (normalMap η x)
  have hCV := integral_image_eq_integral_deriv_smul_of_monotoneOn (f:=v)
    (f':=deriv v) (MeasurableSet.univ : MeasurableSet (univ : Set ℝ))
    (fun x _ => (hv x).hasDerivAt.hasDerivWithinAt) (hvm.monotone.monotoneOn _) g
  rw [hIm,setIntegral_univ,setIntegral_univ] at hCV
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (hCV.trans ?_)
  · by_cases hx : A x=0
    · simp [hx,g]
    · simp [g,normalMap_inner η x (hS x hx)]
  · apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp [g,pullAmplitude]
    rw [hR,mul_assoc]

end KAM.III.History.LoudPhase
