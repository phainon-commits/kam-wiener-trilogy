import KAM.III.PairLoudStationaryError
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

noncomputable section
namespace KAM.III.History.LoudPhase
open Filter Set MeasureTheory

def dividedProfile (A' : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..1, A' (t*x)

def dividedProfileDeriv (A'' : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..1, t • A'' (t*x)

theorem dividedProfile_eq {A A' : ℝ → ℂ} (hd : ∀ x, HasDerivAt A (A' x) x)
    (hC : Continuous A') (x : ℝ) :
    (x:ℂ)*dividedProfile A' x=A x-A 0 := by
  have hder (t : ℝ) : HasDerivAt (fun u => A (u*x)) (x • A' (t*x)) t := by
    have hline : HasDerivAt (fun u : ℝ => u*x) x t := by
      simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const x)
    simpa only [Function.comp_apply] using! (hd (t*x)).scomp t hline
  have hc : Continuous (fun t : ℝ => x • A' (t*x)) := by fun_prop
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun t _ => hder t) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul] at hI
  simpa only [dividedProfile,Complex.real_smul,one_mul,zero_mul] using hI

theorem dividedProfile_differentiable {A' A'' : ℝ → ℂ} (hd : ∀ x, HasDerivAt A' (A'' x) x)
    (hC : Continuous A'') {M : ℝ} (hM : ∀ x, ‖A'' x‖ ≤ M) (x : ℝ) :
    HasDerivAt (dividedProfile A') (dividedProfileDeriv A'' x) x := by
  have hA (x : ℝ) : Continuous (fun t : ℝ => A' (t*x)) :=
    (show Differentiable ℝ A' from fun x => (hd x).differentiableAt).continuous.comp
      (continuous_id.mul continuous_const)
  have hAc : Continuous (fun t : ℝ => t • A'' (t*x)) :=
    continuous_id.smul (hC.comp (continuous_id.mul continuous_const))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun x t : ℝ => A' (t*x)) (F':=fun x t : ℝ => t • A'' (t*x))
    (bound:=fun _ : ℝ => M) (s:=Set.univ)
    Filter.univ_mem (Eventually.of_forall (fun x => (hA x).aestronglyMeasurable))
    ((hA x).intervalIntegrable _ _) hAc.aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) ?_).2
  · exact ae_of_all _ (fun t ht x _ => by
      have ht' : t ∈ Set.Ioc (0:ℝ) 1 := by simpa using ht
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht'.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht'.2).trans (hM _))
  · exact ae_of_all _ (fun t _ y _ => by
      have hline : HasDerivAt (fun x : ℝ => t*x) t y := by
        simpa only [id_eq,mul_one] using ((hasDerivAt_id y).const_mul t)
      simpa only [Function.comp_apply] using! (hd (t*y)).scomp y hline)

end KAM.III.History.LoudPhase
