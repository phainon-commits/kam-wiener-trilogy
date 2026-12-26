import KAM.I.JetFourier
import KAM.I.JetMean
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.MeanValue

/-! Passing from a real symmetric Fourier series to real lift identities. -/
noncomputable section
namespace KAM.I.Strip
open MeasureTheory
variable {ρ : ℝ} {f u : Seq}

def value (f : Seq) (x : ℝ) : ℝ := (eval f x).re

def lift (u : Seq) (x : ℝ) := x + value u x

theorem value_periodic (f : Seq) : Function.Periodic (value f) 1 := by
  intro x
  simp only [value,eval,Complex.ofReal_add,Complex.ofReal_one,wave_translate,wave_one,mul_one]

theorem Mem.value_cont (hf : Mem ρ f) (hp : 0 ≤ ρ) : Continuous (value f) :=
  Complex.continuous_re.comp (hf.continuous_eval hp)

theorem Mem.value_deriv (hf : Mem ρ f) (hp : 0 < ρ) (x : ℝ) :
    HasDerivAt (value f) (value (Coeff.diagonal mode f) x) x :=
  (hf.hasDeriv (z := x) (by simpa using hp)).real_of_complex

theorem Mem.value_integral (hf : Mem ρ f) (hp : 0 ≤ ρ) (hr : RealSeq f) :
    ((∫ x in (0:ℝ)..1, value f x) : ℝ) = (f 0).re := by
  have he : Complex.ofReal (∫ x in (0:ℝ)..1, value f x) = f 0 := by
    rw [← hf.integral_eval hp, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, ← integral_complex_ofReal]
    simp only [value,hr.eval_real]
  simpa only [Complex.ofReal_re] using congrArg Complex.re he

theorem Mem.lift_strict (hu : Mem ρ u) (hp : 0 < ρ)
    (hd : Mem ρ (Coeff.diagonal mode u)) (hs : size ρ (Coeff.diagonal mode u) ≤ 1/2) :
    StrictMono (lift u) := by
  intro x y hxy
  have h := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (hu.value_deriv hp w).hasDerivWithinAt)
    (fun w _ => show ‖value (Coeff.diagonal mode u) w‖ ≤ 1/2 from by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans
        ((hd.eval_bound (z := w) (by simpa using hp.le)).trans hs))
    (Set.left_mem_Icc.mpr hxy.le) (Set.right_mem_Icc.mpr hxy.le)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hxy)] at h
  unfold lift
  linarith [(abs_le.mp h).1]

theorem Mem.lift_solution (hu : Mem ρ u) (hp : 0 ≤ ρ) (hr : RealSeq u) (hz : u 0 = 0)
    {ω : ℝ} (he : ∀ x, value f (lift u x) = value u (x+ω)+value u (x-ω)-2*value u x) :
    KAM.I.LiftSolution ω (value f) (lift u) := by
  refine ⟨continuous_id.add (hu.value_cont hp),?_,?_,?_⟩
  · intro x
    unfold lift
    rw [value_periodic u x]
    ring
  · intro x
    rw [he]
    unfold lift
    ring
  · simp only [lift,add_sub_cancel_left,hu.value_integral hp hr,hz,Complex.zero_re]

theorem Mem.force_zero (hu : Mem ρ u) (hp : 0 < ρ) (hd : Mem ρ (Coeff.diagonal mode u))
    {σ : ℝ} (hf : Mem σ f) (hq : 0 ≤ σ) (hr : RealSeq f)
    {ω : ℝ} (he : ∀ x, value f (lift u x) = value u (x+ω)+value u (x-ω)-2*value u x) :
    f 0 = 0 := by
  have hm := KAM.I.Jet.force_mean ω (hu.value_cont hp.le) (hd.value_cont hp.le)
    (value_periodic _) (value_periodic _) (hu.value_deriv hp)
    (hf.value_cont hq) (value_periodic _) he
  rw [hf.value_integral hq hr] at hm
  have hreal := hr 0
  rw [neg_zero] at hreal
  obtain ⟨r,heq⟩ := Complex.conj_eq_iff_real.mp hreal.symm
  rw [heq, Complex.ofReal_re] at hm
  rw [heq,hm,Complex.ofReal_zero]

end KAM.I.Strip
