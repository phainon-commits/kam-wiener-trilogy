import KAM.I.SmoothScale
import KAM.I.FourierRebuild

/-! A smooth invariant curve on a uniform open interval of the real
parameter. Analyticity of the given force is more than is needed.
The last corollary uses the hypotheses of the Lean Eval KAM problem. -/
namespace KAM.I
open Strip Smooth Shell
open scoped ContDiff

theorem smooth_invariant_curve (α : ℝ) (hd : Smooth.Diophantine α)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1)
    (hz : ∫ x in (0:ℝ)..1, f x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, |c| < δ →
      ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ StrictMono q ∧
        Function.Periodic (fun t => q t - t) 1 ∧
        ∀ t : ℝ, q (t+α) - 2*q t + q (t-α) = c * f (q t) := by
  obtain ⟨a,ha,h₀,hm,he⟩ := real_modes hf hp hz
  obtain ⟨δ,hδ,h⟩ := smooth_branch hd ha h₀ hm
  refine ⟨δ,hδ,fun c hc => ?_⟩
  obtain ⟨q,hq,hmono,hsol⟩ := h c hc
  refine ⟨q,hq,hmono,hsol.periodic,fun t => ?_⟩
  have hh := hsol.eqn t
  rw [realForce,eval_scale,he,← Complex.ofReal_mul,Complex.ofReal_re] at hh
  linarith

/-- Real-analytic, periodic forcing of zero mean. The extra nonconstancy
hypothesis is included for statement compatibility and is unnecessary. -/
theorem kam_invariant_curve (α : ℝ) (hd : Smooth.Diophantine α)
    (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f Set.univ) (hp : Function.Periodic f 1)
    (_hn : ¬ ∃ k : ℝ, ∀ x, f x = k) (hz : ∫ x in (0:ℝ)..1, f x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, |c| < δ →
      ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ StrictMono q ∧
        Function.Periodic (fun t => q t - t) 1 ∧
        ∀ t : ℝ, q (t+α) - 2*q t + q (t-α) = c * f (q t) :=
  smooth_invariant_curve α hd f hf.contDiff hp hz

end KAM.I
