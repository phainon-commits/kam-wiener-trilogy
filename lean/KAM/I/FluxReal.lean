import KAM.I.Lift
import KAM.I.Flux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Solvability of the first difference equation on the real axis. -/
namespace KAM.I.Flux

open MeasureTheory

theorem compatible {h a F V : ℝ → ℝ}
    (dh : ∀ x, HasDerivAt h (a x) x) (ha : Continuous a)
    (hd : ∀ x, h (x+1) = h x + 1)
    (dV : ∀ x, HasDerivAt V (F x) x) (hF : Continuous F)
    (hV : Function.Periodic V 1) (ω : ℝ) :
    (∫ x in (0:ℝ)..1, a x * defect ω F h x) = 0 := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun x => (dh x).continuousAt
  have ap (x : ℝ) : a (x+1) = a x := by
    have h₁ : HasDerivAt (fun z => h (z+1)) (a (x+1)) x := by
      simpa [Function.comp_def] using (dh (x+1)).comp x ((hasDerivAt_id' x).add_const (1:ℝ))
    simp_rw [hd] at h₁
    exact h₁.unique ((dh x).add_const 1)
  let D := fun x => h x - h (x-ω)
  have dp (x : ℝ) : D (x+1) = D x := by
    simp only [D, show x+1-ω = x-ω+1 by ring, hd, add_sub_add_right_eq_sub]
  let g := fun x => a x * (h (x+ω) - h x)
  have gc : Continuous g := by unfold g; fun_prop
  have gp : Function.Periodic g 1 := by
    intro x
    simp only [g, ap, show x+1+ω = x+ω+1 by ring, hd, add_sub_add_right_eq_sub]
  let W := fun x => D x * D x / 2 + V (h x)
  let r := fun x => D x * (a x - a (x-ω)) + F (h x) * a x
  have rc : Continuous r := by unfold r D; fun_prop
  have dw (x : ℝ) : HasDerivAt W (r x) x := by
    have hminus : HasDerivAt (fun z => h (z-ω)) (a (x-ω)) x := by
      simpa [Function.comp_def] using (dh (x-ω)).comp x ((hasDerivAt_id' x).sub_const ω)
    have d : HasDerivAt D (a x - a (x-ω)) x := (dh x).sub hminus
    rw [show r x = ((a x - a (x-ω)) * D x + D x * (a x - a (x-ω))) / 2 +
      F (h x) * a x by unfold r; ring]
    exact ((d.mul d).div_const 2).add ((dV (h x)).comp x (dh x))
  have wp : W 1 = W 0 := by
    have h₀ := dp 0
    have h₁ := hd 0
    rw [zero_add] at h₀ h₁
    simp only [W, h₀, h₁, hV _]
  have ir := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => dw x) (rc.intervalIntegrable 0 1)
  rw [wp, sub_self] at ir
  have hf : (fun x => a x * defect ω F h x) = fun x => g x - g (x + -ω) - r x := by
    funext x
    simp only [g, r, D, defect, ← sub_eq_add_neg, sub_add_cancel]
    ring
  have gs : Continuous (fun x => g (x + -ω)) := gc.comp (continuous_id.add continuous_const)
  rw [hf, intervalIntegral.integral_sub
      ((gc.intervalIntegrable _ _).sub (gs.intervalIntegrable _ _)) (rc.intervalIntegrable _ _),
    intervalIntegral.integral_sub (gc.intervalIntegrable _ _) (gs.intervalIntegrable _ _),
    mean_shift gc gp, ir, sub_self, sub_zero]

end KAM.I.Flux
