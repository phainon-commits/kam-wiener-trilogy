import KAM.I.StripEval
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Termwise complex differentiation on every strictly smaller strip. -/
noncomputable section
namespace KAM.I.Strip
open Filter Topology

theorem deriv_term (f : Seq) (k : ℤ) (z : ℂ) :
    HasDerivAt (fun w => f k * wave k w) (Coeff.diagonal mode f k * wave k z) z := by
  have ht := (((hasDerivAt_id' z).const_mul (mode k)).cexp).const_mul (f k)
  rw [Coeff.diagonal_apply, show mode k * f k * wave k z =
    f k * (Complex.exp (mode k * z) * (mode k * 1)) by unfold wave; ring]
  exact ht

theorem Mem.hasDeriv {f : Seq} {ρ : ℝ} (hf : Mem ρ f) {z : ℂ} (hz : |z.im| < ρ) :
    HasDerivAt (eval f) (eval (Coeff.diagonal mode f) z) z := by
  let σ := (ρ - |z.im|)/2
  have hs : 0 < σ := by unfold σ; linarith
  let g := Coeff.diagonal mode f
  have hg : Mem (ρ-σ) g := (hf.derivative hs).1
  let S := {w : ℂ | |w.im| < ρ-σ}
  have ho : IsOpen S := isOpen_lt Complex.continuous_im.abs continuous_const
  have hS : z ∈ S := by change |z.im| < ρ-σ; unfold σ; linarith
  have hu := tendstoUniformlyOn_tsum (f := fun k w => g k * wave k w) (s := S)
    hg.summable (fun k w hw => term_bound g (le_of_lt hw) k)
  refine hasDerivAt_of_tendstoUniformlyOn
    (f := fun s : Finset ℤ => fun w => ∑ k ∈ s, f k * wave k w) ho hu ?_ ?_ hS
  · exact Eventually.of_forall fun _ w _ =>
      HasDerivAt.fun_sum (fun k _ => deriv_term f k w)
  intro w hw
  have h : |w.im| ≤ ρ := (le_of_lt hw).trans (sub_le_self _ hs.le)
  exact (hf.terms h).of_norm.hasSum

theorem Mem.deriv_bound {f : Seq} {ρ σ : ℝ} (hf : Mem ρ f) (hs : 0 < σ)
    {z : ℂ} (hz : |z.im| ≤ ρ-σ) :
    ‖deriv (eval f) z‖ ≤ σ⁻¹ * size ρ f := by
  rw [(hf.hasDeriv (hz.trans_lt (sub_lt_self _ hs))).deriv]
  exact ((hf.derivative hs).1.eval_bound hz).trans (hf.derivative hs).2

end KAM.I.Strip
