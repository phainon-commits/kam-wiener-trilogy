import KAM.I.NewtonHol
import KAM.I.NewtonExact
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The parameter derivative and the linearized equation on the real axis. -/
noncomputable section
namespace KAM.I.Newton
open Strip Filter Topology

def tangent (u : ℂ → Strip.Seq) (z : ℂ) (i : ℤ) :=
  deriv (fun w => u w i) z

variable {S : Set ℂ} {ρ M ω : ℝ} {u : ℂ → Strip.Seq} {z : ℂ}
  {F G : Strip.Seq}

theorem Hol.tangent_mem (h : Hol S u) (ho : IsOpen S) (hr : 0 < ρ)
    (hb : Bound S ρ M u) (hz : z ∈ S) :
    Mem 0 (tangent u z) := by
  have hh := (h.eval_deriv ho hr hb hz 0).summable.norm
  unfold Mem mass tangent
  simpa [wave_real] using hh

theorem Hol.eval_lift_derivative (h : Hol S u) (ho : IsOpen S) (hr : 0 < ρ)
    (hb : Bound S ρ M u) (hz : z ∈ S) (x : ℝ) :
    HasDerivAt (fun w => lift (u w) x) (eval (tangent u z) x) z := by
  have hh := h.eval_deriv ho hr hb hz x
  have he : DifferentiableOn ℂ (fun w => eval (u w) x) S :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((inverse_weight_sum hr).mul_right M) (fun i => (h i).mul_const (wave i x)) ho
      (fun i w hw => by simpa [wave_real] using hb.coeff w hw i)
  have hd := (he.differentiableAt (ho.mem_nhds hz)).hasDerivAt
  rw [← hh.tsum_eq] at hd
  exact hd.const_add (x:ℂ)

def linearized (ω : ℝ) (F u v : Strip.Seq) (x : ℝ) :=
  eval v (x+ω : ℝ) + eval v (x-ω : ℝ) - 2 * eval v x -
    eval (D F) (lift u x) * eval v x

theorem Hol.linearized_eq (h : Hol S u) (ho : IsOpen S) (hr : 0 < ρ)
    (hb : Bound S ρ M u) (hz : z ∈ S) (hF : Force F) (hG : Force G)
    (hs : ∀ w ∈ S, Solution ω ρ (F + (w-z) • G) (u w)) (x : ℝ) :
    linearized ω F (u z) (tangent u z) x = eval G (lift (u z) x) := by
  let X := fun w => lift (u w) x
  have ht := h.eval_lift_derivative ho hr hb hz
  have hf := (hF.1 (|(X z).im|+1)).hasDeriv (z := X z) (by linarith)
  have hg := (hG.1 (|(X z).im|+1)).hasDeriv (z := X z) (by linarith)
  have hd := (((ht (x+ω)).add (ht (x-ω))).sub ((ht x).const_mul 2)).sub
    ((hf.comp z (ht x)).add (((hasDerivAt_id' z).sub_const z).mul (hg.comp z (ht x))))
  have he : (fun w => lift (u w) (x+ω : ℝ) + lift (u w) (x-ω : ℝ) -
      2 * lift (u w) x - (eval F (X w) + (w-z) * eval G (X w))) =ᶠ[𝓝 z]
      (fun _ => (0:ℂ)) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    have hh := (hs w hw).exact_eq (x:ℂ) (by simpa using hr.le)
    have hx : |(X w).im| ≤ |(X w).im| := le_rfl
    rw [Flux.defect,← Complex.ofReal_add,← Complex.ofReal_sub,
      (hF.1 _).eval_add ((hG.1 _).scale (w-z)).1 hx,eval_scale] at hh
    exact hh
  have h₀ := hd.unique ((hasDerivAt_const z (0:ℂ)).congr_of_eventuallyEq he)
  simp only [sub_self,zero_mul,one_mul,add_zero,Function.comp_apply] at h₀
  unfold linearized
  exact sub_eq_zero.mp (by dsimp [X,D] at *; linear_combination h₀)

end KAM.I.Newton
