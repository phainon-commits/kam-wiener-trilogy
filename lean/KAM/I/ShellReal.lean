import KAM.I.ShellEquation
import KAM.I.Lift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Real C¹ lifts and the solution notion in the contact theorem. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton Filter Topology

def realLift (u : Strip.Seq) (x : ℝ) := x + (eval u x).re
def realForce (f : Strip.Seq) (x : ℝ) := (eval f x).re

variable {u F : Strip.Seq} {ω : ℝ}

theorem deriv_at_axis (hu : Mem 0 u) (hd : Mem 0 (D u)) (x : ℝ) :
    HasDerivAt (fun t : ℝ => eval u t) (eval (D u) x) x := by
  have he := tendstoUniformlyOn_tsum (f := fun k (w : ℝ) => D u k * wave k w)
    (s := Set.univ) (hd.abs_summable le_rfl) (fun k w _ => by simp [wave_real])
  refine hasDerivAt_of_tendstoUniformlyOn
    (f := fun s : Finset ℤ => fun w : ℝ => ∑ k ∈ s, u k * wave k w) isOpen_univ
      he ?_ ?_ (Set.mem_univ x)
  · exact Eventually.of_forall fun _ w _ =>
      HasDerivAt.fun_sum (fun k _ => (deriv_term u k w).comp_ofReal)
  · exact fun w _ => (hu.terms (z := w) (by simp)).of_norm.hasSum

theorem axis_lift_deriv (h : Solution ω 0 F u) (x : ℝ) :
    HasDerivAt (realLift u) (1 + (eval (D u) x).re) x := by
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (deriv_at_axis h.mem h.deriv x)
  exact (hasDerivAt_id' x).add hh

theorem axis_increasing (h : Solution ω 0 F u) :
    StrictMono (realLift u) ∧ Continuous (deriv (realLift u)) := by
  have hh : deriv (realLift u) = fun x : ℝ => 1 + (eval (D u) x).re :=
    funext fun x => (axis_lift_deriv h x).deriv
  constructor
  · apply strictMono_of_deriv_pos
    intro x
    rw [hh]
    have hb := (Complex.abs_re_le_norm _).trans
      ((h.deriv.eval_bound (z := x) (by simp)).trans h.small)
    dsimp
    linarith [(abs_le.mp hb).1]
  · rw [hh]
    exact continuous_const.add (Complex.continuous_re.comp (h.deriv.continuous_eval le_rfl))

theorem axis_embedding (h : RealSeq u) (x : ℝ) : (realLift u x:ℂ) = Newton.lift u x := by
  rw [realLift,Complex.ofReal_add,h.eval_real,Newton.lift]

theorem axis_solution (h : Solution ω 0 F u) (hr : RealSeq u) :
    LiftSolution ω (realForce F) (realLift u) := by
  refine ⟨continuous_iff_continuousAt.mpr (fun x => (axis_lift_deriv h x).continuousAt),?_,?_,?_⟩
  · intro x
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,Complex.ofReal_one,axis_embedding hr,axis_embedding hr,
      Complex.ofReal_add,Complex.ofReal_one,degree]
  · intro x
    have he := h.exact_eq (x:ℂ) (by simp)
    rw [Flux.defect,← Complex.ofReal_add,← Complex.ofReal_sub,
      ← axis_embedding hr,← axis_embedding hr,← axis_embedding hr] at he
    have hh := congrArg Complex.re (sub_eq_zero.mp he)
    simpa [realForce,Complex.mul_re] using hh
  · apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal,Complex.ofReal_zero]
    simp_rw [realLift,add_sub_cancel_left,hr.eval_real]
    exact (h.mem.integral_eval le_rfl).trans h.normalized

end KAM.I.Shell
