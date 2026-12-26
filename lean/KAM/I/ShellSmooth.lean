import KAM.I.ShellSmoothWeight
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smoothness of the same normalized lift for a smooth input. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton
open scoped ContDiff

variable {Ω τ γ C r : ℝ} {f v : Strip.Seq} {z : ℂ}

theorem Moments.axis (h : Moments v) : Mem 0 v :=
  (real_cost (Nat.cast_nonneg (α := ℝ) 0) (h 0)).1

theorem Moments.derivative (h : Moments v) : Moments (D v) := by
  intro n
  have hs : Summable (fun k => Wiener.weight ((↑(n+1:ℕ)):ℝ) k * ‖v k‖) := h (n+1)
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (Wiener.weight_pos _ i).le (norm_nonneg _))
    _ (hs.mul_left (2*Real.pi))
  intro k
  rw [D,Coeff.diagonal_apply,norm_mul,norm_mode,Wiener.weight,Wiener.weight,Nat.cast_add,
    Nat.cast_one,Real.rpow_add (zero_lt_one.trans_le (le_max_left _ _)),Real.rpow_one]
  have he := le_max_right (1:ℝ) |(k:ℝ)|
  calc
    _ ≤ max 1 |(k:ℝ)| ^ (n:ℝ) * (2*Real.pi * max 1 |(k:ℝ)| * ‖v k‖) := by
      gcongr
    _ = _ := by ring

theorem Moments.contDiff (h : Moments v) : ContDiff ℝ ∞ (realForce v) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing v with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact Complex.continuous_re.comp (h.axis.continuous_eval le_rfl)
  | succ n ih =>
    have he (x : ℝ) : HasDerivAt (realForce v) (realForce (D v) x) x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (deriv_at_axis h.axis h.derivative.axis x)
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (he x).differentiableAt,by simp,?_⟩
    rw [show deriv (realForce v) = realForce (D v) from funext fun x => (he x).deriv]
    exact ih h.derivative

theorem Regime.smooth_lift (h : Regime Ω τ γ C r) (d : Data r f) (hz : RealParameter τ C r z)
    (hv : Converges (r-2*τ) (branch Ω τ C r f z) v)
    (hs : ∀ n : ℕ, Wiener.Mem (Wiener.weight (n:ℝ)) f) :
    ContDiff ℝ ∞ (realLift v) := by
  have hm : Moments v := fun n => (h.smooth_mem d hz hv hs (Nat.cast_nonneg n)).1
  exact contDiff_id.add hm.contDiff

end KAM.I.Shell
