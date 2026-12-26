import KAM.III.PairLoudFastProfile
import KAM.I.LiftInverse
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
namespace KAM.III.History.LoudPhase
open Filter Set
open scoped Topology

/-- Smooth degree-one reparameterization from the genuine displacement,
with the physical derivative of the global inverse. -/
theorem smooth_inverse_of_displacement {v : ℝ → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hp : Function.Periodic v 1)
    (hsmall : ∀ x, |deriv v x| ≤ 1/2) :
    ∃ e : ℝ ≃o ℝ, (∀ x, e x+v (e x)=x) ∧ (∀ x, e (x+1)=e x+1) ∧
      (∀ x, HasDerivAt e (1+deriv v (e x))⁻¹ x) ∧ ContDiff ℝ (⊤ : ℕ∞) e := by
  have hd (x : ℝ) : HasDerivAt v (deriv v x) x :=
    (hv.differentiable (by simp) x).hasDerivAt
  have hl (x y : ℝ) : |(-v x)-(-v y)| ≤ |x-y|/2 := by
    have hh := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hd z).hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs]; exact hsmall z) (mem_univ y) (mem_univ x)
    rw [show -v x - -v y=-(v x-v y) by ring,abs_neg]
    simpa [Real.norm_eq_abs,div_eq_mul_inv,mul_comm] using hh
  obtain ⟨e,he,hdeg,_⟩ := KAM.I.inverse_change (w:=fun x => -v x) hv.continuous.neg
    (fun x => congrArg Neg.neg (hp x)) hl
  simp only [sub_neg_eq_add] at he
  have hpos (x : ℝ) : 0 < 1+deriv v x := by
    linarith only [(abs_le.mp (hsmall x)).1]
  have hder (x : ℝ) : HasDerivAt e (1+deriv v (e x))⁻¹ x :=
    HasDerivAt.of_local_left_inverse e.continuous.continuousAt
      ((hasDerivAt_id _).add (hd _)) (hpos _).ne' (Eventually.of_forall he)
  refine ⟨e,he,hdeg,hder,contDiff_infty.mpr ?_⟩
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr e.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (hder x).differentiableAt,by simp,?_⟩
    have hh : ContDiff ℝ (⊤ : ℕ∞) (deriv v) := (contDiff_infty_iff_deriv.mp hv).2
    have hg : ContDiff ℝ n (fun x => 1+deriv v (e x)) :=
      contDiff_const.add (((contDiff_infty.mp hh) n).comp ih)
    have H := hg.inv (fun x => (hpos (e x)).ne')
    change ContDiff ℝ n (fun x => (1+deriv v (e x))⁻¹) at H
    rw [show deriv (e : ℝ → ℝ) = (fun x => (1+deriv v (e x))⁻¹) by
      funext x; exact (hder x).deriv]
    exact H

end KAM.III.History.LoudPhase
