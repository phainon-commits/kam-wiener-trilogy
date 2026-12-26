import KAM.III.PairHistoryRelative
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace KAM.III.History.Flux
open KAM.I Set MeasureTheory intervalIntegral

def vertex (ξ : ℝ → ℝ) (x : ℝ) := x+ξ x

def edge (ω : ℝ) (ξ : ℝ → ℝ) (x : ℝ) := ξ (x+ω)-ξ x

def conductance (ω : ℝ) (ξ A : ℝ → ℝ) (x : ℝ) :=
  A (vertex ξ x)*A (vertex ξ (x+ω))

def flux (ω : ℝ) (ξ A : ℝ → ℝ) (x : ℝ) :=
  conductance ω ξ A x * edge ω ξ x

def taylorError (H A : ℝ → ℝ) (x e : ℝ) := H (x+e)-H x-A x*e

def remainder (ω : ℝ) (ξ H A : ℝ → ℝ) (x : ℝ) :=
  A (vertex ξ x) *
    (taylorError H A (vertex ξ (x+ω)) (-edge ω ξ x)+
      taylorError H A (vertex ξ (x-ω)) (edge ω ξ (x-ω)))
theorem quadratic_error {H A B : ℝ → ℝ} {C : ℝ}
    (hH : ∀ x, HasDerivAt H (A x) x) (hA : ∀ x, HasDerivAt A (B x) x)
    (hB : ∀ x, |B x| ≤ C) (x e : ℝ) :
    |taylorError H A x e| ≤ C*e^2 := by
  have hl (y : ℝ) : |A y-A x| ≤ C*|y-x| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := B)
        (fun t _ => (hA t).hasDerivWithinAt) (fun t _ => by simpa only [Real.norm_eq_abs] using hB t)
        convex_univ (Set.mem_univ x) (Set.mem_univ y)
  let g := fun s : ℝ => H (x+s*e)-H x-A x*(s*e)
  have hg (s : ℝ) : HasDerivAt g ((A (x+s*e)-A x)*e) s := by
    have hm := ((hasDerivAt_id s).mul_const e).const_add x
    have ht := ((hH (x+s*e)).comp s hm).sub_const (H x)
    rw [sub_mul]
    change HasDerivAt ((fun t : ℝ => H (x+t*e)-H x)-(fun t : ℝ => A x*(t*e))) _ s
    simpa only [one_mul,Function.comp_apply,id_eq] using ht.sub (((hasDerivAt_id s).mul_const e).const_mul (A x))
  have hg' : ‖g 1-g 0‖ ≤ C*e^2 := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f' := fun s => (A (x+s*e)-A x)*e) (fun s _ => (hg s).hasDerivWithinAt)
    intro s hs
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_right (hl (x+s*e)) (abs_nonneg e)).trans ?_
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hs.1]
    have hC : 0 ≤ C := (abs_nonneg (B x)).trans (hB x)
    calc
      _ = C*s*|e|^2 := by ring
      _ ≤ C*1*|e|^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs.2.le hC) (sq_nonneg _)
      _ = C*e^2 := by rw [mul_one,sq_abs]
  simpa [g,taylorError,Real.norm_eq_abs] using hg'

theorem flux_identity {ω : ℝ} {F G H ξ A : ℝ → ℝ}
    (hH : LiftSolution ω F H)
    (hcom : LiftSolution ω (fun z => F z+G z) (H ∘ vertex ξ)) (x : ℝ) :
    flux ω ξ A x-flux ω ξ A (x-ω) =
      A (vertex ξ x)*G (H (vertex ξ x))+remainder ω ξ H A x := by
  have hx := hcom.eqn x
  simp only [Function.comp_apply] at hx
  have hs := hH.eqn (vertex ξ x)
  have he₁ : vertex ξ (x+ω)+(-edge ω ξ x)=vertex ξ x+ω := by unfold vertex edge; ring
  have he₂ : vertex ξ (x-ω)+edge ω ξ (x-ω)=vertex ξ x-ω := by
    unfold vertex edge
    rw [sub_add_cancel]
    ring
  unfold flux remainder taylorError conductance
  rw [he₁,he₂,sub_add_cancel]
  linear_combination A (vertex ξ x)*(hx-hs)
theorem remainder_bound {ω : ℝ} {H ξ A B : ℝ → ℝ} {C C₀ : ℝ}
    (hH : ∀ x, HasDerivAt H (A x) x) (hA : ∀ x, HasDerivAt A (B x) x)
    (hB : ∀ x, |B x| ≤ C) (hC₀ : ∀ x, |A x| ≤ C₀) (x : ℝ) :
    |remainder ω ξ H A x| ≤ C₀*C*(edge ω ξ x^2+edge ω ξ (x-ω)^2) := by
  have hC : 0 ≤ C := (abs_nonneg (B x)).trans (hB x)
  have h₀ : 0 ≤ C₀ := (abs_nonneg (A x)).trans (hC₀ x)
  unfold remainder
  rw [abs_mul]
  refine (mul_le_mul (hC₀ _) (abs_add_le _ _) (abs_nonneg _) h₀).trans ?_
  have hF := quadratic_error hH hA hB (vertex ξ (x+ω)) (-edge ω ξ x)
  have hR := quadratic_error hH hA hB (vertex ξ (x-ω)) (edge ω ξ (x-ω))
  rw [neg_pow_two] at hF
  exact (mul_le_mul_of_nonneg_left (add_le_add hF hR) h₀).trans_eq (by ring)

theorem summation_by_parts {ω : ℝ} {ξ Z : ℝ → ℝ}
    (hξ : Continuous ξ) (hZ : Continuous Z)
    (hpξ : Function.Periodic ξ 1) (hpZ : Function.Periodic Z 1) :
    (∫ x in (0:ℝ)..1, ξ x*(Z x-Z (x-ω))) =
      -(∫ x in (0:ℝ)..1, edge ω ξ x*Z x) := by
  let g := fun x => ξ (x+ω)*Z x
  have hg : Continuous g := (hξ.comp (continuous_id.add continuous_const)).mul hZ
  have hgp : Function.Periodic g 1 := by
    intro x
    unfold g
    rw [show x+1+ω=x+ω+1 by ring,hpξ _,hpZ _]
  have hshift := mean_shift hg hgp (-ω)
  have hnorm : (fun x => g (x+-ω)) = fun x => ξ x*Z (x-ω) := by
    funext x
    unfold g
    rw [show x+-ω+ω=x by ring,sub_eq_add_neg]
  rw [hnorm] at hshift
  have h₁ : IntervalIntegrable (fun x : ℝ => ξ x*Z x) volume 0 1 :=
    (hξ.mul hZ).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x : ℝ => ξ x*Z (x-ω)) volume 0 1 :=
    (hξ.mul (hZ.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have h₃ : IntervalIntegrable g volume (0:ℝ) 1 := hg.intervalIntegrable _ _
  rw [show (fun x => ξ x*(Z x-Z (x-ω))) =
    (fun x => ξ x*Z x-ξ x*Z (x-ω)) by funext x; ring, intervalIntegral.integral_sub h₁ h₂,
    hshift]
  unfold edge
  rw [show (fun x => (ξ (x+ω)-ξ x)*Z x) = fun x => g x-ξ x*Z x by funext x; unfold g; ring,
    intervalIntegral.integral_sub h₃ h₁]
  ring
theorem energy_bound {ω a C G X : ℝ} {ξ Z S R : ℝ → ℝ} (ha : 0 < a)
    (hξ : Continuous ξ) (hZ : Continuous Z) (hS : Continuous S) (hR : Continuous R)
    (hpξ : Function.Periodic ξ 1) (hpZ : Function.Periodic Z 1)
    (hX : ∀ x, |ξ x| ≤ X) (hG : ∀ x, |S x| ≤ G)
    (hco : ∀ x, a * edge ω ξ x^2 ≤ edge ω ξ x*Z x)
    (heq : ∀ x, Z x-Z (x-ω)=S x+R x)
    (hRem : ∀ x, |R x| ≤ C*(edge ω ξ x^2+edge ω ξ (x-ω)^2))
    (habs : 2*C*X ≤ a/2) :
    (∫ x in (0:ℝ)..1, edge ω ξ x^2) ≤ (2/a)*X*G := by
  let E := edge ω ξ
  have hE : Continuous E := (hξ.comp (continuous_id.add continuous_const)).sub hξ
  have hpE : Function.Periodic E 1 := by
    intro x
    unfold E edge
    rw [show x+1+ω=x+ω+1 by ring,hpξ _,hpξ _]
  let W := ∫ x in (0:ℝ)..1, E x^2
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hX₀ : 0 ≤ X := (abs_nonneg (ξ 0)).trans (hX 0)
  have h₁ : a*W ≤ ∫ x in (0:ℝ)..1, E x*Z x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.mul (hE.pow 2)).intervalIntegrable _ _)
      ((hE.mul hZ).intervalIntegrable _ _) (fun x _ => hco x)
  have h₃ := summation_by_parts hξ hZ hpξ hpZ (ω := ω)
  simp_rw [heq] at h₃
  have h₂ : (∫ x in (0:ℝ)..1, E x*Z x) ≤ ∫ x in (0:ℝ)..1, |ξ x*(S x+R x)| := by
    rw [← neg_eq_iff_eq_neg] at h₃
    rw [← h₃]
    exact (neg_le_abs _).trans (intervalIntegral.abs_integral_le_integral_abs (by norm_num))
  have h₄ : (∫ x in (0:ℝ)..1, |ξ x*(S x+R x)|) ≤
      ∫ x in (0:ℝ)..1, X*(G+C*(E x^2+E (x-ω)^2)) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact ((hξ.mul (hS.add hR)).abs).intervalIntegrable _ _
    · exact (continuous_const.mul (continuous_const.add (continuous_const.mul
        ((hE.pow 2).add ((hE.comp (continuous_id.sub continuous_const)).pow 2))))).intervalIntegrable _ _
    · intro x _
      rw [abs_mul]
      exact mul_le_mul (hX x) ((abs_add_le _ _).trans (add_le_add (hG x) (hRem x)))
        (abs_nonneg _) hX₀
  have hEp : Function.Periodic (fun x => E x^2) 1 := fun x => congrArg (fun y : ℝ => y^2) (hpE x)
  have hshift := mean_shift (show Continuous (fun x => E x^2) from hE.pow 2) hEp (-ω)
  have hshift' : (∫ x in (0:ℝ)..1, E (x-ω)^2)=W := by simpa only [sub_eq_add_neg,W] using hshift
  have hi₁ : IntervalIntegrable (fun x : ℝ => E x^2) volume 0 1 := (hE.pow 2).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun x : ℝ => E (x-ω)^2) volume 0 1 :=
    ((hE.comp (continuous_id.sub continuous_const)).pow 2).intervalIntegrable _ _
  have hi₃ : IntervalIntegrable (fun x : ℝ => C*(E x^2+E (x-ω)^2)) volume 0 1 :=
    (hi₁.add hi₂).const_mul _
  have hi₄ : IntervalIntegrable (fun _ : ℝ => G) volume 0 1 := continuous_const.intervalIntegrable _ _
  have hcalc : (∫ x in (0:ℝ)..1, X*(G+C*(E x^2+E (x-ω)^2))) = X*(G+2*C*W) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi₄ hi₃,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi₁ hi₂,
      intervalIntegral.integral_const,hshift']
    change X*((1-0)•G+C*(W+W))=_
    rw [sub_zero,one_smul]
    ring
  have hh := h₁.trans (h₂.trans (h₄.trans_eq hcalc))
  have hm := mul_le_mul_of_nonneg_right habs hW
  change W ≤ _
  have hk : (a/2)*W ≤ X*G := by nlinarith only [hh,hm]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith only [hk]
end KAM.III.History.Flux
