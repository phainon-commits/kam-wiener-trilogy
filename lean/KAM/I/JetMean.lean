import KAM.I.Lift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The mean-zero identity for a force realized by an inverse change of coordinates. -/
namespace KAM.I.Jet
open MeasureTheory
variable {u d F : ℝ → ℝ}

theorem delta_mean (ω : ℝ) (hu : Continuous u) (hp : Function.Periodic u 1) :
    (∫ x in (0:ℝ)..1, u (x+ω)+u (x-ω)-2*u x) = 0 := by
  have hm : Continuous (fun x => u (x-ω)) := hu.comp (continuous_id.sub continuous_const)
  have hq : Continuous (fun x => u (x+ω)) := hu.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_sub (f := fun x => u (x+ω)+u (x-ω)) (g := fun x => 2*u x)
    ((hq.add hm).intervalIntegrable _ _) ((continuous_const.mul hu).intervalIntegrable _ _),
    intervalIntegral.integral_add (hq.intervalIntegrable _ _) (hm.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, mean_shift hu hp ω]
  simp_rw [sub_eq_add_neg _ ω, mean_shift hu hp (-ω)]
  ring

theorem weighted_mean (ω : ℝ) (hu : Continuous u) (hd : Continuous d)
    (hp : Function.Periodic u 1) (hq : Function.Periodic d 1)
    (hder : ∀ x, HasDerivAt u (d x) x) :
    (∫ x in (0:ℝ)..1, (u (x+ω)+u (x-ω)-2*u x)*(1+d x)) = 0 := by
  let A := fun x => u (x+ω)+u (x-ω)-2*u x
  let B := fun x => u x*(u (x+ω)-u x)
  let D := fun x => d x*(u (x+ω)-u x) + u x*(d (x+ω)-d x)
  let G := fun x => d x*u (x-ω)
  have hA : Continuous A := by unfold A; fun_prop
  have hD : Continuous D := by unfold D; fun_prop
  have hG : Continuous G := by unfold G; fun_prop
  have hG' : Continuous (fun x => G (x+ω)) := hG.comp (continuous_id.add continuous_const)
  have hGP : Function.Periodic G 1 := by
    intro x
    unfold G
    rw [hq x,show x+1-ω=x-ω+1 by ring,hp]
  have hB (x : ℝ) : HasDerivAt B (D x) x := by
    have hz : HasDerivAt (fun y => u (y+ω)) (d (x+ω)) x := by
      have ht := (hder (x+ω)).comp x ((hasDerivAt_id' x).add_const ω)
      rw [mul_one] at ht
      exact ht
    exact (hder x).mul (hz.sub (hder x))
  have hBD : (∫ x in (0:ℝ)..1, D x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hB x)
      (hD.intervalIntegrable _ _)]
    unfold B
    rw [show (1:ℝ)=0+1 by norm_num,hp 0,zero_add,show 1+ω=ω+1 by ring,hp ω,zero_add,sub_self]
  have he (x : ℝ) : (u (x+ω)+u (x-ω)-2*u x)*(1+d x) =
      (A x + D x) + (G x - G (x+ω)) := by
    unfold A D G
    rw [add_sub_cancel_right]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_add (f := fun x => A x+D x) (g := fun x => G x-G (x+ω))
    ((hA.add hD).intervalIntegrable _ _)
    ((hG.sub hG').intervalIntegrable _ _),
    intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hD.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hG.intervalIntegrable _ _) (hG'.intervalIntegrable _ _),
    mean_shift hG hGP ω,hBD,sub_self,add_zero,add_zero]
  exact delta_mean ω hu hp

theorem force_mean (ω : ℝ) (hu : Continuous u) (hd : Continuous d)
    (hp : Function.Periodic u 1) (hq : Function.Periodic d 1)
    (hder : ∀ x, HasDerivAt u (d x) x) (hF : Continuous F) (hFp : Function.Periodic F 1)
    (he : ∀ x, F (x+u x) = u (x+ω)+u (x-ω)-2*u x) :
    (∫ x in (0:ℝ)..1, F x) = 0 := by
  have dh (x : ℝ) : HasDerivAt (fun y => y+u y) (1+d x) x :=
    (hasDerivAt_id' x).add (hder x)
  have hs := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (fun x _ => dh x) (continuous_const.add hd).continuousOn hF
  simp only [Function.comp_apply,he,zero_add,show u 1 = u 0 by simpa using hp 0] at hs
  have ht := intervalIntegral.integral_comp_add_right (a := 0) (b := 1) F (u 0)
  rw [zero_add] at ht
  rw [← mean_shift hF hFp (u 0),ht,← hs]
  exact weighted_mean ω hu hd hp hq hder

end KAM.I.Jet
