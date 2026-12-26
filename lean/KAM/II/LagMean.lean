import KAM.II.LagInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
namespace KAM.II
open I I.Strip I.Newton MeasureTheory

theorem integral_periodic_parts (f df g dg : ℝ → ℂ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdf : Continuous df) (hdg : Continuous dg)
    (hfp : f 1=f 0) (hgp : g 1=g 0) :
    (∫ x in (0:ℝ)..1, f x*dg x) = -(∫ x in (0:ℝ)..1, df x*g x) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun x => (hg x).continuousAt)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hfc.continuousOn hgc.continuousOn
    (fun x _ => hf x) (fun x _ => hg x) (hdf.intervalIntegrable _ _) (hdg.intervalIntegrable _ _),
    hfp,hgp,sub_self,zero_sub]

theorem axis_deriv {ρ : ℝ} {f : Strip.Seq} (hf : Mem ρ f) (hρ : 0 < ρ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => eval f t) (eval (D f) x) x :=
  (hf.hasDeriv (by simpa using hρ)).comp_ofReal

theorem axis_eval_period (f : Strip.Seq) : eval f (1:ℂ)=eval f (0:ℂ) := by
  simpa only [zero_add] using eval_periodic f 0

/-- The uncentered inverse update has the exact mean claimed for
Lagrange's formula, including complex-valued corrections. -/
theorem candidate_mean {ρ R : ℝ} {u w v : Strip.Seq}
    (hρ : 0 < ρ) (hR : ρ ≤ R) (hu : Mem R u) (hdu : Mem R (D u))
    (hw : Mem R w) (hd : Mem R (D w)) (hsmall : size R w<ρ) (hslope : size R (D w)<1)
    (hv : Mem ρ v) (hvsmall : size ρ v<R-ρ) (hfix : compose w v=v) :
    candidate u v 0 = u 0+conv (slope u) w 0 := by
  have hR0 : 0 ≤ R := hρ.le.trans hR
  have hRp : 0 < R := hρ.trans_le hR
  rw [candidate_fourier_pullback hρ hR hu hw hd hsmall hslope hv hvsmall hfix 0]
  simp only [neg_zero,wave_zero_mode,mul_one]
  let a := fun x : ℝ => eval u x
  let b := fun x : ℝ => eval w x
  let da := fun x : ℝ => eval (D u) x
  let db := fun x : ℝ => eval (D w) x
  have ha := hu.continuous_eval hR0
  have hb := hw.continuous_eval hR0
  have hda := hdu.continuous_eval hR0
  have hdb := hd.continuous_eval hR0
  have hparts := integral_periodic_parts a da b db (axis_deriv hu hRp) (axis_deriv hw hRp)
    hda hdb (axis_eval_period u) (axis_eval_period w)
  have hparts' := integral_periodic_parts b db b db (axis_deriv hw hRp) (axis_deriv hw hRp)
    hdb hdb (axis_eval_period w) (axis_eval_period w)
  have hzero : (∫ x in (0:ℝ)..1, b x*db x)=0 := by
    have he : (fun x => db x*b x) = fun x => b x*db x := funext (fun x => mul_comm _ _)
    rw [he] at hparts'
    linear_combination hparts' / 2
  have hConv : (∫ x in (0:ℝ)..1, (1+da x)*b x) = conv (slope u) w 0 := by
    have hf := ((mem_slope hdu).product hw hR0).1.integral_eval hR0
    rw [← hf]
    apply intervalIntegral.integral_congr
    intro x _
    have hx : |(x : ℂ).im| ≤ R := by simpa using hR0
    change (1+eval (D u) x)*eval w x=eval (conv (slope u) w) x
    rw [(mem_slope hdu).eval_conv hw hx,eval_slope hdu hx]
  change (∫ x in (0:ℝ)..1, (a x+b x)*(1-db x))=_
  simp_rw [show ∀ x, (a x+b x)*(1-db x) = (a x+b x)-(a x*db x+b x*db x) by intro; ring]
  have haI : IntervalIntegrable a volume 0 1 := ha.intervalIntegrable _ _
  have hbI : IntervalIntegrable b volume 0 1 := hb.intervalIntegrable _ _
  have habI : IntervalIntegrable (fun x => a x*db x) volume 0 1 := (ha.mul hdb).intervalIntegrable _ _
  have hbbI : IntervalIntegrable (fun x => b x*db x) volume 0 1 := (hb.mul hdb).intervalIntegrable _ _
  have hdbI : IntervalIntegrable (fun x => da x*b x) volume 0 1 := (hda.mul hb).intervalIntegrable _ _
  have ha0 : (∫ x in (0:ℝ)..1, a x) = u 0 := hu.integral_eval hR0
  have hb0 : (∫ x in (0:ℝ)..1, b x) = w 0 := hw.integral_eval hR0
  rw [intervalIntegral.integral_sub (haI.add hbI) (habI.add hbbI),
    intervalIntegral.integral_add haI hbI, intervalIntegral.integral_add habI hbbI,
    hparts,hzero,ha0,hb0,← hConv]
  simp_rw [add_mul,one_mul]
  rw [intervalIntegral.integral_add hbI hdbI,hb0]
  ring

end KAM.II
