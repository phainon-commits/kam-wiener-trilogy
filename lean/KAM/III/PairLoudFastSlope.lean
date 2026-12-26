import KAM.III.PairLoudChartGeometry

noncomputable section
namespace KAM.III.History.LoudPhase
open Set

namespace LiftParameters
variable (a : LiftParameters)

theorem fastLift_deriv (x : ℝ) :
    HasDerivAt (a.fastLift smoothShapes)
      (1+deriv (fastChart a.tune.ratio a.tune.b a.tune.U) (a.tune.U*x)) x := by
  let f := fastChart a.tune.ratio a.tune.b a.tune.U
  let U := a.tune.U
  have hU : U ≠ 0 := a.tune.Upos.ne'
  have hf : Differentiable ℝ f := (fastChart_contDiff (n:=1) a.tune.Ratiopos a.tune.Ratiosmall).differentiable
    (by norm_num)
  have hline : HasDerivAt (fun x : ℝ => U*x) U x := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul U
  have H := (hline.add ((hf (U*x)).hasDerivAt.comp x hline)).div_const U
  have hfun : a.fastLift smoothShapes = fun y => (U*y+f (U*y))/U := by
    funext y
    rw [a.fastLift_chart,← a.alignU]
  rw [hfun]
  have hEq : (U+deriv f (U*x)*U)/U=1+deriv f (U*x) := by field_simp
  simpa only [Function.comp_apply,Pi.add_def,hEq] using! H

theorem fastLift_strictMono
    (hsmall : ∀ x, |deriv (fastChart a.tune.ratio a.tune.b a.tune.U) x| ≤ 1/2) :
    StrictMono (a.fastLift smoothShapes) :=
  strictMono_of_deriv_pos (fun x => by
    rw [(a.fastLift_deriv x).deriv]
    linarith only [(abs_le.mp (hsmall (a.tune.U*x))).1])

theorem fastSlope_cell (v : ℝ → ℝ) (hv : ∀ z, a.fastLift smoothShapes (v z)=z)
    (hsmall : ∀ x, |deriv (fastChart a.tune.ratio a.tune.b a.tune.U) x| ≤ 1/2)
    (hb : 0 < a.tune.b) (n : ℤ) (u : ℝ) (hu : a.tune.U*u ∈ Ioo (0.2:ℝ) 0.75) :
    a.fastSlopeProfile smoothShapes v ((n:ℝ)/a.tune.U+ψ a.tune.ratio a.tune.b a.tune.U u)-1 =
      (1-a.tune.ratio)/a.tune.ratio *
        (1-Real.exp (-a.tune.b*ψ a.tune.ratio a.tune.b a.tune.U u)) := by
  let U := a.tune.U
  let r := a.tune.ratio
  let b := a.tune.b
  let x := (n:ℝ)/U+u
  let z := (n:ℝ)/U+ψ r b U u
  have hU : 0 < U := a.tune.Upos
  have hRat : 0 < r := a.tune.Ratiopos
  have hRat₁ : r < 1 := a.tune.Ratiosmall
  have he : v z=x :=
    (a.fastLift_strictMono hsmall).injective ((hv z).trans (a.fastLift_cell n u ⟨hu.1.le,hu.2.le⟩).symm)
  have hfr : Int.fract (U*x)=U*u := by
    rw [show U*x=U*u+n by unfold x; field_simp; ring,Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨(by norm_num : (0:ℝ)≤0.2).trans hu.1.le,
      hu.2.trans (by norm_num)⟩
  change a.fastSlopeProfile smoothShapes v z-1 = _
  rw [a.fastSlopeProfile_chart v z hRat hRat₁,he]
  change 1+deriv (fastChart r b U) (U*x)-1 = _
  rw [add_sub_cancel_left,(fastChart_deriv_local hRat hRat₁ hb hU (by rwa [hfr])).deriv,hfr]
  rw [show b/(U*r)*(U*u)=b/r*u by field_simp,show U*u/U=u by field_simp]
  have hh := fast_slope (u:=u) (U:=U) hRat hRat₁ hb.ne'
  have hQ : fastArg r b U u ≠ 0 := (fast_pos hRat hRat₁).ne'
  rw [← hh,div_sub_one hQ]
  unfold fastArg
  congr 1
  ring

end LiftParameters
end KAM.III.History.LoudPhase
