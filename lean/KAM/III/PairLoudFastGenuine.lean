import KAM.III.PairLoudFastBound

noncomputable section
namespace KAM.III.History.LoudPhase
open Set

theorem fastChart_periodic (ratio b U : ℝ) : Function.Periodic (fastChart ratio b U) 1 := by
  unfold fastChart extendChart
  exact periodize_periodic _

theorem LiftParameters.localFast_eq (a : LiftParameters) (x : ℝ) :
    a.localFast smoothShapes x=fastChart a.tune.ratio a.tune.b a.tune.U ((a.cells.U:ℝ)*x) := by
  simp only [LiftParameters.localFast,smoothShapes,fastExtensionMask,periodize,Int.fract_fract,
    fastChart,extendChart,fastDisplacement]

theorem LiftParameters.fastLift_chart (a : LiftParameters) (x : ℝ) :
    a.fastLift smoothShapes x=
      (((a.cells.U:ℝ)*x)+fastChart a.tune.ratio a.tune.b a.tune.U ((a.cells.U:ℝ)*x))/a.tune.U := by
  have hU : a.tune.U ≠ 0 := a.tune.Upos.ne'
  rw [LiftParameters.fastLift,a.localFast_eq,← a.alignU]
  field_simp

theorem LiftParameters.fastSlopeProfile_chart (a : LiftParameters) (v : ℝ → ℝ) (z : ℝ)
    (hRat : 0<a.tune.ratio) (hRat₁ : a.tune.ratio<1) :
    a.fastSlopeProfile smoothShapes v z =
      1+deriv (fastChart a.tune.ratio a.tune.b a.tune.U) (a.tune.U*v z) := by
  let f := fastChart a.tune.ratio a.tune.b a.tune.U
  let U := a.tune.U
  have hf : Differentiable ℝ f := (fastChart_contDiff (n:=1) hRat hRat₁).differentiable (by norm_num)
  have hfun : a.localFast smoothShapes=fun x => f (U*x) := by
    funext x
    rw [a.localFast_eq,← a.alignU]
  have hD : HasDerivAt (a.localFast smoothShapes) (deriv f (U*v z)*U) (v z) := by
    have hline : HasDerivAt (fun x : ℝ => U*x) U (v z) := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id (v z)).const_mul U
    rw [hfun]
    simpa only [Function.comp_apply] using! ((hf (U*v z)).hasDerivAt.comp (v z) hline)
  rw [LiftParameters.fastSlopeProfile,hD.deriv]
  exact congrArg (1+·) (mul_div_cancel_right₀ _ a.tune.Upos.ne')

theorem LiftParameters.fast_inverse (a : LiftParameters) (hsmall : ∀ x,
    |deriv (fastChart a.tune.ratio a.tune.b a.tune.U) x| ≤ 1/2) :
    ∃ v : ℝ → ℝ, (∀ z, a.fastLift smoothShapes (v z)=z) ∧
      (∀ z, HasDerivAt v (a.fastSlopeProfile smoothShapes v z)⁻¹ z) ∧
      (∀ z, v (z+1)=v z+1) ∧ ContDiff ℝ (⊤ : ℕ∞) v := by
  let f := fastChart a.tune.ratio a.tune.b a.tune.U
  let U := a.tune.U
  have hU0 : U ≠ 0 := a.tune.Upos.ne'
  have hRat := a.tune.Ratiopos
  have hRat₁ := a.tune.Ratiosmall
  obtain ⟨e,he,hdeg,hd,hc⟩ := smooth_inverse_of_displacement
    (fastChart_contDiff hRat hRat₁) (fastChart_periodic _ _ _) hsmall
  let v := fun z => e (U*z)/U
  refine ⟨v,?_,?_,?_,((hc.comp (contDiff_const.mul contDiff_id)).div_const _)⟩
  · intro z
    rw [a.fastLift_chart,← a.alignU]
    change (U*(e (U*z)/U)+f (U*(e (U*z)/U)))/U=z
    rw [show U*(e (U*z)/U)=e (U*z) by field_simp [hU0],he,mul_div_cancel_left₀ _ hU0]
  · intro z
    have hline : HasDerivAt (fun x : ℝ => U*x) U z := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id z).const_mul U
    have H := ((hd (U*z)).comp z hline).div_const U
    rw [a.fastSlopeProfile_chart _ _ hRat hRat₁]
    have heq : U*v z=e (U*z) := by dsimp [v]; field_simp [hU0]
    rw [show a.tune.U*v z=U*v z by rfl,heq]
    simpa only [v,Function.comp_apply,mul_div_cancel_right₀ _ hU0] using H
  · have hp : Function.Periodic (fun x : ℝ => e x-x) 1 := fun x => by
      change e (x+1)-(x+1)=e x-x
      rw [hdeg]
      ring
    intro z
    have hP := hp.int_mul a.cells.U (U*z)
    simp only [mul_one] at hP
    have hU : U=(a.cells.U:ℝ) := a.alignU
    change e (U*(z+1))/U=e (U*z)/U+1
    rw [← hU] at hP
    have hez : e (U*(z+1))=e (U*z)+U := by
      rw [show U*(z+1)=U*z+U by ring]
      linarith only [hP]
    rw [hez,add_div,div_self hU0]

end KAM.III.History.LoudPhase
