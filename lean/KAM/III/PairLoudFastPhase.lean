import KAM.III.PairLoudCenters
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Exact composition identities behind the local fast phase. -/
noncomputable section
namespace KAM.III.History.LoudPhase

def fastArg (ratio b _U u : ℝ) := 1+ratio*(Real.exp (b/ratio*u)-1)
def ψ (ratio b U u : ℝ) := Real.log (fastArg ratio b U u)/b
def exponentialPrimitive (b x : ℝ) := (Real.exp (b*x)-1)/b

theorem fast_pos {ratio b U u : ℝ} (hRatio : 0 < ratio) (hRatio₁ : ratio < 1) :
    0 < fastArg ratio b U u := by
  have h : 0 < ratio*Real.exp (b/ratio*u) := mul_pos hRatio (Real.exp_pos _)
  unfold fastArg
  linarith only [h,hRatio₁]

theorem exp_fast {ratio b U u : ℝ} (hRatio : 0 < ratio) (hRatio₁ : ratio < 1) (hb : b ≠ 0) :
    Real.exp (b*ψ ratio b U u)=fastArg ratio b U u := by
  unfold ψ
  rw [mul_div_cancel₀ _ hb,Real.exp_log (fast_pos hRatio hRatio₁)]

set_option backward.isDefEq.respectTransparency false in
theorem fast_deriv {ratio b U u : ℝ} (hRatio : 0 < ratio) (hRatio₁ : ratio < 1) (hb : b ≠ 0) :
    HasDerivAt (ψ ratio b U) (Real.exp (b/ratio*u)/fastArg ratio b U u) u := by
  have hdE := (Real.hasDerivAt_exp (b/ratio*u)).comp u ((hasDerivAt_id u).const_mul (b/ratio))
  have hd₀ := (hdE.sub_const 1).const_mul ratio
  have hd : HasDerivAt (fastArg ratio b U) (b*Real.exp (b/ratio*u)) u := by
    have hEq : ratio*(Real.exp (b/ratio*u)*(b/ratio*1))=b*Real.exp (b/ratio*u) := by
      field_simp
    simpa only [fastArg,Function.comp_apply,id_eq,hEq] using! hd₀.const_add (1:ℝ)
  unfold ψ
  have hEq : b*Real.exp (b/ratio*u)/fastArg ratio b U u/b =
      Real.exp (b/ratio*u)/fastArg ratio b U u := by
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hb]
  simpa only [hEq] using (hd.log (fast_pos hRatio hRatio₁).ne').div_const b

theorem fast_slope {ratio b U u : ℝ} (hRatio : 0 < ratio) (hRatio₁ : ratio < 1) (hb : b ≠ 0) :
    Real.exp (b/ratio*u)/fastArg ratio b U u - 1 =
      (1-ratio)/ratio*(1-Real.exp (-b*ψ ratio b U u)) := by
  rw [neg_mul,Real.exp_neg,exp_fast hRatio hRatio₁ hb]
  have hQ := (fast_pos (b:=b) (U:=U) (u:=u) hRatio hRatio₁).ne'
  field_simp [hRatio.ne',hQ]
  unfold fastArg
  ring

theorem exp_primitive_comp {ratio b U u X : ℝ} (hRatio : 0 < ratio) (hRatio₁ : ratio < 1)
    (hb : b ≠ 0) (hU : U ≠ 0) :
    let η := b/(U*ratio)
    let y := U*u+ratio*U*X
    exponentialPrimitive b (X+ψ ratio b U u) =
      (1-ratio)*exponentialPrimitive b X+(Real.exp (η*y)-1)/(U*η) := by
  intro η y
  have hY : η*y=b/ratio*u+b*X := by
    unfold η y
    field_simp
  have hE : U*η=b/ratio := by unfold η; field_simp
  unfold exponentialPrimitive
  rw [mul_add,Real.exp_add,exp_fast hRatio hRatio₁ hb,hY,Real.exp_add,hE]
  unfold fastArg
  field_simp
  ring

theorem difference_cubic (x x₀ u ratio : ℝ) :
    (x₀+u)^3-(x+u)^3-(1-ratio)*(x₀^3-x^3) =
      (x₀-x)*(3*u*(x₀+x+u)+ratio*(x₀^2+x₀*x+x^2)) := by ring

theorem difference_cubic_bound {x x₀ u ratio A B e : ℝ}
    (hx : |x| ≤ A) (hx₀ : |x₀| ≤ A) (hu : |u| ≤ B) (hRatio : |ratio| ≤ e) :
    |(x₀+u)^3-(x+u)^3-(1-ratio)*(x₀^3-x^3)| ≤
      |x₀-x| *(3*B*(2*A+B)+3*e*A^2) := by
  have hA := (abs_nonneg _).trans hx
  have hB := (abs_nonneg _).trans hu
  have he := (abs_nonneg _).trans hRatio
  rw [difference_cubic,abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le ..).trans ?_) (abs_nonneg _)
  have h₀ : |x₀+x+u| ≤ 2*A+B :=
    ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hx₀ hx)) hu)).trans_eq (by ring)
  have h₁ : |x₀^2+x₀*x+x^2| ≤ 3*A^2 := by
    have h := ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl) :
      |x₀^2+x₀*x+x^2| ≤ (|x₀^2|+|x₀*x|)+|x^2|)
    rw [abs_pow,abs_mul,abs_pow] at h
    exact h.trans ((add_le_add (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hx₀ 2)
      (mul_le_mul hx₀ hx (abs_nonneg _) hA)) (pow_le_pow_left₀ (abs_nonneg _) hx 2)).trans_eq (by ring))
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) h₀
    (abs_nonneg _) (by positivity))
    ((mul_le_mul hRatio h₁ (abs_nonneg _) he).trans_eq (by ring))

end KAM.III.History.LoudPhase
