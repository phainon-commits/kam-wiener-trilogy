import KAM.I.NewtonMean

noncomputable section
namespace KAM.II
open I I.Strip I.Newton MeasureTheory

/-- Adding the linear term gives a primitive on the entire working strip,
with increment equal to the constant Fourier coefficient. -/
def stripPrimitive (f : Strip.Seq) (z : ℂ) : ℂ :=
  eval (Newton.primitive f) z + f 0*z

theorem stripPrimitive_deriv {ρ : ℝ} {f : Strip.Seq} (hf : Mem ρ f) {z : ℂ} (hz : |z.im|<ρ) :
    HasDerivAt (stripPrimitive f) (eval f z) z := by
  have hm : ∀ k ≠ 0, mode k ≠ 0 := fun k hk =>
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (Newton.mode_lower hk))
  have hb (k) (hk : k ≠ 0) : ‖mode k‖⁻¹ ≤ 1 * weight 0 k := by
    rw [weight_real,one_mul]
    exact inv_le_one_of_one_le₀ (Newton.mode_lower hk)
  have he := hf.inverse_bound (m := mode) zero_le_one hm hb
  dsimp only at he
  rw [sub_zero] at he
  have hd := he.1.hasDeriv (z := z) hz
  rw [he.2.2.1] at hd
  have eq : Coeff.removeMean f = f - spike 0 (f 0) := by
    funext k
    by_cases hk : k=0
    · subst k
      simp [Coeff.removeMean,spike]
    · simp [Coeff.removeMean,spike,hk]
  rw [eq,hf.eval_sub (mem_spike _ _ _) hz.le,eval_const] at hd
  have hh := hd.add ((hasDerivAt_id' z).const_mul (f 0))
  change HasDerivAt (eval (Newton.primitive f) + fun y : ℂ => f 0*y) (eval f z) z
  rwa [mul_one,sub_add_cancel] at hh

theorem stripPrimitive_period (f : Strip.Seq) (z : ℂ) :
    stripPrimitive f (z+1)-stripPrimitive f z = f 0 := by
  unfold stripPrimitive
  rw [eval_periodic]
  ring

/-- Complex contour change confined to the strip. The proof uses only the
period increment of a primitive, so it also applies to non-real curves. -/
theorem integral_strip_pullback {ρ : ℝ} {f : Strip.Seq}
    (hf : Mem ρ f) (g d : ℝ → ℂ) (hg : ∀ x, |(g x).im|<ρ)
    (hd : ∀ x, HasDerivAt g (d x) x) (hc : Continuous d)
    (hp : g 1 = g 0+1) :
    (∫ x in (0:ℝ)..1, eval f (g x)*d x) = f 0 := by
  have hder (x : ℝ) : HasDerivAt (fun t => stripPrimitive f (g t)) (eval f (g x)*d x) x := by
    change HasDerivAt (stripPrimitive f ∘ g) _ x
    rw [mul_comm]
    exact (stripPrimitive_deriv hf (hg x)).scomp x (hd x)
  have hcF : Continuous (fun x => eval f (g x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact ((hf.hasDeriv (hz := hg x)).continuousAt).comp (hd x).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    ((hcF.mul hc).intervalIntegrable _ _),hp,stripPrimitive_period]

theorem strip_pullback_displacement {ρ R : ℝ} {f w : Strip.Seq}
    (hf : Mem ρ f) (hw : Mem R w) (hd : Mem R (D w))
    (hR : 0 < R) (hsmall : size R w<ρ) :
    (∫ x in (0:ℝ)..1, eval f ((x : ℂ)-eval w x)*(1-eval (D w) x))=f 0 := by
  let g (x : ℝ) := (x : ℂ)-eval w x
  let d (x : ℝ) := 1-eval (D w) x
  have hg (x : ℝ) : |(g x).im|<ρ := by
    dsimp [g]
    rw [zero_sub,abs_neg]
    exact (Complex.abs_im_le_norm _).trans_lt ((hw.eval_bound (by simpa using hR.le)).trans_lt hsmall)
  have hh (x : ℝ) : HasDerivAt g (d x) x := by
    have h := (hw.hasDeriv (z := (x : ℂ)) (by simpa using hR)).comp_ofReal
    exact ((hasDerivAt_id' (x : ℂ)).comp_ofReal).sub h
  have hc : Continuous d := continuous_const.sub (hd.continuous_eval hR.le)
  have hp : g 1 = g 0+1 := by
    dsimp [g]
    rw [show (1 : ℂ)=0+1 by ring,eval_periodic]
    ring
  exact integral_strip_pullback hf g d hg hh hc hp

end KAM.II
