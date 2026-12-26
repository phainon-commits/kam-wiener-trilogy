import KAM.II.EffectiveSmall

/-! Polynomial scales dominating the losses of a projected correction. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Newton Filter

variable {x J R M ε δ τ C : ℝ} {j n W : ℕ}

theorem step_bound (hx : 2000 ≤ x) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hj : J^2 ≤ x^j) (hr : 0 ≤ R) (hr' : R ≤ x^4*δ)
    (hg : meanError R n ≤ x^5*δ)
    (hm : 0 ≤ M) (hm' : M ≤ x^3) (he : 0 ≤ ε) (he' : ε ≤ x*δ) :
    stepError J R M ε (δ*δ) n ≤ x^(j+12)*δ*δ := by
  have hp : 1 ≤ x := by linarith
  have h0 : 0 < x := by linarith
  have hs : sourceError M ε (δ*δ) ≤ x^6*δ*δ := by
    unfold sourceError
    refine (add_le_add le_rfl (mul_le_mul (mul_le_mul hm' he' he (by positivity)) he' he
      (by positivity))).trans ?_
    rw [show δ*δ+x^3*(x*δ)*(x*δ) = (1+x^5)*δ*δ by ring]
    have hh : 1+x^5 ≤ x^6 := by
      nlinarith [one_le_pow₀ (n:=5) hp, mul_le_mul_of_nonneg_right hx (show 0 ≤ x^5 by positivity)]
    gcongr
  have hs' : (4+M)*ε + sourceError M ε (δ*δ) ≤ 2*(x^6*δ) := by
    have h₁ : 4+M ≤ x^5 := by
      have hj' : x^3+4 ≤ x^4 := by
        nlinarith [one_le_pow₀ (n:=3) hp, mul_le_mul_of_nonneg_right hx (show 0 ≤ x^3 by positivity)]
      exact (by linarith : 4+M ≤ x^4).trans (pow_le_pow_right₀ hp (by decide))
    have h₂ := mul_le_mul h₁ he' he (by positivity)
    linarith [mul_le_of_le_one_right (by positivity : 0 ≤ x^6*δ) hd']
  have h₀ : 0 ≤ (4+M)*ε + sourceError M ε (δ*δ) := by unfold sourceError; positivity
  have h₃ := hr'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hp (by decide : 4 ≤ 5)) hd.le)
  have h₄ := hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hp (by decide : 6 ≤ 11)) hd.le) hd.le)
  have hu : 0 ≤ meanError R n := by unfold meanError;positivity
  unfold stepError
  rw [pow_add,show x^j*x^12*δ*δ = x^j*(x^12*δ*δ) by ring]
  apply mul_le_mul hj _ (by unfold sourceError;positivity) (by positivity)
  have hv := mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 160)) hs' h₀
    (by positivity)
  have hw := mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 300)) hs' h₀
    (by positivity)
  linarith [mul_le_mul_of_nonneg_right (show 1040 ≤ x from by linarith)
    (by positivity : 0 ≤ x^11*δ*δ)]

theorem scale_square (_ht : 0 ≤ τ) (hc : 0 < C) (hw : 1 ≤ (W:ℝ))
    (hm : C*128^τ ≤ (W:ℝ)) :
    (scale τ C (cutLoss (W^2)))^2 ≤ (W:ℝ)^(4*⌈τ⌉₊+2) := by
  have hp : 0 < (W:ℝ) := zero_lt_one.trans_le hw
  have hi : cutLoss (W^2) = (128*(W:ℝ)^2)⁻¹ := by
    unfold cutLoss
    rw [Nat.cast_pow];field_simp
  rw [scale,hi,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv,
    Real.mul_rpow (by positivity) (by positivity),← mul_assoc]
  have h₁ : ((W:ℝ)^2)^τ ≤ ((W:ℝ)^2)^⌈τ⌉₊ := by
    rw [← Real.rpow_natCast _ ⌈τ⌉₊]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hw) (Nat.le_ceil _)
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul hm h₁ (by positivity) hp.le) 2).trans_eq ?_
  rw [mul_pow,← pow_mul,← pow_mul,← pow_add]
  congr 1;omega

theorem small_scalar (hw : 2000 ≤ (W:ℝ)) (he : 1+2*Real.exp (2*Real.pi) ≤ W)
    (hb : 4*Real.exp (4*Real.pi) ≤ W) (hd : 0 < δ)
    (hg : (1/2:ℝ)^(W^2) ≤ δ) :
    inputError δ ≤ (W:ℝ)*δ ∧ slopeError (W^2) δ ≤ (W:ℝ)^4*δ ∧
    meanError (slopeError (W^2) δ) (W^2) ≤ (W:ℝ)^5*δ ∧ bandCost W ≤ (W:ℝ)^3 := by
  have hp : 0 < (W:ℝ) := by linarith
  have h₁ : inputError δ ≤ (W:ℝ)*δ := mul_le_mul_of_nonneg_right he hd.le
  have h₂ : slopeError (W^2) δ ≤ (W:ℝ)^4*δ := by
    rw [slopeError,Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 32*(W:ℝ)^2)).trans ?_
    linarith [mul_le_mul_of_nonneg_right (by linarith : 32 ≤ (W:ℝ)) (by positivity : 0 ≤ (W:ℝ)^3*δ)]
  refine ⟨h₁,h₂,?_,?_⟩
  · unfold meanError
    have hu := one_le_pow₀ (n:=4) (by linarith : 1 ≤ (W:ℝ))
    linarith [mul_le_mul_of_nonneg_right hu hd.le,
      mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (W:ℝ)^4*δ)]
  · unfold bandCost
    linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (W:ℝ))]

end KAM.II.Effective
