import KAM.II.EffectiveScale

/-! Polynomial orders independent of the observations and of the small radius. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Newton Filter

def order (τ r s : ℝ) := 4*⌈τ⌉₊ + 2*⌈s⌉₊ + prec r s + 20
def steps (τ r s : ℝ) := order τ r s + ⌈s+τ+τ⌉₊ + 1

variable {τ C r s : ℝ} {W : ℕ}

theorem step_size (hw : 1 ≤ (W:ℝ)) (hf : factor τ C s ≤ W) :
    factor τ C s * (W:ℝ)^(s+τ+τ) * (↑(W^steps τ r s):ℝ)⁻¹ ≤ tiny W (order τ r s) := by
  have hp := zero_lt_one.trans_le hw
  have h₁ : (W:ℝ)^(s+τ+τ) ≤ (W:ℝ)^⌈s+τ+τ⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hw (Nat.le_ceil _)
  rw [Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hf h₁ (by positivity) hp.le)
    (by positivity : 0 ≤ ((W:ℝ)^steps τ r s)⁻¹)).trans_eq ?_
  rw [steps,pow_succ,pow_add,tiny]
  field_simp

theorem finish_size (hw : 1 ≤ (W:ℝ)) (hs : 0 ≤ s) (hc : Shell.conversion s ≤ W)
    {δ : ℝ} (hd : 0 < δ) (he : inputError δ ≤ W*δ)
    (hδ : δ = tiny W (order τ r s)) :
    Shell.conversion s * (↑(W^2):ℝ)^s * inputError δ ≤ ((W:ℝ)^prec r s)⁻¹ := by
  have hp := zero_lt_one.trans_le hw
  have h₁ : ((W:ℝ)^2)^s ≤ ((W:ℝ)^2)^⌈s⌉₊ := by
    rw [← Real.rpow_natCast _ ⌈s⌉₊]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hw) (Nat.le_ceil _)
  rw [Nat.cast_pow]
  have h₀ := Shell.conversion_pos hs
  refine (mul_le_mul (mul_le_mul hc h₁ (by positivity) hp.le) he
    (by unfold inputError;positivity) (by positivity)).trans ?_
  rw [← pow_mul,hδ,tiny,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  rw [show (W:ℝ)*(W:ℝ)^(2*⌈s⌉₊)*W*(W:ℝ)^prec r s =
    (W:ℝ)^(2*⌈s⌉₊+2+prec r s) by rw [pow_add,pow_add];ring]
  exact pow_le_pow_right₀ hw (by unfold order;omega)

theorem width_small (hw : 2000 ≤ (W:ℝ)) :
    Shell.radius (W^2:ℕ) ≤ width W ∧
    (W:ℝ)/64 ≤ (width W-Shell.radius (W^2:ℕ)) * (↑(W^2):ℝ) := by
  have hp : 0 < (W:ℝ) := by linarith
  unfold width Shell.radius
  rw [Nat.cast_pow]
  constructor <;> field_simp <;> nlinarith

theorem spend_small (hw : 2000 ≤ (W:ℝ)) {j m : ℕ} (h : j+1 ≤ m) :
    (W:ℝ)^j * tiny W m ≤ 1/2000 := by
  have he := spend (by linarith : 1 ≤ (W:ℝ)) h
  have hp : 0 < (W:ℝ) := by linarith
  have hd := tiny_pos hp m
  rw [pow_succ] at he
  linarith [mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (W:ℝ)^j * tiny W m)]

theorem input_small (hw : 2000 ≤ (W:ℝ)) {m : ℕ} (hm : 3 ≤ m)
    (he : inputError (tiny W m) ≤ W*tiny W m) :
    inputError (tiny W m) ≤ 1/2 ∧ 2*width (W^2) + inputError (tiny W m) ≤ 1/W := by
  have hp : 0 < (W:ℝ) := by linarith
  obtain ⟨h₁,h₂⟩ := width_small hw
  have h₃ := spend_small hw (by omega : 1+1 ≤ m)
  have h₄ := spend_small hw (by omega : 2+1 ≤ m)
  rw [pow_one] at h₃
  have h₅ : 2*width (W^2) = Shell.radius (W^2:ℕ) := by unfold width Shell.radius;ring
  have hi : (W:ℝ) * inputError (tiny W m) ≤ 1/2000 := by
    linarith [mul_le_mul_of_nonneg_left he hp.le]
  refine ⟨by linarith,?_⟩
  rw [h₅]
  refine (add_le_add h₁ le_rfl).trans ?_
  rw [width,add_comm,← le_sub_iff_add_le,← sub_div,le_div_iff₀ hp]
  linarith

end KAM.II.Effective
