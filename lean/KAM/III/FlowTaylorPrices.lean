import KAM.III.FlowJetScales

/-! Arithmetic of recovering one derivative by a short rotation. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open Filter KAM.II KAM.III.Moment KAM.III.Lattice
variable {ω p t V x y z m n a e : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j L K : ℕ}

def frequency (V : ℝ) := 2*Real.pi*V

theorem unit_le_frequency (hv : 1 ≤ V) : 1 ≤ frequency V :=
  one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) hv

theorem le_frequency (hv : 0 ≤ V) : V ≤ frequency V :=
  le_mul_of_one_le_left hv (by linarith [Real.two_le_pi])

theorem component_five (hv : 1 ≤ V) (hp : 0 < p) (ha : 0 ≤ a) (hy : 0 ≤ y)
    {R : ℝ} (hr : R^2 ≤ V*p) :
    2*V*p*(frequency V ^ 5*a) + R^2*(frequency V ^ 5*y)/(V*p) ≤
      frequency V ^ 6*(2*p*a+y) := by
  have hv' := zero_lt_one.trans_le hv
  have hq := unit_le_frequency hv
  have hi := le_frequency hv'.le
  have h₁ := mul_le_mul_of_nonneg_right hi
    (show 0 ≤ 2*p*frequency V^5*a by have := zero_le_one.trans hq; positivity)
  have h₂ : R^2*(frequency V ^ 5*y)/(V*p) ≤ frequency V ^ 5*y :=
    (div_le_iff₀ (by positivity)).mpr (by
      rw [mul_comm (frequency V ^ 5*y)]
      exact mul_le_mul_of_nonneg_right hr (by have := zero_le_one.trans hq; positivity))
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by decide : 5 ≤ 6)) hy
  linarith only [h₁,h₂,h₃]

theorem component_six (hv : 1 ≤ V) (hp : 0 < p) (ha : 0 ≤ a) (hy : 0 ≤ y)
    {R : ℝ} (hr : R^3 ≤ V^3*p) :
    2*V*p*(frequency V ^ 6*a) + R^3*(frequency V ^ 5*y)/(V*p) ≤
      frequency V ^ 7*(2*p*a+y) := by
  have hv' := zero_lt_one.trans_le hv
  have hq := zero_le_one.trans (unit_le_frequency hv)
  have hi := le_frequency hv'.le
  have h₁ := mul_le_mul_of_nonneg_right hi (show 0 ≤ 2*p*frequency V^6*a by positivity)
  have h₂ : R^3*(frequency V ^ 5*y)/(V*p) ≤ frequency V ^ 7*y := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    have h₃ := mul_le_mul_of_nonneg_right hr (show 0 ≤ frequency V^5*y by positivity)
    have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv'.le hi 2)
      (show 0 ≤ V*p*frequency V^5*y by positivity)
    linarith only [h₃,h₄]
  linarith only [h₁,h₂]

theorem off_six (hv : 1 ≤ V) (hp : 0 < p) (ha : 0 ≤ a)
    {R : ℝ} (hr : R^2 ≤ V*p) :
    R^2*(frequency V ^ 4*(V*a)) ≤ frequency V ^ 6*(p*a) := by
  have hv' := zero_lt_one.trans_le hv
  have hq := zero_le_one.trans (unit_le_frequency hv)
  have hi := le_frequency hv'.le
  have h₁ := mul_le_mul_of_nonneg_right hr (show 0 ≤ frequency V^4*(V*a) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv'.le hi 2)
    (show 0 ≤ p*frequency V^4*a by positivity)
  linarith only [h₁,h₂]

end KAM.III.Flow
