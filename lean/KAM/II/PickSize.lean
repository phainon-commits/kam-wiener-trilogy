import KAM.II.PickLaw
import KAM.II.PureArithmetic

/-! Sizes that rule out boundary cases in the choice of carrier. -/
noncomputable section
namespace KAM.II
open I I.Strip

variable {ω τ γ r s t k x : ℝ} {P q : ℕ}

theorem amplitude_sq (h : Assumptions ω τ γ r s) (hq : 0 < q) (hp : 0 < P)
    (ht : 0 < t) (ht1 : t ≤ 1) (hk : 0 < k) (hx : 0 < x)
    (hxg : (Nat.gcd q P:ℝ)^2*x ≤ (q:ℝ)*(P:ℝ)^2) :
    amplitude ω r t P q k ^ 2 ≤ (γ⁻¹)^2*(k/x) := by
  have hw := K_pos h.irr r hq
  have hb : (q:ℝ)*K ω r q ≤ (γ⁻¹)^2 := Pure.strength_bound h.pos h.divisor h.regular hq
  rw [amplitude,mul_pow,div_pow,Real.sq_sqrt (by positivity),
    div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) hx]
  have ha := mul_le_mul_of_nonneg_right hxg (show 0 ≤ t*k*K ω r q by positivity)
  have hc := mul_le_mul_of_nonneg_right hb (show 0 ≤ (P:ℝ)^2*t*k by positivity)
  have hd := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ (γ⁻¹)^2*k*(P:ℝ)^2 by positivity)
  linarith only [ha,hc,hd]

theorem amplitude_q (h : Assumptions ω τ γ r s) (hq : 0 < q) (hp : 0 < P)
    (ht : 0 < t) (ht1 : t ≤ 1) (hk : 0 < k) :
    amplitude ω r t P q k ≤ 1+(γ⁻¹)^2*(k/q) := by
  have hx : (Nat.gcd q P:ℝ) ≤ P := by exact_mod_cast Nat.gcd_le_right q hp
  have hy := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx 2)
    (Nat.cast_nonneg (α:=ℝ) q)).trans_eq (mul_comm ..)
  have he := amplitude_sq h hq hp ht ht1 hk (by positivity) hy
  linarith only [he,sq_nonneg (amplitude ω r t P q k-1/2)]

theorem amplitude_P (h : Assumptions ω τ γ r s) (hq : 0 < q) (hp : 0 < P)
    (ht : 0 < t) (ht1 : t ≤ 1) (hk : 0 < k) :
    amplitude ω r t P q k ≤ 1+(γ⁻¹)^2*(k/P) := by
  have hx : (Nat.gcd q P:ℝ) ≤ P := by exact_mod_cast Nat.gcd_le_right q hp
  have hx' : (Nat.gcd q P:ℝ) ≤ q := by exact_mod_cast Nat.gcd_le_left P hq
  have hy : (Nat.gcd q P:ℝ)^2*(P:ℝ) ≤ (q:ℝ)*(P:ℝ)^2 := by
    rw [sq,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hx' hx (by positivity) (by positivity))
      (by positivity)
  have he := amplitude_sq h hq hp ht ht1 hk (by positivity) hy
  linarith only [he,sq_nonneg (amplitude ω r t P q k-1/2)]

end KAM.II
