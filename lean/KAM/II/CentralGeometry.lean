import KAM.II.CarrierBand
import KAM.II.WindowSingle

/-! Individual normalized weights and a one-sided Lipschitz
bound near the carrier. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip
variable {ω τ γ r s x : ℝ} {N L i j : ℕ}

theorem central_pos (hL : 0 < L) (hi : i ∈ centralBand L) : 0 < i := by
  rw [centralBand_iff] at hi
  omega

theorem central_le (hi : i ∈ centralBand L) : i ≤ 2*L := by
  rw [centralBand_iff] at hi
  omega

theorem central_high (hk : 2*(N+1:ℝ) ≤ L) (hi : i ∈ centralBand L) : N < i := by
  have he : 2*(N+1) ≤ L := by exact_mod_cast hk
  rw [centralBand_iff] at hi
  omega

theorem ratio_two (hL : 0 < L) (hi : i ∈ centralBand L) :
    (i:ℝ)/L ≤ 2 := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast central_le hi

theorem power_linear (hx : 0 ≤ x) (hu : x ≤ 2) (n : ℕ) :
    x^n ≤ 1+2^n*|x-1| := by
  induction n with
  | zero => simp [abs_nonneg]
  | succ n ih =>
    have he := (mul_le_mul_of_nonneg_left (le_abs_self (x-1)) (pow_nonneg hx n)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hu n) (abs_nonneg _))
    rw [pow_succ,pow_succ]
    linarith only [ih,he]

theorem rpow_linear (hx : 0 ≤ x) (hu : x ≤ 2) (hr : 0 ≤ r) :
    x^r ≤ 1+2^⌈r⌉₊*|x-1| := by
  rcases le_total x 1 with h|h
  · exact (Real.rpow_le_one hx h hr).trans (le_add_of_nonneg_right (by positivity))
  refine (Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil r)).trans ?_
  rw [Real.rpow_natCast]
  exact power_linear hx hu _

theorem weight_nonneg (h : Assumptions ω τ γ r s) (N L i : ℕ) :
    0 ≤ centralWeight ω r s N L i := by
  have hr := h.rho_pos N
  unfold centralWeight
  positivity

theorem weight_upper (h : Assumptions ω τ γ r s) (N : ℕ) (hL : 0 < L)
    (hi : i ∈ centralBand L) :
    centralWeight ω r s N L i ≤ 2^s * ((chord ω i)⁻¹)^2 / (rho ω (r-s) N * (L:ℝ)^(r-s)) := by
  have hr := h.rho_pos N
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (ratio_two hL hi) h.out) (sq_nonneg _)) (by positivity)

theorem weight_carrier (h : Assumptions ω τ γ r s)
    (hk : 2*(N+1:ℝ) ≤ L) (hi : i ∈ centralBand L) :
    centralWeight ω r s N L i ≤ 1+2^⌈r⌉₊*(|(i:ℝ)-L|/L) := by
  have hl : 0 < (L:ℝ) := by linarith [first_pos N]
  have hp : 0 < (i:ℝ) := by exact_mod_cast central_pos (Nat.cast_pos.mp hl) hi
  have hr := h.rho_pos N
  have hu := h.inv_tail (central_high hk hi)
  have h₁ : centralWeight ω r s N L i ≤ ((i:ℝ)/L)^r := by
    unfold centralWeight
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ((i:ℝ)/L)^s))
      (by positivity : 0 ≤ rho ω (r-s) N * (L:ℝ)^(r-s))).trans_eq ?_
    have he : ((i:ℝ)/L)^r = ((i:ℝ)/L)^s * ((i:ℝ)^(r-s)/(L:ℝ)^(r-s)) := by
      rw [← Real.div_rpow hp.le hl.le,← Real.rpow_add (div_pos hp hl),show s+(r-s)=r by ring]
    rw [he]
    field_simp
  apply h₁.trans
  have he : |(i:ℝ)/L-1| = |(i:ℝ)-L|/L := by rw [div_sub_one hl.ne',abs_div,abs_of_pos hl]
  rw [← he]
  exact rpow_linear (by positivity) (ratio_two (Nat.cast_pos.mp hl) hi) h.reg

end KAM.II
