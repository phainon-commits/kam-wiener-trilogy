import KAM.II.EffectiveBase

/-! Explicit integer exponents for the internal tolerance and phase mesh. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Strip
variable {ω τ γ r s t : ℝ} {N W : ℕ}

def prec (r s : ℝ) := ⌈r-s⌉₊ + 2
def mesh (τ r s : ℝ) := ⌈s+τ+τ⌉₊ + 1 + prec r s

theorem head_lower (a : Assumptions ω τ γ r s) (N : ℕ) :
    (↑(N+1:ℕ):ℝ)^(-(r-s)) ≤ 4 * rho ω (r-s) N := by
  have hp : 0 < chord ω (↑(N+1:ℕ):ℤ) := chord_pos a.irr (by omega)
  have hb : chord ω (↑(N+1:ℕ):ℤ) ≤ 2 := by
    rw [chord_eq]
    linarith [Real.sin_le_one (Real.pi * err ω (↑(N+1:ℕ):ℤ))]
  have hh := a.le_rho (Nat.lt_succ_self N)
  rw [K] at hh
  exact ((div_le_iff₀' (by positivity)).mp hh).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (a.rho_pos N).le)

theorem tolerance (a : Assumptions ω τ γ r s) (w : Window ω N)
    (ht : 0 < t) (ht' : t ≤ 1) :
    ((w.W t:ℝ)^prec r s)⁻¹ ≤ 4 * (t^2 * rho ω (r-s) N) := by
  have hp := w.W_pos t
  have hh : 1 ≤ (w.W t:ℝ) := Nat.one_le_cast.mpr (by have := w.W_ge t;omega)
  have hx : (w.W t:ℝ)⁻¹ ≤ t := (inv_le_iff_one_le_mul₀ hp).mpr ((first_ge N).trans (w.Q_ge.trans ((w.W_mul ht).trans_eq (mul_comm _ _))))
  have hpow : ((w.W t:ℝ)^⌈r-s⌉₊)⁻¹ ≤ 4 * rho ω (r-s) N := by
    rw [← Real.rpow_natCast,← Real.rpow_neg hp.le]
    exact (Real.rpow_le_rpow_of_exponent_le hh (neg_le_neg (Nat.le_ceil _))).trans
      ((Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr (w.W_N ht ht'))
        (by linarith [a.weight] : -(r-s) ≤ 0)).trans (head_lower a _))
  rw [prec,pow_add,mul_inv,← inv_pow _ 2]
  refine (mul_le_mul hpow (pow_le_pow_left₀ (by positivity) hx 2)
    (by positivity) (mul_nonneg (by norm_num) (a.rho_pos N).le)).trans_eq ?_
  ring

theorem mesh_error (τ r s : ℝ) (hw : 1 ≤ (W:ℝ)) (hn : N+1 ≤ W) (ht : 0 < t) (ht' : t ≤ 1)
    {M : ℝ} (hm : 0 ≤ M) :
    M * (W:ℝ)^(s+τ+τ) * ((10*N+4:ℝ)*t/↑(W^mesh τ r s)) ≤
      14 * M * ((W:ℝ)^prec r s)⁻¹ := by
  have hp : 0 < (W:ℝ) := by linarith
  have hn' : (N:ℝ)+1 ≤ W := by exact_mod_cast hn
  have hh : (10*N+4:ℝ)*t ≤ 14*W :=
    (mul_le_of_le_one_right (by positivity) ht').trans (by linarith)
  have he : (W:ℝ)^(s+τ+τ) ≤ (W:ℝ)^⌈s+τ+τ⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hw (Nat.le_ceil _)
  rw [Nat.cast_pow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he hm)
    (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (W:ℝ)^mesh τ r s))
    (by positivity) (by positivity)).trans_eq ?_
  rw [mesh,pow_add,pow_succ]
  field_simp

end KAM.II.Effective
