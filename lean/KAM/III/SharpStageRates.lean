import KAM.III.SharpStages

/-! Scale calculations for the observation test and the unweighted error. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem stop_decay (hp : 0 < P) :
    (stop P:ℝ)^(-r) ≤ 2^r*(P:ℝ)^(-r)*decay P := by
  have hp' : (0:ℝ) < P := by positivity
  have hh : (P:ℝ)^(1.001:ℝ)/2 ≤ (stop P:ℝ) := by
    have hu := mul_le_mul_of_nonneg_right (depth_bounds hp).1 hp'.le
    rw [div_mul_eq_mul_div,← Real.rpow_add_one hp'.ne'] at hu
    rw [show (0.001:ℝ)+1 = 1.001 by norm_num] at hu
    rw [stop,Nat.cast_mul]
    exact hu
  have he := Real.rpow_le_rpow_of_nonpos (by positivity) hh (by norm_num [r] : -r ≤ 0)
  rw [Real.div_rpow (by positivity) (by norm_num),← Real.rpow_mul hp'.le,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul] at he
  apply he.trans
  rw [decay,mul_assoc,← Real.rpow_add hp',mul_comm (2^r)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp)
    (by norm_num [r])) (by positivity)

theorem start_decay (hp : 0 < P) (hl : start P < L) :
    (L:ℝ)^(-r) ≤ (P:ℝ)^(-r)*(P:ℝ)^(0.1002:ℝ) := by
  have hh : (P:ℝ)^(0.98:ℝ) ≤ L := (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hl)
  have he := Real.rpow_le_rpow_of_nonpos (by positivity) hh (by norm_num [r] : -r ≤ 0)
  rw [← Real.rpow_mul (Nat.cast_nonneg _),
    show (0.98:ℝ)* -r = -r+0.1002 by norm_num [r], Real.rpow_add (by positivity)] at he
  exact he

theorem jacobi_decay (hp : 0 < P) (hl : start P < L)
    (ht : t ≤ 8*(P:ℝ)^(-0.1499:ℝ)) :
    (L:ℝ)^(-r)*((P:ℝ)^(0.00701:ℝ)*t) ≤ 8*(P:ℝ)^(-r)*decay P := by
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (P:ℝ)^(0.00701:ℝ))) (by positivity : 0 ≤ (L:ℝ)^(-r))).trans
  apply (mul_le_mul_of_nonneg_right (start_decay hp hl) (by positivity)).trans
  have hp' : (0:ℝ) < P := by positivity
  have he : (P:ℝ)^(0.1002:ℝ)*(P:ℝ)^(0.00701:ℝ)*(P:ℝ)^(-0.1499:ℝ) ≤ decay P := by
    rw [← Real.rpow_add hp',← Real.rpow_add hp',decay]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (P:ℝ)^(-r))]

theorem lattice_decay (hp : 0 < P) (hl : start P < L)
    (hq : (P:ℝ)^(1.72:ℝ)/2 ≤ Q) :
    (L:ℝ)^(-r)*((3:ℝ)*stop P*(P:ℝ)^2) ≤ 12*unitScale P Q*decay P := by
  have hp' : (0:ℝ) < P := by positivity
  have hu := pow_le_pow_left₀ (by positivity) hq 2
  rw [div_pow,← Real.rpow_natCast _ 2,← Real.rpow_mul hp'.le] at hu
  apply (mul_le_mul_of_nonneg_right (start_decay hp hl) (by positivity)).trans
  have hv := mul_le_mul_of_nonneg_left (stop_bound hp)
    (by positivity : 0 ≤ (P:ℝ)^(0.1002:ℝ)*(P:ℝ)^2)
  have hh : (P:ℝ)^(0.1002:ℝ)*(P:ℝ)^2*(P:ℝ)^(1.001:ℝ) ≤ 4*(Q:ℝ)^2*decay P := by
    have ht : (P:ℝ)^((1.72:ℝ)*((2:ℕ):ℝ)) ≤ 4*(Q:ℝ)^2 := by linarith only [hu]
    apply le_trans _ (mul_le_mul_of_nonneg_right ht (decay_pos hp).le)
    rw [← Real.rpow_two,← Real.rpow_add hp',← Real.rpow_add hp',decay,← Real.rpow_add hp']
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp) (by norm_num)
  unfold unitScale
  linarith only [mul_le_mul_of_nonneg_left (hv.trans hh) (by positivity : 0 ≤ (P:ℝ)^(-r))]

end KAM.III.Sharp
