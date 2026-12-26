import KAM.III.PairThird
import KAM.II.ArithmeticFixed

noncomputable section
namespace KAM.III.SparsePairs
open KAM.I KAM.I.Strip KAM.II
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
theorem row_power {q : ℕ} (hq : 0 < q) :
    (q:ℝ)^2*K ω r q = (q:ℝ)^(2-r) / (chord ω q)^2 := by
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr hq
  rw [K,← Real.rpow_two,← mul_div_assoc,← Real.rpow_add hp,sub_eq_add_neg]

include h

theorem row_global {q : ℕ} (hq : 0 < q) :
    (q:ℝ)^2*K ω r q ≤ (q:ℝ)^(0.99:ℝ) := by
  have hqR : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hK := h.data.divisor.K_bound h.data.pos q
  have he : (q:ℝ)^2*K ω r q = K ω 4 q*(q:ℝ)^(6-r) := by
    rw [row_power hq,K,div_mul_eq_mul_div,← Real.rpow_add hqR]
    congr 1
    ring
  rw [he]
  norm_num at hK
  exact (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hqR.le _)).trans_eq
    (by rw [one_mul,show 6-r=0.99 by norm_num [r]])

theorem curvature_global {N : ℕ} (w : Window ω N) :
    w.curvature r ≤ (w.P:ℝ)^(0.99:ℝ) := by
  apply w.curvature_le
  intro q hq
  rcases Nat.eq_zero_or_pos q with rfl|hq'
  · simp
    positivity
  exact (h.row_global hq').trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hq) (by norm_num))

theorem curvature_U {N : ℕ} (w : Window ω N) (j : ℕ) (he : w.u = CF.pair hw (h.index j)) :
    w.curvature r ≤ w.baseWeight r := by
  have hp : w.P = h.U j := congrArg CF.Pair.q he
  have hq : w.Q = h.P j := congrArg CF.Pair.Q he
  have hbase : (h.U j:ℝ)^(0.99:ℝ) ≤ w.baseWeight r := by
    unfold Window.baseWeight Window.jumpWeight
    rw [hp,hq]
    apply le_max_of_le_right
    have hu : 0 < (h.U j:ℝ) := Nat.cast_pos.mpr (den_pos hw _)
    have hUsq : (h.U j:ℝ)^2 ≤ h.P j := by exact_mod_cast (h.P_bounds j).1
    have hs := pow_le_pow_left₀ (sq_nonneg (h.U j:ℝ)) hUsq 2
    have he : (h.U j:ℝ)^(2-r)*((h.U j:ℝ)^2)^2 = (h.U j:ℝ)^(0.99:ℝ) := by
      rw [← pow_mul, show (2:ℕ)*2=4 by decide, ← Real.rpow_natCast,
        ← Real.rpow_add hu]
      norm_num [r]
    rw [← he]
    exact mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hu.le _)
  exact (h.curvature_global w).trans (by simpa only [hp] using hbase)
theorem curvature_P {N : ℕ} (w : Window ω N) (j : ℕ) (he : w.u = CF.pair hw (h.index j+1)) :
    w.curvature r ≤ 4*(h.P j:ℝ)^(0.495:ℝ) := by
  have hp : w.P = h.P j := congrArg CF.Pair.q he
  let p : ℝ := h.P j
  let u : ℝ := h.U j
  have hP₁ : 1 ≤ p := Nat.one_le_cast.mpr (den_pos hw _)
  have hP := zero_lt_one.trans_le hP₁
  have hU : 0 < u := Nat.cast_pos.mpr (den_pos hw _)
  have hUsq : u^2 ≤ p := by dsimp [u,p]; exact_mod_cast (h.P_bounds j).1
  have hUpow : u^(0.99:ℝ) ≤ p^(0.495:ℝ) := by
    rw [show (0.99:ℝ)=2*0.495 by norm_num,Real.rpow_mul hU.le,Real.rpow_two]
    exact Real.rpow_le_rpow (sq_nonneg _) hUsq (by norm_num)
  apply w.curvature_le
  intro q hqp
  rw [hp] at hqp
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · simp
    positivity
  rcases le_or_gt q (h.U j) with hqu|hqu
  · refine (h.row_global hq).trans (?_ : (q:ℝ)^(0.99:ℝ) ≤ 4*p^(0.495:ℝ))
    exact ((Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hqu) (by norm_num)).trans hUpow).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hP.le _) (by norm_num))
  by_cases hqp' : q < h.P j
  · let v := CF.pair hw (h.index j)
    have huv : v.q < v.Q := KAM.II.Fixed.strict hw (by have := h.index_ge j; omega)
    have hB := (v.chord_pair huv).1.trans
      (mul_le_mul_of_nonneg_left (v.chord_best huv hq hqp') v.Qpos.le)
    have hc := chord_pos hw (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0)
    have hI : (chord ω q)⁻¹ ≤ p := (inv_le_iff_one_le_mul₀ hc).2 (by exact (by norm_num : (1:ℝ)≤2).trans hB)
    rw [row_power hq,div_eq_mul_inv,← inv_pow]
    refine (mul_le_mul (Real.rpow_le_rpow_of_nonpos hU (Nat.cast_le.mpr hqu.le) (by norm_num [r]))
      (pow_le_pow_left₀ (by positivity) hI 2) (by positivity) (by positivity)).trans ?_
    have hP₂ : p ≤ 2*u^2 := by dsimp [u,p]; exact_mod_cast (h.P_bounds j).2
    calc
      u^(2-r)*p^2 ≤ u^(2-r)*(2*u^2)^2 := by gcongr
      _ = 4*u^(0.99:ℝ) := by
        rw [show (2*u^2)^2 = 4*u^(4:ℝ) by rw [show (4:ℝ)=2+2 by norm_num,Real.rpow_add hU,Real.rpow_two]; ring,
          mul_left_comm,← Real.rpow_add hU]
        congr 2
        norm_num [r]
      _ ≤ _ := mul_le_mul_of_nonneg_left hUpow (by norm_num)
  have hEq : q=h.P j := by omega
  subst q
  let v := CF.pair hw (h.index j+1)
  have huv : v.q < v.Q := KAM.II.Fixed.strict hw (by omega)
  have hbound := v.K_le_W huv r
  change K ω r (h.P j) ≤ v.W r at hbound
  calc
    _ ≤ p^2*(4*p^(-(1.57:ℝ))) :=
      mul_le_mul_of_nonneg_left (hbound.trans (h.W_P_upper j)) (sq_nonneg _)
    _ = 4*p^(0.43:ℝ) := by
      rw [mul_left_comm,← Real.rpow_two,← Real.rpow_add hP]
      congr 2
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num)) (by norm_num)

end KAM.III.SparsePairs
