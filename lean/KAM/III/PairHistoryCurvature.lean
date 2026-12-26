import KAM.III.PairHistoryRho

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II

theorem curvature_power {ω : ℝ} {j : ℕ} (hj : 0 < j) :
    (j:ℝ)^2*K ω r j = (j:ℝ)^(2-r)*(chord ω j)⁻¹^2 := by
  have h : (0:ℝ) < j := Nat.cast_pos.mpr hj
  rw [K,div_eq_mul_inv,← inv_pow,← mul_assoc,← Real.rpow_two,← Real.rpow_add h,sub_eq_add_neg]

theorem curvature_type_two {ω : ℝ} (a : Assumptions ω 2 1 r 0) {j : ℕ} (hj : 0 < j) :
    (j:ℝ)^2*K ω r j ≤ (j:ℝ)^(0.99:ℝ) := by
  have hJ : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hc := a.divisor (j:ℤ) (by exact_mod_cast hj.ne')
  rw [Int.cast_natCast,abs_of_pos hJ,Real.rpow_two] at hc
  have hs : (chord ω j)⁻¹ ≤ (j:ℝ)^2 := (inv_le_iff_one_le_mul₀
    (chord_pos a.irr (by exact_mod_cast hj.ne'))).2 (by
    simpa only [mul_comm,chord] using hc)
  have hC : 0 < chord ω (j:ℤ) := chord_pos a.irr (by exact_mod_cast hj.ne')
  rw [curvature_power hj]
  calc
    _ ≤ (j:ℝ)^(2-r)*((j:ℝ)^2)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hs 2) (by positivity)
    _ = _ := by
      rw [← pow_mul,show (2:ℕ)*2=4 by decide,← Real.rpow_natCast,← Real.rpow_add hJ]
      norm_num [r]

theorem history_curvature {ω : ℝ} (a : Assumptions ω 2 1 r 0) {N n : ℕ}
    (w : Window ω N) (b : Block) (h : 0 < n)
    (hu : b.U.curr = CF.den a.irr n) (hp : b.P.curr = CF.den a.irr (n+1))
    (hQ : b.Q.curr = CF.den a.irr (n+2)) (he : w.u = CF.pair a.irr (n+1)) :
    w.curvature r ≤ 4*(b.P.curr:ℝ)^(0.495:ℝ) := by
  let p := (b.P.curr:ℝ)
  let u := (b.U.curr:ℝ)
  have hp₁ : 1 ≤ p := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hp₀ := zero_lt_one.trans_le hp₁
  have hu₀ : 0 < u := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have hwp : w.P = b.P.curr := (congrArg CF.Pair.q he).trans hp.symm
  have hwq : w.Q = b.Q.curr := (congrArg CF.Pair.Q he).trans hQ.symm
  have hUP : u^(0.99:ℝ) ≤ p^(0.495:ℝ) := by
    rw [show (0.99:ℝ)=2*0.495 by norm_num,Real.rpow_mul hu₀.le,Real.rpow_two]
    exact Real.rpow_le_rpow (sq_nonneg _) b.P_ge_square (by norm_num)
  apply w.curvature_le
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl|hi₀
  · simp [K_zero]
    positivity
  by_cases hiu : i ≤ b.U.curr
  · exact (curvature_type_two a hi₀).trans (((Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hiu) (by norm_num : (0:ℝ) ≤ 0.99)).trans hUP).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have hip : i ≤ b.P.curr := hi.trans_eq hwp
  rcases lt_or_eq_of_le hip with hiP|rfl
  · let v := CF.pair a.irr n
    have hv := Fixed.strict a.irr h
    have hiP' : i < v.Q := hiP.trans_eq hp
    have hV : (chord ω i)⁻¹ ≤ p := by
      have hc := chord_pos a.irr (by exact_mod_cast hi₀.ne' : (i:ℤ) ≠ 0)
      have hh := (v.chord_pair hv).1.trans
        (mul_le_mul_of_nonneg_left (v.chord_best hv hi₀ hiP') v.Qpos.le)
      apply (inv_le_iff_one_le_mul₀ hc).2
      change 2 ≤ (CF.den a.irr (n+1):ℝ)*chord ω i at hh
      rw [← hp] at hh
      exact (by norm_num : (1:ℝ)≤2).trans hh
    have hC : 0 < chord ω (i:ℤ) := chord_pos a.irr (by exact_mod_cast hi₀.ne')
    have hp₂ : p ≤ 2*u^2 := by
      unfold p u
      have h := b.U_valid.2
      have h' := Nat.le_mul_of_pos_left b.U.curr (b.U_valid.1.trans_le b.U_valid.2)
      exact_mod_cast (show b.P.curr ≤ 2*b.U.curr^2 by
        change b.U.curr*b.U.curr+b.U.prev ≤ 2*b.U.curr^2
        rw [pow_two]; omega)
    rw [curvature_power hi₀]
    calc
      _ ≤ u^(2-r)*p^2 :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos hu₀ (Nat.cast_le.mpr (le_of_not_ge hiu))
          (by norm_num [r])) (pow_le_pow_left₀ (by positivity) hV 2) (by positivity) (by positivity)
      _ ≤ u^(2-r)*(2*u^2)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hp₀.le hp₂ 2) (by positivity)
      _ = 4*u^(0.99:ℝ) := by
        rw [show (2*u^2)^2=4*u^(4:ℝ) by
          rw [show (4:ℝ)=2+2 by norm_num,Real.rpow_add hu₀,Real.rpow_two]; ring,
          mul_left_comm,← Real.rpow_add hu₀]
        congr 2
        norm_num [r]
      _ ≤ _ := mul_le_mul_of_nonneg_left hUP (by norm_num)
  · have hK := w.u.K_le_W w.strict r
    change K ω r w.P ≤ (w.P:ℝ)^(-r)*(w.Q:ℝ)^2 at hK
    rw [hwp,hwq] at hK
    calc
      _ ≤ p^2*(p^(-r)*(b.Q.curr:ℝ)^2) := mul_le_mul_of_nonneg_left hK (sq_nonneg p)
      _ ≤ p^2*(p^(-r)*(2*p^(1.72:ℝ))^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) b.Q_bounds.2 2) (by positivity)) (sq_nonneg p)
      _ = 4*p^(0.43:ℝ) := by
        rw [show (2*p^(1.72:ℝ))^2=4*p^(1.72+1.72:ℝ) by rw [Real.rpow_add hp₀]; ring,
          show p^2*(p^(-r)*(4*p^(1.72+1.72:ℝ))) = 4*(p^(2:ℝ)*p^(-r)*p^(1.72+1.72:ℝ)) by
            rw [Real.rpow_two]; ring,
          ← Real.rpow_add hp₀,← Real.rpow_add hp₀]
        congr 2
        norm_num [r]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)) (by norm_num)

end KAM.III.History
