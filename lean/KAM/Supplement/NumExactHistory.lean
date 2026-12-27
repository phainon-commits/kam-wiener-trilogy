import KAM.Supplement.WidePrevious

/-! Exact powers of the bound on the delay between pairs. -/
noncomputable section
namespace KAM.III.ReadyPairs

open KAM.I

variable {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)

private theorem delay_power_inequality (j : ℕ) :
    (h.Q j:ℝ)^(3.01:ℝ) ≤ h.H*(h.U (j+1):ℝ)^(1.01:ℝ) := by
  have hu : 0 < (h.U (j+1):ℝ) := Nat.cast_pos.mpr (den_pos hw _)
  have hq : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (den_pos hw _)
  have he : (h.U (j+1):ℝ)^(-(1.01:ℝ)) ≤ h.H*(h.Q j:ℝ)^(-(3.01:ℝ)) := by
    simpa only [show 4-r= -(1.01:ℝ) by norm_num [r],show 2-r= -(3.01:ℝ) by norm_num [r]] using
      h.delay_eq j
  rw [Real.rpow_neg hu.le,Real.rpow_neg hq.le,inv_eq_one_div,← div_eq_mul_inv,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hq _),one_mul] at he
  exact he

/-- The next initial denominator with the explicit constant arising from the delay. -/
theorem delayed_initial_exact (j : ℕ) :
    h.H^(-100/101:ℝ)*(h.Q j:ℝ)^(301/101:ℝ) ≤ (h.U (j+1):ℝ) := by
  have hH : 0 < h.H := zero_lt_one.trans_le h.H_ge
  have hq : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (den_pos hw _)
  apply (Real.rpow_le_rpow_iff (by positivity) (Nat.cast_nonneg _) (by norm_num : (0:ℝ)<1.01)).mp
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hH.le,← Real.rpow_mul hq.le,
    show (-100/101:ℝ)*1.01 = -1 by norm_num,show (301/101:ℝ)*1.01 = 3.01 by norm_num,
    Real.rpow_neg_one]
  exact (inv_mul_le_iff₀ hH).2 (h.delay_power_inequality j)

/-- The previous terminal denominator with the precise exponent before absorbing the delay. -/
theorem previous_Q_exact (j : ℕ) :
    (h.Q j:ℝ) ≤ h.H^(100/301:ℝ)*(h.P (j+1):ℝ)^(101/602:ℝ) := by
  let u : ℝ := h.U (j+1)
  let p : ℝ := h.P (j+1)
  have hH : 0 < h.H := zero_lt_one.trans_le h.H_ge
  have hp : 0 < p := Nat.cast_pos.mpr (den_pos hw _)
  have hu : 0 < u := Nat.cast_pos.mpr (den_pos hw _)
  have hb : u^2 ≤ p := by dsimp [u,p]; exact_mod_cast (h.P_bounds (j+1)).1
  have hu' : u^(1.01:ℝ) ≤ p^(0.505:ℝ) := by
    rw [show (1.01:ℝ)=2*0.505 by norm_num,Real.rpow_mul hu.le,Real.rpow_two]
    exact Real.rpow_le_rpow (sq_nonneg _) hb (by norm_num)
  change (h.Q j:ℝ) ≤ h.H^(100/301:ℝ)*p^(101/602:ℝ)
  apply (Real.rpow_le_rpow_iff (Nat.cast_nonneg _) (by positivity) (by norm_num : (0:ℝ)<3.01)).mp
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hH.le,← Real.rpow_mul hp.le,
    show (100/301:ℝ)*3.01 = 1 by norm_num,show (101/602:ℝ)*3.01 = 0.505 by norm_num,
    Real.rpow_one]
  exact (h.delay_power_inequality j).trans (mul_le_mul_of_nonneg_left hu' hH.le)

/-- The exact exponent for a past jump, given its bound in terms of the previous denominator. -/
theorem earlier_jump_product_power_exact (j : ℕ) {a b : ℝ}
    (hab : a*b ≤ 2*(h.Q j:ℝ)^(68/43:ℝ)) :
    a*b ≤ 2*h.H^(6800/12943:ℝ)*(h.P (j+1):ℝ)^(3434/12943:ℝ) := by
  have hH : 0 ≤ h.H := zero_le_one.trans h.H_ge
  have hp : 0 ≤ (h.P (j+1):ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ 2*(h.Q j:ℝ)^(68/43:ℝ) := hab
    _ ≤ 2*(h.H^(100/301:ℝ)*(h.P (j+1):ℝ)^(101/602:ℝ))^(68/43:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (h.previous_Q_exact j)
        (by norm_num)) (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hH _) (Real.rpow_nonneg hp _),
        ← Real.rpow_mul hH,← Real.rpow_mul hp,
        show (100/301:ℝ)*(68/43) = 6800/12943 by norm_num,
        show (101/602:ℝ)*(68/43) = 3434/12943 by norm_num,mul_assoc]


/-- Before the current pair, the exceptional steps after the fixed prefix obey the exact exponent. -/
theorem earlier_jump_product_exact (j i : ℕ) (hstart : h.index 0 ≤ i)
    (hi : i < h.index (j+1)) (hjump : (2:ℝ)*(CF.den hw i) < CF.den hw (i+1)) :
    (CF.den hw i:ℝ)*(CF.den hw (i+1):ℝ) ≤
      2*h.H^(6800/12943:ℝ)*(h.P (j+1):ℝ)^(3434/12943:ℝ) := by
  obtain ⟨a,ha⟩ : ∃ a, i=h.index a ∨ i=h.index a+1 := by
    by_contra! hn
    have hs := congrArg (fun n : ℕ => (n:ℝ)) (h.ordinary i hstart (fun a => hn a))
    rw [Nat.cast_add] at hs
    have hm : (CF.den hw (i-1):ℝ) ≤ CF.den hw i :=
      Nat.cast_le.mpr (KAM.II.den_mono hw (Nat.sub_le i 1))
    linarith
  have haj : a ≤ j := by
    by_contra! hh
    have hm := h.index_mono (show j+1 ≤ a by omega)
    rcases ha with ha|ha <;> omega
  let p : ℝ := h.P a
  let q : ℝ := h.Q a
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (den_pos hw _)
  have hq : 1 ≤ q := Nat.one_le_cast.mpr (den_pos hw _)
  have hp₀ := zero_le_one.trans hp
  have hq₀ := zero_le_one.trans hq
  have hpq : p^(1.72:ℝ) ≤ 2*q := by
    have hh := (h.Q_bounds a).1
    change p^(1.72:ℝ)/2 ≤ q at hh
    linarith
  have hqj : q ≤ (h.Q j:ℝ) := by
    have hm := h.index_mono haj
    exact Nat.cast_le.mpr (KAM.II.den_mono hw (by omega))
  apply h.earlier_jump_product_power_exact j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq₀ hqj (by norm_num)) (by norm_num))
  rcases ha with ha|ha
  · subst i
    change (h.U a:ℝ)*p ≤ 2*q^(68/43:ℝ)
    have hu : (h.U a:ℝ) ≤ p^(1/2:ℝ) := by
      have hb : (h.U a:ℝ)^2 ≤ p := by dsimp [p]; exact_mod_cast (h.P_bounds a).1
      have hc := Real.rpow_le_rpow (sq_nonneg (h.U a:ℝ)) hb (by norm_num : (0:ℝ) ≤ 1/2)
      rwa [← Real.rpow_two,← Real.rpow_mul (Nat.cast_nonneg _),
        show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one] at hc
    calc
      _ ≤ p^(1/2:ℝ)*p := mul_le_mul_of_nonneg_right hu hp₀
      _ = p^(1.5:ℝ) := by rw [← Real.rpow_add_one (by linarith : p ≠ 0)]; norm_num
      _ ≤ p^(1.72:ℝ) := Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
      _ ≤ 2*q := hpq
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hq (by norm_num : (1:ℝ) ≤ 68/43)
  · subst i
    change p*q ≤ 2*q^(68/43:ℝ)
    have ha : p ≤ 2*q^(25/43:ℝ) := by
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg hp₀ _) hpq (by norm_num : (0:ℝ) ≤ 25/43)
      rw [← Real.rpow_mul hp₀,show (1.72:ℝ)*(25/43)=1 by norm_num,
        Real.rpow_one,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hq₀] at hh
      have h2 : (2:ℝ)^(25/43:ℝ) ≤ 2 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (25/43:ℝ) ≤ 1)
      exact hh.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    calc
      _ ≤ (2*q^(25/43:ℝ))*q := mul_le_mul_of_nonneg_right ha hq₀
      _ = _ := by
        rw [mul_assoc,← Real.rpow_add_one (by linarith : q ≠ 0)]
        congr 2
        norm_num

end KAM.III.ReadyPairs
