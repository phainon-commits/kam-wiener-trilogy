import KAM.III.PairRanges

noncomputable section
namespace KAM.III.SparsePairs
open KAM.I KAM.II
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

theorem gain_sqrt_decreasing (P Q F : ℝ) (_hF : 0 ≤ F) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) :
    gain r P Q y * Real.sqrt (y*F) ≤ gain r P Q x * Real.sqrt (x*F) := by
  have hy := hx.trans_le hxy
  have he (z : ℝ) (hz : 0 < z) :
      gain r P Q z * Real.sqrt (z*F) =
        ((P*Q)^2*Real.sqrt F)*z^(-r-2+1/2:ℝ) := by
    rw [gain,Real.sqrt_mul hz.le,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
    rw [show (P*Q)^2*z^(-r-2)*(z^(1/2:ℝ)*F^(1/2:ℝ)) =
      ((P*Q)^2*F^(1/2:ℝ))*(z^(-r-2)*z^(1/2:ℝ)) by ring,← Real.rpow_add hz]
  rw [he y hy,he x hx]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num [r]))
    (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))

theorem crossing_gain (j : ℕ) :
    gain r (h.P j) (h.Q j) (kStar (h.P j)) ≤ (2:ℝ)^r*(h.Q j:ℝ)^(2-r) := by
  let p : ℝ := h.P j
  let q : ℝ := h.Q j
  have hp : 0 < p := Nat.cast_pos.mpr (den_pos hw _)
  have hq : 0 < q := Nat.cast_pos.mpr (den_pos hw _)
  have hr : 0 ≤ r := by norm_num [r]
  have hc : (q / p^(1.72:ℝ))^r ≤ (2:ℝ)^r :=
    Real.rpow_le_rpow (by positivity) ((div_le_iff₀ (by positivity)).2 (h.Q_bounds j).2) hr
  change gain r p q (kStar p) ≤ _
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hq.le _))
  unfold gain kStar
  rw [← Real.rpow_mul hp.le,alpha_eq,Real.div_rpow hq.le (Real.rpow_nonneg hp.le _),
    ← Real.rpow_mul hp.le]
  have hE : (2+1.72*r)/(r+2)*(-r-2) = -2-1.72*r := by norm_num [r]
  rw [hE,show -2-1.72*r = -(2:ℝ)+(-(1.72*r)) by ring,
    Real.rpow_add hp,Real.rpow_neg hp.le,Real.rpow_two,Real.rpow_neg hp.le,
    div_eq_mul_inv,show (q^r*(p^(1.72*r))⁻¹)*q^(2-r) =
      (q^r*q^(2-r))*(p^(1.72*r))⁻¹ by ring,← Real.rpow_add hq,
    show r+(2-r)=2 by ring,Real.rpow_two,mul_pow]
  field_simp [hp.ne']

theorem W_P_upper (j : ℕ) :
    (CF.pair hw (h.index j+1)).W r ≤ 4*(h.P j:ℝ)^(-(1.57:ℝ)) := by
  let p : ℝ := h.P j
  have hp : 0 < p := Nat.cast_pos.mpr (den_pos hw _)
  change p^(-r)*(h.Q j:ℝ)^2 ≤ _
  calc
    _ ≤ p^(-r)*(2*p^(1.72:ℝ))^2 := by gcongr; exact (h.Q_bounds j).2
    _ = 4*p^(-(1.57:ℝ)) := by
      rw [show (2*p^(1.72:ℝ))^2 = 4*p^(1.72+1.72:ℝ) by
        rw [Real.rpow_add hp]; ring,
        mul_left_comm,← Real.rpow_add hp]
      congr 2
      norm_num [r]
    _ = _ := rfl

theorem transition_sqrt (j : ℕ) {t : ℝ} (_ht : 0 ≤ t) (ht' : t ≤ 1/4) :
    t*kStar (h.P j)*(CF.pair hw (h.index j+1)).W r ≤ 1 := by
  let p : ℝ := h.P j
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (den_pos hw _)
  have hp₀ := zero_lt_one.trans_le hp
  calc
    _ ≤ (1/4:ℝ)*kStar p*(4*p^(-(1.57:ℝ))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right ht' (kStar_pos hp₀).le)
        (h.W_P_upper j) ((CF.pair hw _).W_pos r).le (mul_nonneg (by norm_num) (kStar_pos hp₀).le)
    _ = p^(alpha-1.57) := by
      unfold kStar
      rw [sub_eq_add_neg,Real.rpow_add hp₀]
      ring
    _ ≤ _ := Real.rpow_le_one_of_one_le_of_nonpos hp (by norm_num [alpha])

theorem second_range (j : ℕ) {k t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/4)
    (hP : (h.P j:ℝ) ≤ k) (hQ : k ≤ h.Q j) :
    h.secondProfile j k ≤ envelope hw k t ∧
      envelope hw k t ≤ max 4 ((2:ℝ)^r)*h.secondProfile j k := by
  have hk : 0 < k := (Nat.cast_pos.mpr (den_pos hw (h.index j+1))).trans_le hP
  rw [h.envelope_block hk ht' (n := h.index j+1) hP hQ]
  let p : ℝ := h.P j
  let q : ℝ := h.Q j
  let g := gain r p q k
  have hg : 0 ≤ g := by unfold g gain; positivity
  let W := (CF.pair hw (h.index j+1)).W r
  let S := (2:ℝ)^r
  have hS : 1 ≤ S := Real.one_le_rpow (by norm_num) (by norm_num [r])
  let Z := h.secondProfile j k
  have hZ : 0 ≤ Z := hg.trans (le_max_right _ _)
  change Z ≤ max (g*max 1 (Real.sqrt (t*k*W))) _ ∧
    max (g*max 1 (Real.sqrt (t*k*W))) _ ≤ max 4 S*Z
  refine ⟨max_le (le_max_of_le_right (h.star_P j).1)
    (le_max_of_le_left (le_mul_of_one_le_right hg (le_max_left _ _))),?_⟩
  apply max_le _ ((h.star_P j).2.trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) (by positivity) (by norm_num)))
  rw [mul_max_of_nonneg _ _ hg,mul_one]
  apply max_le
  · exact (le_max_right _ _ : g ≤ Z).trans
      (le_mul_of_one_le_left hZ (le_max_of_le_left (by norm_num)))
  by_cases hks : k ≤ kStar p
  · have hsq : Real.sqrt (t*k*W) ≤ 1 := Real.sqrt_le_one.mpr
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hks ht) ((CF.pair hw _).W_pos r).le).trans
        (h.transition_sqrt j ht ht'))
    exact (mul_le_of_le_one_right hg hsq).trans
      ((le_max_right _ _ : g ≤ Z).trans (le_mul_of_one_le_left hZ (le_max_of_le_left (by norm_num))))
  have hks₀ : 0 < kStar p := kStar_pos (Nat.cast_pos.mpr (den_pos hw _))
  have he := gain_sqrt_decreasing p q (t*W) (mul_nonneg ht ((CF.pair hw _).W_pos r).le)
    hks₀ (le_of_not_ge hks)
  have hb : kStar p*(t*W) ≤ 1 := by
    rw [← mul_assoc,mul_comm (kStar p) t]
    exact h.transition_sqrt j ht ht'
  have hG := h.crossing_gain j
  unfold g
  rw [mul_comm t k,mul_assoc k t]
  refine he.trans ((mul_le_of_le_one_right (by unfold gain; positivity) (Real.sqrt_le_one.mpr hb)).trans ?_)
  exact hG.trans (mul_le_mul (le_max_right _ _) (le_max_left _ _) (by positivity) (by positivity))

end KAM.III.SparsePairs



