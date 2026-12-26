import KAM.III.SlowPoint

/-! Below P the prefix cost per inverse is P. Larger prefixes are
absorbed in the eighth power of the scale ratio. -/
noncomputable section
namespace KAM.III.High
open KAM.I KAM.I.Strip KAM.II KAM.III.Slow

variable {ω : ℝ} {hw : Irrational ω} {p S x : ℝ}

theorem before_den (hw : Irrational ω) {i k : ℕ} (hi : 0 < i) (hb : i < CF.den hw k) :
    (chord ω i)⁻¹ ^ 2 ≤ (CF.den hw k:ℝ)^2 := by
  have hc := chord_pos hw (by exact_mod_cast hi.ne' : (i:ℤ) ≠ 0)
  obtain ⟨j,hj,hj'⟩ := CF.bracket hw hi
  have hn : j < k := by
    by_contra! hh
    exact hb.not_ge ((den_mono hw hh).trans hj)
  let u := CF.pair hw j
  have hlu : u.q < u.Q := hj.trans_lt hj'
  have hh := (u.chord_pair hlu).1.trans
    (mul_le_mul_of_nonneg_left (u.chord_best hlu hi hj') u.Qpos.le)
  have ht : (chord ω i)⁻¹ ≤ (CF.den hw (j+1):ℝ) :=
    (inv_le_iff_one_le_mul₀ hc).mpr (le_trans (by norm_num : (1:ℝ) ≤ 2) hh)
  exact pow_le_pow_left₀ (inv_nonneg.mpr hc.le) (ht.trans
    (Nat.cast_le.mpr (den_mono hw (show j+1 ≤ k by omega)))) 2

theorem high_cross (hp : 1 ≤ p) (hs : 0 < S)
    (hS : S ≤ p^(0.71:ℝ)) (hx : p ≤ x) :
    x^(4:ℝ) ≤ p^2 * (1+x/S)^(8:ℝ) := by
  have hp' := zero_lt_one.trans_le hp
  have hx' := hp'.trans_le hx
  have hs8 : S^8 ≤ p^6 := by
    have hh := Real.rpow_le_rpow hs.le hS (by norm_num : (0:ℝ) ≤ 8)
    rw [← Real.rpow_mul hp'.le] at hh
    have he := hh.trans (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (0.71:ℝ)*8 ≤ 6))
    simpa only [show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,
      Real.rpow_natCast] using he
  have hh : S^8 ≤ p^2 * x^4 := by
    refine hs8.trans ?_
    rw [show (6:ℕ) = 2+4 by decide,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp'.le hx _) (sq_nonneg _)
  have hxy : x/S ≤ 1+x/S := le_add_of_nonneg_left zero_le_one
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxy 8)
    (sq_nonneg p))
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ x^4 by positivity)).trans_eq (by ring)

theorem high_prefix (h : SparsePairs hw) (j : ℕ) (hs : 0 < S)
    (hS : S ≤ (h.P j:ℝ)^(0.71:ℝ)) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M 8 ∧ M^2 = spacingConstant * (h.P j:ℝ)^2 := by
  have hp : (1:ℝ) ≤ h.P j := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  refine prefix_of_point hw hs (by positivity) (by norm_num) ?_
  intro i hi
  by_cases he : i < h.P j
  · refine (before_den (k := h.index j+1) hw hi he).trans ?_
    exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow
      (le_add_of_nonneg_right (by positivity)) (by norm_num))
  · exact (global_point h i hi).trans (high_cross hp hs hS (Nat.cast_le.mpr (le_of_not_gt he)))

end KAM.III.High
