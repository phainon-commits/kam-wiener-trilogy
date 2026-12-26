import KAM.II.RenamePrefix
import KAM.II.PrefixSum

/-! One cohomological inverse below the slow cutoff, including the long prefixes
that pass the first jump. The fixed large exponent depends only on the gap
between the slow cutoff and the paired-jump scale. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.II

private theorem high_prefix_power {p u S x : ℝ} (hp : 1 ≤ p)
    (hu : p^(1/2:ℝ) ≤ 2*u) (hS : 0 < S)
    (hs : S ≤ 2*p^(0.49999:ℝ)) (hx : u ≤ x) :
    x^2 ≤ (2*4^(49999:ℝ))*S*(1+x/S)^(50001:ℝ) := by
  have hp0 := zero_lt_one.trans_le hp
  have ha : 0 < p^(0.00001:ℝ) := Real.rpow_pos_of_pos hp0 _
  have hc : p^(0.00001:ℝ)*p^(0.49999:ℝ) = p^(1/2:ℝ) := by
    rw [← Real.rpow_add hp0]
    norm_num
  have hpow : p^(0.00001:ℝ) ≤ 4*(x/S) := by
    have hmul := mul_le_mul_of_nonneg_left hs ha.le
    rw [← mul_assoc, mul_comm (p^(0.00001:ℝ)) (2:ℝ), mul_assoc, hc] at hmul
    have hle : p^(0.00001:ℝ)*S ≤ 4*x := by linarith
    have hh := (le_div_iff₀ hS).mpr hle
    simpa [mul_div_assoc] using hh
  have hpow' : p^(0.49999:ℝ) ≤ 4^(49999:ℝ)*(x/S)^(49999:ℝ) := by
    have h := Real.rpow_le_rpow ha.le hpow (by norm_num : (0:ℝ) ≤ 49999)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by linarith), ← Real.rpow_mul hp0.le] at h
    convert h using 2; norm_num
  have hx0 : 0 ≤ x := by linarith [Real.rpow_pos_of_pos hp0 (1/2:ℝ)]
  have hy : 0 ≤ x/S := div_nonneg hx0 hS.le
  have hS' : S ≤ (2*4^(49999:ℝ))*(x/S)^(49999:ℝ) := by linarith
  have hf := mul_le_mul_of_nonneg_right hS' (show 0 ≤ S*(x/S)^2 by positivity)
  have he : S*(x/S)^2*S = x^2 := by field_simp
  have hm : (x/S)^(49999:ℝ) * (x/S)^2 = (x/S)^(50001:ℝ) := by
    have hy' : 0 < x/S := div_pos (by linarith [Real.rpow_pos_of_pos hp0 (1/2:ℝ)]) hS
    rw [← Real.rpow_two (x/S), ← Real.rpow_add hy']
    norm_num
  calc
    x^2 = S*(S*(x/S)^2) := by rw [mul_comm S (S*(x/S)^2),he]
    _ ≤ (2*4^(49999:ℝ))*(x/S)^(49999:ℝ)*(S*(x/S)^2) := hf
    _ = (2*4^(49999:ℝ))*S*(x/S)^(50001:ℝ) := by rw [← hm]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy (by linarith) (by norm_num)) (by positivity)

theorem slowPrefixMajorant {ω p u q S C : ℝ} (hw : Irrational ω)
    (hp : 1 ≤ p) (hu : p^(1/2:ℝ) ≤ 2*u) (hS : 1 ≤ S)
    (hs : S ≤ 2*p^(0.49999:ℝ)) (hq : q ≤ S) (hC : 0 < C)
    (hlow : ∀ i : ℕ, 0 < i → (i:ℝ) < u → (chord ω i)⁻¹ ≤ C*(q+i))
    (hglobal : ∀ i : ℕ, 0 < i → (chord ω i)⁻¹ ≤ C*(i:ℝ)^2) :
    PrefixMajorant ω S (Real.sqrt spacingConstant * (C*(2*4^(49999:ℝ))*S)) 100002 := by
  intro B _
  have hS0 := zero_lt_one.trans_le hS
  have hK : 1 ≤ (2*4^(49999:ℝ) : ℝ) := by
    have h := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 49999)
    exact le_trans h (le_mul_of_one_le_left (by positivity) (by norm_num))
  let D := C*(2*4^(49999:ℝ))*S
  let y := 1+(B:ℝ)/S
  have hD : 0 < D := by dsimp [D]; positivity
  have hy : 1 ≤ y := by dsimp [y]; linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) B) hS0.le]
  have hy0 := zero_lt_one.trans_le hy
  refine (prefix_sum (ω := ω) (B := B) (D := (D*y^(50001:ℝ))^2) hw (by positivity) ?_).trans_eq ?_
  · intro i hi hiB
    have hiB' : (i:ℝ) ≤ B := by exact_mod_cast hiB
    have hiy : 1+(i:ℝ)/S ≤ y := by dsimp [y]; linarith [div_le_div_of_nonneg_right hiB' hS0.le]
    refine pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) ?_ 2
    rcases lt_or_ge (i:ℝ) u with hiu|hiu
    · refine (hlow i hi hiu).trans ?_
      have hq' : q+(i:ℝ) ≤ S*y := by
        dsimp [y]
        have he : S*((B:ℝ)/S) = B := by field_simp
        rw [mul_add,mul_one,he]
        linarith
      have hy' : y ≤ y^(50001:ℝ) := by
        conv_lhs => rw [← Real.rpow_one y]
        exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
      have hle := mul_le_mul (mul_le_mul_of_nonneg_left hK hC.le)
        (mul_le_mul_of_nonneg_left hy' hS0.le) (by positivity) (by positivity)
      calc
        C*(q+i) ≤ C*(S*y) := mul_le_mul_of_nonneg_left hq' hC.le
        _ ≤ C*(2*4^(49999:ℝ))*(S*y^(50001:ℝ)) := by simpa only [mul_one] using hle
        _ = D*y^(50001:ℝ) := by dsimp [D]; simp only [mul_assoc]
    · refine (hglobal i hi).trans ?_
      have hh := high_prefix_power hp hu hS0 hs hiu
      refine (mul_le_mul_of_nonneg_left hh hC.le).trans ?_
      have hh' := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity : 0 ≤ 1+(i:ℝ)/S) hiy (by norm_num : (0:ℝ) ≤ 50001))
        hD.le
      exact (le_of_eq (by dsimp [D]; ring)).trans hh'

  · change spacingConstant * (D*y^(50001:ℝ))^2 =
      (Real.sqrt spacingConstant * D)^2*y^(100002:ℝ)
    have he : (y^(50001:ℝ))^2 = y^(100002:ℝ) := by
      rw [← Real.rpow_two (y^(50001:ℝ)), ← Real.rpow_mul hy0.le]
      norm_num
    rw [mul_pow D, mul_pow (Real.sqrt spacingConstant),Real.sq_sqrt spacingConstant_pos.le,he]
    ring

end KAM.III





