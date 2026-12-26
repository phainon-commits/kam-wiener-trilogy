import KAM.II.PacketLocal

noncomputable section
namespace KAM.II.Packet
open I.Strip MeasureTheory

def localIntegral (l : ℝ) (p : ℝ → ℝ) (k : ℤ) : ℂ :=
  ∫ y in -l..l, localWave l p y * wave (-k) y

theorem wave_parts (l : ℝ) (k : ℤ) (v dv : ℝ → ℂ)
    (hv : ∀ y, HasDerivAt v (dv y) y) (hcont : Continuous dv)
    (h₁ : v (-l) = 0) (h₂ : v l = 0) :
    mode (-k) * (∫ y in -l..l, v y * wave (-k) y) =
      -(∫ y in -l..l, dv y * wave (-k) y) := by
  have hdiff (y : ℝ) := (wave_deriv_lag (-k) (y:ℂ)).comp_ofReal
  have hdc : Continuous (fun y : ℝ => mode (-k) * wave (-k) y) :=
    continuous_const.mul (wave_continuous (-k))
  have ht := parts_zero (-l) l v dv (fun y => wave (-k) y)
    (fun y => mode (-k) * wave (-k) y) hv hdiff hcont hdc h₁ h₂
  have hfun : (fun y : ℝ => v y * (mode (-k) * wave (-k) y)) =
      fun y : ℝ => mode (-k) * (v y * wave (-k) y) := by funext y; ring
  rw [hfun, intervalIntegral.integral_const_mul] at ht
  exact ht

theorem local_twice (l : ℝ) (hl : 0 < l) (k : ℤ) (p d dd : ℝ → ℝ)
    (hp : ∀ y, HasDerivAt p (d y) y) (hd : ∀ y, HasDerivAt d (dd y) y)
    (hdd : Continuous dd) :
    (mode (-k))^2 * localIntegral l p k =
      ∫ y in -l..l, localDD l p d dd y * wave (-k) y := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := local_endpoints l hl p d
  have hD : Continuous (localD l p d) :=
    continuous_iff_continuousAt.mpr (fun y => (localD_deriv l (hp y) (hd y)).continuousAt)
  have hp₀ : Continuous p := continuous_iff_continuousAt.mpr fun y => (hp y).continuousAt
  have hd₀ : Continuous d := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have hDD : Continuous (localDD l p d dd) := by
    unfold localDD windowDD windowD window
    have hwave : Continuous (fun y => waveR (p y)) := (wave_continuous 1).comp hp₀
    fun_prop
  have hA := wave_parts l k (localWave l p) (localD l p d) (fun y => local_deriv l (hp y))
    hD h₁ h₂
  have hB := wave_parts l k (localD l p d) (localDD l p d dd)
    (fun y => localD_deriv l (hp y) (hd y)) hDD h₃ h₄
  unfold localIntegral
  rw [pow_two, mul_assoc, hA, mul_neg, hB, neg_neg]

theorem local_length_bound (l : ℝ) (hl : 0 < l) (k : ℤ) (p : ℝ → ℝ) :
    ‖localIntegral l p k‖ ≤ 2*l := by
  unfold localIntegral
  have hh : ∀ y ∈ Set.uIoc (-l) l, ‖localWave l p y * wave (-k) y‖ ≤ 1 := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith : -l ≤ l)] at hy
    rw [norm_mul, wave_real, mul_one]
    exact local_norm l y hl (abs_le.mpr ⟨hy.1.le,hy.2⟩) p
  simpa [two_mul, sub_neg_eq_add, abs_of_pos (show 0 < l + l by positivity)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const hh)

theorem local_second_bound (l : ℝ) (hl : 0 < l) (k : ℤ) (p d dd : ℝ → ℝ)
    (hp : ∀ y, HasDerivAt p (d y) y) (hd : ∀ y, HasDerivAt d (dd y) y)
    (hdd : Continuous dd) (h₁ : ∀ y, |y| ≤ l → |d y| ≤ 2/l)
    (h₂ : ∀ y, |y| ≤ l → |dd y| ≤ 1/l^2) :
    |(k:ℝ)|^2 * ‖localIntegral l p k‖ ≤ 2*localConst/(l*(2*Real.pi)^2) := by
  have hh : ∀ y ∈ Set.uIoc (-l) l, ‖localDD l p d dd y * wave (-k) y‖ ≤ localConst/l^2 := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith : -l ≤ l)] at hy
    have habs : |y| ≤ l := abs_le.mpr ⟨hy.1.le,hy.2⟩
    rw [norm_mul, wave_real, mul_one]
    exact localDD_norm l y hl habs p d dd (h₁ y habs) (h₂ y habs)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [← local_twice l hl k p d dd hp hd hdd, norm_mul, norm_pow, norm_mode,
    Int.cast_neg, abs_neg] at hb
  have hπ : 0 < (2*Real.pi)^2 := by positivity
  apply (le_div_iff₀ (mul_pos hl hπ)).2
  rw [abs_of_pos (show 0 < l - -l by linarith)] at hb
  calc
    _ = l * ((2 * Real.pi * |(k:ℝ)|)^2 * ‖localIntegral l p k‖) := by ring
    _ ≤ l * (localConst / l^2 * (l - -l)) := mul_le_mul_of_nonneg_left hb hl.le
    _ = _ := by field_simp [hl.ne']; ring

end KAM.II.Packet

