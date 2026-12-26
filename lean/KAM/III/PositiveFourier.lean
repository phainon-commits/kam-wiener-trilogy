import KAM.II.PacketAverage
import Mathlib.Analysis.Real.Pi.Bounds

/-! Real frequencies for the normalized positive window. -/
noncomputable section
namespace KAM.III.Positive
open KAM.I.Strip KAM.II.Packet MeasureTheory Set

def sample (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ z in (-1:ℝ)..1, f z * waveR (-ξ*z)

def bump (z : ℝ) : ℝ := (15/16) * window 1 z
def bumpD (z : ℝ) : ℝ := (15/16) * windowD 1 z
def bumpDD (z : ℝ) : ℝ := (15/16) * windowDD 1 z
def bumpC (z : ℝ) : ℂ := bump z

theorem bump_nonneg (z : ℝ) : 0 ≤ bump z := by unfold bump window; positivity

theorem bump_deriv (z : ℝ) : HasDerivAt bump (bumpD z) z :=
  (window_deriv 1 z).const_mul _

theorem bumpD_deriv (z : ℝ) : HasDerivAt bumpD (bumpDD z) z :=
  (windowD_deriv 1 z).const_mul _

theorem bump_continuous : Continuous bump :=
  continuous_iff_continuousAt.mpr (fun z => (bump_deriv z).continuousAt)

theorem bumpD_continuous : Continuous bumpD :=
  continuous_iff_continuousAt.mpr (fun z => (bumpD_deriv z).continuousAt)

theorem bumpDD_continuous : Continuous bumpDD := by unfold bumpDD windowDD; fun_prop

theorem bump_bounds (z : ℝ) (hz : |z| ≤ 1) :
    bump z ≤ 1 ∧ |bumpD z| ≤ 4 ∧ |bumpDD z| ≤ 16 := by
  obtain ⟨h₀,h₁,h₂⟩ := window_bounds 1 z zero_lt_one hz
  norm_num [bump, bumpD, bumpDD, abs_mul] at *
  constructor
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans h₀) (by norm_num)).trans (by norm_num)
  · exact ⟨by nlinarith,by nlinarith⟩

theorem bump_endpoints : bump (-1) = 0 ∧ bump 1 = 0 ∧ bumpD (-1) = 0 ∧ bumpD 1 = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := window_endpoints 1 zero_lt_one
  simp [bump,bumpD,h₁,h₂,h₃,h₄]

theorem bump_normalized : (∫ z in (-1:ℝ)..1, bump z) = 1 := by
  simp [bump, intervalIntegral.integral_const_mul, window_integral 1 zero_lt_one]

theorem sample_length {f : ℝ → ℂ} (M : ℝ) (h : ∀ z, |z| ≤ 1 → ‖f z‖ ≤ M) (ξ : ℝ) :
    ‖sample f ξ‖ ≤ 2*M := by
  unfold sample
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (-1:ℝ)) (b := 1) (f := fun z => f z * waveR (-ξ*z))
    (C := M) (fun z hz => by
      rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
      rw [norm_mul,waveR_norm,mul_one]
      exact h z (abs_le.mpr ⟨hz.1.le,hz.2⟩))
  norm_num at hb ⊢
  linarith

theorem bump_sample_one (ξ : ℝ) : ‖sample bumpC ξ‖ ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun z => bumpC z * waveR (-ξ*z)) (by norm_num : (-1:ℝ) ≤ 1)
  simp_rw [norm_mul,waveR_norm,mul_one,bumpC,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (bump_nonneg _),bump_normalized] at h
  exact h

def phaseSlope (ξ : ℝ) : ℂ := mode 1 * ((-ξ : ℝ) : ℂ)

theorem sample_parts {f df : ℝ → ℂ} (ξ : ℝ)
    (hf : ∀ z, HasDerivAt f (df z) z) (hd : Continuous df) (h₁ : f (-1) = 0) (h₂ : f 1 = 0) :
    phaseSlope ξ * sample f ξ = -sample df ξ := by
  have hw (z : ℝ) : HasDerivAt (fun z => waveR (-ξ*z))
      (phaseSlope ξ * waveR (-ξ*z)) z :=
    waveR_deriv (by simpa only [id_eq,mul_one] using (hasDerivAt_id z).const_mul (-ξ))
  have hc : Continuous (fun z => phaseSlope ξ * waveR (-ξ*z)) :=
    continuous_const.mul ((wave_continuous 1).comp (continuous_const.mul continuous_id))
  have h := parts_zero (-1) 1 f df _ _ hf hw hd hc h₁ h₂
  have he (z : ℝ) : f z * (phaseSlope ξ * waveR (-ξ*z)) =
      phaseSlope ξ * (f z * waveR (-ξ*z)) := by ring
  simp_rw [he,intervalIntegral.integral_const_mul] at h
  exact h

theorem slope_norm (ξ : ℝ) : ‖phaseSlope ξ‖ = unitSlope*|ξ| := by
  simp [phaseSlope, unitSlope, Complex.norm_real, Real.norm_eq_abs]

theorem unitSlope_one : 1 ≤ unitSlope := by
  rw [unitSlope,norm_mode]
  push_cast
  norm_num
  linarith [Real.two_le_pi]

theorem sample_slope_le (ξ : ℝ) : |ξ| ≤ ‖phaseSlope ξ‖ := by
  rw [slope_norm]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right unitSlope_one (abs_nonneg ξ)

theorem bump_sample_decay (ξ : ℝ) : |ξ|^2 * ‖sample bumpC ξ‖ ≤ 32 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := bump_endpoints
  let d : ℝ → ℂ := fun z => bumpD z
  let dd : ℝ → ℂ := fun z => bumpDD z
  have hA := sample_parts (f:=bumpC) (df:=d) ξ
    (fun z => ofReal_deriv (bump_deriv z)) (Complex.continuous_ofReal.comp bumpD_continuous)
    (by simp [bumpC,h₁]) (by simp [bumpC,h₂])
  have hB := sample_parts (f:=d) (df:=dd) ξ
    (fun z => ofReal_deriv (bumpD_deriv z)) (Complex.continuous_ofReal.comp bumpDD_continuous)
    (by simp [d,h₃]) (by simp [d,h₄])
  have he : phaseSlope ξ ^ 2 * sample bumpC ξ = sample dd ξ := by
    rw [pow_two,mul_assoc,hA,mul_neg,hB,neg_neg]
  have hk := sample_length 16 (f:=dd) (fun z hz => by
    simpa [dd,Complex.norm_real,Real.norm_eq_abs] using (bump_bounds z hz).2.2) ξ
  calc
    _ ≤ ‖phaseSlope ξ‖^2 * ‖sample bumpC ξ‖ := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (sample_slope_le ξ) _) (norm_nonneg _)
    _ = ‖sample dd ξ‖ := by rw [← norm_pow, ← norm_mul, he]
    _ ≤ 32 := by norm_num at hk ⊢; exact hk

end KAM.III.Positive
