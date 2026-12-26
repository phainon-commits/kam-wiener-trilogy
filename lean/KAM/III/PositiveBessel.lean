import KAM.III.PositiveFourier
import Mathlib.Analysis.Fourier.AddCircle

/-! A finite sampling estimate with a constant independent of spacing and offset. -/
noncomputable section
namespace KAM.III.Positive
open KAM.I.Strip KAM.II.Packet MeasureTheory Set

def freq (T β : ℝ) (j : ℤ) : ℝ := T*((j:ℝ)-β)

theorem sample_energy {f : ℝ → ℂ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z, |z| ≤ 1 → ‖f z‖ ≤ M) {T : ℝ} (hT : 1 ≤ T) (β : ℝ) (S : Finset ℤ) :
    ∑ j ∈ S, ‖sample f (freq T β j)‖^2 ≤ 9*M^2 := by
  let n : ℕ := ⌈2*T⌉₊
  let d : ℝ := (n:ℝ)/T
  let b : ℝ := d-1
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hn : 2*T ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) < 2*T+1 := Nat.ceil_lt_add_one (by positivity)
  have hd : 2 ≤ d := (le_div_iff₀ hT').2 hn
  have hd' : d ≤ 3 := (div_le_iff₀ hT').2 (by linarith)
  have hdb : b-(-1) = d := by dsimp [b]; ring
  have hb : (-1:ℝ) < b := by dsimp [b]; linarith
  have hn₀ : (n:ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by intro e; simp [e] at hn; linarith)
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn₀
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn₀
  let g : ℝ → ℂ := Set.indicator (Iic 1) (fun z => waveR (T*β*z) * f z)
  have hcg : Continuous (fun z : ℝ => waveR (T*β*z) * f z) :=
    ((wave_continuous 1).comp (continuous_const.mul continuous_id)).mul hf
  have hgm : Measurable g := hcg.measurable.indicator measurableSet_Iic
  have haux (z : ℝ) (hz : z ∈ Ioc (-1:ℝ) b) : ‖g z‖ ≤ M := by
    by_cases h : z ≤ 1
    · simp only [g,indicator_of_mem (Set.mem_Iic.mpr h),norm_mul,waveR_norm,one_mul]
      exact hbound z (abs_le.mpr ⟨hz.1.le,h⟩)
    · simpa only [g,indicator_of_notMem (fun h' => h (Set.mem_Iic.mp h')),norm_zero] using hM
  let : IsFiniteMeasure (volume.restrict (Ioc (-1:ℝ) b)) :=
    isFiniteMeasure_restrict.mpr (measure_Ioc_lt_top.ne)
  have hL2 : MemLp g 2 (volume.restrict (Ioc (-1) b)) := by
    apply MemLp.of_bound hgm.aestronglyMeasurable M
    exact (ae_restrict_mem measurableSet_Ioc).mono haux
  have hnorm : (∫ z in (-1:ℝ)..b, ‖g z‖^2) ≤ M^2*d := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(-1:ℝ)) (b:=b) (f:=fun z => ‖g z‖^2) (C:=M^2) (fun z hz => by
        rw [uIoc_of_le hb.le] at hz
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (haux z hz) _)
    rw [hdb, abs_of_nonneg (by linarith : 0 ≤ d)] at h
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h)
  have hrel (j : ℤ) :
      fourierCoeffOn hb g ((n:ℤ)*j) = d⁻¹ • sample f (freq T β j) := by
    rw [fourierCoeffOn_eq_integral, hdb, one_div]
    congr 1
    have he (z : ℝ) : fourier (-((n:ℤ)*j)) (z : AddCircle d) =
        waveR (-(T*(j:ℝ))*z) := by
      rw [fourier_coe_apply, waveR, wave, mode]
      congr 1
      unfold d
      push_cast
      field_simp [hnC]
      try ring
    simp_rw [he,smul_eq_mul]
    have hs (z : ℝ) : waveR (-(T*(j:ℝ))*z) * g z =
        (Iic 1).indicator (fun z => f z * waveR (-freq T β j*z)) z := by
      by_cases hz : z ∈ Iic (1:ℝ)
      · simp only [g,indicator_of_mem hz]
        rw [← mul_assoc, ← waveR_add]
        rw [show -(T*(j:ℝ))*z+T*β*z = -freq T β j*z by unfold freq; ring]
        exact mul_comm _ _
      · simp [g,indicator_of_notMem hz]
    simp_rw [hs]
    exact intervalIntegral.integral_indicator (show (1:ℝ) ∈ Icc (-1) b from
      ⟨by norm_num, by dsimp [b]; linarith⟩)
  have hfin := (hasSum_sq_fourierCoeffOn hb hL2).summable.sum_le_tsum
    (S.image fun j => (n:ℤ)*j) (fun _ _ => sq_nonneg _)
  rw [(hasSum_sq_fourierCoeffOn hb hL2).tsum_eq,Finset.sum_image] at hfin
  swap
  · intro i _ j _ h
    exact mul_left_cancel₀ hn₀ h
  simp_rw [hrel,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (by linarith : 0<d)),
    mul_pow,← Finset.mul_sum,smul_eq_mul] at hfin
  rw [hdb] at hfin
  have hdpos : 0 < d := by linarith
  have hfin' : d⁻¹^2 * (∑ j ∈ S, ‖sample f (freq T β j)‖^2) ≤ M^2 := by
    refine hfin.trans ((mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq ?_)
    field_simp [hdpos.ne']
  have hc : (∑ j ∈ S, ‖sample f (freq T β j)‖^2) ≤ M^2 / d⁻¹^2 :=
    (le_div_iff₀ (show 0 < d⁻¹^2 by positivity)).2 (by rwa [mul_comm])
  calc
    _ ≤ M^2 / d⁻¹^2 := hc
    _ = M^2*d^2 := by field_simp [hdpos.ne']
    _ ≤ 9*M^2 := by nlinarith [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr
        (pow_le_pow_left₀ hdpos.le hd' 2))]

end KAM.III.Positive
