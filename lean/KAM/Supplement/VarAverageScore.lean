import KAM.Supplement.VarAverage
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace KAM.Supplement

open KAM.I.Strip KAM.III.Profile Filter MeasureTheory Set
open scoped Topology

theorem varAverage_unit {ι : Type*} {F : (ι → ℝ) → ℂ}
    (h : ∀ x, ‖F x‖ ≤ 1) (r u : ι → ℤ) (x : ℝ) :
    ‖varAverage F r u x‖ ≤ 1 := by
  simpa [varAverage] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (f:=varOffset F r u x) (C:=1) (fun y _ => h _)

theorem varAverage_coeff_swap {ι : Type*} {F : (ι → ℝ) → ℂ}
    (hF : Continuous F) (h : ∀ x, ‖F x‖ ≤ 1) (r u : ι → ℤ) (j : ℤ) :
    unitCoeff (varAverage F r u) j =
      ∫ y in (0:ℝ)..1, unitCoeff (fun x => varOffset F r u x y) j := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let f : ℝ → ℝ → ℂ := fun x y => varOffset F r u x y * wave (-j) x
  have hf : Continuous (Function.uncurry f) :=
    (varOffset_continuous hF r u).mul ((wave_continuous (-j)).comp continuous_fst)
  have hi : Integrable (Function.uncurry f) (ν.prod ν) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun z => by
      change ‖varOffset F r u z.1 z.2 * wave (-j) z.1‖ ≤ 1
      rw [norm_mul,wave_real,mul_one]
      exact h _)
  unfold unitCoeff varAverage
  simp_rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le zero_le_one]
  exact integral_integral_swap hi

theorem varOffset_coeff_continuous {ι : Type*} {F : (ι → ℝ) → ℂ}
    (hF : Continuous F) (r u : ι → ℤ) (j : ℤ) :
    Continuous (fun y => unitCoeff (fun x => varOffset F r u x y) j) := by
  unfold unitCoeff
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((varOffset_continuous hF r u).comp (continuous_snd.prodMk continuous_fst)).mul
    ((wave_continuous (-j)).comp continuous_snd)

theorem varAverage_score_le {ι : Type*} {F : (ι → ℝ) → ℂ}
    (hF : Continuous F) (h : ∀ x, ‖F x‖ ≤ 1) (r u : ι → ℤ) {Z : ℝ}
    (hZ : ∀ y, weightedScore (fun x => varOffset F r u x y) ≤ Z) :
    weightedScore (varAverage F r u) ≤ Z := by
  classical
  unfold weightedScore
  apply (varScore_summable (varAverage_unit h r u)).tsum_le_of_sum_le
  intro S
  let f := fun j y => w j * ‖unitCoeff (fun x => varOffset F r u x y) j‖
  have hf (j : ℤ) : Continuous (f j) :=
    continuous_const.mul (varOffset_coeff_continuous hF r u j).norm
  have hsum : Continuous (fun y => ∑ j ∈ S, f j y) :=
    continuous_finsetSum _ (fun j _ => hf j)
  calc
    _ ≤ ∑ j ∈ S, w j * (∫ y in (0:ℝ)..1, ‖unitCoeff (fun x => varOffset F r u x y) j‖) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg j)
      rw [varAverage_coeff_swap hF h]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = ∫ y in (0:ℝ)..1, ∑ j ∈ S, f j y := by
      rw [intervalIntegral.integral_finsetSum (f:=f) (fun j _ => (hf j).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl
      intro j _
      exact (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ _y in (0:ℝ)..1, Z := by
      apply intervalIntegral.integral_mono_on zero_le_one (hsum.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro y _
      refine ((varScore_summable (fun _ => h _)).sum_le_tsum S (fun j _ => ?_)).trans (hZ y)
      exact mul_nonneg (weight_nonneg j) (norm_nonneg _)
    _ = Z := by simp

theorem varScore_tendsto_diff {f g : ℕ → ℝ → ℂ}
    (hf : ∀ n x, ‖f n x‖ ≤ 1) (hg : ∀ n x, ‖g n x‖ ≤ 1)
    (h : ∀ j, Tendsto (fun n => unitCoeff (f n) j-unitCoeff (g n) j) atTop (𝓝 0)) :
    Tendsto (fun n => weightedScore (f n)-weightedScore (g n)) atTop (𝓝 0) := by
  let a := fun n j => w j * (‖unitCoeff (f n) j‖-‖unitCoeff (g n) j‖)
  have ha (j : ℤ) : Tendsto (fun n => a n j) atTop (𝓝 (0:ℝ)) := by
    have h' : Tendsto (fun n => ‖unitCoeff (f n) j‖-‖unitCoeff (g n) j‖) atTop (𝓝 0) := by
      have hj := h j
      rw [Metric.tendsto_nhds] at hj ⊢
      intro ε hε
      filter_upwards [hj ε hε] with n hn
      simpa only [dist_zero_right,Real.norm_eq_abs] using
        (abs_norm_sub_norm_le (unitCoeff (f n) j) (unitCoeff (g n) j)).trans_lt
          (by simpa only [dist_zero_right] using hn)
    simpa only [a,mul_zero] using h'.const_mul (w j)
  have hb : ∀ᶠ n in atTop, ∀ j, ‖a n j‖ ≤ (2:ℝ)*w j := by
    refine Eventually.of_forall fun n j => ?_
    rw [show a n j = w j * (‖unitCoeff (f n) j‖-‖unitCoeff (g n) j‖) by rfl,
      norm_mul,Real.norm_of_nonneg (weight_nonneg j)]
    rw [mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg j)
    have he := norm_sub_le (‖unitCoeff (f n) j‖) (‖unitCoeff (g n) j‖)
    rw [Real.norm_of_nonneg (norm_nonneg _),Real.norm_of_nonneg (norm_nonneg _)] at he
    exact he.trans (by linarith only [coeff_bound (hf n) j,coeff_bound (hg n) j])
  have ht := tendsto_tsum_of_dominated_convergence (weight_summable.mul_left (2:ℝ)) ha hb
  have he : (fun n => weightedScore (f n)-weightedScore (g n)) = fun n => ∑' j, a n j := by
    funext n
    unfold weightedScore
    rw [← Summable.tsum_sub (varScore_summable (hf n)) (varScore_summable (hg n))]
    apply tsum_congr
    intro j
    simp [a,mul_sub]
  rw [he]
  simpa only [tsum_zero] using ht

end KAM.Supplement
