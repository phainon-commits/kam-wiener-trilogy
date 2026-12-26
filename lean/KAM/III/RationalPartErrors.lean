import KAM.III.RationalPart

noncomputable section
namespace KAM.III
open Finset Set MeasureTheory

theorem rational_integral_error_step {f g h : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hh : IntervalIntegrable h volume 0 1) :
    ‖∫ z in (0:ℝ)..1, (f z-h z)‖ ≤
      ‖∫ z in (0:ℝ)..1, (f z-g z)‖+‖∫ z in (0:ℝ)..1, (g z-h z)‖ := by
  rw [intervalIntegral.integral_sub hf hh,intervalIntegral.integral_sub hf hg,
    intervalIntegral.integral_sub hg hh]
  nth_rewrite 1 [show (∫ z in (0:ℝ)..1, f z)-(∫ z in (0:ℝ)..1, h z) =
    ((∫ z in (0:ℝ)..1, f z)-(∫ z in (0:ℝ)..1, g z))+
      ((∫ z in (0:ℝ)..1, g z)-(∫ z in (0:ℝ)..1, h z)) by abel]
  exact norm_add_le _ _

theorem rational_integral_chunk_error_step {ι : Type*} (T : Finset ι)
    (f g h : ι → ℝ → ℂ) (E₀ E₁ : ℝ)
    (hf : ∀ i ∈ T, IntervalIntegrable (f i) volume 0 1)
    (hg : ∀ i ∈ T, IntervalIntegrable (g i) volume 0 1)
    (hh : ∀ i ∈ T, IntervalIntegrable (h i) volume 0 1)
    (h₀ : (∑ i ∈ T, ‖∫ z in (0:ℝ)..1, (f i z-g i z)‖) ≤ E₀)
    (h₁ : (∑ i ∈ T, ‖∫ z in (0:ℝ)..1, (g i z-h i z)‖) ≤ E₁) :
    (∑ i ∈ T, ‖∫ z in (0:ℝ)..1, (f i z-h i z)‖) ≤ E₀+E₁ := by
  refine (sum_le_sum (fun i hi => rational_integral_error_step (hf i hi) (hg i hi) (hh i hi))).trans ?_
  rw [sum_add_distrib]
  exact add_le_add h₀ h₁

theorem rational_integrated_discard {ι : Type*} (T : Finset ι) (f : ι → ℝ → ℂ)
    (hInt : ∀ i ∈ T, IntervalIntegrable (f i) volume 0 1)
    {E : ℝ} (hE : ∀ z ∈ Icc (0:ℝ) 1, ∑ i ∈ T, ‖f i z‖ ≤ E) :
    ∑ i ∈ T, ‖∫ z in (0:ℝ)..1, f i z‖ ≤ E := by
  let F (z : ℝ) := ∑ i ∈ T, ‖f i z‖
  have hI : IntervalIntegrable F volume 0 1 := by
    rw [show F=(∑ i ∈ T, fun z => ‖f i z‖) from by funext z; simp [F]]
    exact IntervalIntegrable.sum T fun i hi => (hInt i hi).norm
  calc
    _ ≤ ∑ i ∈ T, ∫ z in (0:ℝ)..1, ‖f i z‖ :=
      sum_le_sum (fun _ _ => intervalIntegral.norm_integral_le_integral_norm zero_le_one)
    _ = ∫ z in (0:ℝ)..1, F z :=
      (intervalIntegral.integral_finsetSum (fun i hi => (hInt i hi).norm)).symm
    _ ≤ ∫ _ in (0:ℝ)..1, E :=
      intervalIntegral.integral_mono_on zero_le_one hI (continuous_const.intervalIntegrable _ _) hE
    _ = E := by simp

end KAM.III
