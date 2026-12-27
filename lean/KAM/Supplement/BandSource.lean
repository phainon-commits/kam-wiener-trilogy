import KAM.Supplement.BandRowGap
import KAM.Supplement.BandDecay

/-! Sum the contour estimates using the physical Fourier mass. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III

theorem band_source_decomposition {ρ : ℝ} {A u F : Strip.Seq} {S : Finset ℤ}
    (hρ : 0 ≤ ρ) (hA : Mem ρ A) (hu : Mem ρ u) (hF : Jet.Supported S F) :
    conv A (compose F u) = ∑ q ∈ S, F q • conv A (carrier q u) := by
  rw [Jet.compose_sum hF]
  have hTerm (q : ℤ) : compTerm F u q = F q • carrier q u := by
    funext i
    simp only [compTerm,carrier,compose,series,Pi.smul_apply,smul_eq_mul,spike_conv]
    rw [tsum_eq_single q]
    · simp [spike]
    · intro j hj
      simp [spike,hj]
  simp_rw [hTerm]
  clear hF
  have hm (T : Finset ℤ) : Mem ρ (∑ j ∈ T, F j • carrier j u) := by
    induction T using Finset.induction_on with
    | empty => simp [mem_zero]
    | insert j T hj ih =>
      rw [Finset.sum_insert hj]
      exact (((mem_carrier hu hρ j).scale (F j)).1.add ih).1
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    funext i
    simp [conv]
  | insert q S hq ih =>
    rw [Finset.sum_insert hq,Finset.sum_insert hq,
      hA.conv_add ((mem_carrier hu hρ q).scale (F q)).1 (hm S) hρ,conv_scale,ih]

theorem band_source_coefficient {ρ : ℝ} {A u F : Strip.Seq} {S : Finset ℤ}
    (hρ : 0 ≤ ρ) (hA : Mem ρ A) (hu : Mem ρ u) (hF : Jet.Supported S F)
    {i : ℤ} {M : ℝ} (hCol : ∀ q ∈ S, F q ≠ 0 → ‖conv A (carrier q u) i‖ ≤ M) :
    ‖conv A (compose F u) i‖ ≤ (∑ q ∈ S, ‖F q‖)*M := by
  rw [band_source_decomposition hρ hA hu hF,Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro q hq
  rw [Pi.smul_apply,smul_eq_mul,norm_mul]
  by_cases h : F q=0
  · rw [h,norm_zero,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (hCol q hq h) (norm_nonneg _)

end KAM.Supplement
