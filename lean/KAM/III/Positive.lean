import KAM.III.PositiveModel

/-! The paper's common constant and parameter choices for the positive window. -/
noncomputable section
namespace KAM.III
open KAM.II.Packet MeasureTheory Set KAM.III.Positive

theorem lem_positive_low_window :
    ∃ C : ℝ, 0 < C ∧ ∀ {H d dd a da : ℝ → ℝ}
      (_hH : ∀ x, HasDerivAt H (d x) x) (_hd : ∀ x, HasDerivAt d (dd x) x)
      (_ha : ∀ x, HasDerivAt a (da x) x) (_hda : Continuous da)
      (_hHp : ∀ x, H (x+1) = H x+1) (_hap : Function.Periodic a 1)
      {L P : ℕ} (_hP : 0 < P) {A K : ℝ} (_hA : 0 ≤ A) (_hK : 0 ≤ K)
      (_hsize : ∀ x, |a x| ≤ 1) (_hAsup : ∀ x, |da x| ≤ A)
      (_hcurv : ∀ u, (∃ q ∈ tsupport a, |u-q| ≤ 2*radius P) → |dd u| ≤ K),
      (∑' j, ‖coefficient H a L (row P 0 j)‖) ≤
        (∫ x in (0:ℝ)..1, |a x|) +
          C*((spread P)⁻¹^2 + radius P*A + (L:ℝ)*(radius P)^2*K) := by
  let C : ℝ := 1536+90+90*unitSlope
  have hU : 0 ≤ unitSlope := norm_nonneg _
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro H d dd a da hH hd ha hda hHp hap L P hP A K hA hK hsize hAsup hcurv
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have h := (low_window hH hd ha hda hHp hap (L:=L) hP (spread_ge hp) hA hK hsize hAsup hcurv 0).2
  change (∑' j, ‖coefficient H a L (row P 0 j)‖) ≤
    (∫ x in (0:ℝ)..1, |a x|) + 1536*(spread P)⁻¹^2 + 90*errorScale L (radius P) A K at h
  have hR := (radius_pos hp).le
  have h₁ : 1536*(spread P)⁻¹^2 ≤ C*(spread P)⁻¹^2 :=
    mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg _)
  have h₂ : 90*(radius P*A) ≤ C*(radius P*A) :=
    mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (mul_nonneg hR hA)
  have h₃ : (90*unitSlope)*((L:ℝ)*(radius P)^2*K) ≤ C*((L:ℝ)*(radius P)^2*K) :=
    mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
  refine h.trans ?_
  unfold errorScale
  nlinarith only [h₁,h₂,h₃]

end KAM.III
