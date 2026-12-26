import KAM.III.RationalPartCutoff
import KAM.III.RationalDiscards

noncomputable section
namespace KAM.III
open KAM.I.Strip Finset Set MeasureTheory

theorem rational_mask_unique_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ) (R : ℝ)
    (hR : 0 ≤ R) (hB : ∀ j ∈ S, ‖f j‖ ≤ R)
    (hUnique : ∀ j ∈ S, ∀ k ∈ S, f j ≠ 0 → f k ≠ 0 → j=k) :
    ‖∑ j ∈ S, f j‖ ≤ R := by
  classical
  by_cases h : ∃ j ∈ S, f j ≠ 0
  · obtain ⟨j,hj,hj₀⟩ := h
    rw [sum_eq_single_of_mem j hj]
    · exact hB j hj
    · intro k hk hkj
      by_contra hne
      exact hkj (hUnique k hk j hj hne hj₀)
  · rw [sum_eq_zero (fun j hj => by
      by_contra hne
      exact h ⟨j,hj,hne⟩),norm_zero]
    exact hR

theorem rational_erase_transmission_pointwise {ι κ : Type*}
    (J : Finset ι) (S : Finset κ) (w : ι → κ → ℂ) (φ t : ι → κ → ℝ)
    {R E : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hw : ∀ j ∈ J, ∀ n ∈ S, ‖w j n‖ ≤ R)
    (ht : ∀ j ∈ J, ∀ n ∈ S, |t j n| ≤ E)
    (hSingle : ∀ n ∈ S, ∀ j ∈ J, ∀ k ∈ J, w j n ≠ 0 → w k n ≠ 0 → j=k) :
    ‖(∑ j ∈ J, ∑ n ∈ S, w j n*signedWave (φ j n+t j n))-
      ∑ j ∈ J, ∑ n ∈ S, w j n*signedWave (φ j n)‖ ≤
      (S.card:ℝ)*(R*(KAM.II.Packet.unitSlope*E)) := by
  classical
  let e j n := w j n*(signedWave (φ j n+t j n)-signedWave (φ j n))
  have hEq :
      (∑ j ∈ J, ∑ n ∈ S, w j n*signedWave (φ j n+t j n))-
      (∑ j ∈ J, ∑ n ∈ S, w j n*signedWave (φ j n)) = ∑ n ∈ S, ∑ j ∈ J, e j n := by
    rw [sum_comm (s := S),← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun n _ => (mul_sub _ _ _).symm
  rw [hEq]
  refine (norm_sum_le ..).trans ?_
  have hL : 0 ≤ KAM.II.Packet.unitSlope := by unfold KAM.II.Packet.unitSlope; positivity
  refine (sum_le_sum (g := fun _ => R*(KAM.II.Packet.unitSlope*E)) (fun n hn => ?_)).trans_eq ?_
  · apply rational_mask_unique_sum _ _ _ (by positivity)
    · intro j hj
      unfold e
      rw [norm_mul]
      refine mul_le_mul (hw j hj n hn) ?_ (norm_nonneg _) hR
      have H := Positive.waveR_lipschitz (φ j n) (φ j n+t j n)
      change ‖signedWave (φ j n+t j n)-signedWave (φ j n)‖ ≤ _ at H
      rw [add_sub_cancel_left] at H
      exact H.trans (mul_le_mul_of_nonneg_left (ht j hj n hn) hL)
    · intro j hj k hk hj₀ hk₀
      exact hSingle n hn j hj k hk (fun h => hj₀ (by simp [e,h])) (fun h => hk₀ (by simp [e,h]))
  · simp

end KAM.III
