import KAM.III.SignedFinePhysical
import KAM.III.RationalCollar
import KAM.III.RationalPhase

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Finset Set

theorem physicalGrid_translate_interval (U c l r : ℝ) :
    physicalGrid U c (l+c) (r+c) = physicalGrid U 0 l r := by
  unfold physicalGrid
  rw [add_sub_cancel_right,add_sub_cancel_right,sub_zero,sub_zero]

theorem signed_fine_weight_scale {S : Finset ℤ} {U H : ℝ}
    (hU : 0 < U) (f : ℤ → ℂ) {a : ℂ}
    (ha : ‖a‖ ≤ 1) (h : ‖∑ i ∈ S, f i‖/U ≤ H) :
    ‖∑ i ∈ S, a*f i‖/U ≤ H := by
  rw [← mul_sum,norm_mul]
  refine (div_le_div_of_nonneg_right ?_ hU.le).trans h
  exact mul_le_of_le_one_left (norm_nonneg _) ha

theorem rational_coarse_translate {P B B₀ C σ l r c : ℝ} {b bc : ℝ → ℝ}
    (hP : 1 ≤ P) (hC : 1 ≤ C) (hσ : -(0.02447:ℝ) ≤ σ)
    (hLarge : 8*C^2 ≤ P^(0.00053:ℝ)) (hB : P^σ/C ≤ |B|)
    (hBC : |B-B₀| ≤ C*P^(-(0.0255:ℝ)))
    (hBand : ∀ x ∈ Icc l r, |bc x-B₀| ≤ P^(-(0.025:ℝ)))
    (hApprox : ∀ x ∈ Icc l r, |b x-bc x| ≤ C*P^(-(0.0255:ℝ)))
    (hL : ∀ x ∈ Icc l r, |b (x+c)-b x| ≤ C*P^(-(0.20:ℝ))) :
    ∀ y ∈ Icc (l+c) (r+c), |b y-B| ≤ |B|/2 := by
  intro y hy
  have hy' : y-c ∈ Icc l r := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  refine rational_collar_coarse hP hC hσ hLarge hB hBC (hBand _ hy') (hApprox _ hy') ?_
  simpa only [sub_add_cancel] using hL _ hy'

end KAM.III
