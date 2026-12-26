import KAM.III.RationalLagGoal

noncomputable section
namespace KAM.III
open Finset

theorem lag_pair_fiber_average {S : Finset (ℕ×ℚ)} (cost : ℕ×ℚ → ℝ)
    (allowance : ℚ → ℝ) {D : ℕ} (hD : 0 < D)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ D ∧ p.2.den ∣ p.1)
    (hA : ∀ q ∈ S.image Prod.snd, 0 ≤ allowance q)
    (hCost : ∀ p ∈ S, cost p ≤ allowance p.2) :
    (∑ p ∈ S, cost p)/(D:ℝ) ≤ ∑ q ∈ S.image Prod.snd, allowance q/(q.den:ℝ) := by
  have hDp : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hMaps (i : ℕ×ℚ) (hi : i ∈ S) : i.2 ∈ S.image Prod.snd := mem_image.mpr ⟨i,hi,rfl⟩
  rw [← sum_fiberwise_of_maps_to hMaps cost,sum_div]
  refine sum_le_sum fun q hq => ?_
  let T := S.filter (fun p => p.2=q)
  have hinj : Set.InjOn Prod.fst (T : Set (ℕ×ℚ)) := by
    intro p hp r hr h
    exact Prod.ext h ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm)
  have hCount : (T.card:ℝ) ≤ (D:ℝ)/q.den := by
    rw [← card_image_of_injOn hinj]
    refine lag_multiple_count q.den_pos (fun ν hν => ?_)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hν
    have H := hS p (mem_filter.mp hp).1
    rwa [(mem_filter.mp hp).2] at H
  have hTot : ∑ p ∈ T, cost p ≤ (T.card:ℝ)*allowance q := by
    have H := sum_le_sum (s := T) (g := fun _ => allowance q) (fun p hp => by
      simpa only [(mem_filter.mp hp).2] using hCost p (mem_filter.mp hp).1)
    simpa only [sum_const,nsmul_eq_mul] using H
  refine (div_le_div_of_nonneg_right hTot hDp.le).trans ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCount (hA q hq)) hDp.le).trans_eq
    (by field_simp [hDp.ne'])

theorem rational_pairs_allowance_average {S : Finset (ℕ×ℚ)} {D : ℕ} {P γ w C : ℝ}
    (hP : 1 ≤ P) (hD : 0 < D) (hC : 0 < C)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ D ∧ p.2.den ∣ p.1)
    (hden : ∀ p ∈ S, P^γ/C ≤ (p.2.den:ℝ)) (A : ℚ → ℝ) (cost : ℕ×ℚ → ℝ)
    (hA : ∀ q ∈ S.image Prod.snd, 0 ≤ A q)
    (hSum : (∑ q ∈ S.image Prod.snd, A q) ≤ C)
    (hcost : ∀ p ∈ S, cost p ≤ C*P^(-(w-γ+0.0002))*A p.2) :
    (∑ p ∈ S, cost p)/(D:ℝ) ≤ C^3*P^(-w-0.0002) := by
  have hp := zero_lt_one.trans_le hP
  have hA' : ∀ q ∈ S.image Prod.snd, 0 ≤ C*P^(-(w-γ+0.0002))*A q :=
    fun q hq => mul_nonneg (by positivity) (hA q hq)
  have H := lag_pair_fiber_average cost (fun q => C*P^(-(w-γ+0.0002))*A q) hD hS hA' hcost
  refine H.trans ?_
  have hDen (q : ℚ) (hq : q ∈ S.image Prod.snd) : (q.den:ℝ)⁻¹ ≤ C*P^(-γ) := by
    obtain ⟨p,ht,rfl⟩ := mem_image.mp hq
    refine (inv_anti₀ (div_pos (pow_pos_of_large hP _) hC) (hden p ht)).trans_eq ?_
    rw [inv_div,Real.rpow_neg hp.le,div_eq_mul_inv]
  calc
    _ ≤ ∑ q ∈ S.image Prod.snd, (C^2*P^(-w-0.0002))*A q := by
      apply sum_le_sum
      intro q hq
      rw [div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left (hDen q hq) (hA' q hq)).trans_eq ?_
      rw [show (C*P^(-(w-γ+0.0002))*A q)*(C*P^(-γ)) =
        C^2*(P^(-(w-γ+0.0002))*P^(-γ))*A q by ring,← Real.rpow_add hp,
        show -(w-γ+0.0002)+(-γ) = -w-0.0002 by ring]
    _ ≤ (C^2*P^(-w-0.0002))*C := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by ring

end KAM.III
