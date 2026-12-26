import KAM.II.FixedBlock

/-! Exact crossing and uniform comparison of square-root scores on
both sides of the crossing. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A : ℝ} {N i j n : ℕ}

namespace Fixed
variable (hw : Irrational ω)

variable {x t C : ℝ}

theorem cross_pos (hb : BddAbove (Set.range (K ω A))) (n : ℕ) : 0 < cross hw A n :=
  Real.rpow_pos_of_pos (div_pos
    (pow_pos (mul_pos (Ppos hw n) (Qpos hw n)) _) (star_pos hw hb n)) _

theorem cross_pow (hb : BddAbove (Set.range (K ω A))) (ha : 0 ≤ A) (n : ℕ) :
    (cross hw A n)^(A+2) = (P hw n * Q hw n)^2 / star hw A n := by
  have hp := star_pos hw hb n
  rw [cross,one_div,Real.rpow_inv_rpow (by positivity) (by linarith)]

theorem gain_cross (hb : BddAbove (Set.range (K ω A))) (ha : 0 ≤ A) (n : ℕ) :
    gain A (P hw n) (Q hw n) (cross hw A n) = star hw A n := by
  rw [gain_div _ _ _ (cross_pos hw hb n),cross_pow hw hb ha]
  have hp := Ppos hw n
  have hq := Qpos hw n
  have hs := star_pos hw hb n
  field_simp

theorem cross_bill (hb : BddAbove (Set.range (K ω A))) (ha : 0 ≤ A) (n : ℕ) :
    (cross hw A n)^(A+2) ≤ P hw n ^ 2 * Q hw n ^ A := by
  have hq := Qpos hw n
  rw [cross_pow hw hb ha,mul_pow,div_le_iff₀ (star_pos hw hb n)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (star_floor hw hb n) (by positivity))
  rw [mul_assoc,← Real.rpow_add hq,show A+(2-A) = 2 by ring,Real.rpow_two]

theorem cross_le_Q (hb : BddAbove (Set.range (K ω A))) (ha : 0 ≤ A) (n : ℕ) :
    cross hw A n ≤ Q hw n := by
  have hq := Qpos hw n
  rw [← Real.rpow_le_rpow_iff (cross_pos hw hb n).le hq.le
    (show 0 < A+2 by linarith)]
  apply (cross_bill hw hb ha n).trans
  rw [Real.rpow_add hq,Real.rpow_two,mul_comm (Q hw n ^ A)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Ppos hw n).le (PQ hw n) 2)
    (by positivity)

theorem score_max (hb : BddAbove (Set.range (K ω A))) (ha : 0 ≤ A) (n : ℕ)
    (hx : 0 < x) (ht : 0 ≤ t) (hc : 0 ≤ C) :
    gain A (P hw n) (Q hw n) x * Real.sqrt (t*x*C) / P hw n ≤
      max (gain A (P hw n) (Q hw n) x) (star hw A n) *
        (Real.sqrt (t*cross hw A n*C) / P hw n) := by
  have hp := Ppos hw n
  rcases le_total x (cross hw A n) with h|h
  · rw [mul_div_assoc]
    exact mul_le_mul (le_max_left _ _)
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h ht) hc)) hp.le)
      (by positivity) ((gain_pos hp (Qpos hw n) hx A).le.trans (le_max_left _ _))
  apply (gain_sqrt_mono (cross_pos hw hb n) h ha ht hc hp (Q hw n)).trans
  rw [gain_cross hw hb ha,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem crossing_integer (hb : BddAbove (Set.range (K ω A))) (ha : 0 ≤ A)
    (hx : 32*P hw n ≤ cross hw A n) :
    ∃ N : ℕ, ∃ w : Window ω N, w.u = CF.pair hw n ∧
      ((N:ℝ)+1) ≤ cross hw A n ∧ cross hw A n ≤ 32*((N:ℝ)+1) := by
  let k := ⌊cross hw A n / 16⌋₊
  have hp := Pge hw n
  have hh := cross_pos hw hb n
  have h₁ : (k:ℝ) ≤ cross hw A n / 16 := Nat.floor_le (by positivity)
  have h₂ : cross hw A n / 16 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hN,Nat.cast_succ] at h₁ h₂
  have hl : P hw n ≤ 8*((N:ℝ)+1) := by linarith
  have hu : 8*((N:ℝ)+1) < Q hw n := by linarith [cross_le_Q hw hb ha n]
  change ((CF.pair hw n).q:ℝ) ≤ _ at hl
  change _ < ((CF.pair hw n).Q:ℝ) at hu
  exact ⟨N,⟨CF.pair hw n,by exact_mod_cast hl,by exact_mod_cast hu,hw,n,rfl⟩,rfl,
    by linarith,by linarith⟩

end Fixed
end KAM.II
