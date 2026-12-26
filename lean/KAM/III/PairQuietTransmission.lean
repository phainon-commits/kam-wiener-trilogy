import KAM.III.PairQuietMultiplier

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip

theorem divisor_perturb {ω : ℝ} (s j : ℤ) :
    |chord ω (s+j)-chord ω s| ≤ chord ω j := by
  have he : symbol ω (s+j)-symbol ω s = wave s ω * symbol ω j := by
    unfold symbol
    rw [wave_add]
    ring
  have hn := abs_norm_sub_norm_le (symbol ω (s+j)) (symbol ω s)
  rw [he,norm_mul,wave_real,one_mul] at hn
  exact hn

theorem retained_slow_shift {ω : ℝ} (u : CF.Pair ω) {s n : ℤ}
    (hB : |(n:ℝ)| ≤ (u.Q:ℝ)/2)
    (hδ : 2*Real.pi*|(n:ℝ)| *u.x ≤ chord ω s/2) :
    chord ω s/2 ≤ chord ω (s+n*(u.q:ℤ)) ∧
      chord ω (s+n*(u.q:ℤ)) ≤ 3*chord ω s/2 := by
  have hc := chord_upper ω (n*(u.q:ℤ))
  rw [lattice_error u hB, ← mul_assoc] at hc
  obtain ⟨ha,hb⟩ := abs_le.mp ((divisor_perturb s (n*(u.q:ℤ))).trans (hc.trans hδ))
  constructor <;> linarith only [ha,hb]

theorem transmitted_sum {ω : ℝ} (u : CF.Pair ω) (A B : Finset ℤ) (a : Seq)
    (Z : ℤ → Seq) (hB : ∀ n ∈ B, |(n:ℝ)| ≤ (u.Q:ℝ)/2)
    (hδ : ∀ s ∈ A, ∀ n ∈ B, 2*Real.pi*|(n:ℝ)| *u.x ≤ chord ω s/2)
    (hNZ : ∀ s ∈ A, 0 < chord ω s) {X : ℝ} (hX : ∀ s ∈ A, ∑ n ∈ B, ‖Z s n‖ ≤ X) :
    (∑ s ∈ A, ∑ n ∈ B, ‖(symbol ω (s+n*(u.q:ℤ)))⁻¹*a s*Z s n‖)
      ≤ 2*X*∑ s ∈ A, ‖a s‖/(chord ω s) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  have h (n : ℤ) (hn : n ∈ B) : (chord ω (s+n*(u.q:ℤ)))⁻¹ ≤ 2/(chord ω s) := by
    have hC := (retained_slow_shift u (hB n hn) (hδ s hs n hn)).1
    calc
      _ ≤ (chord ω s/2)⁻¹ := inv_anti₀ (half_pos (hNZ s hs)) hC
      _ = _ := by rw [inv_div]
  calc
    _ ≤ ∑ n ∈ B, (2/(chord ω s))*‖a s‖*‖Z s n‖ := by
      apply Finset.sum_le_sum
      intro n hn
      simp only [norm_mul,norm_inv]
      rw [← chord]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h n hn) (norm_nonneg _)) (norm_nonneg _)
    _ = (2/(chord ω s))*‖a s‖*(∑ n ∈ B, ‖Z s n‖) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2/(chord ω s))*‖a s‖*X :=
      mul_le_mul_of_nonneg_left (hX s hs)
        (mul_nonneg (div_nonneg (by norm_num) (hNZ s hs).le) (norm_nonneg _))
    _ = _ := by ring

end KAM.III.History
