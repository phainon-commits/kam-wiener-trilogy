import KAM.III.PairHistoryBounds
import KAM.II.FixedBlock

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II

theorem W_of_successor {ω : ℝ} (hw : Irrational ω) (i : ℕ) {b : ℝ}
    (h : (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ)^b) :
    (CF.pair hw i).W r ≤ 4*(CF.den hw i:ℝ)^(2*b-r) := by
  let q := (CF.den hw i:ℝ)
  have hq : 0 < q := (CF.pair hw i).qpos
  change q^(-r)*(CF.den hw (i+1):ℝ)^2 ≤ _
  calc
    _ ≤ q^(-r)*(2*q^b)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h 2) (by positivity)
    _ = _ := by
      rw [show (2*q^b)^2=4*q^(2*b) by rw [mul_comm (2:ℝ) b,Real.rpow_mul hq.le,Real.rpow_two]; ring,
        mul_left_comm, ← Real.rpow_add hq]
      congr 2
      ring

theorem delayed_future_row {ω : ℝ} (hw : Irrational ω) {n i : ℕ} (hi : n < i)
    (h : (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ) ∨
      (Fixed.Q hw n)^100 ≤ (CF.den hw i:ℝ) ∧
      (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ)^(2:ℝ)) :
    (CF.pair hw i).W r ≤ 4*(Fixed.Q hw n)^(2-r) := by
  have hq := Fixed.Qpos hw n
  rcases h with h|⟨h₁,h₂⟩
  · have hh := W_of_successor hw i (b := 1) (by simpa only [Real.rpow_one] using h)
    rw [show (2:ℝ)*1-r=2-r by ring] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hq
      (Nat.cast_le.mpr (den_mono hw (Nat.succ_le_of_lt hi))) (by norm_num [r])) (by norm_num))
  · have hh := W_of_successor hw i h₂
    rw [show (2:ℝ)*2-r=4-r by ring] at hh
    have he := Real.rpow_le_rpow_of_nonpos (pow_pos hq 100) h₁ (by norm_num [r] : 4-r≤0)
    rw [← Real.rpow_natCast,← Real.rpow_mul hq.le] at he
    exact hh.trans (mul_le_mul_of_nonneg_left (he.trans
      (Real.rpow_le_rpow_of_exponent_le (Fixed.Qge hw n) future_delay_exponent)) (by norm_num))

theorem tail_arithmetic {ω : ℝ} (a : Assumptions ω 2 1 r 0) {n N : ℕ}
    (hf : ∀ i, n < i → (CF.pair a.irr i).W r ≤ 4*(Fixed.Q a.irr n)^(2-r)) :
    rho ω r N ≤ (2:ℝ)^r * max (gain r (Fixed.P a.irr n) (Fixed.Q a.irr n) ((N:ℝ)+1))
      (4*(Fixed.Q a.irr n)^(2-r)) := by
  have h := Fixed.block_upper a.irr a n N
  rw [sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (Fixed.star_le a.irr hf)) (by positivity))
end KAM.III.History
