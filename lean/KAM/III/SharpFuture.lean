import KAM.III.BandJets
import KAM.II.ResidueCost

/-! Every row, including all future pairs, beyond the second denominator. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem future_row (h : SparsePairs hw) (j : ℕ) {i : ℕ} (hi : h.Q j ≤ i) :
    Strip.K ω r i ≤ 4*(h.Q j:ℝ)^(2-r) := by
  have hp : 0 < i := lt_of_lt_of_le (SparsePairs.den_pos hw _) hi
  obtain ⟨l,hl,hl'⟩ := CF.bracket hw hp
  have hn : h.index j+2 ≤ l := by
    by_contra! hb
    exact hl'.not_ge ((den_mono hw (show l+1 ≤ h.index j+2 by omega)).trans hi)
  apply le_trans _ (h.tail_after_Q j l hn)
  have hu : 0 < (CF.den hw l:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  change Strip.K ω r i ≤ (CF.den hw l:ℝ)^(-r) * (CF.den hw (l+1):ℝ)^2
  rw [Strip.K,div_eq_mul_inv,← inv_pow]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hu (Nat.cast_le.mpr hl) (by norm_num [r]))
    (High.before_den hw hp hl') (sq_nonneg _) (by positivity)

theorem future_square (h : SparsePairs hw) (j : ℕ) {i : ℕ} (hi : h.Q j ≤ i) :
    (chord ω i)⁻¹ ^ 2 ≤ 4*(h.Q j:ℝ)^(2-r)*(i:ℝ)^r := by
  have hp : 0 < (i:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (SparsePairs.den_pos hw _) hi)
  have he := future_row h j hi
  rw [Strip.K,Real.rpow_neg hp.le,div_eq_mul_inv,← inv_pow,
    ← div_eq_inv_mul,div_le_iff₀ (by positivity)] at he
  exact he

theorem future_prefix (h : SparsePairs hw) (j : ℕ) (i : ℕ) (hi : 0 < i) :
    (chord ω i)⁻¹ ^ 2 ≤ 4*(h.Q j:ℝ)^(2-r)*(max (h.Q j:ℝ) i)^r := by
  have hq : (0:ℝ) < h.Q j := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  rcases le_or_gt (h.Q j) i with hx|hx
  · rw [max_eq_right (Nat.cast_le.mpr hx)]
    exact future_square h j hx
  rw [max_eq_left (Nat.cast_le.mpr hx.le),mul_assoc,← Real.rpow_add hq,
    sub_add_cancel,Real.rpow_two]
  exact (High.before_den hw hi (show i < CF.den hw (h.index j+2) from hx)).trans
    (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))

end KAM.III.Sharp
