import KAM.III.SharpTotal
import KAM.III.SharpCharge

/-! A second choice of moment radius improves just the omitted rows. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem smaller_square {p l : ℝ} (hp : 1 ≤ p) :
    (p^(0.9:ℝ)/l)^2 ≤ (p/l)^2*p^(-0.01:ℝ) := by
  have hp' := zero_lt_one.trans_le hp
  rw [div_pow,div_pow,div_mul_eq_mul_div,← Real.rpow_two,← Real.rpow_mul hp'.le,
    ← Real.rpow_two p,← Real.rpow_add hp']
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp (by norm_num)) (sq_nonneg _)

theorem sharp_source (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hP : h.P j ≤ N+1) (hN : N < L) (hL : L ≤ h.Q j)
    (hs : price (h.P j) ‖proj N f‖ ≤ 1/40) :
    SmallTail (h.P j) L (source L (axis ω r 0 f)) (price (h.P j) ‖proj N f‖) := by
  have hl : 0 < L := Nat.zero_lt_of_lt hN
  have hl' : 0 < (L:ℝ) := by positivity
  have hp : 1 ≤ (h.P j:ℝ) := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  have hu := (finite_prefix reg hw h.data.out hl hf he).1
  have hv : thin L < (1/32:ℝ)/L := div_lt_div_of_pos_right (by norm_num) hl'
  have hx : 0 ≤ thin L := by unfold thin; positivity
  have hw : thin L * L ≤ 1 := by unfold thin; rw [div_mul_cancel₀ _ hl'.ne']; norm_num
  have hd := wide_small_total h reg hf ht he hP hN hL le_rfl
  have hh := source_tail hx hv hu.mem hu.deriv (Jet.unpack_real _ _).2 hl hw hd hs
    (Real.rpow_pos_of_pos hp' _)
  intro i hi
  apply ((hh i).2 hi).trans
  rw [mul_assoc sourceCost]
  exact mul_le_mul_of_nonneg_left ((smaller_square hp).trans
    (mul_le_mul_of_nonneg_left (decay_le_price _ (norm_nonneg (proj N f))) (sq_nonneg _)))
    sourceCost_pos.le

end KAM.III.Sharp
