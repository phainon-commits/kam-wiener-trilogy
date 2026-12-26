import KAM.III.LatticeFiber
import KAM.III.LatticeShift
import KAM.III.HighBand

/-! Far prefixes are absorbed in a fixed polynomial of the strip loss. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}


variable {p D a b : ℝ}

theorem large_prefix (hp : 1 ≤ p) (hD : 1 ≤ D) (hb : 0 ≤ b)
    (hM : b ≤ High.M p) (hr : p ≤ 8*(D*b)) : (D*b)^4 ≤ 8^10*D^14 := by
  have hp' := zero_lt_one.trans_le hp
  have hD' := zero_lt_one.trans_le hD
  have hgap : p^(0.29:ℝ) ≤ 8*D := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hp' (0.71:ℝ))
    rw [← Real.rpow_add hp',show (0.29:ℝ)+0.71 = 1 by norm_num,Real.rpow_one,mul_assoc]
    exact hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM hD'.le) (by norm_num))
  have h₁ : b^4 ≤ (8*D)^10 := by
    refine (pow_le_pow_left₀ hb hM 4).trans ?_
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hgap 10)
    unfold High.M
    rw [← Real.rpow_mul_natCast hp'.le,← Real.rpow_mul_natCast hp'.le]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ D^4)).trans_eq (by ring)

theorem whole_sum {hw : Irrational ω} (h : SparsePairs hw) {B : ℝ} (hb : 0 < B)
    (s : Finset ℤ) (hs : ∀ i ∈ s, |(i:ℝ)| ≤ B) :
    ∑ i ∈ s, (chord ω i)⁻¹^2 ≤ spacingConstant * B^4 := by
  have ht : s ⊆ Wiener.indices ⌊B⌋₊ := by
    intro k hk
    rw [Wiener.mem_indices]
    apply Nat.le_floor
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact hs k hk
  refine (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)).trans ?_
  refine prefix_sum hw (by positivity) ?_
  intro i hi hB
  have hz := Slow.global_point h i hi
  rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hz
  exact hz.trans (pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hB).trans (Nat.floor_le hb.le)) 4)

def nearCost := 12*(2*Real.pi)^2
def farCost := spacingConstant * 8^10
def blockCost := nearCost+farCost

theorem near_pos : 0 < nearCost := by unfold nearCost; positivity
theorem far_pos : 0 < farCost := mul_pos spacingConstant_pos (by positivity)
theorem block_pos : 0 < blockCost := add_pos near_pos far_pos

theorem short_cost (ha : 0 < a) (hb : 0 ≤ b) (hD : 1 ≤ D) :
    (2*(D*b/a)+3)*(4*(a*(2*Real.pi))^2) ≤ nearCost*(a+b)^2*D^14 := by
  have hD' := zero_lt_one.trans_le hD
  have h₀ : (2*(D*b/a)+3)*(4*(a*(2*Real.pi))^2) =
      (2*D*b*a+3*a^2)*(4*(2*Real.pi)^2) := by field_simp
  have h₁ : (2*D*b*a+3*a^2) ≤ 3*(a+b)^2*D := by
    have h₂ := mul_le_mul_of_nonneg_right hD (sq_nonneg a)
    linarith only [h₂,show 0 ≤ D*b*a by positivity,show 0 ≤ b^2*D by positivity]
  rw [h₀]
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_self_pow₀ hD
    (by norm_num : (14:ℕ) ≠ 0)) (mul_nonneg near_pos.le (sq_nonneg (a+b))))
  unfold nearCost
  exact le_of_eq (by ring)

end KAM.III.Lattice
