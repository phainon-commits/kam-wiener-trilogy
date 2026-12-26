import KAM.III.SharpFarBudget

/-! The off-residue term below the transition scale. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def nearPrice := 2*Central.packetConstant

theorem nearPrice_pos : 0 < nearPrice := mul_pos (by norm_num) Central.packet_pos

theorem small_spill (h : SparsePairs hw) (j : ℕ) (hL : (L:ℝ) ≤ lStar (h.P j)) :
    (L:ℝ)/(h.Q j)*rowBudget (h.P j) L ≤ nearPrice*(h.P j:ℝ)^(-c₀) := by
  let p : ℝ := h.P j
  let q : ℝ := h.Q j
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  have hq : 0 < q := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hq' : p^(1.72:ℝ)/2 ≤ q := (h.Q_bounds j).1
  have hc := Central.packet_pos
  have hm : rowBudget (h.P j) L ≤ Central.packetConstant*p^(0.0052:ℝ) :=
    Central.packet_scale hp hL
  have hu : (L:ℝ)/q ≤ p^(alpha+0.0008)/(p^(1.72:ℝ)/2) := by
    rw [← SparsePairs.lStar_rpow p hp']
    exact (div_le_div_of_nonneg_right hL hq.le).trans
      (div_le_div_of_nonneg_left (lStar_pos hp').le (by positivity) hq')
  refine (mul_le_mul hu hm (rowBudget_pos _ _).le (by positivity)).trans ?_
  calc
    _ = nearPrice*p^(alpha+0.0008-1.72+0.0052) := by
      rw [Real.rpow_add hp' (alpha+0.0008-1.72) 0.0052,Real.rpow_sub hp']
      unfold nearPrice
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp (by norm_num [alpha,c₀])) nearPrice_pos.le

end KAM.III.Sharp
