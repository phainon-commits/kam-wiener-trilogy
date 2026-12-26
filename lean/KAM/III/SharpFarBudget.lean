import KAM.III.SharpFar
import KAM.III.SharpPacket

/-! Above the short central range, both mass and the full residue loss are small after normalization. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem packet_big {p l : ℝ} (hp : 1 ≤ p) (hl : lStar p ≤ l) :
    1 ≤ Real.sqrt (l*(4*p^(0.495:ℝ)))/p := by
  have hp' := zero_lt_one.trans_le hp
  rw [le_div_iff₀ hp',one_mul,Real.le_sqrt hp'.le (by have := (lStar_pos hp').trans_le hl; positivity)]
  have hi := lStar_pos hp'
  refine le_trans ?_ (mul_le_mul hl
    (le_mul_of_one_le_left (Real.rpow_nonneg hp'.le (0.495:ℝ)) (by norm_num : (1:ℝ) ≤ 4))
    (by positivity) (hi.le.trans hl))
  rw [SparsePairs.lStar_rpow p hp',← Real.rpow_add hp',← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num [alpha])

def distantCost := Central.packetConstant*(2*(2:ℝ)^r)

theorem distantCost_pos : 0 < distantCost := mul_pos Central.packet_pos (by positivity)

theorem far_packet (h : SparsePairs hw) (j : ℕ) (hL : lStar (h.P j) ≤ (L:ℝ)) :
    gain r (h.P j) (h.Q j) L*rowBudget (h.P j) L ≤
      distantCost*(h.Q j:ℝ)^(2-r)*(h.P j:ℝ)^(-c₀) := by
  have hp : 1 ≤ (h.P j:ℝ) := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hq : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hv := further_score hp hq (h.Q_bounds j).2 hL
  have hx := packet_big hp hL
  let p : ℝ := h.P j
  let Z := Real.sqrt (L*(4*p^(0.495:ℝ)))/p
  have hy : Real.sqrt (L*(Bands.D 2*p^(0.495:ℝ)))/p ≤ Real.sqrt (Bands.D 2)*Z := by
    unfold Z
    rw [← mul_div_assoc,← Real.sqrt_mul (Bands.D_pos _).le]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Real.sqrt_le_sqrt
    have hc := Bands.D_pos 2
    linarith only [show 0 ≤ (L:ℝ)*(Bands.D 2*p^(0.495:ℝ)) by positivity]
  have he : rowBudget (h.P j) L ≤ Central.packetConstant*Z := by
    apply (mul_le_mul_of_nonneg_left (add_le_add hx hy) Packet.residueConst_pos.le).trans_eq
    unfold Central.packetConstant Z p
    ring
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ gain r (h.P j) (h.Q j) L by unfold gain; positivity)).trans
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hv Central.packet_pos.le).trans_eq (by unfold distantCost; ring)

end KAM.III.Sharp
