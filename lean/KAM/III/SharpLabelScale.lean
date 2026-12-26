import KAM.III.SharpDiscardTotal
import KAM.III.ProfileLinearLower
import KAM.III.ProfileHigherRows
import KAM.III.ProfileLowRows

/-! Separation of the label scale from the arithmetical precision. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

structure Room (u : CF.Pair ω) (Y x : ℝ) : Prop where
  y : 1 ≤ Y
  pos : 0 < x
  small : x ≤ 1/1024
  space : 8*u.q*Y ≤ u.Q*x
  gold : |clusterTheta u - golden| ≤ 4/(u.Q:ℝ)^2

theorem scale_room (h : SparsePairs hw) (j : ℕ)
    (hx : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024) :
    Room (CF.pair hw (h.index j+1)) ((h.P j:ℝ)^(0.04:ℝ)) ((h.P j:ℝ)^(-0.01:ℝ)) := by
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let U : ℝ := h.U (j+1)
  have hp : 1 ≤ P := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hq : 0 < Q := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  have hu : 0 < U := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hQ : P^(1.72:ℝ)/2 ≤ Q := (h.Q_bounds j).1
  refine ⟨Real.one_le_rpow hp (by norm_num),Real.rpow_pos_of_pos hp' _,hx,?_,?_⟩
  · change 8*P*P^(0.04:ℝ) ≤ Q*P^(-0.01:ℝ)
    apply le_trans _ (mul_le_mul_of_nonneg_right hQ (by positivity))
    have ht := (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (-0.67:ℝ) ≤ -0.01)).trans hx
    have hn : P*P^(0.04:ℝ) = P^(1.72:ℝ)*P^(-0.01:ℝ)*P^(-0.67:ℝ) := by
      rw [← Real.rpow_add hp',← Real.rpow_add hp',mul_comm P,← Real.rpow_add_one hp'.ne']
      norm_num
    rw [mul_assoc,hn]
    have hm := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ P^(1.72:ℝ)*P^(-0.01:ℝ))
    linarith only [hm,mul_nonneg (Real.rpow_nonneg hp'.le (1.72:ℝ))
      (Real.rpow_nonneg hp'.le (-0.01:ℝ))]
  have hθ := forward_golden_error h j
  have hd : Q^2 ≤ U := delayed_Q_squared h j
  have h₁ : Q/U ≤ 1/Q := by
    refine (div_le_div_of_nonneg_left hq.le (sq_pos_of_pos hq) hd).trans_eq ?_
    field_simp
  have h₂ := pow_le_pow_left₀ (div_nonneg hq.le hu.le) h₁ 2
  apply hθ.trans
  change 4*(Q/U)^2 ≤ 4/Q^2
  exact (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by rw [div_pow,one_pow,mul_one_div])

variable {u : CF.Pair ω} {Y x : ℝ}

theorem Room.spaceY (h : Room u Y x) : Y ≤ u.Q*x := by
  have hq : (1:ℝ) ≤ u.q := Nat.one_le_cast.mpr u.hq
  have hy := h.y
  nlinarith only [h.space,mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ Y),hy]

theorem Room.spaceP (h : Room u Y x) : (u.q:ℝ) ≤ u.Q*x := by
  have hq := u.qpos
  linarith only [h.space,mul_le_mul_of_nonneg_left h.y hq.le,hq]

theorem Room.qle (h : Room u Y x) : (u.q:ℝ) ≤ u.Q :=
  h.spaceP.trans (mul_le_of_le_one_right u.Qpos.le (by linarith [h.small]))

end KAM.III.Sharp
