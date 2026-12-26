import KAM.III.PairBase
import KAM.II.JumpIsolated
import KAM.II.FixedBase

noncomputable section
namespace KAM.III.SparsePairs
open KAM.I KAM.I.Strip
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

theorem den_pos (hw : Irrational ω) (i : ℕ) : 1 ≤ CF.den hw i := (CF.pair hw i).hq

include h

theorem P_bounds (j : ℕ) : (h.U j)^2 ≤ h.P j ∧ h.P j ≤ 2*(h.U j)^2 := by
  rw [h.P_eq]
  have he := KAM.II.den_mono hw (Nat.sub_le (h.index j) 1)
  change h.V j ≤ h.U j at he
  have hp := den_pos hw (h.index j)
  change 1 ≤ h.U j at hp
  have hh : h.U j ≤ h.U j*h.U j := Nat.le_mul_of_pos_left _ hp
  rw [pow_two]
  omega

theorem Q_bounds (j : ℕ) :
    (h.P j:ℝ)^(1.72:ℝ)/2 ≤ h.Q j ∧ (h.Q j:ℝ) ≤ 2*(h.P j:ℝ)^(1.72:ℝ) := by
  let p : ℝ := h.P j
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (den_pos hw (h.index j+1))
  have hu : (h.U j:ℝ) ≤ p := Nat.cast_le.mpr (KAM.II.den_mono hw (Nat.le_succ _))
  have hl : 1 ≤ p^(18/25:ℝ) := Real.one_le_rpow hp (by norm_num)
  obtain ⟨hfloor,hfloor'⟩ := KAM.II.Jump.digit_floor_bounds _ hl
  have hx : p^(18/25:ℝ)*p = p^(1.72:ℝ) := by
    calc
      _ = p^(18/25:ℝ)*p^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hp)]; norm_num
  have hlow := mul_le_mul_of_nonneg_right hfloor (zero_le_one.trans hp)
  rw [div_mul_eq_mul_div,hx] at hlow
  have hhigh := mul_le_mul_of_nonneg_right hfloor' (zero_le_one.trans hp)
  rw [hx] at hhigh
  have hlarge : p ≤ p^(1.72:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (1:ℝ)≤1.72)
  rw [h.Q_eq,Nat.cast_add,Nat.cast_mul]
  change p^(1.72:ℝ)/2 ≤ (⌊p^(18/25:ℝ)⌋₊:ℝ)*p+(h.U j:ℝ) ∧
    (⌊p^(18/25:ℝ)⌋₊:ℝ)*p+(h.U j:ℝ) ≤ 2*p^(1.72:ℝ)
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (h.U j)]

theorem successor_cap (i : ℕ) : (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ)^(2:ℝ) := by
  by_cases hz : i=0
  · subst i; rw [h.initial,CF.den_zero]; norm_num
  have hi : 1 ≤ i := Nat.pos_of_ne_zero hz
  by_cases he : ∃ j, i=h.index j ∨ i=h.index j+1
  · obtain ⟨j,hj|hj⟩ := he
    · subst i
      rw [Real.rpow_two,← Nat.cast_pow]
      exact_mod_cast (h.P_bounds j).2
    · subst i
      exact (h.Q_bounds j).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (den_pos hw _)) (by norm_num)) (by norm_num))
  · rw [h.ordinary i hi (fun j => ⟨fun eq => he ⟨j,Or.inl eq⟩,fun eq => he ⟨j,Or.inr eq⟩⟩)]
    have hm := KAM.II.den_mono hw (Nat.sub_le i 1)
    have hp : (1:ℝ) ≤ CF.den hw i := Nat.one_le_cast.mpr (den_pos hw i)
    have hm' : (CF.den hw (i-1):ℝ) ≤ CF.den hw i := Nat.cast_le.mpr hm
    rw [Nat.cast_add,Real.rpow_two]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg (α := ℝ) (CF.den hw i))]

theorem data : KAM.II.Assumptions ω 2 1 r 0 :=
  ⟨hw,by norm_num,by norm_num,KAM.II.Jump.dioph_of_successors hw (by norm_num) h.successor_cap,
    by norm_num [r],le_rfl,by norm_num [r]⟩

end KAM.III.SparsePairs


