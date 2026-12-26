import KAM.III.PairHistoryConverge
import KAM.III.PairCubicBills

noncomputable section
namespace KAM.III.History
open KAM.I KAM.II

theorem Block.P_ge_square (b : Block) : (b.U.curr:ℝ)^2 ≤ b.P.curr := by
  exact_mod_cast (show b.U.curr^2 ≤ b.U.curr*b.U.curr+b.U.prev by rw [pow_two]; omega)

theorem Block.previous_bound (b : Block) : (b.before.curr:ℝ) ≤ (b.P.curr:ℝ)^(0.005:ℝ) := by
  have hU : (0:ℝ) < b.U.curr := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have hB : (b.B.curr:ℝ) ≤ b.U.curr := by
    cases he : b.loud
    · simp [Block.U,he]
    · simp only [Block.U,he,if_true]
      have h₁ : b.B.curr ≤ b.D.curr := b.D_valid.2
      have h₂ : b.D.curr ≤ b.E.curr := b.E_valid.2
      exact Nat.cast_le.mpr (h₁.trans (h₂.trans ((Nat.le_add_right _ _).trans (ordinary_growth b.E_valid _))))
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ (b.before.curr:ℝ)^100)
    (b.wait_bound.1.trans hB) (by norm_num : (0:ℝ) ≤ 0.01)
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)] at h
  norm_num only [Nat.cast_ofNat,show (100:ℝ)*0.01=1 by norm_num,Real.rpow_one] at h
  refine h.trans ?_
  rw [show (1/100:ℝ)=2*0.005 by norm_num,Real.rpow_mul hU.le,Real.rpow_two]
  exact Real.rpow_le_rpow (sq_nonneg _) b.P_ge_square (by norm_num)

theorem Block.loud_past_bound (b : Block) (he : b.loud = true) :
    (b.D.curr:ℝ) ≤ 2*(b.P.curr:ℝ)^(0.33125:ℝ) := by
  have h₁ := (b.loud_scale he).2.2.2.2.2.2.1
  have hD : (0:ℝ) < b.D.curr := Nat.cast_pos.mpr (b.D_valid.1.trans_le b.D_valid.2)
  have hU : (0:ℝ) < b.U.curr := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ (b.D.curr:ℝ)^(1/dExponent))
    (show (b.D.curr:ℝ)^(1/dExponent) ≤ 2*(b.U.curr:ℝ) by linarith only [h₁])
    (by norm_num [dExponent] : 0 ≤ dExponent)
  rw [← Real.rpow_mul hD.le,show (1/dExponent)*dExponent=1 by norm_num [dExponent],
    Real.rpow_one,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hU.le] at h
  have h2 : (2:ℝ)^dExponent ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num [dExponent])
  have h3 : (b.U.curr:ℝ)^dExponent ≤ (b.P.curr:ℝ)^(0.33125:ℝ) := by
    rw [show dExponent=2*0.33125 by norm_num [dExponent],Real.rpow_mul hU.le,Real.rpow_two]
    exact Real.rpow_le_rpow (sq_nonneg _) b.P_ge_square (by norm_num)
  exact h.trans (mul_le_mul h2 h3 (by positivity) (by norm_num))

theorem Block.D_square (b : Block) :
    (b.B.curr:ℝ)^2 ≤ b.D.curr ∧ (b.D.curr:ℝ) ≤ 2*(b.B.curr:ℝ)^2 := by
  have hb := b.B_valid.2
  have hmul := Nat.le_mul_of_pos_left b.B.curr (b.B_valid.1.trans_le b.B_valid.2)
  refine ⟨?_,?_⟩
  · exact_mod_cast (show b.B.curr^2 ≤ b.B.curr*b.B.curr+b.B.prev by rw [pow_two]; omega)
  · exact_mod_cast (show b.B.curr*b.B.curr+b.B.prev ≤ 2*b.B.curr^2 by rw [pow_two]; omega)

theorem Block.loud_D_scale (b : Block) (he : b.loud = true) :
    (b.U.curr:ℝ)^dExponent/(6:ℝ)^dExponent ≤ b.D.curr ∧
      (b.D.curr:ℝ) ≤ (2:ℝ)^dExponent*(b.U.curr:ℝ)^dExponent := by
  obtain ⟨_,_,_,_,_,_,hlo,hhi⟩ := b.loud_scale he
  have hD : (0:ℝ) < b.D.curr := Nat.cast_pos.mpr (b.D_valid.1.trans_le b.D_valid.2)
  have hU : (0:ℝ) < b.U.curr := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have hδ : 0 ≤ dExponent := by norm_num [dExponent]
  have hcancel : (1/dExponent)*dExponent=1 := by norm_num [dExponent]
  have h₁ := Real.rpow_le_rpow hU.le hhi hδ
  have h₂ := Real.rpow_le_rpow (Real.rpow_nonneg hD.le _)
    (show (b.D.curr:ℝ)^(1/dExponent) ≤ 2*(b.U.curr:ℝ) by linarith only [hlo]) hδ
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤6) (Real.rpow_nonneg hD.le _),
    ← Real.rpow_mul hD.le,hcancel,Real.rpow_one] at h₁
  rw [← Real.rpow_mul hD.le,hcancel,Real.rpow_one,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hU.le] at h₂
  exact ⟨(div_le_iff₀ (by positivity)).2 (h₁.trans_eq (mul_comm _ _)),h₂⟩
theorem history_old_row {ω : ℝ} (hw : Irrational ω) (b : Block) {i : ℕ}
    (hprev : (CF.den hw i:ℝ) ≤ 2*(b.P.curr:ℝ)^(0.33125:ℝ))
    (hcap : (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ)^(2:ℝ)) :
    (Nat.gcd (CF.den hw i) b.P.curr:ℝ)^2*(CF.pair hw i).W r ≤
      8*(b.P.curr:ℝ)^(0.33:ℝ) := by
  have hp₁ : 1 ≤ (b.P.curr:ℝ) := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hp := zero_lt_one.trans_le hp₁
  have hq := (CF.pair hw i).qpos
  have hu := row_cap hw i b.P.curr hcap
  rw [show (2:ℝ)*2+2-r=0.99 by norm_num [r]] at hu
  have ht := Real.rpow_le_rpow hq.le hprev (by norm_num : (0:ℝ) ≤ 0.99)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
    ← Real.rpow_mul hp.le] at ht
  have h2 : (2:ℝ)^(0.99:ℝ) ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have h3 : (b.P.curr:ℝ)^((0.33125:ℝ)*0.99) ≤ (b.P.curr:ℝ)^(0.33:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)
  exact hu.trans ((mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul h2 h3 (by positivity) (by norm_num)))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

end KAM.III.History
