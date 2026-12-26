import KAM.III.LedgerSigned
import KAM.III.PairPrevious

noncomputable section
namespace KAM.III
open KAM.I

theorem pow_order {P a b : ℝ} (hP : 1 ≤ P) (hab : a ≤ b) : P^a ≤ P^b :=
  Real.rpow_le_rpow_of_exponent_le hP hab

theorem pow_pos_of_large {P : ℝ} (hP : 1 ≤ P) (a : ℝ) : 0 < P^a :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le hP) _

theorem signed_log_budget {P σ : ℝ} (hP : 1 ≤ P) (hσ : 0 < σ) :
    Real.log P ≤ P^σ/σ := by
  have H := Real.log_le_sub_one_of_pos (pow_pos_of_large hP σ)
  rw [Real.log_rpow (zero_lt_one.trans_le hP)] at H
  apply (le_div_iff₀ hσ).2
  linarith

theorem signed_floor_budget {X : ℝ} (hX : 1 ≤ X) :
    0 < ⌊X⌋₊ ∧ X/2 ≤ (⌊X⌋₊:ℝ) ∧ (⌊X⌋₊:ℝ) ≤ X := by
  have hf := Nat.lt_floor_add_one X
  have h₁ : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hX
  have h₂ : (1:ℝ) ≤ ⌊X⌋₊ := Nat.one_le_cast.mpr h₁
  exact ⟨h₁,by linarith,Nat.floor_le (by linarith)⟩

theorem ledger_distance_scale {P : ℝ} (hP : 1 < P) (x : Ledger.Point)
    {d : ℕ} (hd : 1 ≤ d) (hd' : d < ⌊P^x.massExp⌋₊) :
    ∃ ζ : ℝ, 0 ≤ ζ ∧ ζ ≤ x.massExp ∧
      (d:ℝ)=P^(x.massExp-ζ) ∧
      (d:ℝ)/P^(x.widthExp+x.massExp)=P^(-x.widthExp-ζ) ∧
      P^(x.taylorExp-x.betaExp)*(d:ℝ)=P^(x.derivativeExp ζ) := by
  let ζ := x.massExp-Real.log d/Real.log P
  have hp := zero_lt_one.trans hP
  have hl := Real.log_pos hP
  have hd₁ : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr hd
  have hd₂ : (d:ℝ) ≤ P^x.massExp :=
    (Nat.cast_le.mpr hd'.le).trans (Nat.floor_le (pow_pos_of_large hP.le _).le)
  have hdl := Real.log_le_log (zero_lt_one.trans_le hd₁) hd₂
  rw [Real.log_rpow hp] at hdl
  have he : (d:ℝ) = P^(x.massExp-ζ) := by
    dsimp [ζ]
    rw [sub_sub_cancel,Real.rpow_def_of_pos hp,mul_comm (Real.log P),
      div_mul_cancel₀ _ hl.ne',Real.exp_log (zero_lt_one.trans_le hd₁)]
  refine ⟨ζ,sub_nonneg.mpr ((div_le_iff₀ hl).2 (by linarith)),
    sub_le_self _ (div_nonneg (Real.log_nonneg hd₁) hl.le),he,?_,?_⟩
  · rw [he,← Real.rpow_sub hp]
    congr 1
    ring
  · rw [he,← Real.rpow_add hp]
    congr 1
    unfold Ledger.Point.derivativeExp
    ring
namespace SparsePairs
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

include h in
theorem U_square_comparison (j : ℕ) :
    (h.U j:ℝ) ≤ (h.P j:ℝ)^(0.5:ℝ) ∧ (h.P j:ℝ)^(0.5:ℝ) ≤ 2*h.U j := by
  let P := (h.P j:ℝ)
  let U := (h.U j:ℝ)
  have hP : 0 ≤ P := Nat.cast_nonneg _
  have hU : 0 ≤ U := Nat.cast_nonneg _
  have hlo : U^2 ≤ P := by dsimp [U,P]; exact_mod_cast (h.P_bounds j).1
  have hhi : P ≤ 2*U^2 := by dsimp [U,P]; exact_mod_cast (h.P_bounds j).2
  have hx : (P^(0.5:ℝ))^2=P := by
    rw [← Real.rpow_two,← Real.rpow_mul hP,show (0.5:ℝ)*2=1 by norm_num,Real.rpow_one]
  have hy : 0 ≤ P^(0.5:ℝ) := Real.rpow_nonneg hP _
  constructor
  · nlinarith
  · have H : P ≤ (2*U)^2 := by nlinarith [sq_nonneg U]
    nlinarith

include h in
theorem grid_frequency_error (j : ℕ) :
    |(CF.num hw (h.index j):ℝ)/(h.U j:ℝ)-ω| ≤ 2*(h.P j:ℝ)^(-(1.5:ℝ)) := by
  let a := CF.pair hw (h.index j)
  let P := (h.P j:ℝ)
  let U := (h.U j:ℝ)
  have hP : 0 < P := a.Qpos
  have hU : 0 < U := a.qpos
  have hA : |(a.q:ℝ)*ω-a.p| = a.x := by
    have H := congrArg abs a.left
    rwa [abs_mul,a.esign,one_mul,abs_of_pos a.xp] at H
  change |(a.p:ℝ)/U-ω| ≤ _
  rw [show (a.p:ℝ)/U-ω=((a.p:ℝ)-U*ω)/U by field_simp [hU.ne'],
    abs_div,abs_of_pos hU,abs_sub_comm]
  change |(a.q:ℝ)*ω-a.p|/U ≤ _
  rw [hA]
  have H : a.x ≤ 1/P := by
    exact (le_div_iff₀ hP).2 (by change a.x*(a.Q:ℝ) ≤ 1; simpa only [mul_comm] using a.x_upper.le)
  calc
    _ ≤ (1/P)/U := div_le_div_of_nonneg_right H hU.le
    _ = 1/(U*P) := by ring
    _ ≤ 2*P^(-(1.5:ℝ)) := by
      rw [Real.rpow_neg hP.le,← div_eq_mul_inv]
      apply (div_le_div_iff₀ (mul_pos hU hP) (Real.rpow_pos_of_pos hP _)).2
      rw [one_mul,show P^(1.5:ℝ)=P^(0.5:ℝ)*P by
        rw [← Real.rpow_add_one hP.ne']; norm_num]
      have hu := (h.U_square_comparison j).2
      exact (mul_le_mul_of_nonneg_right hu hP.le).trans_eq (by ring)

end SparsePairs
end KAM.III
