import KAM.III.PairHistoryScales
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace KAM.III.History

theorem ordinary_upper {v : DenState} (hv : Valid v) (n : ℕ) :
    (ordinary v n).curr ≤ 2^n*v.curr := by
  induction n with
  | zero => simp [ordinary]
  | succ n ih =>
      have hh := (ordinary_valid hv n).2
      show 1*(ordinary v n).curr+(ordinary v n).prev ≤ 2^(n+1)*v.curr
      calc
        _ ≤ 2*(ordinary v n).curr := by omega
        _ ≤ 2*(2^n*v.curr) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ring

def Block.onesLength (b : Block) := if b.loud then b.slow else b.wait

theorem Block.wait_bound (b : Block) :
    (b.before.curr:ℝ)^100 ≤ b.B.curr ∧ (b.B.curr:ℝ) ≤ 2^b.wait*b.before.curr := by
  constructor
  · exact_mod_cast (waitLength_spec b.before b.before_valid).2
  · exact_mod_cast ordinary_upper b.before_valid b.wait

theorem Block.quiet_log (b : Block) (h : b.loud = false) :
    (99/100)*Real.log b.U.curr ≤ (b.onesLength:ℝ)*Real.log 2 := by
  obtain ⟨hlo,hhi⟩ := b.wait_bound
  have hb : (0:ℝ) < b.before.curr := Nat.cast_pos.mpr (b.before_valid.1.trans_le b.before_valid.2)
  have hc : (0:ℝ) < b.B.curr := Nat.cast_pos.mpr (b.B_valid.1.trans_le b.B_valid.2)
  have hl := Real.log_le_log (show (0:ℝ)<(b.before.curr:ℝ)^100 by positivity) hlo
  have hr := Real.log_le_log hc hhi
  rw [Real.log_pow] at hl
  rw [Real.log_mul (by positivity) hb.ne',Real.log_pow] at hr
  simp only [Block.U,h,Bool.false_eq_true,if_false,Block.onesLength]
  norm_num at hl ⊢
  linarith

theorem Block.loud_log (b : Block) (h : b.loud = true)
    (hm : (b.D.curr:ℝ)^wordExponent ≤ (coeff b.slow).curr)
    (hu : (b.U.curr:ℝ) ≤ 6*(b.D.curr:ℝ)^(1/dExponent)) :
    mu*(Real.log b.U.curr-Real.log 6) ≤ (b.onesLength:ℝ)*Real.log 2 := by
  have hD : (0:ℝ) < b.D.curr := Nat.cast_pos.mpr (b.D_valid.1.trans_le b.D_valid.2)
  have hU : (0:ℝ) < b.U.curr := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have hmc := hm.trans (show ((coeff b.slow).curr:ℝ) ≤ 2^b.slow from by
    exact_mod_cast coeff_pow b.slow)
  have hl := Real.log_le_log (show (0:ℝ)<(b.D.curr:ℝ)^wordExponent by positivity) hmc
  have hr := Real.log_le_log hU hu
  rw [Real.log_rpow hD,Real.log_pow] at hl
  rw [Real.log_mul (by norm_num : (6:ℝ)≠0) (by positivity),Real.log_rpow hD] at hr
  have he : mu * (1/dExponent) = wordExponent := by norm_num [mu,dExponent,wordExponent]
  calc
    _ ≤ mu*((1/dExponent)*Real.log b.D.curr) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num [mu])
      linarith only [hr]
    _ = _ := by rw [← mul_assoc,he]
    _ ≤ _ := by simpa [Block.onesLength,h] using hl

end KAM.III.History
