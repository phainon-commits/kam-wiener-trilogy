import KAM.III.PairLoudIndexShift
import KAM.III.PairLoudForceProfile

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def fastEdge (i : ProfileIndex hw A) (k : ℝ) (x : ℝ) : ℝ :=
  (i.fast (i.fastInv x+k*i.p.shiftU)-i.fast (i.fastInv x))/i.u

def fastLinear (i : ProfileIndex hw A) (x : ℝ) : ℝ :=
  i.p.shiftU*deriv i.fast (i.fastInv x)/i.u

def fastSecond (i : ProfileIndex hw A) (x : ℝ) : ℝ :=
  i.fastEdge 1 x+i.fastEdge (-1) x

theorem inv_U_pow : Scalar (fun i : ProfileIndex hw A => i.u⁻¹) (-1) := by
  apply ScalarPower.inv pos (A:=1) zero_lt_one
  exact pos.mono fun _ h => by rw [Real.rpow_one,abs_of_pos h,one_mul]

theorem fast_linear_power (h : Realization hw) (hA : 1 ≤ A) :
    Jets (fastLinear : ProfileIndex hw A → ℝ → ℝ) (-3.018) := by
  have hs := (timeShift_powers h (A:=A)).2.2.2.1
  have h := ((fastJets (hw:=hw) hA).2.2.const_smul pos hs).const_smul pos inv_U_pow
  unfold Jets
  convert h using 1
  · funext i x
    simp only [fastLinear,smul_eq_mul,div_eq_mul_inv,mul_comm]
  · norm_num

theorem fast_edge_power (h : Realization hw) (hA : 1 ≤ A) (k : ℝ) :
    Jets (fun (i : ProfileIndex hw A) => i.fastEdge k) (-3.018) := by
  have hs := (timeShift_powers h (A:=A)).2.2.2.1
  have hk := (ScalarPower.constant (l:=scales hw A) (U:=u) k).mul pos hs
  have hShift : Scalar (fun i : ProfileIndex hw A => ‖k*i.p.shiftU‖) (-2) := by
    simpa only [Scalar,zero_add,Real.norm_eq_abs] using hk.abs
  have h₀ := (fastJets (hw:=hw) hA).1.fixed_step grow hShift (by norm_num)
  have h₁ := h₀.comp_shift grow (fastJets (hw:=hw) hA).2.1 (by norm_num)
  have h₂ := h₁.const_smul pos inv_U_pow
  unfold Jets
  convert h₂ using 1
  · funext i x
    have he : x+(i.fastInv x-x)=i.fastInv x := by ring
    rw [he]
    unfold profileStep fastEdge
    rw [div_eq_mul_inv,smul_eq_mul,mul_comm]
  · norm_num

theorem fast_second_power (h : Realization hw) (hA : 1 ≤ A) :
    Jets (fastSecond : ProfileIndex hw A → ℝ → ℝ) (-5.018) := by
  have hs := (timeShift_powers h (A:=A)).2.2.2.1
  have hShift : Scalar (fun i : ProfileIndex hw A => ‖i.p.shiftU‖) (-2) := by
    simpa only [Scalar,Real.norm_eq_abs] using hs.abs
  have h₀ := (fastJets (hw:=hw) hA).1.fixed_even grow hShift (by norm_num)
  have h₁ := h₀.comp_shift grow (fastJets (hw:=hw) hA).2.1 (by norm_num)
  have h₂ := h₁.const_smul pos inv_U_pow
  unfold Jets
  convert h₂ using 1
  · funext i x
    have he : x+(i.fastInv x-x)=i.fastInv x := by ring
    rw [he]
    unfold profileSecond fastSecond fastEdge
    simp only [one_mul,neg_one_mul,sub_eq_add_neg,smul_eq_mul,div_eq_mul_inv]
    ring
  · norm_num

theorem fast_edge_remainder_power (h : Realization hw) (hA : 1 ≤ A) (k : ℝ) :
    Jets (fun (i : ProfileIndex hw A) x => i.fastEdge k x-k*i.fastLinear x) (-5.018) := by
  have hs := (timeShift_powers h (A:=A)).2.2.2.1
  have hk := (ScalarPower.constant (l:=scales hw A) (U:=u) k).mul pos hs
  have hShift : Scalar (fun i : ProfileIndex hw A => |k*i.p.shiftU|) (-2) := by
    simpa only [Scalar,zero_add] using hk.abs
  have hp : Jets (fun (i : ProfileIndex hw A) (_ : ℝ) => k*i.p.shiftU) (-2) := by
    obtain ⟨C,hC,h⟩ := hShift
    intro n
    refine ⟨C,hC,h.mono ?_⟩
    intro i hi
    exact (IteratedBudget.const (E:=ℝ) n (k*i.p.shiftU)).mono (by simpa only [Real.norm_eq_abs,abs_abs] using hi)
  have h₀ := (fastJets (hw:=hw) hA).1.variable_remainder grow hp (by norm_num) (fun _ => 0)
  have h₁ := h₀.comp_shift grow (fastJets (hw:=hw) hA).2.1 (by norm_num)
  have h₂ := h₁.const_smul pos inv_U_pow
  unfold Jets
  convert h₂ using 1
  · funext i x
    have he : x+(i.fastInv x-x)=i.fastInv x := by ring
    rw [he]
    unfold fastEdge fastLinear
    simp only [add_zero,smul_eq_mul]
    have hl : (fderiv ℝ i.fast (i.fastInv x)) (k*i.p.shiftU)=
        k*i.p.shiftU * deriv i.fast (i.fastInv x) := by
      rw [← mul_one (k*i.p.shiftU),← smul_eq_mul,map_smul,fderiv_apply_one_eq_deriv,smul_eq_mul]
      ring
    rw [hl]
    ring
  · norm_num

end ProfileIndex
end KAM.III.History.LoudPhase
