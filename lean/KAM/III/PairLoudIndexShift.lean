import KAM.III.PairLoudIndexFast
import KAM.III.PairLoudPowerDifferences

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter KAM.I

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def shiftE (i : ProfileIndex hw A) : ℝ :=
  signedReturn hw ((words i.j).length+(blocks i.j).wait+2)

def angleShift (i : ProfileIndex hw A) : Angles := ![i.p.shiftB,i.p.shiftD,i.shiftE,i.p.shiftU]

def shiftNums (i : ProfileIndex hw A) : Fin 4 → ℤ :=
  ![CF.num hw ((words i.j).length+(blocks i.j).wait),
    CF.num hw ((words i.j).length+(blocks i.j).wait+1),
    CF.num hw ((words i.j).length+(blocks i.j).wait+2),CF.num hw (uIndex i.j)]

theorem angleShift_trace (h : Realization hw) (i : ProfileIndex hw A) :
    ∀ k, i.angleShift k=(i.p.axes k:ℝ)*ω-i.shiftNums k := by
  intro k
  have H := h.loud_returns i.j i.loud
  fin_cases k <;> simp only [angleShift,shiftNums,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,
    LiftParameters.axes,Fin.reduceFinMk,show (1:Fin 4)≠0 by decide,show (2:Fin 4)≠0 by decide,
    show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,
    show (3:Fin 4)≠2 by decide,if_true,if_false,i.lift.θB,i.lift.θD,i.lift.θU,i.lift.center,shiftE]
  · rw [signedReturn,← H.1]
    rfl
  · rw [signedReturn,← H.2.1]
    rfl
  · rw [signedReturn,← H.2.2.1]
    rfl
  · rw [signedReturn,← h.U i.j]
    rfl

theorem timeShift_bounds (h : Realization hw) (i : ProfileIndex hw A) :
    (1/(2*(i.p.cells.D:ℝ)) ≤ |i.p.shiftB| ∧ |i.p.shiftB| ≤ 1/(i.p.cells.D:ℝ)) ∧
    (1/(2*(i.p.cells.E:ℝ)) ≤ |i.p.shiftD| ∧ |i.p.shiftD| ≤ 1/(i.p.cells.E:ℝ)) ∧
    |i.shiftE| ≤ 1/(i.p.cells.E:ℝ) ∧ |i.p.shiftU| ≤ i.u^(-2:ℝ) := by
  have H := h.loud_returns i.j i.loud
  rw [i.lift.θB,i.lift.θD,i.lift.θU,i.lift.center]
  have hU : 0 < i.u := Nat.cast_pos.mpr ((blocks i.j).U_valid.1.trans_le (blocks i.j).U_valid.2)
  refine ⟨⟨H.2.2.2.2.1.1,H.2.2.2.2.1.2.le⟩,⟨H.2.2.2.2.2.1.1,H.2.2.2.2.2.1.2.le⟩,
    H.2.2.2.2.2.2.1.le,H.2.2.2.2.2.2.2.2.le.trans ?_⟩
  rw [Real.rpow_neg hU.le,Real.rpow_two,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (blocks i.j).P_ge_square

theorem inverse_E_power : Scalar (fun i : ProfileIndex hw A => (i.p.cells.E:ℝ)⁻¹) (-e) := by
  apply ScalarPower.inv pos (A:=(6:ℝ)^(-e)/2) (by positivity)
  exact Eventually.of_forall fun i => by
    rw [i.lift.center]
    change (6:ℝ)^(-e)/2*i.u^e ≤ |((blocks i.j).E.curr:ℝ)|
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Loud.Block.loud_E_scale (blocks i.j) i.loud).1

theorem timeShift_powers (h : Realization hw) :
    Scalar (fun i : ProfileIndex hw A => i.p.shiftB) (-dExponent) ∧
    Scalar (fun i : ProfileIndex hw A => i.p.shiftD) (-e) ∧
    Scalar (shiftE : ProfileIndex hw A → ℝ) (-e) ∧
    Scalar (fun i : ProfileIndex hw A => i.p.shiftU) (-2) ∧
    Scalar (fun i : ProfileIndex hw A => i.p.shiftB⁻¹) dExponent ∧
    Scalar (fun i : ProfileIndex hw A => i.p.shiftD⁻¹) e := by
  obtain ⟨D,hD,hDb⟩ := inverse_D_power (hw:=hw) (A:=A)
  obtain ⟨E,hE,hEb⟩ := inverse_E_power (hw:=hw) (A:=A)
  obtain ⟨D',hD',hDb'⟩ := D_power (hw:=hw) (A:=A)
  obtain ⟨E',hE',hEb'⟩ := E_power (hw:=hw) (A:=A)
  have hDB (i : ProfileIndex hw A) : 0 < (i.p.cells.D:ℝ) := by exact_mod_cast i.p.cells.Dpos
  have hEB (i : ProfileIndex hw A) : 0 < (i.p.cells.E:ℝ) := by
    rw [i.lift.center]
    exact Nat.cast_pos.mpr ((blocks i.j).E_valid.1.trans_le (blocks i.j).E_valid.2)
  refine ⟨⟨D,hD,hDb.mono fun i hi => (timeShift_bounds h i).1.2.trans ?_⟩,
    ⟨E,hE,hEb.mono fun i hi => (timeShift_bounds h i).2.1.2.trans ?_⟩,
    ⟨E,hE,hEb.mono fun i hi => (timeShift_bounds h i).2.2.1.trans ?_⟩,
    ⟨1,zero_le_one,Eventually.of_forall fun i => by simpa only [one_mul] using (timeShift_bounds h i).2.2.2⟩,
    ⟨2*D',by positivity,hDb'.mono fun i hi => ?_⟩,
    ⟨2*E',by positivity,hEb'.mono fun i hi => ?_⟩⟩
  · simpa only [abs_of_pos (inv_pos.mpr (hDB i)),one_div] using hi
  · simpa only [abs_of_pos (inv_pos.mpr (hEB i)),one_div] using hi
  · simpa only [abs_of_pos (inv_pos.mpr (hEB i)),one_div] using hi
  · have hf := inv_anti₀ (one_div_pos.mpr (mul_pos (by norm_num) (hDB i))) (timeShift_bounds h i).1.1
    rw [one_div,inv_inv] at hf
    rw [abs_inv]
    exact hf.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans hi) (by norm_num)).trans_eq (by ring))
  · have hf := inv_anti₀ (one_div_pos.mpr (mul_pos (by norm_num) (hEB i))) (timeShift_bounds h i).2.1.1
    rw [one_div,inv_inv] at hf
    rw [abs_inv]
    exact hf.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans hi) (by norm_num)).trans_eq (by ring))

end ProfileIndex
end KAM.III.History.LoudPhase
