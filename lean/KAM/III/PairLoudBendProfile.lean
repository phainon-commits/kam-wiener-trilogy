import KAM.III.PairLoudCenteredProduct
import KAM.III.PairLoudInnerCentered

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter

inductive BendIndex where
  | B | D

def BendIndex.coord : BendIndex → Fin 4
  | .B => 0
  | .D => 1

def BendIndex.row : BendIndex → Row
  | .B => fB
  | .D => fD

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def bendCoeff (i : ProfileIndex hw A) : BendIndex → ℝ
  | .B => i.p.tune.b*i.p.cells.c/(2*i.p.cells.B)
  | .D => i.p.tune.b*(1-i.p.cells.c*i.p.cells.B)/(2*(i.p.cells.D:ℝ)^2)

def bend (i : ProfileIndex hw A) (k : BendIndex) (x : ℝ) := i.bendCoeff k*chartPower 2 x
def bendFreq (i : ProfileIndex hw A) (k : BendIndex) : ℝ := i.p.axes k.coord
def bendShift (i : ProfileIndex hw A) (k : BendIndex) : ℝ := i.angleShift k.coord

def bendGain (i : ProfileIndex hw A) (k : BendIndex) : ℝ :=
  -2*i.p.shiftU*i.bendFreq k/(i.bendShift k*i.u)

def qFast (i : ProfileIndex hw A) (x : ℝ) := deriv i.fast (i.fastInv x)

def bendAdjust (i : ProfileIndex hw A) (k : BendIndex) (x : Angles) :=
  i.bendGain k*i.bend k (x k.coord)*i.qFast (x 3)

theorem bend_eq (i : ProfileIndex hw A) (x : Angles) :
    i.bend .B (x 0)=i.p.profileBendB smoothShapes x ∧
    i.bend .D (x 1)=i.p.profileBendD smoothShapes x := ⟨rfl,rfl⟩

theorem bend_power (hA : 1 ≤ A) (k : BendIndex) :
    Jets (fun i : ProfileIndex hw A => i.bend k) k.row.height := by
  have h : Jets (fun (_i : ProfileIndex hw A) => chartPower 2) 0 := by
    intro n
    obtain ⟨C,hC,H⟩ := shape_power_budget 2 n
    exact ⟨C,zero_le_one.trans hC,Eventually.of_forall fun _ => by simpa only [Real.rpow_zero,mul_one] using H⟩
  cases k
  · change Jets (fun i x => i.bend .B x) fB.height
    simpa only [bend,bendCoeff,smul_eq_mul,add_zero] using
      h.const_smul pos (scalar_outer_B (hw:=hw) hA)
  · change Jets (fun i x => i.bend .D x) fD.height
    simpa only [bend,bendCoeff,smul_eq_mul,add_zero] using
      h.const_smul pos (scalar_outer_D (hw:=hw) hA)

theorem bend_scalar_ranges (h : Realization hw) (k : BendIndex) :
    Scalar (fun i : ProfileIndex hw A => i.bendFreq k) k.row.freq ∧
    Scalar (fun i : ProfileIndex hw A => i.bendShift k) (-k.row.shift) ∧
    Scalar (fun i : ProfileIndex hw A => (i.bendShift k)⁻¹) k.row.shift := by
  have hFreq (i : ProfileIndex hw A) : (i.bendFreq .B=(i.p.cells.B:ℝ)) ∧
      (i.bendFreq .D=(i.p.cells.D:ℝ)) := by
    simp [bendFreq,BendIndex.coord,LiftParameters.axes]
  cases k
  · refine ⟨?_,(timeShift_powers h (A:=A)).1,(timeShift_powers h (A:=A)).2.2.2.2.1⟩
    simpa only [(hFreq _).1,BendIndex.row,fB] using (B_power (hw:=hw) (A:=A))
  · refine ⟨?_,(timeShift_powers h (A:=A)).2.1,(timeShift_powers h (A:=A)).2.2.2.2.2⟩
    simpa only [(hFreq _).2,BendIndex.row,fD] using (D_power (hw:=hw) (A:=A))

theorem bend_gain_power (h : Realization hw) (k : BendIndex) :
    Scalar (fun i : ProfileIndex hw A => i.bendGain k) (-2+k.row.freq+k.row.shift-1) := by
  have hs := (timeShift_powers h (A:=A)).2.2.2.1
  have hK := ScalarPower.constant (l:=scales hw A) (U:=u) (-2:ℝ)
  have hG := ((((hK.mul pos hs).mul pos (bend_scalar_ranges h (A:=A) k).1).mul pos
      (bend_scalar_ranges h (A:=A) k).2.2).mul pos inv_U_pow)
  convert hG using 1
  · funext i
    unfold bendGain
    rw [div_eq_mul_inv,mul_inv]
    ring
  · ring

theorem qFast_power (hA : 1 ≤ A) :
    Jets (qFast : ProfileIndex hw A → ℝ → ℝ) (-0.018) := (fastJets hA).2.2

theorem bend_adjust_power (h : Realization hw) (hA : 1 ≤ A) (k : BendIndex) :
    Jets (fun i : ProfileIndex hw A => i.bendAdjust k) (correction k.row) := by
  have H := (((bend_power hA k).coord k.coord).smul pos ((qFast_power (hw:=hw) hA).coord (3:Fin 4))).const_smul pos
    (bend_gain_power h (A:=A) k)
  convert H using 1
  · funext i x
    simp only [bendAdjust,smul_eq_mul,mul_assoc]
  · unfold correction
    ring

end ProfileIndex
end KAM.III.History.LoudPhase
