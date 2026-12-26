import KAM.III.PairLoudVectorPower

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter

def slowBD (x : Angles) : Angles := ![x 0,x 1,0,0]
def slowDEU (x : Angles) : Angles := ![0,x 1,x 2,x 3]

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def axesBD (i : ProfileIndex hw A) : Angles := slowBD (i.p.anglePath 1)
def axesDEU (i : ProfileIndex hw A) : Angles := slowDEU (i.p.anglePath 1)
def shiftBD (i : ProfileIndex hw A) : Angles := slowBD i.angleShift
def shiftDEU (i : ProfileIndex hw A) : Angles := slowDEU i.angleShift

theorem axes_components (i : ProfileIndex hw A) :
    i.p.anglePath 1 = ![(i.p.cells.B:ℝ),(i.p.cells.D:ℝ),(i.p.cells.E:ℝ),i.u] := by
  ext k
  fin_cases k <;> norm_num [LiftParameters.anglePath,LiftParameters.axes,Fin.ext_iff] <;> rw [i.lift.center] <;> rfl

theorem axes_power :
    Scalar (fun i : ProfileIndex hw A => ‖i.p.anglePath 1‖) 1 ∧
    Scalar (fun i : ProfileIndex hw A => ‖i.axesBD‖) dExponent ∧
    Scalar (fun i : ProfileIndex hw A => ‖i.axesDEU‖) 1 := by
  have hB := (B_power (hw:=hw) (A:=A)).weaken large (show Loud.p ≤ 1 by norm_num [Loud.p,dExponent])
  have hB' := (B_power (hw:=hw) (A:=A)).weaken large (show Loud.p ≤ dExponent by norm_num [Loud.p,dExponent])
  have hD := (D_power (hw:=hw) (A:=A)).weaken large (show dExponent ≤ 1 by norm_num [dExponent])
  have hE := (E_power (hw:=hw) (A:=A)).weaken large (show e ≤ 1 by norm_num [e,mu])
  have hZ (b : ℝ) : Scalar (fun _ : ProfileIndex hw A => (0:ℝ)) b :=
    ⟨0,le_rfl,Eventually.of_forall (fun _ => by simp)⟩
  refine ⟨finite_vector_power ?_,finite_vector_power ?_,finite_vector_power ?_⟩ <;>
    intro k <;> fin_cases k <;>
    simp only [axes_components,axesBD,axesDEU,slowBD,slowDEU,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Fin.reduceFinMk] <;>
    first | exact hB | exact hB' | exact hD | exact D_power | exact hE | exact U_pow | exact hZ _

theorem shifts_power (h : Realization hw) :
    Scalar (fun i : ProfileIndex hw A => ‖i.shiftBD‖) (-dExponent) ∧
    Scalar (fun i : ProfileIndex hw A => ‖i.shiftDEU‖) (-e) := by
  obtain ⟨hB,hD,hE,hU,_,_⟩ := timeShift_powers h (A:=A)
  have hD' := hD.weaken large (show -e ≤ -dExponent by norm_num [e,mu,dExponent])
  have hU' := hU.weaken large (show -(2:ℝ) ≤ -e by norm_num [e,mu])
  have hZ (b : ℝ) : Scalar (fun _ : ProfileIndex hw A => (0:ℝ)) b :=
    ⟨0,le_rfl,Eventually.of_forall (fun _ => by simp)⟩
  refine ⟨finite_vector_power ?_,finite_vector_power ?_⟩ <;>
    intro k <;> fin_cases k <;>
    simp only [angleShift,shiftBD,shiftDEU,slowBD,slowDEU,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Fin.reduceFinMk] <;>
    first | exact hB | exact hD | exact hD' | exact hE | exact hU' | exact hZ _

end ProfileIndex
end KAM.III.History.LoudPhase
