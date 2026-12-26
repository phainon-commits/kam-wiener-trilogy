import KAM.III.PairLoudOuterSlopes

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter
namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def innerCenter (i : ProfileIndex hw A) (l : ℝ) (x : Angles) : Angles :=
  x+i.innerDisplacement l x • i.axesBD

def outerSlopeJump (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :=
  i.outerSlope k (x+i.shiftBD)-i.outerSlope k (x-i.shiftBD)

theorem innerCenter_power (h : Realization hw) (hA : 1 ≤ A) (l : ℝ) :
    Jets (fun (i : ProfileIndex hw A) x => i.innerDisplacement l x • i.axesBD) (-2.0355) := by
  have H := (inner_profile_power h hA l).scalar_vector pos (axes_power (hw:=hw) (A:=A)).2.1
  simpa only [innerDisplacement,show (-2.698:ℝ)+dExponent = -2.0355 by norm_num [dExponent]] using H

theorem outer_jump_fixed_error (h : Realization hw) (hA : 1 ≤ A) (k : ℝ) :
    Jets (fun (i : ProfileIndex hw A) x => i.outerSlopeJump k x-i.bendJ .B x-i.bendJ .D x) (-2.019) := by
  have hBend (j : BendIndex) : Jets (fun (i : ProfileIndex hw A) x =>
      i.outerSlopeBend j (x+i.shiftBD)-i.outerSlopeBend j (x-i.shiftBD)-i.bendJ j x) (-2.019) := by
    obtain ⟨hF,hσ,_⟩ := bend_scalar_ranges h (A:=A) j
    have hδ : -j.row.shift < 0 := by cases j <;> norm_num [BendIndex.row,fB,fD,dExponent,e,mu]
    have hh := (((bend_power hA j).derivative.scalar_odd grow hσ hδ).coord j.coord).const_smul pos hF
    have he : j.row.freq+(j.row.height+2*(-j.row.shift)) ≤ -2.019 := by
      cases j <;> norm_num [BendIndex.row,fB,fD,dExponent,Loud.p,a,l₀,alpha,e,mu]
    apply (hh.weaken large he).eq_of_fun
    refine Eventually.of_forall fun i x => ?_
    have hc : i.shiftBD j.coord=i.bendShift j := by cases j <;> rfl
    simp only [smul_eq_mul,outerSlopeBend,bendJ,Pi.add_apply,Pi.sub_apply,hc]
    ring
  have hH := (outer_slope_height_power (A:=A) h).fixed_jump grow (shifts_power (A:=A) h).1
    (by norm_num [dExponent])
  have hE := (outer_slope_extra_power (hw:=hw) hA k).fixed_jump grow (shifts_power (A:=A) h).1
    (by norm_num [dExponent])
  have H := (((hBend .B).add (hBend .D)).add (hH.weaken large
    (by norm_num [pureHeight,Loud.p,dExponent,lengthPower,l₀,alpha]))).add
    (hE.weaken large (by norm_num [cubic,a,l₀,alpha,mu,dExponent]))
  apply H.eq_of_fun
  refine Eventually.of_forall fun i x => ?_
  simp only [outerSlopeJump,outerSlope,Pi.add_apply]
  ring

theorem outer_jump_error (h : Realization hw) (hA : 1 ≤ A) (k l : ℝ) :
    Jets (fun (i : ProfileIndex hw A) x => i.outerSlopeJump k (i.innerCenter l x)-
      i.bendJ .B x-i.bendJ .D x) (-2.019) := by
  have hS := outer_slope_power h hA k
  have hV := innerCenter_power h hA l
  have hA₁ := (hS.variable_shift grow hV (by norm_num) (fun i => i.shiftBD)).weaken large
    (by norm_num : (-0.678:ℝ)+ -2.0355 ≤ -2.019)
  have hA₂ := (hS.variable_shift grow hV (by norm_num) (fun i => -i.shiftBD)).weaken large
    (by norm_num : (-0.678:ℝ)+ -2.0355 ≤ -2.019)
  have H := (hA₁.sub hA₂).add (outer_jump_fixed_error h hA k)
  apply H.eq_of_fun
  refine Eventually.of_forall fun i x => ?_
  simp only [Pi.add_apply,Pi.sub_apply,outerSlopeJump,innerCenter]
  rw [show x+(-i.shiftBD)+i.innerDisplacement l x • i.axesBD =
    x+i.innerDisplacement l x • i.axesBD-i.shiftBD by abel, ← sub_eq_add_neg x i.shiftBD]
  rw [add_right_comm x (i.shiftBD)]
  abel

theorem outer_jump_power (h : Realization hw) (hA : 1 ≤ A) (k l : ℝ) :
    Jets (fun i : ProfileIndex hw A => fun x => i.outerSlopeJump k (i.innerCenter l x)) (-1.675) := by
  have hBd (j : BendIndex) : j.row.first ≤ -1.675 := by
    cases j <;> norm_num [BendIndex.row,Row.first,fB,fD,a,l₀,alpha,dExponent,e,mu,Loud.p]
  have H := (((outer_jump_error h hA k l).weaken large (by norm_num : (-2.019:ℝ) ≤ -1.675)).add
    ((bend_J_power h hA .B).weaken large (hBd .B))).add
    ((bend_J_power h hA .D).weaken large (hBd .D))
  apply H.eq_of_fun
  refine Eventually.of_forall fun i x => ?_
  simp only [Pi.add_apply]
  ring

end ProfileIndex
end KAM.III.History.LoudPhase
