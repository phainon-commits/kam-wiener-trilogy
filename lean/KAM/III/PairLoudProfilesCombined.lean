import KAM.III.PairLoudBendCentered
import KAM.III.PairLoudPowerInverse

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter
namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def cubicProfile (i : ProfileIndex hw A) (x : Angles) :=
  (i.p.tune.b^2/6+i.p.tune.C₃)*(i.p.profileSlowX smoothShapes x)^3

theorem scalar_cubic_height (hA : 1 ≤ A) :
    Scalar (fun i : ProfileIndex hw A => i.p.tune.b^2/6+i.p.tune.C₃) (-2*a) := by
  have h₁ := ((b_power (hw:=hw) (A:=A)).mul pos b_power).mul pos
    (ScalarPower.constant (l:=scales hw A) (U:=u) (1/6:ℝ))
  have hC : Scalar (fun i : ProfileIndex hw A => i.p.tune.C₃) (-2*a) := (scalar_C₃ (hw:=hw) hA).weaken large (by norm_num [dExponent,mu,χ,a,l₀,alpha])
  obtain ⟨C,hC₁,HC⟩ := hC
  obtain ⟨D,hD,HD⟩ := h₁
  refine ⟨D+C,add_nonneg hD hC₁,?_⟩
  filter_upwards [HC,HD] with i hi hj
  have he : (-a + -a + 0)= -2*a := by ring
  rw [he] at hj
  have hh : i.p.tune.b^2/6 = i.p.tune.b*i.p.tune.b*(1/6:ℝ) := by ring
  rw [hh,add_mul]
  exact (abs_add_le ..).trans (add_le_add hj hi)

theorem cubic_power (hA : 1 ≤ A) :
    Jets (cubicProfile : ProfileIndex hw A → Angles → ℝ) cubic.height := by
  have hX := slowX_power (hw:=hw) (A:=A)
  have h := ((hX.smul pos (hX.smul pos hX))).const_smul pos (scalar_cubic_height hA)
  convert h using 1
  · funext i x
    simp only [cubicProfile,smul_eq_mul]
    ring
  · unfold cubic
    ring

def outerPure (i : ProfileIndex hw A) (x : ℝ) :=
  i.bend .B x+(i.p.height/i.p.tune.L)*chartPower 2 x

def outerSlow (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :=
  i.bend .D (x 1)+i.mixedHeightProfile x+i.cubicProfile x+i.profileOuterMask k x

theorem outer_pure_power (hA : 1 ≤ A) :
    Jets (outerPure : ProfileIndex hw A → ℝ → ℝ) fB.height := by
  have h : Jets (fun (_i : ProfileIndex hw A) => chartPower 2) 0 := by
    intro n
    obtain ⟨C,hC,H⟩ := shape_power_budget 2 n
    exact ⟨C,zero_le_one.trans hC,Eventually.of_forall fun _ => by simpa only [Real.rpow_zero,mul_one] using H⟩
  have H : Jets (fun (i : ProfileIndex hw A) x => (i.p.height/i.p.tune.L)*chartPower 2 x) pureHeight.height := by
    simpa only [smul_eq_mul,add_zero] using h.const_smul pos (scalar_height_div (hw:=hw) (A:=A))
  exact (bend_power hA .B).add (H.weaken large (by norm_num [BendIndex.row,pureHeight,fB,dExponent,lengthPower,l₀,a,e,Loud.p,mu,alpha]))

theorem outer_slow_power (hA : 1 ≤ A) (k : ℝ) :
    Jets (fun i : ProfileIndex hw A => i.outerSlow k) fD.height := by
  have hD := (bend_power (hw:=hw) hA .D).coord (1:Fin 4)
  have hH := mixed_height_power (hw:=hw) (A:=A)
  have hC := cubic_power (hw:=hw) hA
  have hM := outer_mask_power (hw:=hw) (A:=A) k
  exact (((hD.add (hH.weaken large (by norm_num [BendIndex.row,mixedHeight,fD,dExponent,Loud.p,lengthPower,l₀,alpha,a,mu]))).add
    (hC.weaken large (by norm_num [BendIndex.row,cubic,fD,dExponent,a,l₀,alpha,mu]))).add
    (hM.weaken large (by norm_num [BendIndex.row,outerMask,fD,dExponent,a,l₀,alpha,mu,lengthPower])))

theorem outer_eq (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :
    i.p.outerProfile smoothShapes k x=i.outerPure (x 0)+i.outerSlow k x := by
  unfold LiftParameters.outerProfile outerPure outerSlow cubicProfile profileOuterMask mixedHeightProfile
  rw [(i.bend_eq x).1,(i.bend_eq x).2]
  have hθ : i.p.profileTheta smoothShapes x=shiftedB i.βB x := rfl
  rw [hθ]
  dsimp only [smoothShapes]
  ring

theorem outer_profile_power (hA : 1 ≤ A) (k : ℝ) :
    Jets (fun i : ProfileIndex hw A => i.p.outerProfile smoothShapes k) fD.height := by
  have h := ((outer_pure_power (hw:=hw) hA).coord (0:Fin 4)).weaken large
    (show fB.height ≤ fD.height by norm_num [fB,fD,dExponent,e,mu,Loud.p]; linarith)
  have H := h.add (outer_slow_power hA k)
  convert H using 1
  funext i x
  exact i.outer_eq k x

theorem inner_eq (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :
    i.p.innerProfile smoothShapes (fun y => 1+i.qFast y) k x =
      i.bendAdjust .D x+i.bendAdjust .B x+i.innerSP k x := by
  unfold LiftParameters.innerProfile innerSP profileS profileInnerMask bendAdjust bendGain
  change _ = -2*i.p.shiftU*i.bendFreq .D/(i.bendShift .D*i.u)*i.bend .D (x 1)*i.qFast (x 3) +
    -2*i.p.shiftU*i.bendFreq .B/(i.bendShift .B*i.u)*i.bend .B (x 0)*i.qFast (x 3) + _
  rw [(i.bend_eq x).1,(i.bend_eq x).2]
  have hU : (i.p.cells.U:ℝ)=i.u := by rw [i.lift.center]; rfl
  have hEq : i.p.profileInnerY smoothShapes x=shapedY i.βY x := rfl
  rw [hU,hEq]
  have hB : i.bendFreq .B = (i.p.cells.B:ℝ) := rfl
  have hD : i.bendFreq .D = (i.p.cells.D:ℝ) := rfl
  have hsB : i.bendShift .B = i.p.shiftB := rfl
  have hsD : i.bendShift .D = i.p.shiftD := rfl
  rw [hB,hD,hsB,hsD]
  unfold shapedS
  dsimp only [smoothShapes]
  have hCube : shapedY i.βY x-chartPower 1 (x 3)/i.p.tune.m =
      shapedY i.βY x-(1/(i.p.cells.m:ℝ))*chartPower 1 (x 3) := by
    rw [i.p.alignm]
    ring
  rw [hCube]
  simp only [Pi.add_apply]
  ring

theorem inner_profile_power (h : Realization hw) (hA : 1 ≤ A) (k : ℝ) :
    Jets (fun i : ProfileIndex hw A => i.p.innerProfile smoothShapes (fun y => 1+i.qFast y) k)
      (-2.698) := by
  have hD := (bend_adjust_power h hA .D).weaken large
    (show correction fD ≤ -2.698 by norm_num [correction,fD,innerMask,dExponent,e,mu,a,alpha,l₀,lengthPower])
  have hB := (bend_adjust_power h hA .B).weaken large
    (show correction fB ≤ -2.698 by norm_num [correction,fB,innerMask,dExponent,e,mu,a,alpha,l₀,lengthPower,Loud.p])
  have H := (hD.add hB).add ((innerSP_power (hw:=hw) (A:=A) k).weaken large (by norm_num [innerMask,lengthPower,l₀,alpha,mu]))
  convert H using 1
  funext i x
  exact i.inner_eq k x

end ProfileIndex
end KAM.III.History.LoudPhase
