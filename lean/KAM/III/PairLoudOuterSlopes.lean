import KAM.III.PairLoudInnerEdgeTotal

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter
namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def outerHeightB (i : ProfileIndex hw A) (x : ℝ) :=
  (i.p.height/i.p.tune.L)*chartPower 2 x

def outerExtra (i : ProfileIndex hw A) (k : ℝ) : Angles → ℝ :=
  i.mixedHeightProfile+i.cubicProfile+i.profileOuterMask k

def outerSlopeBend (i : ProfileIndex hw A) (j : BendIndex) (x : Angles) :=
  i.bendFreq j*deriv (i.bend j) (x j.coord)

def outerSlopeHeight (i : ProfileIndex hw A) (x : Angles) :=
  i.bendFreq .B*deriv i.outerHeightB (x 0)

def outerSlopeExtra (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :=
  fderiv ℝ (i.outerExtra k) x i.axesBD

def outerSlope (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :=
  i.outerSlopeBend .B x+i.outerSlopeBend .D x+i.outerSlopeHeight x+i.outerSlopeExtra k x

theorem outer_heightB_power :
    Jets (outerHeightB : ProfileIndex hw A → ℝ → ℝ) pureHeight.height := by
  have h : Jets (fun (_i : ProfileIndex hw A) => chartPower 2) 0 := by
    intro n
    obtain ⟨C,hC,H⟩ := shape_power_budget 2 n
    exact ⟨C,zero_le_one.trans hC,Eventually.of_forall fun _ => by simpa only [Real.rpow_zero,mul_one] using H⟩
  change Jets (fun i x => (i.p.height/i.p.tune.L)*chartPower 2 x) pureHeight.height
  simpa only [smul_eq_mul,add_zero] using h.const_smul pos (scalar_height_div (hw:=hw) (A:=A))

theorem outer_extra_power (hA : 1 ≤ A) (k : ℝ) :
    Jets (fun i : ProfileIndex hw A => i.outerExtra k) cubic.height := by
  exact ((mixed_height_power (hw:=hw) (A:=A)).weaken large
    (by norm_num [mixedHeight,cubic,Loud.p,dExponent,a,l₀,alpha,mu,lengthPower])).add
    (cubic_power hA) |>.add ((outer_mask_power (hw:=hw) (A:=A) k).weaken large
    (by norm_num [outerMask,cubic,dExponent,a,l₀,alpha,mu,lengthPower]))

theorem outer_slope_bend_power (h : Realization hw) (hA : 1 ≤ A) (j : BendIndex) :
    Jets (fun i : ProfileIndex hw A => i.outerSlopeBend j) (j.row.height+j.row.freq) := by
  have H := ((bend_power hA j).derivative.coord j.coord).const_smul pos (bend_scalar_ranges h (A:=A) j).1
  change Jets (fun (i : ProfileIndex hw A) (x : Angles) => i.bendFreq j*deriv (i.bend j) (x j.coord)) _
  simpa only [smul_eq_mul,add_comm] using H

theorem outer_slope_height_power (h : Realization hw) :
    Jets (outerSlopeHeight : ProfileIndex hw A → Angles → ℝ) (pureHeight.height+Loud.p) := by
  have H := ((outer_heightB_power (hw:=hw) (A:=A)).derivative.coord (0:Fin 4)).const_smul pos
    (bend_scalar_ranges h (A:=A) .B).1
  change Jets (fun (i : ProfileIndex hw A) (x : Angles) => i.bendFreq .B*deriv i.outerHeightB (x 0)) _
  simpa only [smul_eq_mul,add_comm,fB,BendIndex.row] using H

theorem outer_slope_extra_power (hA : 1 ≤ A) (k : ℝ) :
    Jets (fun i : ProfileIndex hw A => i.outerSlopeExtra k) (cubic.height+dExponent) :=
  (outer_extra_power hA k).direction_family pos (axes_power (hw:=hw) (A:=A)).2.1

theorem outer_slope_power (h : Realization hw) (hA : 1 ≤ A) (k : ℝ) :
    Jets (fun i : ProfileIndex hw A => i.outerSlope k) (-0.678) := by
  have hB : Jets (fun i : ProfileIndex hw A => i.outerSlopeBend .B) (-0.678) := (outer_slope_bend_power h hA .B).weaken large
    (by norm_num [BendIndex.row,fB,a,e,dExponent,Loud.p,l₀,alpha,mu])
  have hD : Jets (fun i : ProfileIndex hw A => i.outerSlopeBend .D) (-0.678) := (outer_slope_bend_power h hA .D).weaken large
    (by norm_num [BendIndex.row,fD,a,e,dExponent,Loud.p,l₀,alpha,mu])
  have hH : Jets (outerSlopeHeight : ProfileIndex hw A → Angles → ℝ) (-0.678) := (outer_slope_height_power (A:=A) h).weaken large
    (by norm_num [pureHeight,dExponent,Loud.p,lengthPower,l₀,alpha])
  have hE : Jets (fun i : ProfileIndex hw A => i.outerSlopeExtra k) (-0.678) := (outer_slope_extra_power (hw:=hw) hA k).weaken large
    (by norm_num [cubic,a,e,dExponent,Loud.p,l₀,alpha,mu])
  exact ((hB.add hD).add hH).add hE

theorem outer_slope_eq (hA : 1 ≤ A) (k : ℝ) :
    ∀ᶠ i : ProfileIndex hw A in scales hw A, ∀ x,
      fderiv ℝ (i.p.outerProfile smoothShapes k) x i.axesBD=i.outerSlope k x := by
  obtain ⟨B,hB,h₁⟩ := bend_power (hw:=hw) hA .B 1
  obtain ⟨D,hD,h₂⟩ := bend_power (hw:=hw) hA .D 1
  obtain ⟨H,hH,h₃⟩ := outer_heightB_power (hw:=hw) (A:=A) 1
  obtain ⟨C,hC,h₄⟩ := outer_extra_power (hw:=hw) hA k 1
  filter_upwards [h₁,h₂,h₃,h₄] with i h₁ h₂ h₃ h₄
  let J (j : Fin 4) : Angles →L[ℝ] ℝ := ContinuousLinearMap.proj j
  intro x
  have hD₁ (j : Fin 4) {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g (x j)) :
      HasFDerivAt (fun y : Angles => g (y j)) ((fderiv ℝ g (x j)).comp (J j)) x :=
    hg.hasFDerivAt.comp x (J j).hasFDerivAt
  have h₁' := hD₁ 0 (h₁.1.differentiable (by norm_num) _)
  have h₂' := hD₁ 1 (h₂.1.differentiable (by norm_num) _)
  have h₃' := hD₁ 0 (h₃.1.differentiable (by norm_num) _)
  have h₄' := (h₄.1.differentiable (by norm_num) x).hasFDerivAt
  have he : i.p.outerProfile smoothShapes k = fun y => i.bend .B (y 0)+i.bend .D (y 1)+i.outerHeightB (y 0)+i.outerExtra k y := by
    funext y
    rw [i.outer_eq]
    simp only [outerPure,outerSlow,outerHeightB,outerExtra,Pi.add_apply]
    ring
  rw [he]
  have hd := (((h₁'.add h₂').add h₃').add h₄').fderiv
  change fderiv ℝ (fun y => i.bend .B (y 0)+i.bend .D (y 1)+i.outerHeightB (y 0)+i.outerExtra k y) x = _ at hd
  rw [hd]
  simp only [outerSlope,outerSlopeBend,outerSlopeHeight,outerSlopeExtra,add_apply,
    ContinuousLinearMap.comp_apply,J,ContinuousLinearMap.proj_apply,fderiv_real_direction]
  have hB : i.axesBD 0=i.bendFreq .B := by
    change (i.p.axes 0:ℝ)*1 = (i.p.axes 0:ℝ)
    exact mul_one _
  have hD : i.axesBD 1=i.bendFreq .D := by
    change (i.p.axes 1:ℝ)*1 = (i.p.axes 1:ℝ)
    exact mul_one _
  simp only [hB,hD,BendIndex.coord]

end ProfileIndex
end KAM.III.History.LoudPhase
