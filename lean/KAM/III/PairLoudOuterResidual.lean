import KAM.III.PairLoudInverseBoth
import KAM.III.PairLoudOuterJump
import KAM.III.PairLoudDefect

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter
namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def outerFixed (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :=
  profileSecond i.shiftBD (i.p.outerProfile smoothShapes k) x

def outerEdgeInput (i : ProfileIndex hw A) (l k : ℝ) (x : Angles) : Angles :=
  i.innerEdge l k x • i.axesBD

def outerResidual (i : ProfileIndex hw A) (k l : ℝ) (x : Angles) :=
  let T := i.p.outerProfile smoothShapes k
  let X := i.innerCenter l x
  i.innerEven l x+
    (T (X+i.shiftBD+i.outerEdgeInput l 1 x)-T (X+i.shiftBD))+
    (T (X-i.shiftBD+i.outerEdgeInput l (-1) x)-T (X-i.shiftBD))-i.fastSecond (x 3)

theorem outerProfile_ignore (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :
    i.p.outerProfile smoothShapes k (slowBD x) = i.p.outerProfile smoothShapes k x := by
  simp [LiftParameters.outerProfile,LiftParameters.profileBendB,LiftParameters.profileBendD,
    LiftParameters.profileSlowX,LiftParameters.profileTheta,LiftParameters.profileY,slowBD]

theorem outerEdgeInput_power (h : Realization hw) (hA : 1 ≤ A) (l k : ℝ)
    (hk : k=1 ∨ k= -1) :
    Jets (fun i : ProfileIndex hw A => i.outerEdgeInput l k) (-2.3555) := by
  have H := (inner_edge_power h hA l k hk).scalar_vector pos (axes_power (hw:=hw) (A:=A)).2.1
  change Jets (fun i x => i.innerEdge l k x • i.axesBD) _
  simpa only [show (-3.018:ℝ)+dExponent= -2.3555 by norm_num [dExponent]] using H

theorem outerResidual_power (h : Realization hw) (hA : 1 ≤ A) (k l : ℝ) :
    Jets (fun i : ProfileIndex hw A => i.outerResidual k l) (-5.019) := by
  let F (i : ProfileIndex hw A) := i.p.outerProfile smoothShapes k
  let vp (i : ProfileIndex hw A) (x : Angles) := i.outerEdgeInput l 1 x
  let vm (i : ProfileIndex hw A) (x : Angles) := i.outerEdgeInput l (-1) x
  let cp (i : ProfileIndex hw A) (x : Angles) := i.innerDisplacement l x • i.axesBD
  let w (i : ProfileIndex hw A) := i.shiftBD
  have hF := outer_profile_power (hw:=hw) hA k
  have hVp := outerEdgeInput_power h hA l 1 (Or.inl rfl)
  have hVm := outerEdgeInput_power h hA l (-1) (Or.inr rfl)
  have hCp := innerCenter_power h hA l
  -- In the Taylor remainders the perturbing edge is not confused with the common displacement.
  have hRem (v : ProfileIndex hw A → Angles → Angles) (w' : ProfileIndex hw A → Angles)
      (hV : Jets v (-2.3555)) :
      Jets (fun i x => F i (i.innerCenter l x+w' i+v i x)-F i (i.innerCenter l x+w' i)-
        fderiv ℝ (F i) (i.innerCenter l x+w' i) (v i x)) (-5.019) := by
    -- Apply the fixed-argument variable Taylor formula after choosing a globally
    -- smooth inverse of the common shift; this preserves all profile powers.
    have hCP := inner_profile_power h hA l
    obtain ⟨s,hs,hs'⟩ := hCP.inverse_profile grow (ν:=axesBD)
      ((axes_power (hw:=hw) (A:=A)).2.1.imp fun _ hh =>
        ⟨hh.1, hh.2.mono fun _ hi => (le_abs_self _).trans hi⟩) (by norm_num [dExponent])
    have hDir := hs.scalar_vector pos (axes_power (hw:=hw) (A:=A)).2.1
    have hA₁ := hV.comp_shift grow hDir (by norm_num [dExponent])
    have hl := hF.variable_remainder grow hA₁ (by norm_num) w'
    have hComp := hl.comp_shift grow hCp (by norm_num)
    have hh : fD.height+2*(-2.3555) ≤ -5.019 := by norm_num [fD,a,l₀,alpha,mu,dExponent]
    apply (hComp.weaken large hh).eq_of_fun
    obtain ⟨K,hK,hBudget⟩ := hCP 1
    obtain ⟨Q,hQ,hAxis⟩ := (axes_power (hw:=hw) (A:=A)).2.1
    have hp : ∀ᶠ i : ProfileIndex hw A in scales hw A,
        K*i.u^(-2.698:ℝ)*‖i.axesBD‖ ≤ 1/2 := by
      have hpow : Scalar (fun i : ProfileIndex hw A => K*Q*i.u^(-2.698+dExponent)) (-2.698+dExponent) :=
        ⟨K*Q,mul_nonneg hK hQ,pos.mono fun i hi => abs_of_nonneg (by positivity) |>.le⟩
      have hsm := hpow.eventually_small grow (by norm_num [dExponent]) (by norm_num : (0:ℝ)<1/2)
      filter_upwards [hsm,hAxis,pos (hw:=hw) (A:=A)] with i hsm hax hu
      rw [abs_of_nonneg (norm_nonneg _)] at hax
      exact (mul_le_mul_of_nonneg_left hax (by positivity)).trans
        ((le_of_eq (by rw [Real.rpow_add hu]; ring)).trans ((le_abs_self _).trans hsm))
    filter_upwards [hs',hBudget,hp] with i hS hBudget hSm
    have hE (x : Angles) : i.innerCenter l x+s i (i.innerCenter l x) • i.axesBD=x := by
      apply inverse_shift_left_of_budget 0 i.axesBD hBudget hSm hS.1
    intro x
    have hEq : i.innerCenter l x=x+cp i x := rfl
    rw [← hEq,hE]
  have hrp := hRem vp w hVp
  have hrm := hRem vm (fun i => -w i) hVm
  have hEven := inner_even_power h hA l
  have hSlope := outer_slope_power h hA k
  have hMinus : Jets (fun (i : ProfileIndex hw A) x => i.outerSlope k (i.innerCenter l x-i.shiftBD)) (-0.678) := by
    have H := (hSlope.translate (fun i => -w i)).comp_shift grow hCp (by norm_num)
    apply H.eq_of_fun
    exact Eventually.of_forall fun i x => congrArg (i.outerSlope k) (by
      change x+cp i x + -w i = x+cp i x-i.shiftBD
      rw [sub_eq_add_neg])
  have h1 := (hMinus.smul pos hEven).weaken large (by norm_num : (-0.678:ℝ)+ -4.69 ≤ -5.019)
  have h2 := ((outer_jump_power h hA k l).smul pos (inner_edge_linear_error h hA l 1 (Or.inl rfl))).weaken large
    (by norm_num : (-1.675:ℝ)+ -3.69 ≤ -5.019)
  have h3 := ((outer_jump_error h hA k l).smul pos ((fast_linear_power h hA).coord (3:Fin 4))).weaken large
    (by norm_num : (-2.019:ℝ)+ -3.018 ≤ -5.019)
  have h4 := (bend_centered_error h hA .D).weaken large (by norm_num : (-5.05:ℝ) ≤ -5.019)
  have h5 := (bend_centered_error h hA .B).weaken large (by norm_num : (-5.05:ℝ) ≤ -5.019)
  have h6 := (inner_centered_power h hA l).weaken large
    (show innerMask.second ≤ (-5.019:ℝ) by norm_num [innerMask,Row.second,mu,lengthPower,l₀,alpha,e])
  have H := ((((((h1.add h2).add h3).add h4).add h5).add h6).add hrp).add hrm
  apply H.eq_of_fun
  filter_upwards [outer_slope_eq (hw:=hw) (A:=A) hA k] with i hsl
  intro x
  simp only [Pi.add_apply,smul_eq_mul,F,vp,vm,w,outerEdgeInput,map_smul,hsl,
    outerResidual,sub_eq_add_neg,one_mul]
  generalize i.innerCenter l x = Y
  have hh := i.inner_even_eq h l x
  unfold outerSlopeJump
  unfold innerEven at hh ⊢
  linear_combination -hh

end ProfileIndex
end KAM.III.History.LoudPhase
