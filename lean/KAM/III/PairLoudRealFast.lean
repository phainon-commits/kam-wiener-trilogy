import KAM.III.PairLoudBendProfile

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

theorem fast_inv_genuine (hA : 1 ≤ A) :
    ∀ᶠ i : ProfileIndex hw A in scales hw A,
      (∀ s, i.fastInv s+i.fast (i.fastInv s)=s) ∧
      (∀ s, i.fastInv (s+i.fast s)=s) ∧
      (∀ s, i.fastInv (s+1)=i.fastInv s+1) ∧
      (∀ x, |deriv i.fast x| ≤ 1/2) := by
  obtain ⟨D,hD,hder⟩ := fastChart_deriv_bound
  filter_upwards [eta_small (hw:=hw) hA (show 0 < 1 from zero_lt_one),
      eta_small (hw:=hw) hA (show 0 < 1/(2*D) by positivity)] with i hE hE'
  have hsmall (x : ℝ) : |deriv i.fast x| ≤ 1/2 :=
    (hder i.p.tune.Ratiopos i.p.tune.Ratiosmall i.slope_pos i.p.tune.Upos hE x).trans (by
      have H := (le_div_iff₀ (by positivity : 0 < 2*D)).mp hE'
      change D*i.p.eta ≤ 1/2
      linarith only [H])
  obtain ⟨e,he,hper,_,_⟩ := smooth_inverse_of_displacement
    (fastChart_contDiff i.p.tune.Ratiopos i.p.tune.Ratiosmall)
    (fastChart_periodic _ _ _) hsmall
  have hEq := i.fastInv_eq he hsmall
  rw [hEq]
  have hMon : StrictMono (fun x => x+i.fast x) := by
    apply strictMono_of_deriv_pos
    intro x
    have hh : HasDerivAt i.fast (deriv i.fast x) x := ((fastChart_contDiff (n:=1) i.p.tune.Ratiopos i.p.tune.Ratiosmall).differentiable
      (by norm_num) x).hasDerivAt
    have hD : HasDerivAt (fun y => y+i.fast y) (1+deriv i.fast x) x := by
      simpa only [Pi.add_def,id_eq] using! (hasDerivAt_id x).add hh
    rw [hD.deriv]
    linarith only [(abs_le.mp (hsmall x)).1]
  exact ⟨he,fun s => hMon.injective (he _),hper,hsmall⟩

theorem qFast_periodic (i : ProfileIndex hw A) (he : ∀ s, i.fastInv (s+1)=i.fastInv s+1) :
    Function.Periodic i.qFast 1 := by
  intro s
  unfold qFast
  rw [he]
  rw [← deriv_comp_add_const]
  have h : (fun x => i.fast (x+1)) = i.fast := funext (fastChart_periodic _ _ _)
  rw [h]

theorem fast_edge_physical (h : Realization hw) (i : ProfileIndex hw A)
    (he : ∀ s, i.fastInv (s+i.fast s)=s) (x : ℝ) :
    let z := i.p.fastLift smoothShapes
    z (x+ω)=z x+ω+i.fastEdge 1 (i.p.anglePath (z x) 3) ∧
    z (x-ω)=z x-ω+i.fastEdge (-1) (i.p.anglePath (z x) 3) := by
  intro z
  have hU : i.p.tune.U=i.u := by rw [i.p.alignU,i.lift.center]; rfl
  have hFreq : (i.p.axes (3:Fin 4):ℝ)=i.u := by
    have H := congrFun i.axes_components (3:Fin 4)
    change (i.p.axes (3:Fin 4):ℝ)*1=i.u at H
    rwa [mul_one] at H
  have hz (x : ℝ) : z x=x+i.fast (i.p.tune.U*x)/i.p.tune.U := by
    unfold z
    rw [i.p.fastLift_chart,← i.p.alignU,add_div,mul_div_cancel_left₀ _ i.p.tune.Upos.ne']
  have he' (x : ℝ) : i.fastInv (i.p.tune.U*z x)=i.p.tune.U*x := by
    rw [hz,show i.p.tune.U*(x+i.fast (i.p.tune.U*x)/i.p.tune.U) =
      i.p.tune.U*x+i.fast (i.p.tune.U*x) by field_simp [i.p.tune.Upos.ne'],he]
  have hσ : i.p.shiftU=i.p.tune.U*ω-i.shiftNums 3 := by
    have H := i.angleShift_trace h 3
    rwa [hFreq,← hU] at H
  have hp := fastChart_periodic i.p.tune.ratio i.p.tune.b i.p.tune.U
  have hplus := i.p.fast_edge_profile (ω:=ω) (i.shiftNums 3) hz he' hp x
  have hminus := i.p.fast_edge_profile (ω:= -ω) (-i.shiftNums 3) hz he' hp x
  have hneg : i.p.tune.U*(-ω)-(-i.shiftNums 3:ℤ)= -i.p.shiftU := by push_cast; rw [hσ]; ring
  rw [← hσ] at hplus
  rw [hneg] at hminus
  unfold LiftParameters.edgeProfile at hplus hminus
  rw [hU] at hplus hminus
  exact ⟨by simpa only [fastEdge,one_mul] using hplus,
    by simpa only [fastEdge,neg_one_mul,sub_eq_add_neg] using hminus⟩

theorem fastSecond_uniform (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ω A : ℝ} {hw : Irrational ω} (_h : Realization hw), 1 ≤ A →
    ∀ᶠ i : ProfileIndex hw A in scales hw A,
      IteratedBudget n ((C/A)*i.u^edge) i.fastSecond := by
  obtain ⟨B,ε,hB,hε,hF⟩ := fastProfile_uniform (n+1)
  let C₀ := 2*binomBudget n*shiftCost n 1*B*n.factorial*2^n*(2*loudSlopeUpper)
  let C := C₀+1
  have hC₀ : 0 ≤ C₀ := by
    unfold C₀
    positivity [binomBudget_nonneg n,shiftCost_nonneg n zero_le_one,loud_slope_constants.2]
  have hC : 0 < C := by dsimp [C]; linarith only [hC₀]
  refine ⟨C,hC,fun {ω A hw} h hA => ?_⟩
  filter_upwards [fast_inv_genuine (hw:=hw) hA,eta_small (hw:=hw) hA hε,
    eta_small (hw:=hw) hA (by positivity : 0 < 1/B),large (hw:=hw) (A:=A)] with i hi hη hη' hu
  obtain ⟨e,he,_,hf,hQ,_⟩ := hF i.p.tune.Ratiopos i.p.tune.Ratiosmall i.slope_pos i.p.tune.Upos hη
  have heq := i.fastInv_eq he hi.2.2.2
  have hσ := (timeShift_bounds h i).2.2.2
  have hu' := zero_lt_one.trans_le hu
  have hσ₁ : ‖i.p.shiftU‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact hσ.trans (Real.rpow_le_one_of_one_le_of_nonpos hu (by norm_num))
  have hf' : IteratedBudget (n+2) (B*i.p.eta) i.fast := by simpa only [Nat.add_assoc, show (1:ℕ)+1=2 by decide, LiftParameters.eta] using hf
  have hZ := hf'.fixed_second hσ₁
  let q : ℝ → ℝ := fun x => e x-x
  have hQ' : IteratedBudget n (B*i.p.eta) q :=
    ⟨hQ.1.of_le (by norm_cast; omega),fun j hj x => hQ.2 j (by omega) x⟩
  have hD : B*i.p.eta ≤ 1 := by
    have H := (le_div_iff₀ hB).mp hη'
    simpa only [mul_comm] using H
  have hE : ∀ j, 1 ≤ j → j ≤ n → ∀ x, ‖iteratedFDeriv ℝ j e x‖ ≤ (2:ℝ) := by
    intro j hj hj' x
    have H := (hQ'.mono hD).add_id_deriv j hj hj' x
    simpa only [show id+q=e by funext x; dsimp [q]; ring,show (1:ℝ)+1=2 by norm_num] using H
  have hc : ContDiff ℝ n e := by
    have H := contDiff_id.add hQ'.1
    rwa [show (fun x => id x+q x)=e by funext x; dsimp [q]; ring] at H
  have H := (hZ.comp hc (show (1:ℝ) ≤ 2 by norm_num) hE).const_smul i.u⁻¹
  have heF : i.fastSecond = fun x => i.u⁻¹ • (profileSecond i.p.shiftU i.fast) (e x) := by
    funext x
    unfold fastSecond fastEdge profileSecond
    rw [heq]
    simp only [one_mul,neg_one_mul,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  rw [heF]
  apply H.mono
  simp only [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu')]
  have hσ₂ := pow_le_pow_left₀ (abs_nonneg _) hσ 2
  have hη₂ : i.p.eta ≤ 2*loudSlopeUpper/A*i.u^(-0.018:ℝ) := i.lift.etaUpper
  have hConst : 0 ≤ i.u⁻¹*(n.factorial*(2:ℝ)^n*(2*binomBudget n*shiftCost n 1*B)) := by
    positivity [binomBudget_nonneg n,shiftCost_nonneg n zero_le_one]
  have hb := mul_le_mul hη₂ hσ₂ (sq_nonneg _) (by positivity [loud_slope_constants.2])
  refine (le_of_eq (show _ = _ from by ring)).trans
    ((mul_le_mul_of_nonneg_left hb hConst).trans ((le_of_eq (b:=((C₀/A)*i.u^edge)) ?_).trans ?_))
  swap
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by dsimp [C]; linarith) (by linarith only [hA])) (by positivity)
  unfold C₀ edge
  rw [← Real.rpow_two,← Real.rpow_mul hu'.le,show (-2:ℝ)*2= -4 by norm_num,← Real.rpow_neg_one,
    div_eq_mul_inv,div_eq_mul_inv,show (-5.018:ℝ)= -1+(-0.018+ -4) by norm_num,
    Real.rpow_add hu',Real.rpow_add hu']
  ring

end ProfileIndex
end KAM.III.History.LoudPhase
