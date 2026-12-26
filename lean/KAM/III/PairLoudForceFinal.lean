import KAM.III.PairLoudLowSpectrum
import KAM.III.PairLoudHighSpectrum
import KAM.III.PairLoudMassFinal

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter KAM.I KAM.I.Strip KAM.II
namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

theorem H_regular (h : Realization hw) (hA : 1 ≤ A) (k l : ℝ) :
    ∀ᶠ i : ProfileIndex hw A in scales hw A,
      ContDiff ℝ 2 (i.H k l) ∧ ∀ x, i.H k l (x+1)=i.H k l x+1 := by
  obtain ⟨C,hC,hComb⟩ := combined_power h hA k l 2
  filter_upwards [hComb,fast_inv_genuine (hw:=hw) (A:=A) hA] with i hF hInv
  have hu : i.p.tune.U=i.u := by rw [i.p.alignU,i.lift.center]; rfl
  have hU : i.p.tune.U≠0 := i.p.tune.Upos.ne'
  have hz : i.p.fastLift smoothShapes=fun x => x+i.fast (i.p.tune.U*x)/i.p.tune.U := by
    funext x
    rw [i.p.fastLift_chart,← i.p.alignU,add_div,mul_div_cancel_left₀ _ hU]
  have hf : ContDiff ℝ 2 (i.p.fastLift smoothShapes) := by
    rw [hz]
    exact contDiff_id.add (((fastChart_contDiff i.p.tune.Ratiopos i.p.tune.Ratiosmall).comp
      (contDiff_const.mul contDiff_id)).div_const _)
  have hLine : ContDiff ℝ 2 (i.p.anglePath) := contDiff_pi.mpr fun j => contDiff_const.mul contDiff_id
  have hC : ContDiff ℝ 2 (i.H k l) := by
    rw [show i.H k l = fun x => i.p.fastLift smoothShapes x+i.combined k l (i.p.anglePath
      (i.p.fastLift smoothShapes x)) from funext (i.combined_trace k l)]
    exact hf.add (hF.1.comp (hLine.comp hf))
  refine ⟨hC,?_⟩
  intro x
  have hP := (fastChart_periodic i.p.tune.ratio i.p.tune.b i.p.tune.U).int_mul i.p.cells.U (i.p.tune.U*x)
  simp only [mul_one,← i.p.alignU] at hP
  have hzP : i.p.fastLift smoothShapes (x+1)=i.p.fastLift smoothShapes x+1 := by
    rw [hz]
    dsimp only
    rw [mul_add,mul_one]
    rw [show i.fast (i.p.tune.U*x+i.p.tune.U) = i.fast (i.p.tune.U*x) from hP]
    ring
  have hQ := i.qFast_periodic hInv.2.2.1
  have hPer := i.combined_periodic k l hQ
  have hAngle : (1:ℝ) • i.p.anglePath 1 = (fun j => (i.p.axes j:ℝ)) := by
    rw [one_smul]
    funext j
    change (i.p.axes j:ℝ)*1 = _
    exact mul_one _
  rw [i.combined_trace,i.combined_trace,hzP,i.p.anglePath_add,hAngle,hPer]
  ring

theorem force_after_spectrum (_h : Realization hw) (i : ProfileIndex hw A) (k l : ℝ)
    (hc : ContDiff ℝ 2 (i.H k l)) (hper : ∀ x, i.H k l (x+1)=i.H k l x+1)
    {F : ℝ → ℝ} {M : ℝ} (a : RealSpectrum r M F)
    (hEq : ∀ x, F (i.H k l x)=i.H k l (x+ω)+i.H k l (x-ω)-2*i.H k l x) :
    ∃ f : Wiener.X, ‖f‖ ≤ M ∧ ∀ x,
      i.H k l (x+ω)+i.H k l (x-ω)-2*i.H k l x=Shell.realForce (Jet.unpack r f) (i.H k l x) := by
  let v (x : ℝ) := i.H k l x-x
  have hv : ContDiff ℝ 2 v := hc.sub contDiff_id
  have hdp : Function.Periodic v 1 := fun x => by unfold v; rw [hper]; ring
  have hF : Continuous F := by
    have H := Complex.continuous_re.comp ((a.mem_zero (by norm_num [r])).continuous_eval le_rfl)
    have he : Complex.re ∘ (fun x : ℝ => eval a.seq x)=F := funext fun x => by
      change (eval a.seq (x:ℂ)).re = F x
      exact (congrArg Complex.re (a.eval x)).trans (Complex.ofReal_re _)
    rwa [he] at H
  have hPF : Function.Periodic F 1 := by
    intro x
    have H := eval_periodic a.seq (x:ℂ)
    rw [← Complex.ofReal_one,← Complex.ofReal_add,a.eval (x+1),a.eval x] at H
    exact Complex.ofReal_injective H
  have hV (x : ℝ) : x+v x=i.H k l x := by unfold v; ring
  have hForce (x : ℝ) : F (x+v x)=v (x+ω)+v (x-ω)-2*v x := by
    rw [hV,hEq]
    unfold v
    ring
  have hd := hv.differentiable (by norm_num)
  have hCD := hv.continuous_deriv (by norm_num)
  have hdPer : Function.Periodic (deriv v) 1 := by
    intro x
    rw [← deriv_comp_add_const,show (fun y => v (y+1)) = v from funext hdp]
  obtain ⟨f,hf,hR⟩ := force_sequence_to_Wiener (ω:=ω) (r:=r) (by norm_num [r]) hv.continuous
    hCD (fun x => (hd x).hasDerivAt) hdp hdPer hF hPF hForce a.mem a.norm a.eval
  exact ⟨f,hf,fun x => (hEq x).symm.trans (congrFun hR (i.H k l x)).symm⟩

theorem t_lower (i : ProfileIndex hw A) : i.u^target/2 ≤ (blocks i.j).t := by
  have hp : 0 < ((blocks i.j).P.curr:ℝ) := Nat.cast_pos.mpr ((blocks i.j).P_valid.1.trans_le (blocks i.j).P_valid.2)
  have hu : 0 < i.u := Nat.cast_pos.mpr ((blocks i.j).U_valid.1.trans_le (blocks i.j).U_valid.2)
  have hP := (blocks i.j).P_le_twice_square
  have H := Real.rpow_le_rpow_of_nonpos hp hP (by norm_num : (-0.004:ℝ)≤0)
  change (2*i.u^2)^(-0.004:ℝ) ≤ (blocks i.j).t at H
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_two,← Real.rpow_mul hu.le,
    show (2:ℝ)*(-0.004)=target by norm_num [target]] at H
  have htwo : (1/2:ℝ) ≤ (2:ℝ)^(-0.004:ℝ) := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right htwo (by positivity))).trans H

theorem force_for_all_switches (h : Realization hw) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ i : ProfileIndex hw A in scales hw A, ∀ s : Fin 4,
      ∃ f : Wiener.X, ‖f‖ ≤ (blocks i.j).t/2 ∧ Continuous (i.H (switchPairs s).1 (switchPairs s).2) ∧
        (∀ x, i.H (switchPairs s).1 (switchPairs s).2 (x+1)=i.H (switchPairs s).1 (switchPairs s).2 x+1) ∧
        ∀ x, i.H (switchPairs s).1 (switchPairs s).2 (x+ω)+i.H (switchPairs s).1 (switchPairs s).2 (x-ω)-
          2*i.H (switchPairs s).1 (switchPairs s).2 x =
            Shell.realForce (Jet.unpack r f) (i.H (switchPairs s).1 (switchPairs s).2 x) := by
  classical
  choose C hC hHigh using (fun s : Fin 4 => high_spectra (switchPairs s).1 (switchPairs s).2)
  let A := 1+8*∑ s : Fin 4, C s
  have hSum : 0 ≤ ∑ s : Fin 4, C s := Finset.sum_nonneg (fun s _ => (hC s).le)
  have hA : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg (by norm_num) hSum)
  have hA' := zero_lt_one.trans_le hA
  refine ⟨A,hA,Filter.eventually_all.mpr fun s => ?_⟩
  have hC' : C s/A ≤ 1/8 := by
    rw [div_le_iff₀ hA']
    have H := Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_univ s)
    dsimp [A]
    linarith only [H]
  let k := (switchPairs s).1
  let l := (switchPairs s).2
  obtain ⟨E,hE,hF⟩ := hHigh s h hA
  obtain ⟨D,hD,hG⟩ := low_spectra h hA k l
  have hLate₁ := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.001)).comp (grow (hw:=hw) (A:=A))).const_mul E)
  have hLate₂ := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.002)).comp (grow (hw:=hw) (A:=A))).const_mul D)
  rw [mul_zero] at hLate₁ hLate₂
  filter_upwards [hF,hG,H_regular (A:=A) h hA k l,fast_inv_genuine (hw:=hw) (A:=A) hA,
    hLate₁.eventually_le_const (show 0<(1/16:ℝ) by norm_num),
    hLate₂.eventually_le_const (show 0<(1/16:ℝ) by norm_num),pos (hw:=hw) (A:=A)]
    with i ⟨F,G,⟨hF⟩,⟨hG⟩,hFG⟩ ⟨D',⟨hD'⟩,hDP⟩ hReg hInv hLate₁ hLate₂ hu
  change E*i.u^(-0.001:ℝ) ≤ (1/16:ℝ) at hLate₁
  change D*i.u^(-0.002:ℝ) ≤ (1/16:ℝ) at hLate₂
  have hsp := (hD'.add hF (by norm_num [r])).add hG (by norm_num [r])
  have hh : (D*i.u^(-0.01:ℝ)+C s/A*i.u^target)+E*i.u^(-0.009:ℝ) ≤ (blocks i.j).t/2 := by
    rw [show (-0.01:ℝ)=target+(-0.002) by norm_num [target],
      show (-0.009:ℝ)=target+(-0.001) by norm_num [target],Real.rpow_add hu,Real.rpow_add hu]
    have hh₀ := mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hu.le target)
    have hh₁ := mul_le_mul_of_nonneg_left hLate₁ (Real.rpow_nonneg hu.le target)
    have hh₂ := mul_le_mul_of_nonneg_left hLate₂ (Real.rpow_nonneg hu.le target)
    linarith only [hh₀,hh₁,hh₂,t_lower i, mul_left_comm D (i.u^target) (i.u^(-0.002:ℝ)),
      mul_left_comm E (i.u^target) (i.u^(-0.001:ℝ))]
  have hEq x : ((D'+F)+G) (i.H k l x)=i.H k l (x+ω)+i.H k l (x-ω)-2*i.H k l x := by
    rw [Pi.add_apply,Pi.add_apply,hDP,(hFG x).1,(hFG x).2,
      i.actual_force_eq h hInv.2.1 (i.qFast_periodic hInv.2.2.1)]
  obtain ⟨f,hf,he⟩ := force_after_spectrum h i k l hReg.1 hReg.2 hsp hEq
  exact ⟨f,hf.trans hh,hReg.1.continuous,hReg.2,he⟩

end ProfileIndex
end KAM.III.History.LoudPhase
