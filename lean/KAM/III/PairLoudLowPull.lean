import KAM.III.PairLoudOuterPull

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter
namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def Bsecond (i : ProfileIndex hw A) := profileSecond (i.bendShift .B) i.outerPure
def Dsecond (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :=
  profileSecond i.shiftBD (i.outerSlow k) x

theorem outerFixed_split (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :
    i.outerFixed k x=i.Bsecond (x 0)+i.Dsecond k x := by
  unfold outerFixed Bsecond Dsecond profileSecond
  simp only [i.outer_eq,Pi.add_apply,Pi.sub_apply,shiftBD,slowBD,Matrix.cons_val_zero]
  have he : i.angleShift 0=i.bendShift .B := rfl
  rw [he]
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem Bsecond_power (h : Realization hw) (hA : 1 ≤ A) :
    Jets (Bsecond : ProfileIndex hw A → ℝ → ℝ) fB.second := by
  have H := (outer_pure_power (hw:=hw) hA).fixed_even grow
    (v:=fun i => i.bendShift .B) (by simpa only [Real.norm_eq_abs] using (bend_scalar_ranges h (A:=A) .B).2.1.abs)
    (by norm_num [BendIndex.row,fB,dExponent])
  change Jets (fun i => profileSecond (i.bendShift .B) i.outerPure) _
  simpa only [fB,Row.second,BendIndex.row,sub_eq_add_neg,mul_neg] using H

theorem Dsecond_power (h : Realization hw) (hA : 1 ≤ A) (k : ℝ) :
    Jets (fun i : ProfileIndex hw A => i.Dsecond k) fD.second := by
  have H := ((bend_power hA .D).fixed_even grow (v:=fun i => i.bendShift .D)
    (by simpa only [Real.norm_eq_abs] using (bend_scalar_ranges h (A:=A) .D).2.1.abs)
    (by norm_num [BendIndex.row,fD,e,mu])).coord (1:Fin 4)
  have hD : Jets (fun (i : ProfileIndex hw A) (x : Angles) => profileSecond (i.bendShift .D) (i.bend .D) (x 1)) fD.second := by
    simpa only [BendIndex.row,fD,Row.second,sub_eq_add_neg,mul_neg] using H
  have hE := ((outer_extra_power (hw:=hw) hA k).fixed_even grow (shifts_power (A:=A) h).1
    (by norm_num [dExponent])).weaken large (show cubic.height+2*(-dExponent) ≤ fD.second by
      norm_num [fD,cubic,Row.second,a,l₀,alpha,mu,e,dExponent])
  apply (hD.add hE).eq_of_fun
  refine Eventually.of_forall fun i x => ?_
  unfold Dsecond outerSlow outerExtra profileSecond
  simp only [Pi.add_apply,Pi.sub_apply,shiftBD,slowBD,Matrix.cons_val_one]
  have he : i.angleShift 1=i.bendShift .D := rfl
  rw [he]
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  ring

def purePulled (i : ProfileIndex hw A) (s : ℝ → ℝ) (x : ℝ) :=
  i.Bsecond (inverseShift (i.bendFreq .B) s x)

def slowPulled (i : ProfileIndex hw A) (k : ℝ) (s : ℝ → ℝ) (v : Angles → ℝ) (x : Angles) :=
  i.purePulled s ((inverseShift i.axesBD v x) 0)-i.purePulled s (x 0)+
  i.Dsecond k (i.outerPull s v x)

theorem split_pulled_exact (i : ProfileIndex hw A) (k : ℝ) (s : ℝ → ℝ) (v : Angles → ℝ) (x : Angles) :
    i.outerFixed k (i.outerPull s v x)=i.purePulled s (x 0)+i.slowPulled k s v x := by
  rw [i.outerFixed_split]
  unfold slowPulled purePulled outerPull outerPurePull inverseShift
  simp only [Pi.add_apply,Pi.smul_apply,axesBD_zero]
  ring

theorem purePulled_power (h : Realization hw) (hA : 1 ≤ A) {s : ProfileIndex hw A → ℝ → ℝ}
    (hs : Jets s fB.height) :
    Jets (fun i => i.purePulled (s i)) fB.second := by
  have hF : Scalar (fun i : ProfileIndex hw A => ‖i.bendFreq .B‖) fB.freq := by
    simpa only [Real.norm_eq_abs,BendIndex.row] using (bend_scalar_ranges h (A:=A) .B).1.abs
  have hs' := hs.scalar_vector pos hF
  exact (Bsecond_power h hA).comp_shift grow hs' (by norm_num [fB,e,a,mu,l₀,alpha])

theorem slowPulled_power (h : Realization hw) (hA : 1 ≤ A) (k : ℝ)
    {s : ProfileIndex hw A → ℝ → ℝ} {v : ProfileIndex hw A → Angles → ℝ}
    (hs : Jets s fB.height) (hv : Jets v fD.height) :
    Jets (fun i => i.slowPulled k (s i) (v i)) fD.second := by
  have hV := hv.scalar_vector pos (axes_power (hw:=hw) (A:=A)).2.1
  let axis (i : ProfileIndex hw A) : Angles := ![i.bendFreq .B,0,0,0]
  have hA' : Scalar (fun i : ProfileIndex hw A => ‖axis i‖) Loud.p := by
    apply finite_vector_power
    intro j
    have h₀ : Scalar (fun _ : ProfileIndex hw A => (0:ℝ)) Loud.p :=
      ⟨0,le_rfl,Eventually.of_forall fun _ => by simp⟩
    fin_cases j <;> first | exact (bend_scalar_ranges h (A:=A) .B).1 | exact h₀
  have hVB := hv.scalar_vector pos hA'
  have hP := ((purePulled_power h hA hs).coord (0:Fin 4)).variable_shift grow hVB
    (by norm_num [fD,a,l₀,alpha,mu,dExponent,Loud.p]) (fun _ => 0)
  have hP' := hP.weaken large (show fB.second+(fD.height+Loud.p) ≤ fD.second by
    norm_num [Row.second,fB,fD,Loud.p,e,dExponent,mu,a,l₀,alpha])
  have hP'' : Jets (fun (i : ProfileIndex hw A) x =>
      i.purePulled (s i) ((inverseShift i.axesBD (v i) x) 0)-i.purePulled (s i) (x 0)) fD.second := by
    apply hP'.eq_of_fun
    refine Eventually.of_forall fun i x => ?_
    have hEq : axis i 0=i.axesBD 0 := (i.axesBD_zero).symm
    simp only [inverseShift,add_zero,Pi.add_apply,Pi.smul_apply,hEq]
    rw [show (0:Angles) 0=0 from rfl, add_zero]
  have hS := (hs.coord (0:Fin 4)).scalar_vector pos (axes_power (hw:=hw) (A:=A)).2.1
  have hD := ((Dsecond_power h hA k).comp_shift grow hS
    (by norm_num [fB,a,l₀,alpha,mu,dExponent,Loud.p,e])).comp_shift grow hV
    (by norm_num [fD,a,l₀,alpha,mu,dExponent])
  apply (hP''.add hD).eq_of_fun
  exact Eventually.of_forall fun _ _ => rfl

end ProfileIndex
end KAM.III.History.LoudPhase
