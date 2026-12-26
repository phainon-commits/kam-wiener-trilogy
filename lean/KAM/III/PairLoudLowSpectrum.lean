import KAM.III.PairLoudHighSpectrum

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter KAM.I.Strip
namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def axesBint (i : ProfileIndex hw A) : Fin 4 → ℤ := ![i.p.cells.B,0,0,0]
def axesBDint (i : ProfileIndex hw A) : Fin 4 → ℤ := ![i.p.cells.B,i.p.cells.D,0,0]

theorem axesBD_cast (i : ProfileIndex hw A) : (fun j => (i.axesBDint j:ℝ))=i.axesBD := by
  rw [axesBD,axes_components]
  funext j
  fin_cases j <;> simp [axesBDint,slowBD]

theorem axesBint_power (_h : Realization hw) :
    Scalar (fun i : ProfileIndex hw A => ‖fun j => (i.axesBint j:ℝ)‖) Loud.p := by
  apply finite_vector_power
  intro j
  have hZ : Scalar (fun _ : ProfileIndex hw A => (0:ℝ)) Loud.p :=
    ⟨0,le_rfl,Eventually.of_forall fun _ => by simp⟩
  fin_cases j
  · change Scalar (fun i : ProfileIndex hw A => (i.p.cells.B:ℝ)) Loud.p
    exact B_power (hw:=hw) (A:=A)
  all_goals
    change Scalar (fun _ : ProfileIndex hw A => ((0:ℤ):ℝ)) Loud.p
    simpa only [Int.cast_zero] using hZ

theorem Dsecond_periodic (i : ProfileIndex hw A) (k : ℝ) : LatticePeriodic (i.Dsecond k) := by
  have h := i.outer_slow_periodic k
  intro x z
  have hp (v : Angles) : i.outerSlow k (x+(fun j => (z j:ℝ))+v)=i.outerSlow k (x+v) := by
    rw [add_right_comm,h]
  unfold Dsecond profileSecond
  rw [hp,show x+(fun j => (z j:ℝ))-i.shiftBD=x+(fun j => (z j:ℝ))+(-i.shiftBD) by abel,
    hp,h,← sub_eq_add_neg]

theorem purePulled_periodic (i : ProfileIndex hw A) {s : ℝ → ℝ} (hs : Function.Periodic s 1) :
    Function.Periodic (i.purePulled s) 1 := by
  have h : Function.Periodic i.Bsecond 1 := by
    intro x
    unfold Bsecond profileSecond
    rw [add_right_comm x 1 _,show x+1-i.bendShift .B=x-i.bendShift .B+1 by ring,
      i.outer_pure_periodic,i.outer_pure_periodic,i.outer_pure_periodic]
  intro x
  unfold purePulled inverseShift
  rw [hs,add_right_comm x 1 _,h]

theorem slowPulled_periodic (i : ProfileIndex hw A) (k : ℝ) {s : ℝ → ℝ} {v : Angles → ℝ}
    (hs : Function.Periodic s 1) (hv : LatticePeriodic v) :
    LatticePeriodic (i.slowPulled k s v) := by
  have hp := LatticePeriodic.coord (0:Fin 4) (i.purePulled_periodic hs)
  have hD := i.Dsecond_periodic k
  have hShift := (hD.shift (LatticePeriodic.coord (0:Fin 4) hs) i.axesBD 0)
  have hR := i.inverseShift_periodic
    (f:=fun x => i.Dsecond k (i.outerPurePull s x)) (by simpa only [outerPurePull,add_zero] using hShift) hv i.axesBD
  have hP := i.inverseShift_periodic hp hv i.axesBD
  exact (hP.sub hp).add hR

theorem Dsecond_ignore (i : ProfileIndex hw A) (k : ℝ) (x : Angles) :
    i.Dsecond k (slowBD x)=i.Dsecond k x := by
  have hS (y : Angles) : i.outerSlow k (slowBD y)=i.outerSlow k y := by
    unfold outerSlow mixedHeightProfile cubicProfile profileOuterMask
    unfold shiftedB LiftParameters.profileSlowX LiftParameters.profileTheta LiftParameters.profileY
    rfl
  unfold Dsecond profileSecond
  rw [show slowBD x+i.shiftBD=slowBD (x+i.shiftBD) from by funext j; fin_cases j <;> simp [slowBD,shiftBD,Fin.reduceFinMk],
    show slowBD x-i.shiftBD=slowBD (x-i.shiftBD) from by funext j; fin_cases j <;> simp [slowBD,shiftBD,Fin.reduceFinMk],
    hS,hS,hS]

theorem slowPulled_ignore (i : ProfileIndex hw A) (k : ℝ) {s : ℝ → ℝ} {v : Angles → ℝ}
    (hv : ∀ x, v (slowBD x)=v x) (x : Angles) :
    i.slowPulled k s v (slowBD x)=i.slowPulled k s v x := by
  unfold slowPulled outerPull outerPurePull inverseShift
  rw [hv,show slowBD x+v x • i.axesBD=slowBD (x+v x • i.axesBD) from by funext j; fin_cases j <;> simp [slowBD,axesBD,Fin.reduceFinMk]]
  have hE (y : Angles) : slowBD y+s (y 0) • i.axesBD=slowBD (y+s (y 0) • i.axesBD) := by
    funext j
    fin_cases j <;> simp [slowBD,axesBD,Fin.reduceFinMk]
  rw [show slowBD (x+v x • i.axesBD) 0=(x+v x • i.axesBD) 0 from rfl,hE,i.Dsecond_ignore]
  rfl

theorem low_spectra (h : Realization hw) (hA : 1 ≤ A) (k l : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ i : ProfileIndex hw A in scales hw A,
      ∃ f : ℝ → ℝ, Nonempty (RealSpectrum r (E*i.u^(-0.01:ℝ)) f) ∧
        ∀ x, f (i.H k l x)=i.outerFixed k (i.p.anglePath (i.W l x)) := by
  obtain ⟨s,v,hs,hv,hI⟩ := outer_pulls h hA k
  have hB := (purePulled_power h hA hs).coord (0:Fin 4)
  have hP : ∀ᶠ i in scales hw A, LatticePeriodic (fun x : Angles => i.purePulled (s i) (x 0)) :=
    hI.mono fun i h => LatticePeriodic.coord (0:Fin 4) (i.purePulled_periodic h.1)
  have hD := slowPulled_power h hA k hs hv
  have hQ : ∀ᶠ i in scales hw A, LatticePeriodic (i.slowPulled k (s i) (v i)) :=
    hI.mono fun i h => i.slowPulled_periodic k h.1 h.2.1
  have hAxis : Scalar (fun i : ProfileIndex hw A => ‖fun j => (i.axesBDint j:ℝ)‖) dExponent := by
    simpa only [axesBD_cast] using (axes_power (hw:=hw) (A:=A)).2.1
  obtain ⟨B,hB₀,hBF⟩ := hB.fourier_trace (r:=r) (ν:=axesBint) large (by norm_num [r]) (by norm_num [r])
    (by norm_num [Loud.p,dExponent]) hP (axesBint_power (A:=A) h)
  obtain ⟨D,hD₀,hDF⟩ := hD.fourier_trace (r:=r) (ν:=axesBDint) large (by norm_num [r]) (by norm_num [r])
    (by norm_num [dExponent]) hQ hAxis
  obtain ⟨K,hK,hO⟩ := outer_profile_power (hw:=hw) hA k 1
  have hSm : ∀ᶠ i : ProfileIndex hw A in scales hw A, K*i.u^fD.height*‖i.axesBD‖ ≤ 1/2 := by
    have hPow : Scalar (fun i : ProfileIndex hw A => K*i.u^fD.height) fD.height :=
      ⟨K,hK,pos.mono fun i hi => abs_of_nonneg (by positivity) |>.le⟩
    exact ((hPow.mul pos (axes_power (hw:=hw) (A:=A)).2.1).eventually_small grow
      (by norm_num [fD,a,l₀,alpha,mu,dExponent]) (by norm_num : (0:ℝ)<1/2)).mono fun _ h => (le_abs_self _).trans h
  refine ⟨B+D,add_nonneg hB₀ hD₀,?_⟩
  filter_upwards [hI,hBF,hDF,hO,hSm,large (hw:=hw) (A:=A)] with i hI ⟨hBF⟩ ⟨hDF⟩ hO hSm hu
  have hf := hBF.add hDF (by norm_num [r])
  have hE : KAM.I.Wiener.size (KAM.I.Wiener.weight r) hf.seq ≤ (B+D)*i.u^(-0.01:ℝ) := hf.norm.trans (by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu
      (show fB.second+r*Loud.p≤ -0.01 by norm_num [Row.second,fB,dExponent,Loud.p,a,l₀,alpha,mu,e,r])) hB₀)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu
        (show fD.second+r*dExponent≤ -0.01 by norm_num [Row.second,fD,dExponent,a,l₀,alpha,mu,e,r])) hD₀))
  refine ⟨_,⟨⟨hf.seq,hf.mem,hE,hf.eval⟩⟩,fun x => ?_⟩
  let Y := i.p.anglePath (i.H k l x)
  let W := i.p.anglePath (i.W l x)
  have hY : slowBD Y = slowBD W+i.p.outerProfile smoothShapes k W • i.axesBD := by
    unfold Y H
    rw [i.p.outerProfile_trace,i.p.anglePath_add]
    change slowBD (W+i.p.outerProfile smoothShapes k W • i.p.anglePath 1) = _
    funext j
    fin_cases j <;> simp [slowBD,axesBD,Fin.reduceFinMk]
  have hInj := small_profile_injective 0 i.axesBD hO hSm
  have hInv : i.outerPull (s i) (v i) (slowBD Y)=slowBD W := by
    apply hInj
    dsimp only
    rw [hI.2.2.2 (slowBD Y), i.outerProfile_ignore k W]
    exact hY
  have hBtr : traceProfile i.axesBint (fun X : Angles => i.purePulled (s i) (X 0)) (i.H k l x)=
      i.purePulled (s i) ((slowBD Y) 0) := by
    unfold traceProfile Y
    simp [axesBint,slowBD,LiftParameters.anglePath,LiftParameters.axes]
  have hDtr : traceProfile i.axesBDint (i.slowPulled k (s i) (v i)) (i.H k l x)=
      i.slowPulled k (s i) (v i) (slowBD Y) := by
    unfold traceProfile Y
    have hEq : (fun j => (i.axesBDint j:ℝ)*i.H k l x) = slowBD (i.p.anglePath (i.H k l x)) := by
      funext j
      fin_cases j <;> simp [axesBDint,slowBD,LiftParameters.anglePath,LiftParameters.axes]
    rw [hEq]
  rw [Pi.add_apply,hBtr,hDtr,← i.split_pulled_exact,hInv]
  unfold outerFixed profileSecond
  have hplus : slowBD W+i.shiftBD=slowBD (W+i.shiftBD) := by
    funext j
    fin_cases j <;> simp [slowBD,shiftBD,Fin.reduceFinMk]
  have hminus : slowBD W-i.shiftBD=slowBD (W-i.shiftBD) := by
    funext j
    fin_cases j <;> simp [slowBD,shiftBD,Fin.reduceFinMk]
  rw [hplus,hminus,
    i.outerProfile_ignore,i.outerProfile_ignore,i.outerProfile_ignore]

end ProfileIndex
end KAM.III.History.LoudPhase
