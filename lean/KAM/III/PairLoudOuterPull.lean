import KAM.III.PairLoudForcePhysicalExact

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def outerPurePull (i : ProfileIndex hw A) (s : ℝ → ℝ) (x : Angles) : Angles :=
  x+s (x 0) • i.axesBD

def outerAddedPhysical (i : ProfileIndex hw A) (k : ℝ) (s : ℝ → ℝ) (x : Angles) :=
  i.outerSlow k (i.outerPurePull s x)

def outerPull (i : ProfileIndex hw A) (s : ℝ → ℝ) (v : Angles → ℝ) (x : Angles) :=
  i.outerPurePull s (inverseShift i.axesBD v x)

theorem axesBD_zero (i : ProfileIndex hw A) : i.axesBD 0=i.bendFreq .B := by
  simp [axesBD,slowBD,axes_components,bendFreq,BendIndex.coord,LiftParameters.axes]

theorem outer_pull_exact (i : ProfileIndex hw A) (k : ℝ) (s : ℝ → ℝ) (v : Angles → ℝ)
    (hs : ∀ x, s x = -i.outerPure (inverseShift (i.bendFreq .B) s x))
    (hv : ∀ x, v x = -i.outerAddedPhysical k s (inverseShift i.axesBD v x)) (x : Angles) :
    i.outerPull s v x + i.p.outerProfile smoothShapes k (i.outerPull s v x) • i.axesBD = x := by
  let y := inverseShift i.axesBD v x
  have hP : (i.outerPurePull s y) 0=inverseShift (i.bendFreq .B) s (y 0) := by
    unfold outerPurePull inverseShift
    rw [Pi.add_apply,Pi.smul_apply,axesBD_zero]
  have hT : i.p.outerProfile smoothShapes k (i.outerPurePull s y)= -s (y 0)-v x := by
    rw [i.outer_eq,hP,← neg_eq_iff_eq_neg.mpr (hs (y 0))]
    have hV := hv x
    change v x= -i.outerSlow k (i.outerPurePull s y) at hV
    linarith only [hV]
  unfold outerPull
  change i.outerPurePull s y + i.p.outerProfile smoothShapes k (i.outerPurePull s y) • i.axesBD = _
  rw [hT]
  unfold outerPurePull y inverseShift
  simp only [sub_smul,neg_smul]
  abel

theorem outer_pure_periodic (i : ProfileIndex hw A) : Function.Periodic i.outerPure 1 := by
  intro x
  unfold outerPure bend
  simpa only [Int.cast_one] using congrArg₂ (·+·)
    (congrArg (i.bendCoeff BendIndex.B*·) (chartPower_int 2 1 x))
    (congrArg ((i.p.height/i.p.tune.L)*·) (chartPower_int 2 1 x))

theorem outer_slow_periodic (i : ProfileIndex hw A) (k : ℝ) : LatticePeriodic (i.outerSlow k) := by
  have h := i.outer_periodic k
  have hs := (LatticePeriodic.coord (0:Fin 4) i.outer_pure_periodic)
  have he : i.outerSlow k = i.p.outerProfile smoothShapes k-(fun x : Angles => i.outerPure (x 0)) := by
    funext x
    rw [Pi.sub_apply,i.outer_eq]
    ring
  rw [he]
  exact h.sub hs

theorem outer_pulls (h : Realization hw) (hA : 1 ≤ A) (k : ℝ) :
    ∃ (s : ProfileIndex hw A → ℝ → ℝ) (v : ProfileIndex hw A → Angles → ℝ),
      Jets s fB.height ∧ Jets v fD.height ∧
      (∀ᶠ i : ProfileIndex hw A in scales hw A,
        Function.Periodic (s i) 1 ∧ LatticePeriodic (v i) ∧
        (∀ x, v i (slowBD x)=v i x) ∧
        (∀ x, i.outerPull (s i) (v i) x+i.p.outerProfile smoothShapes k (i.outerPull (s i) (v i) x) • i.axesBD=x)) := by
  obtain ⟨KB,hKB,hB⟩ := (bend_scalar_ranges h (A:=A) .B).1
  have hB' : ∀ᶠ i : ProfileIndex hw A in scales hw A, ‖i.bendFreq .B‖ ≤ KB*i.u^Loud.p :=
    hB.mono fun _ hi => by simpa only [Real.norm_eq_abs,BendIndex.row,fB] using hi
  obtain ⟨s,hs,hs'⟩ := (outer_pure_power (hw:=hw) hA).inverse_profile grow
    (ν:=fun i => i.bendFreq .B) ⟨KB,hKB,hB'⟩
    (by norm_num [fB,a,e,mu,Loud.p,dExponent,l₀,alpha])
  have hsAngle := (hs.coord (0:Fin 4)).scalar_vector pos (axes_power (hw:=hw) (A:=A)).2.1
  have hD : Jets (fun i => i.outerAddedPhysical k (s i)) fD.height :=
    (outer_slow_power hA k).comp_shift grow hsAngle
      (by norm_num [fB,a,e,mu,Loud.p,dExponent,l₀,alpha])
  obtain ⟨v,hv,hv'⟩ := hD.inverse_profile grow (ν:=axesBD)
    ((axes_power (hw:=hw) (A:=A)).2.1.imp fun _ hh =>
      ⟨hh.1, hh.2.mono fun _ hi => (le_abs_self _).trans hi⟩)
    (by norm_num [fD,a,mu,dExponent,l₀,alpha])
  refine ⟨s,v,hs,hv,?_⟩
  filter_upwards [hs',hv'] with i hs' hv'
  have hp₁ : Function.Periodic (s i) 1 := hs'.2 1 i.outer_pure_periodic
  have hp_d : LatticePeriodic (i.outerAddedPhysical k (s i)) := by
    have h := (i.outer_slow_periodic k).shift (LatticePeriodic.coord (0:Fin 4) hp₁) i.axesBD 0
    change LatticePeriodic (fun x => i.outerSlow k (x+s i (x 0) • i.axesBD))
    simpa only [add_zero] using h
  have hDS (x : Angles) : i.outerSlow k (slowBD x)=i.outerSlow k x := by
    unfold outerSlow mixedHeightProfile cubicProfile profileOuterMask
    unfold shiftedB LiftParameters.profileSlowX LiftParameters.profileTheta LiftParameters.profileY
    rfl
  have hvBD (x : Angles) : v i (slowBD x)=v i x := by
    let z := x-slowBD x
    have hS (y : Angles) :
        slowBD (y+z)=slowBD y := by
      funext j
      fin_cases j
      · change y 0+(x 0-x 0)=y 0
        rw [sub_self, add_zero]
      · change y 1+(x 1-x 1)=y 1
        rw [sub_self, add_zero]
      · rfl
      · rfl
    have hAdd (y : Angles) :
        slowBD (i.outerPurePull (s i) (y+z))=slowBD (i.outerPurePull (s i) y) := by
      unfold outerPurePull
      have hzero := congrFun (hS y) 0
      change (y+z) 0=y 0 at hzero
      rw [hzero]
      funext j
      fin_cases j
      · change y 0+(x 0-x 0)+s i (y 0)*i.axesBD 0 = y 0+s i (y 0)*i.axesBD 0
        rw [sub_self, add_zero]
      · change y 1+(x 1-x 1)+s i (y 0)*i.axesBD 1 = y 1+s i (y 0)*i.axesBD 1
        rw [sub_self, add_zero]
      · rfl
      · rfl
    have hg (y : Angles) : i.outerAddedPhysical k (s i) (y+z)=i.outerAddedPhysical k (s i) y := by
      unfold outerAddedPhysical
      rw [← hDS (i.outerPurePull (s i) (y+z)),hAdd,hDS]
    rw [← hv'.2 z hg (slowBD x),show slowBD x+z=x by unfold z; abel]
  exact ⟨hp₁,fun x z => hv'.2 _ (fun y => hp_d y z) x,hvBD,i.outer_pull_exact k _ _ hs'.1 hv'.1⟩

end ProfileIndex
end KAM.III.History.LoudPhase
