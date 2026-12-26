import KAM.III.PairLoudLowPull

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter
namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def combined (i : ProfileIndex hw A) (k l : ℝ) : Angles → ℝ :=
  i.p.combinedProfile smoothShapes (fun z => 1+i.qFast z) k l

theorem combined_power (h : Realization hw) (hA : 1 ≤ A) (k l : ℝ) :
    Jets (fun i : ProfileIndex hw A => i.combined k l) fD.height := by
  have hI := inner_profile_power h hA l
  have hV := hI.scalar_vector pos (axes_power (hw:=hw) (A:=A)).1
  have hO := (outer_profile_power (hw:=hw) hA k).comp_shift grow hV (by norm_num)
  have h := hI.weaken large (show (-2.698:ℝ)≤ fD.height by norm_num [fD,a,l₀,mu,alpha,dExponent])
  apply (h.add hO).eq_of_fun
  exact Eventually.of_forall fun _ _ => rfl

theorem combined_periodic (i : ProfileIndex hw A) (k l : ℝ) (hq : Function.Periodic i.qFast 1) :
    LatticePeriodic (i.combined k l) := by
  have hI := i.inner_periodic l hq
  have hO := (i.outer_periodic k).shift hI (i.p.anglePath 1) 0
  have he : i.combined k l = (fun x => i.innerDisplacement l x +
      i.p.outerProfile smoothShapes k (x+0+i.innerDisplacement l x • i.p.anglePath 1)) := by
    funext x
    simp only [combined,LiftParameters.combinedProfile,inverseShift,add_zero,innerDisplacement]
  rw [he]
  exact hI.add hO

theorem combined_trace (i : ProfileIndex hw A) (k l x : ℝ) :
    i.H k l x = i.p.fastLift smoothShapes x +
      i.combined k l (i.p.anglePath (i.p.fastLift smoothShapes x)) := by
  unfold H W combined
  exact i.p.combinedProfile_trace smoothShapes (fun z => 1+i.qFast z) k l _

theorem combined_inverse (h : Realization hw) (hA : 1 ≤ A) (k l : ℝ) :
    ∃ s : ProfileIndex hw A → Angles → ℝ, Jets s fD.height ∧
      ∀ᶠ i : ProfileIndex hw A in scales hw A, LatticePeriodic (s i) ∧
      ∀ x, inverseShift (i.p.anglePath 1) (s i) (i.p.anglePath (i.H k l x)) =
        i.p.anglePath (i.p.fastLift smoothShapes x) := by
  have hp := combined_power h hA k l
  obtain ⟨s,hs,hI⟩ := hp.inverse_profile grow (ν:=fun i => i.p.anglePath 1)
    ((axes_power (hw:=hw) (A:=A)).1.imp fun _ hh =>
      ⟨hh.1, hh.2.mono fun _ hi => (le_abs_self _).trans hi⟩) (by norm_num [fD,a,l₀,alpha,mu,dExponent])
  obtain ⟨B,hB,hp₁⟩ := hp 1
  obtain ⟨C,hC,hC'⟩ := (axes_power (hw:=hw) (A:=A)).1
  have hV := (((ScalarPower.constant (l:=scales hw A) (U:=u) B).mul pos
    (show Scalar (fun (i : ProfileIndex hw A) => i.u^fD.height) fD.height from
      ⟨1,zero_le_one,pos.mono fun i hi => by rw [one_mul,abs_of_nonneg (Real.rpow_nonneg hi.le _)]⟩)).mul pos
      (axes_power (hw:=hw) (A:=A)).1).eventually_small grow
        (by norm_num [fD,a,l₀,alpha,mu,dExponent]) (show 0 < (1/2:ℝ) by norm_num)
  refine ⟨s,hs,?_⟩
  filter_upwards [hI,hp₁,hV,fast_inv_genuine (hw:=hw) (A:=A) hA,pos (hw:=hw) (A:=A)]
    with i hI hBudget hSmall hF hU
  have hper := i.combined_periodic k l (i.qFast_periodic hF.2.2.1)
  refine ⟨fun x K => hI.2 _ (fun Y => hper Y K) x,?_⟩
  intro x
  rw [i.combined_trace,i.p.anglePath_add]
  exact inverse_shift_left_of_budget 0 _ hBudget ((le_abs_self _).trans hSmall) hI.1 _

theorem exact_axes_bound (i : ProfileIndex hw A) (k : Fin 4) : |(i.p.axes k:ℝ)| ≤ i.u := by
  let b := blocks i.j
  have hU : b.E.curr ≤ b.U.curr := by
    have he := ordinary_growth b.E_valid b.slow
    rw [Block.U, i.loud, if_pos rfl]
    omega
  have hEB : b.B.curr ≤ b.E.curr := by
    have hg := b.E_valid.2
    change b.D.curr ≤ b.E.curr at hg
    have hd := b.D_valid.2
    change b.B.curr ≤ b.D.curr at hd
    exact hd.trans hg
  have hED : b.D.curr ≤ b.E.curr := b.E_valid.2
  have H := congrFun i.axes_components k
  simp only [LiftParameters.anglePath,mul_one] at H
  rw [H]
  fin_cases k
  · change |(i.p.cells.B:ℝ)| ≤ i.u
    rw [i.lift.center]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    change ((b.B.curr:ℤ):ℝ) ≤ (b.U.curr:ℝ)
    exact_mod_cast hEB.trans hU
  · change |(i.p.cells.D:ℝ)| ≤ i.u
    rw [i.lift.center]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    change ((b.D.curr:ℤ):ℝ) ≤ (b.U.curr:ℝ)
    exact_mod_cast hED.trans hU
  · change |(i.p.cells.E:ℝ)| ≤ i.u
    rw [i.lift.center]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    change ((b.E.curr:ℤ):ℝ) ≤ (b.U.curr:ℝ)
    exact_mod_cast hU
  · change |i.u| ≤ i.u
    exact (abs_of_nonneg (Nat.cast_nonneg _)).le

end ProfileIndex
end KAM.III.History.LoudPhase
