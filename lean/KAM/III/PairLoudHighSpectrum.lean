import KAM.III.PairLoudCombinedPull

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter KAM.I.Strip

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

theorem fastEdge_periodic (i : ProfileIndex hw A) (k : ℝ)
    (h : ∀ x, i.fastInv (x+1)=i.fastInv x+1) : Function.Periodic (i.fastEdge k) 1 := by
  intro x
  unfold fastEdge
  have hp : Function.Periodic i.fast 1 := fastChart_periodic i.p.tune.ratio i.p.tune.b i.p.tune.U
  rw [h,add_right_comm (i.fastInv x) 1 _,hp,hp]

theorem fastSecond_periodic (i : ProfileIndex hw A) (h : ∀ x, i.fastInv (x+1)=i.fastInv x+1) :
    Function.Periodic i.fastSecond 1 := by
  intro x
  unfold fastSecond
  rw [i.fastEdge_periodic 1 h,i.fastEdge_periodic (-1) h]

theorem innerEdge_periodic (i : ProfileIndex hw A) (l k : ℝ) (h : ∀ x, i.fastInv (x+1)=i.fastInv x+1) :
    LatticePeriodic (i.innerEdge l k) := by
  have hq := i.qFast_periodic h
  have hp := i.inner_periodic l hq
  have hE := LatticePeriodic.coord (3:Fin 4) (i.fastEdge_periodic k h)
  have hShift := hp.shift hE (i.p.anglePath 1) (k • i.angleShift)
  change LatticePeriodic (((fun x : Angles => i.fastEdge k (x 3)) +
    fun x => i.innerDisplacement l (x+k • i.angleShift+i.fastEdge k (x 3) • i.p.anglePath 1)) - i.innerDisplacement l)
  exact (hE.add hShift).sub hp

theorem residual_periodic (i : ProfileIndex hw A) (k l : ℝ)
    (h : ∀ x, i.fastInv (x+1)=i.fastInv x+1) :
    LatticePeriodic (i.outerResidual k l) := by
  intro x z
  have hI := i.inner_periodic l (i.qFast_periodic h)
  have hp := i.outer_periodic k
  have hf := LatticePeriodic.coord (3:Fin 4) (i.fastSecond_periodic h)
  have hPE := i.innerEdge_periodic l 1 h
  have hME := i.innerEdge_periodic l (-1) h
  have hCentre : i.innerCenter l (x+(fun j => (z j:ℝ))) =
      i.innerCenter l x+(fun j => (z j:ℝ)) := by unfold innerCenter; rw [hI]; abel
  unfold outerResidual innerEven outerEdgeInput
  have hfast := hf x z
  dsimp only at hfast ⊢
  rw [hCentre,hPE,hME,hfast]
  have hA (y w : Angles) : y+(fun j => (z j:ℝ))+w=y+w+(fun j => (z j:ℝ)) := by abel
  have hB (y w : Angles) : y+(fun j => (z j:ℝ))-w=y-w+(fun j => (z j:ℝ)) := by abel
  rw [hA,hA,hB,hA,hp,hp,hp,hp]

theorem inverseShift_periodic (i : ProfileIndex hw A) {f s : Angles → ℝ}
    (hf : LatticePeriodic f) (hs : LatticePeriodic s) (ν : Angles) :
    LatticePeriodic (f ∘ inverseShift ν s) := by
  change LatticePeriodic (fun x => f (x+s x • ν))
  simpa only [add_zero] using hf.shift hs ν 0

theorem eventual_small_budget {f : ProfileIndex hw A → Angles → Angles} {c : ℝ}
    (hf : Jets f c) (hc : c < 0) (n : ℕ) :
    ∀ᶠ i : ProfileIndex hw A in scales hw A, IteratedBudget n 1 (f i) := by
  obtain ⟨B,hB,h⟩ := hf n
  filter_upwards [h,pow_eventual_le_one grow (B:=B) hc] with i hi hB
  exact hi.mono hB

set_option maxHeartbeats 600000 in
theorem high_spectra (k l : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ω A : ℝ} {hw : Irrational ω} (h : Realization hw), 1 ≤ A →
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ i : ProfileIndex hw A in scales hw A,
      ∃ f g : ℝ → ℝ, Nonempty (RealSpectrum r (C/A*i.u^target) f) ∧
        Nonempty (RealSpectrum r (E*i.u^(-0.009:ℝ)) g) ∧
        ∀ x, f (i.H k l x)=i.fastSecond (i.p.anglePath (i.p.fastLift smoothShapes x) 3) ∧
          g (i.H k l x)=i.outerResidual k l (i.p.anglePath (i.p.fastLift smoothShapes x)) := by
  obtain ⟨K,hK,hF⟩ := fastSecond_uniform 32
  let C := (32:ℕ).factorial*(2:ℝ)^32*K*(profileFourierConstant 4 r+1)
  have hP : 0 ≤ profileFourierConstant 4 r := by unfold profileFourierConstant; positivity
  refine ⟨C,by positivity,fun {ω A hw} h hA => ?_⟩
  obtain ⟨s,hs,hS⟩ := combined_inverse h hA k l
  have hV := hs.scalar_vector pos (axes_power (hw:=hw) (A:=A)).1
  let v (i : ProfileIndex hw A) := inverseShift (i.p.anglePath 1) (s i)
  let F (i : ProfileIndex hw A) (x : Angles) := i.fastSecond (v i x 3)
  let G (i : ProfileIndex hw A) := i.outerResidual k l ∘ v i
  have hG : Jets G (-5.019) := by
    have hP := (outerResidual_power h hA k l).comp_shift grow hV
      (by norm_num [fD,a,l₀,alpha,mu,dExponent])
    exact hP
  have hGp : ∀ᶠ i in scales hw A, LatticePeriodic (G i) := by
    filter_upwards [hS,fast_inv_genuine (hw:=hw) (A:=A) hA] with i hS hInv
    exact i.inverseShift_periodic (i.residual_periodic k l hInv.2.2.1) hS.1 _
  have hAxes : Scalar (fun i : ProfileIndex hw A => ‖fun k => (i.p.axes k:ℝ)‖) 1 := by
    have he (i : ProfileIndex hw A) : i.p.anglePath 1 = fun j => (i.p.axes j:ℝ) := by
      funext j
      exact mul_one _
    simpa only [he] using (axes_power (hw:=hw) (A:=A)).1
  obtain ⟨E,hE,hG'⟩ := hG.fourier_trace (ν:=fun i => i.p.axes) large (by norm_num [r]) (by norm_num [r])
    zero_le_one hGp hAxes
  refine ⟨E,hE,?_⟩
  filter_upwards [hF h hA,hG',eventual_small_budget hV (by norm_num [fD,a,l₀,alpha,mu,dExponent]) 32,
    fast_inv_genuine (hw:=hw) (A:=A) hA,hS,large (hw:=hw) (A:=A)] with i hf hGi hV hInv hi hu
  let D := (32:ℕ).factorial*(2:ℝ)^32
  have hComp : IteratedBudget 32 (D*(K/A*i.u^edge)) (F i) := by
    have hc := (hf.coord (3:Fin 4)).comp (contDiff_id.add hV.1) (by norm_num : (1:ℝ)≤2)
      (by simpa only [show (1:ℝ)+1=2 by norm_num] using hV.add_id_deriv)
    exact hc
  have hPer : LatticePeriodic (F i) := i.inverseShift_periodic
    (LatticePeriodic.coord (3:Fin 4) (i.fastSecond_periodic hInv.2.2.1)) hi.1 _
  obtain ⟨f,hFm,hFn,hFe⟩ := Fourier_profile_real (d:=4) hComp hPer i.p.axes
    (by norm_num [r]) (by norm_num [r]) hu i.exact_axes_bound
  have hU' := zero_lt_one.trans_le hu
  have hFA : Wiener.size (Wiener.weight r) f ≤ C/A*i.u^target := by
    apply hFn.trans
    rw [← critical_fast.1,Real.rpow_add hU']
    change i.u^r*profileFourierConstant 4 r*(D*(K/A*i.u^edge)) ≤ _
    calc
      _ = (D*K*profileFourierConstant 4 r)/A*(i.u^edge*i.u^r) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right _ (by linarith only [hA])) (by positivity)
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hGi' : Nonempty (RealSpectrum r (E*i.u^(-0.009:ℝ)) (traceProfile i.p.axes (G i))) := by
    simpa only [show (-5.019:ℝ)+r*1= -0.009 by norm_num [r]] using hGi
  refine ⟨traceProfile i.p.axes (F i),traceProfile i.p.axes (G i),⟨⟨f,hFm,hFA,hFe⟩⟩,hGi',fun x => ?_⟩
  change F i (i.p.anglePath (i.H k l x)) = _ ∧ G i (i.p.anglePath (i.H k l x))=_
  unfold F G
  dsimp only [Function.comp_apply,v]
  rw [hi.2]

end ProfileIndex
end KAM.III.History.LoudPhase
