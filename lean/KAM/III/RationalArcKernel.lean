import KAM.III.CellGrid
import KAM.III.RationalRescale
import KAM.III.RationalPhysicalPhase
import KAM.III.SignedPhysicalError

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.II MeasureTheory Set Finset Classical

def rationalCarrier (F : ℝ → ℝ) (v Jt Jd : Strip.Seq) (L : ℝ) (x : ℝ) : ℝ :=
  L*(fastPureLift F v x+value Jt x+value Jd x)

theorem rational_carrier_lag {F : ℝ → ℝ} {v Jt Jd : Strip.Seq} {U : ℕ}
    (per : Function.Periodic (value v) (1/(U:ℝ)))
    (ν : ℕ) (n : ℤ) (L s z : ℝ) :
    let τ := (ν:ℝ)/(U:ℝ)
    Cells.Arc.diff (U := U) (rationalCarrier F v Jt Jd L) n (τ+s) (z/(U:ℝ)) =
      fastPurePhase F (Flow.liftJet v 0) L U τ ((n:ℝ)/U) s z+
      physicalCorrection Jt L U (z/U) τ s n+physicalCorrection Jd L U (z/U) τ s n := by
  dsimp only
  unfold Cells.Arc.diff rationalCarrier physicalCorrection
  simp only [Cells.node_eq]
  let X := (n:ℝ)/(U:ℝ)+z/(U:ℝ)
  let τ := (ν:ℝ)/(U:ℝ)
  have hx : z/(U:ℝ)+(n:ℝ)/(U:ℝ)=X := by dsimp [X]; ring
  rw [hx,show X+((ν:ℝ)/U+s)=X+τ+s by dsimp [τ]; ring]
  rw [← pure_cell_lag_exact per n ν L s z]
  dsimp [X,τ]
  ring

def rationalNearKernel {U : ℕ} (I : Cells.Arc U) (a F : ℝ → ℝ) (v Jt Jd : Strip.Seq)
    (L : ℝ) (ν : ℕ) (n : ℤ) (s z : ℝ) : ℂ :=
  let x := z/(U:ℝ)
  let τ := (ν:ℝ)/(U:ℝ)
  let pure := fastPurePhase F (Flow.liftJet v 0) L U τ ((n:ℝ)/U) s z
  let it := physicalCorrection Jt L U x τ s n
  let id := physicalCorrection Jd L U x τ s n
  if x ∈ I.overlap s then
    ((U:ℝ):ℂ)⁻¹*((a (z+(U:ℝ)*s):ℂ)*a z*signedWave (pure+it+id))
  else 0

theorem rational_arc_integral_exact {F a : ℝ → ℝ} {v Jt Jd : Strip.Seq} {P U : ℕ}
    (hU : 0 < U) (per : Function.Periodic (value v) (1/(U:ℝ))) (I : Cells.Arc U)
    (ν : ℕ) (j n : ℤ) (L : ℝ) :
    I.integral (fun x => a ((U:ℝ)*x)) (rationalCarrier F v Jt Jd L) P ν j n =
      ∫ z in (0:ℝ)..1, rationalNearKernel I a F v Jt Jd L ν n (Cells.shift P U ν j) z := by
  classical
  let s := Cells.shift P U ν j
  let H := rationalCarrier F v Jt Jd L
  let A := fun x : ℝ => a ((U:ℝ)*x)
  let K := Cells.Arc.kernel (U := U) A H n (Cells.node P j) s
  let G := (I.overlap s).indicator K
  have hU₀ : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  have hCover : I.overlap s ⊆ Set.Ioc (0:ℝ) (1/(U:ℝ)) := by
    intro u hu
    exact ⟨I.start.trans_lt hu.1.1,hu.1.2.trans (by simpa only [Cells.step,one_div] using I.last)⟩
  have hMeas : MeasurableSet (I.overlap s) := measurableSet_Ioc.inter measurableSet_Ioc
  have hInt : (∫ u in I.lo s..I.hi s, K u)=∫ u in (0:ℝ)..1/(U:ℝ), G u := by
    rw [intervalIntegral.integral_of_le (I.lo_le_hi s),← I.overlap_eq,
      intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤1/(U:ℝ))]
    unfold G
    rw [setIntegral_indicator hMeas,Set.inter_eq_right.mpr hCover]
  change (∫ u in I.lo s..I.hi s, K u)=_
  rw [hInt,rational_integrals_rescale G]
  apply intervalIntegral.integral_congr
  intro z _
  change (((U:ℝ):ℂ)⁻¹)*G (z/(U:ℝ))=rationalNearKernel I a F v Jt Jd L ν n s z
  by_cases h : z/(U:ℝ) ∈ I.overlap s
  · simp only [G,Set.indicator_of_mem h,rationalNearKernel,if_pos h,K,Cells.Arc.kernel,A]
    rw [show (U:ℝ)*(z/(U:ℝ)+s)=z+(U:ℝ)*s by rw [mul_add,mul_div_cancel₀ _ hU₀.ne'],
      mul_div_cancel₀ _ hU₀.ne']
    have hNode : Cells.node P j=(ν:ℝ)/(U:ℝ)+s := by dsimp [s,Cells.shift]; simp only [Cells.node_eq,Int.cast_natCast]; ring
    rw [hNode]
    exact congrArg (fun r : ℝ => (((U:ℝ):ℂ)⁻¹)*((a (z+(U:ℝ)*s):ℂ)*a z*signedWave r))
      (rational_carrier_lag per ν n L s z)
  · simp only [G,Set.indicator_of_notMem h,mul_zero,rationalNearKernel,if_neg h]

theorem rationalNearKernel_field {U : ℕ} (I : Cells.Arc U) {a F : ℝ → ℝ} {v Jt Jd : Strip.Seq}
    (L : ℝ) (ν : ℕ) (n : ℤ) (s : ℝ) (hU : 0 < U)
    (ha : Continuous a) (haB : ∀ x, |a x| ≤ 1)
    (hF : Continuous F) (hv : Continuous (value v))
    (hIt : Continuous (value Jt)) (hId : Continuous (value Jd)) :
    Cells.Field (rationalNearKernel I a F v Jt Jd L ν n s) := by
  classical
  let x := fun z : ℝ => z/(U:ℝ)
  let τ := (ν:ℝ)/(U:ℝ)
  let f := fastPurePhase F (Flow.liftJet v 0) L U τ ((n:ℝ)/U) s
  let g₁ := fun z => physicalCorrection Jt L U (x z) τ s n
  let g₂ := fun z => physicalCorrection Jd L U (x z) τ s n
  let W := fun z => ((U:ℝ):ℂ)⁻¹*((a (z+(U:ℝ)*s):ℂ)*a z*signedWave (f z+g₁ z+g₂ z))
  have hx : Continuous x := continuous_id.div_const _
  have hψ : Continuous (Flow.liftJet v 0) := continuous_id.add hv
  have hf : Continuous f := by
    unfold f fastPurePhase
    exact ((hF.comp (continuous_const.add (hψ.comp (hx.add_const s)))).sub
      (hF.comp (continuous_const.add (hψ.comp hx)))).const_mul L
  have hG (J : Strip.Seq) (hJ : Continuous (value J)) :
      Continuous (fun z => physicalCorrection J L U (x z) τ s n) := by
    unfold physicalCorrection
    exact ((hJ.comp (((continuous_const.add hx).add_const τ).add_const s)).sub
      (hJ.comp (continuous_const.add hx))).const_mul L
  have hWave : Continuous signedWave := continuous_iff_continuousAt.mpr fun y =>
    (KAM.II.Packet.waveR_deriv (hasDerivAt_id y)).continuousAt
  have hW : Continuous W := (continuous_const.mul
    (((Complex.continuous_ofReal.comp (ha.comp (continuous_id.add_const _))).mul
     (Complex.continuous_ofReal.comp ha)).mul (hWave.comp ((hf.add (hG Jt hIt)).add (hG Jd hId)))))
  let E := x ⁻¹' I.overlap s
  have hE : MeasurableSet E := (measurableSet_Ioc.inter measurableSet_Ioc).preimage hx.measurable
  have hEq : rationalNearKernel I a F v Jt Jd L ν n s=E.indicator W := by
    funext z
    by_cases h : z ∈ E
    · simp only [Set.indicator_of_mem h,rationalNearKernel,if_pos,show z/(U:ℝ)∈I.overlap s from h,
        W,f,g₁,g₂,x,τ]
    · simp only [Set.indicator_of_notMem h,rationalNearKernel,
        if_neg (show z/(U:ℝ)∉I.overlap s from h)]
  rw [hEq]
  have H₀ : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  refine ⟨hW.measurable.indicator hE,⟨1/(U:ℝ),?_⟩⟩
  intro z
  by_cases h : z ∈ E
  · rw [Set.indicator_of_mem h]
    unfold W
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H₀,norm_mul,norm_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      show ‖signedWave (f z+g₁ z+g₂ z)‖=1 from wave_real _ _,mul_one,one_div]
    exact mul_le_of_le_one_right (by positivity)
      (mul_le_one₀ (haB _) (abs_nonneg _) (haB _))
  · rw [Set.indicator_of_notMem h,norm_zero]
    positivity

end KAM.III