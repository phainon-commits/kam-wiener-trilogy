import KAM.III.PairLoudCellGenuine
import KAM.III.SignedReciprocal

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter Set KAM.II.Packet KAM.I.Strip
namespace CellIndex
variable {ω A : ℝ} {hw : Irrational ω}

def physicalMix (c : CellIndex hw A) (t : ℝ) :=
  let W₀ := c.physicalW 0 t
  let W₁ := c.physicalW 1 t
  mask (c.p.switch*c.p.outerMask smoothShapes W₀)-
    waveR (c.p.tune.L*(c.p.outer smoothShapes 0 W₁-c.p.outer smoothShapes 0 W₀))*
      mask (c.p.switch*c.p.outerMask smoothShapes W₁)

theorem waveR_integer (j : ℤ) : waveR j=1 := KAM.III.signedWave_int j
theorem mix_support (c : CellIndex hw A) {t : ℝ} (ht : c.physicalMix t≠0) :
    c.p.innerMask smoothShapes (c.physicalFast t)≠0 ∧
      ∃ l : ℝ, (l=0 ∨ l=1) ∧ c.p.outerMask smoothShapes (c.physicalW l t)≠0 := by
  constructor
  · intro h
    have hW : c.physicalW 1 t=c.physicalW 0 t := by
      unfold physicalW LiftParameters.inner
      rw [h]
      ring
    dsimp only [physicalMix] at ht
    have h0 : waveR 0=1 := by simpa only [Int.cast_zero] using waveR_integer 0
    exact ht (by simp only [hW,sub_self,mul_zero,h0,one_mul])
  · by_contra! h
    have h₀ := h 0 (Or.inl rfl)
    have h₁ := h 1 (Or.inr rfl)
    dsimp only [physicalMix] at ht
    exact ht (by simp only [h₀,h₁,mul_zero,mask_zero,sub_self])

theorem local_mask_agrees (c : CellIndex hw A) (l : ℝ) {t : ℝ} (ht : t ∈ Icc (0.2:ℝ) 0.75) :
    c.localOuterMask l t=c.p.switch*c.p.outerMask smoothShapes (c.physicalW l t) := by
  rw [localOuterMask,c.localW_physical l ht,c.index.lift.switch]
  unfold mOuter LiftParameters.outerMask LiftParameters.anglePath LiftParameters.axes
  simp [δswitch,smoothShapes]

theorem leading_inner_agrees (c : CellIndex hw A) {t : ℝ} (ht : t ∈ Icc (0.2:ℝ) 0.75) :
    c.leadingInner t=c.p.switch*c.p.innerMask smoothShapes (c.physicalFast t) := by
  rw [leadingInner,c.localAngles_exact ht,c.index.lift.switch]
  unfold mInner LiftParameters.innerMask LiftParameters.innerY LiftParameters.slowY shapedY
    LiftParameters.anglePath LiftParameters.axes physicalFast physicalSample
  norm_num [δswitch,smoothShapes,ProfileIndex.βY,
    show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 1 by decide,
    show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,show (3:Fin 4) ≠ 2 by decide]

theorem localMix_agrees (c : CellIndex hw A) {t : ℝ} (ht : t ∈ Icc (0.2:ℝ) 0.75) :
    c.cellMix t=c.physicalMix t := by
  have hInner : c.p.tune.L*(c.physicalW 1 t-c.physicalW 0 t)=c.leadingInner t := by
    rw [c.leading_inner_agrees ht]
    exact c.p.inner_switch smoothShapes c.physicalQ (c.physicalFast t)
  have hOuter (l : ℝ) :
      c.p.outer smoothShapes 0 (c.physicalW l t)=
        c.physicalW l t+c.p.outerProfile smoothShapes 0 (c.localW l t) := by
    rw [c.localW_physical l ht,c.p.outerProfile_trace]
  have hE : c.innerWavePhase t=
       c.p.tune.L*(c.p.outer smoothShapes 0 (c.physicalW 1 t)-c.p.outer smoothShapes 0 (c.physicalW 0 t)) := by
    rw [hOuter 0,hOuter 1,innerWavePhase,← hInner]
    ring
  dsimp only [cellMix,physicalMix]
  rw [hE,c.local_mask_agrees 0 ht,c.local_mask_agrees 1 ht]

theorem phaseError_actual (c : CellIndex hw A) (he : ∀ s, c.index.fastInv s+c.index.fast (c.index.fastInv s)=s)
    (hsmall : ∀ x, |deriv c.index.fast x| ≤ 1/2) (hD : c.p.shiftD≠0)
    {t : ℝ} (ht : t ∈ Ioo (0.2:ℝ) 0.75) (hArc : CellChartData c.p c.ell c.n (c.localV t)) :
    c.phaseError t =
      c.p.tune.L*(phaseTaylorError c.p.tune.ratio c.p.tune.b c.X c.X₀ (c.localV t)+
        c.p.phaseEdgeError c.physicalQ c.ell c.n (c.localV t))+c.localRound := by
  let vInv := fun z : ℝ => c.index.fastInv (c.p.tune.U*z)/c.p.tune.U
  have hU := c.p.tune.Upos.ne'
  have hv (z : ℝ) : c.p.fastLift smoothShapes (vInv z)=z := by
    rw [c.p.fastLift_chart,← c.p.alignU]
    have h : c.p.tune.U*vInv z=c.index.fastInv (c.p.tune.U*z) := by unfold vInv; field_simp
    rw [h,show fastChart c.p.tune.ratio c.p.tune.b c.p.tune.U=c.index.fast from rfl,he,mul_div_cancel_left₀ _ hU]
  have hq : c.p.fastSlopeProfile smoothShapes vInv=c.physicalQ := by
    funext z
    rw [c.p.fastSlopeProfile_chart _ _ c.p.tune.Ratiopos c.p.tune.Ratiosmall,physicalQ,ProfileIndex.qFast,← c.p.alignU]
    have h : c.p.tune.U*vInv z=c.index.fastInv (c.p.tune.U*z) := by unfold vInv; field_simp
    rw [h]
  have hT : c.p.tune.U=c.u := c.p.alignU.trans c.u_align
  have ht' : c.p.tune.U*(t/c.u) ∈ Ioo (0.2:ℝ) 0.75 := by
    rwa [hT,mul_div_cancel₀ _ (hT ▸ hU)]
  have hV := c.localV_agrees ⟨ht.1.le,ht.2.le⟩
  have hRD := c.p.adjustD_cell_exact vInv hv hsmall c.index.slope_pos hD c.index.lift.κeq c.ell c.n (t/c.u) ht'
    (hV ▸ hArc.y)
  dsimp only at hRD
  rw [hq,← hV] at hRD
  have hX : c.p.cells.cellD c.ell c.n (c.localV t)/c.p.cells.D=c.X₀+c.localV t-c.centerW := by
    have H := c.p.cells.cellX₀ c.ell c.n (c.localV t)
    rw [c.u_align] at H
    unfold X₀ centerW θ
    linarith only [H]
  rw [hX] at hRD
  have hZ := c.physicalFast_cell ⟨ht.1.le,ht.2.le⟩
  have hAngles : c.localAngles t=c.p.anglePath (c.physicalFast t) :=
    c.localAngles_exact ⟨ht.1.le,ht.2.le⟩
  have hRB : c.index.bendAdjust .B (c.localAngles t)=
      c.p.adjustB smoothShapes c.physicalQ (c.p.cells.cellLift c.n (c.localV t)) := by
    rw [hAngles,hZ]
    norm_num [ProfileIndex.bendAdjust,ProfileIndex.bendGain,ProfileIndex.bend,ProfileIndex.bendCoeff,
      LiftParameters.adjustB,LiftParameters.bendB,physicalQ,ProfileIndex.bendFreq,ProfileIndex.bendShift,
      BendIndex.coord,LiftParameters.anglePath,LiftParameters.axes,ProfileIndex.angleShift,smoothShapes,
      c.u_align,show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,show (3:Fin 4) ≠ 2 by decide]
  have hOuter : c.p.outerProfile smoothShapes 0 (c.localW 0 t)-
      c.p.outerProfile smoothShapes 0 (c.localAngles t) =
      c.p.outer smoothShapes 0 (c.physicalW 0 t)-c.p.outer smoothShapes 0 (c.physicalFast t)-
      (c.physicalW 0 t-c.physicalFast t) := by
    rw [c.localW_physical 0 ⟨ht.1.le,ht.2.le⟩,hAngles,
      c.p.outerProfile_trace smoothShapes 0 (c.physicalW 0 t),c.p.outerProfile_trace smoothShapes 0 (c.physicalFast t)]
    ring
  unfold phaseError localTaylor localOuterPay localDpay LiftParameters.phaseEdgeError
  dsimp only
  have hW : c.physicalW 0 t=c.p.inner smoothShapes c.physicalQ 0 (c.p.cells.cellLift c.n (c.localV t)) := by
    unfold physicalW
    rw [hZ]
  rw [hRB,hOuter,hW,hZ,hRD]
  unfold X₀
  ring

end CellIndex
end KAM.III.History.LoudPhase
