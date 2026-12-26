import KAM.III.PairLoudPhaseGenuine

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Set Filter KAM.II.Packet KAM.I.Strip
namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def alternating (i : ProfileIndex hw A) (x : ℝ) : ℂ :=
  waveR (i.p.tune.L*i.H 0 0 x)-waveR (i.p.tune.L*i.H 1 0 x)-
  waveR (i.p.tune.L*i.H 0 1 x)+waveR (i.p.tune.L*i.H 1 1 x)

def rowIntegrand (i : ProfileIndex hw A) (l : ℤ) (x : ℝ) :=
  i.alternating x*waveR (-(l:ℝ)*i.p.cells.P*x)

end ProfileIndex

namespace CellIndex
variable {ω A : ℝ} {hw : Irrational ω}

theorem common_shift_eq (c : CellIndex hw A) (t : ℝ) :
    c.p.cells.common c.ell c.n (t/c.u)=t+c.xShift := by
  have hU : c.u ≠ 0 := by rw [← c.u_align]; exact_mod_cast c.p.cells.Upos.ne'
  unfold CenterData.common xShift X
  rw [c.u_align,← c.p.alignRatio,mul_div_cancel₀ _ hU]

theorem cell_phase_integrand (c : CellIndex hw A) (hC : c.index.CellSmall)
    (he : ∀ s, c.index.fastInv s+c.index.fast (c.index.fastInv s)=s)
    (hsmall : ∀ x, |deriv c.index.fast x| ≤ 1/2) (hD : c.p.shiftD≠0)
    (l : ℤ) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    c.index.rowIntegrand l (c.physicalSample t) =
      c.cellAmp (t+c.xShift)*waveR
        (phase c.p.tune.U c.p.tune.L c.p.eta c.p.cells.P l (t+c.xShift)) := by
  have hAlt := c.p.four_alternation smoothShapes c.physicalQ (c.physicalSample t)
  change c.index.alternating (c.physicalSample t)=
    waveR (c.p.tune.L*c.index.H 0 0 (c.physicalSample t))*c.physicalMix t at hAlt
  unfold ProfileIndex.rowIntegrand
  rw [hAlt,mul_comm (waveR _) (c.physicalMix t),mul_assoc,← waveR_add]
  by_cases hM : c.physicalMix t=0
  · rw [hM,zero_mul]
    have hT : (t+c.xShift)-c.xShift=t := by ring
    unfold cellAmp
    rw [hT]
    dsimp only
    by_cases ht' : t ∈ Icc (0.2:ℝ) 0.75
    · rw [c.localMix_agrees ht',hM,mul_zero,smul_zero,zero_mul]
    · have hc : cellCut t=0 := by
        by_cases h₀ : (0.2:ℝ)≤t
        · exact cellCut_zero (.inr (by linarith only [lt_of_not_ge (fun h₁ => ht' ⟨h₀,h₁⟩)]))
        · exact cellCut_zero (.inl (by linarith only [lt_of_not_ge h₀]))
      rw [hc,zero_smul,zero_mul]
  · obtain ⟨hInner,j,hj,hOuter⟩ := c.mix_support hM
    obtain ⟨hT,hArc⟩ := c.active_phase_chart hC ht hj hInner hOuter
    have ht' : t ∈ Ioo (0.2:ℝ) 0.75 := ⟨by linarith only [hT.1],by linarith only [hT.2]⟩
    have hT' : c.p.tune.U*(t/c.u) ∈ Icc (0.2:ℝ) 0.75 := by
      have hU := c.p.alignU.trans c.u_align
      rw [hU,mul_div_cancel₀ _ (hU ▸ c.p.tune.Upos.ne')]
      exact ⟨ht'.1.le,ht'.2.le⟩
    have hv := c.localV_agrees ⟨ht'.1.le,ht'.2.le⟩
    have hB : 0 < (c.p.cells.B:ℝ) := by
      rw [c.index.lift.center]
      exact Nat.cast_pos.mpr ((blocks c.index.j).B_valid.1.trans_le (blocks c.index.j).B_valid.2)
    have hR := c.p.four_cell_phase c.physicalQ c.ell c.n c.index.lift.K₂ c.index.lift.L l
      c.index.lift.heightIndex (t/c.u) c.index.lift.kdiv c.index.lift.ldiv
      (by simpa only [Int.cast_natCast] using c.index.lift.knum)
      (by simpa only [Int.cast_natCast] using c.index.lift.lnum)
      c.index.slope_pos hB
      hT' c.index.lift.height (hv ▸ hArc.y) hArc.theta (hv ▸ hArc.w) (hv ▸ hArc.fast) hArc.cube
    obtain ⟨Z,hZ⟩ := hR
    dsimp only at hZ
    rw [← hv,c.common_shift_eq] at hZ
    have hx : (c.n:ℝ)/c.p.cells.U+t/c.u=c.physicalSample t := by
      rw [physicalSample,c.u_align,add_div]
    rw [hx] at hZ
    change c.p.tune.L*c.index.H 0 0 (c.physicalSample t)-
      (l:ℝ)*c.p.cells.P*c.physicalSample t = _ at hZ
    have heR := c.phaseError_actual he hsmall hD ht' hArc
    have hZ' : c.p.tune.L*c.index.H 0 0 (c.physicalSample t)+
        -(l:ℝ)*c.p.cells.P*c.physicalSample t =
          Z+c.phaseError t+phase c.p.tune.U c.p.tune.L c.p.eta c.p.cells.P l (t+c.xShift) := by
      rw [heR,localRound]
      unfold X X₀
      linarith only [hZ]
    rw [hZ',waveR_add,waveR_add,waveR_integer Z,one_mul]
    unfold cellAmp
    rw [show t+c.xShift-c.xShift=t by ring]
    dsimp only
    rw [c.localMix_agrees ⟨ht'.1.le,ht'.2.le⟩,
      cellCut_one ⟨by linarith only [hT.1],by linarith only [hT.2]⟩,one_smul]
    ring

end CellIndex
end KAM.III.History.LoudPhase
