import KAM.III.PairQuietCoarse
import KAM.III.CellActual

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Flow KAM.III.Lattice KAM.III.Moment Filter
open scoped Topology
open Wiener (X proj)

theorem Realization.quiet_cell_actual {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) :
    ∀ᶠ j in atTop, (blocks j).loud=false →
      let p := ((blocks j).P.curr:ℝ)
      let t := (blocks j).t
      let U := (blocks j).U.curr
      let K := ⌊High.H p⌋₊
      ∀ {L : ℕ}, K ≤ L → (L:ℝ) ≤ High.M p → ∀ {f : X}, proj L f=f → ‖f‖ ≤ t →
      ∃ ξ J B, QuietReduction ω t U p K L f ξ J B ∧
        Cells.Actual U ω p (quietPhysicalFactor*t) quietEndpointCost
          (Relative.prefixLift ω f K) (keep U ξ) J B := by
  have hε : 0 < Shell.small 2 C r := Shell.small_pos 2 reg.positive r
  have hSmall : ∀ᶠ j in atTop, 3*(blocks j).t ≤ Shell.small 2 C r := by
    filter_upwards [blocks_t_zero.eventually_le_const (show 0 < Shell.small 2 C r/3 by positivity)]
      with j hj
    linarith only [hj]
  have hPart := blocks_t_zero.eventually_le_const (show 0 < 1/quietPhysicalFactor from
    div_pos zero_lt_one quietPhysicalFactor_pos)
  filter_upwards [h.quiet_cell_data reg,h.quiet_entry_with_part reg,hSmall,hPart,
    blocks_P_tendsto.eventually Flow.threshold_late,blocks_P_tendsto.eventually Slow.ready_late,
    blocks_t_zero.eventually_le_const zero_lt_one] with j hData hEntry hSmall hPart hBase hCoarse ht
  intro hq
  dsimp only
  intro L hKL hL f hf hft
  let p := ((blocks j).P.curr:ℝ)
  let U := (blocks j).U.curr
  let K := ⌊High.H p⌋₊
  have hK : 0 < K := (High.natural_split hBase.one).1
  have hT : 0 < (blocks j).t := Real.rpow_pos_of_pos hBase.pos _
  have hfs : ‖f‖ ≤ Shell.small 2 C r := by linarith only [hft,hT,hSmall]
  obtain ⟨ξ,J,B,hR,hP,hD⟩ := hData hq hKL hL hf hft
  obtain ⟨ζ,hζ,hE,_,_,_⟩ := hEntry hq hKL hL hf hft hSmall
  have he := QuietLink.unique (hw:=hw) reg hK hKL hfs hR.chart hζ
  subst ζ
  have hu := (Relative.prefix_solution reg hw hfs hK).mem
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr ((blocks j).U_valid.1.trans_le (blocks j).U_valid.2)
  have hL₀ : 0 < L := hK.trans_le hKL
  have hV : 0 < flowWidth L/2 := div_pos (flowWidth_pos hL₀) (by norm_num)
  have hJ : 0 < 2*quietSpare L := by have := quietSpare_pos hL₀; positivity
  have hv := (hE.proj.plain hU).1
  have hG := (hR.physical.plain hU).1
  have hPart' : quietPhysicalFactor*(blocks j).t ≤ 1 := by
    have H := (le_div_iff₀ quietPhysicalFactor_pos).mp hPart
    linarith only [H]
  have hh : p^(0.5:ℝ) ≤ 2*(U:ℝ) := by
    simpa only [show (0.5:ℝ)=1/2 by norm_num] using (blocks j).half_scale
  have hHeight : ∀ x ∈ Set.Icc 0 (Cells.step U),
      |liftJet (keep U ξ) 0 x| ≤ 3*p^(-0.5:ℝ) := by
    apply Cells.chart_height_generic hBase.one hh
    intro y
    have hv' := (hE.proj.jets hU hV.le) 0 (by decide) y
    rwa [Cells.eval_zero,pow_zero,one_mul] at hv'
  exact ⟨ξ,J,B,hR,hD,⟨mul_pos quietPhysicalFactor_pos hT,hPart'⟩,hR.periodic,
    ⟨_,by positivity,hu⟩,⟨_,hV,hv⟩,⟨_,hJ,hR.transmitted_mem,hG⟩,hR.transmitted,hP,hHeight,
    h.quiet_coarse reg j hq hBase hCoarse hfs (hft.trans ht)⟩

end KAM.III.History
