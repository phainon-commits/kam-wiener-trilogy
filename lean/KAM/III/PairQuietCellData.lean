import KAM.III.PairQuietEndpoints
import KAM.III.CellReady

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Flow KAM.III.Lattice KAM.III.Moment Filter
open scoped Topology
open Wiener (X proj)

/-- The actual lifted and residual phases on a quiet history block give the
same physical data as the general absolute central estimate. -/
theorem Realization.quiet_cell_data {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) :
    ∀ᶠ j in atTop, (blocks j).loud=false →
      let p := ((blocks j).P.curr:ℝ)
      let t := (blocks j).t
      let U := (blocks j).U.curr
      let K := ⌊High.H p⌋₊
      ∀ {L : ℕ}, K ≤ L → (L:ℝ) ≤ High.M p → ∀ {f : X}, proj L f=f → ‖f‖ ≤ t →
      ∃ ξ J B, QuietReduction ω t U p K L f ξ J B ∧
        Physical U ω p (quietPhysicalFactor*t) B ∧
        Cells.PhysicalData U p quietEndpointCost (Relative.prefixLift ω f K) (keep U ξ) J B := by
  have hSmall : ∀ᶠ j in atTop, (blocks j).t ≤ Shell.small 2 C r :=
    blocks_t_zero.eventually_le_const (Shell.small_pos 2 reg.positive r)
  have hCost₀ : 0 ≤ jetCost*quietPhysicalFactor := mul_nonneg jetCost_pos.le quietPhysicalFactor_pos.le
  have hCost := blocks_P_tendsto.eventually (Under.late hCost₀ (by norm_num : (0:ℝ)<0.001))
  filter_upwards [h.quiet_endpoint_model reg,blocks_P_tendsto.eventually Flow.threshold_late,
    hSmall,hCost,blocks_t_zero.eventually_le_const zero_lt_one,blocks_P_tendsto.eventually Cells.large_late]
    with j hEP hLarge hSmall hCost ht hCell
  intro hq
  dsimp only
  intro L hKL hL f hf hft
  let p := ((blocks j).P.curr:ℝ)
  let U := (blocks j).U.curr
  let K := ⌊High.H p⌋₊
  have hK : 0 < K := (High.natural_split hLarge.one).1
  have hL' : 0 < L := hK.trans_le hKL
  have hT : 0 < (blocks j).t := Real.rpow_pos_of_pos hLarge.pos _
  obtain ⟨ξ,J,B,hR,hP,hE⟩ := hEP hq hKL hL hf hft
  have hu := (Relative.prefix_solution reg hw (hft.trans hSmall) hK).mem
  have hρ : 0 < 2*quietSpare L := by have := quietSpare_pos hL'; positivity
  have huρ : 0 < (1/32:ℝ)/K := by positivity
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr ((blocks j).U_valid.1.trans_le (blocks j).U_valid.2)
  have hPer (i : ℤ) : Function.Periodic (value (keep U ξ)) (Cells.node U i) := by
    rw [Cells.node_eq,div_eq_mul_inv]
    exact (by simpa only [one_div] using hR.periodic.int_mul i)
  have hCost' : Under p (jetCost*(quietPhysicalFactor*(blocks j).t)) 0.001 := by
    rw [← mul_assoc]
    exact hCost.lower (mul_nonneg hCost₀ hT.le) (mul_le_of_le_one_right hCost₀ ht)
  have hG : Strip.Mem (2*quietSpare L) B := (hR.physical.plain hU).1
  exact ⟨ξ,J,B,hR,hP,Cells.physical_from_strips hCell (blocks_under j) hE hCost'
    (lift_jet_diff huρ hu 0) hPer hρ hR.transmitted_mem hG hR.transmitted hP⟩

end KAM.III.History
