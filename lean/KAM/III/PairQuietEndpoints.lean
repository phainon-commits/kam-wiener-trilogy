import KAM.III.PairQuietPhysical
import KAM.III.PairQuietBasic
import KAM.III.FlowEndpoints

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux KAM.II KAM.III.Flow
open KAM.III.Moment KAM.III.Lattice Filter Topology
open Wiener (X proj)

def quietEndpointCost : ℝ := max endpointCost ((2*Real.pi)^7*quietVCost)

theorem quiet_endpoint_ge : 1 ≤ quietEndpointCost := endpointCost_ge.trans (le_max_left _ _)

theorem quiet_endpoint_fast {p V t : ℝ} (hp : 1 ≤ p) (hv : 0 < V) (hu : V^2 ≤ p)
    (ht : 0 ≤ t) (ht' : t ≤ 1) {k : ℕ} (hk : k ≤ 5) :
    frequency V^(k+2)*(quietVCost*p^2*High.gamma p t) ≤
      quietEndpointCost*V^k*p^(0.4950501:ℝ) := by
  have hc := quietFastCosts.2.2
  have h₁ := Under.gamma hp ht ht'
  have h₂ := pow_le_pow_right₀ (by linarith [Real.two_le_pi] : (1:ℝ)≤2*Real.pi)
    (by omega : k+2 ≤ 7)
  have hp' := zero_lt_one.trans_le hp
  calc
    _ = ((2*Real.pi)^(k+2)*quietVCost)*V^k*(V^2*p^2*High.gamma p t) := by
      rw [frequency,mul_pow,pow_add V]
      ring
    _ ≤ quietEndpointCost*V^k*(p*p^2*p^(-2.5049499:ℝ)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_right hu (sq_nonneg p)) h₁.le h₁.nn (by positivity))
        (mul_nonneg (by positivity) h₁.nn) (mul_nonneg (zero_le_one.trans quiet_endpoint_ge) (by positivity))
      exact (mul_le_mul_of_nonneg_right h₂ hc.le).trans (le_max_right _ _)
    _ = _ := by
      rw [← Real.rpow_two, ← Real.rpow_one p, Real.rpow_one p]
      conv_lhs => rhs; lhs; lhs; rw [← Real.rpow_one p]
      rw [← Real.rpow_add hp',← Real.rpow_add hp']
      norm_num

set_option maxHeartbeats 600000 in
theorem Realization.quiet_endpoint_model {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) :
    ∀ᶠ j in atTop, (blocks j).loud=false →
      let p := ((blocks j).P.curr:ℝ)
      let t := (blocks j).t
      let U := (blocks j).U.curr
      let K := ⌊High.H p⌋₊
      ∀ {L : ℕ}, K ≤ L → (L:ℝ) ≤ High.M p → ∀ {f : X}, proj L f=f → ‖f‖ ≤ t →
      ∃ ξ J B, QuietReduction ω t U p K L f ξ J B ∧ Physical U ω p (quietPhysicalFactor*t) B ∧
        EndpointJets (Relative.prefixLift ω f K) (keep U ξ) U p quietEndpointCost := by
  let small := Shell.small 2 C r
  have h₀ := Shell.small_pos 2 reg.positive r
  have hSmall : ∀ᶠ j in atTop, 3*(blocks j).t ≤ Shell.small 2 C r := by
    filter_upwards [blocks_t_zero.eventually (gt_mem_nhds (show 0 < small/3 by dsimp [small]; positivity))] with j hj
    dsimp [small] at hj
    linarith only [hj]
  have hDebit : ∀ᶠ j in atTop, 2*High.costD 0*(blocks j).t ≤ 1/512 := by
    have hD := High.costD_pos 0
    filter_upwards [blocks_t_zero.eventually (gt_mem_nhds (show 0<1/(512*(2*High.costD 0)) by positivity))]
      with j hj
    have H := (lt_div_iff₀ (by positivity : 0<512*(2*High.costD 0))).mp hj
    linarith only [H]
  have hExp : ∀ᶠ j in atTop, ((blocks j).P.curr:ℝ)^(-0.0049:ℝ) ≤ 1/16 :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.0049)).comp blocks_P_tendsto).eventually_le_const (by norm_num)
  filter_upwards [h.quiet_physical_model reg,h.quiet_seven reg,h.quiet_entry_with_part reg,
    blocks_P_tendsto.eventually Flow.threshold_late,hSmall,hDebit,hExp,
    blocks_t_zero.eventually (gt_mem_nhds zero_lt_one)] with j hM h7 hE ht hS hDeb hExp hOne
  intro hq
  dsimp only at hM h7 hE ⊢
  intro L hKL hL f hF hf
  let p : ℝ := (blocks j).P.curr
  let U := (blocks j).U.curr
  let K := ⌊High.H p⌋₊
  have hK : 0 < K := (High.natural_split ht.one).1
  have hKu : (K:ℝ) ≤ High.H p := Nat.floor_le (Real.rpow_nonneg ht.pos.le _)
  have hL₀ := hK.trans_le hKL
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr ((blocks j).U_valid.1.trans_le (blocks j).U_valid.2)
  have htp : 0 < (blocks j).t := Real.rpow_pos_of_pos ht.pos _
  have hfS : ‖f‖ ≤ Shell.small 2 C r := by linarith only [hf,hS,htp]
  have hf₁ : ‖f‖ ≤ 1 := hf.trans hOne.le
  have hDeb' := (mul_le_mul_of_nonneg_left hf
    (mul_nonneg (by norm_num) (High.costD_pos 0).le)).trans hDeb
  obtain ⟨ξ,J,B,hR,hPhys⟩ := hM hq hKL hL hF hf
  obtain ⟨ξ',hξ',hFast⟩ := h7 hq hKL hL hF hf hS
  obtain ⟨ζ,hζ,hEntry,_,_,_⟩ := hE hq hKL hL hF hf hS
  have he := QuietLink.unique (hw:=hw) reg hK hKL hfS hR.chart hξ'
  have he' := QuietLink.unique (hw:=hw) reg hK hKL hfS hR.chart hζ
  subst ξ'; subst ζ
  have hσ : 0 < flowWidth L/2 := div_pos (flowWidth_pos hL₀) (by norm_num)
  have hDS : 0 < Slow.width K := by unfold Slow.width; positivity
  have huK : (K:ℝ) ≤ U := by
    have hh : 2*High.H p ≤ p^(0.5:ℝ) :=
      ((ht.two.mul (Under.power ht.one 0.49999)).relax (by norm_num [slack])).le
    have hRoot : p^(0.5:ℝ) ≤ 2*(U:ℝ) := by
      simpa only [show (0.5:ℝ)=1/2 by norm_num] using (blocks j).half_scale
    exact hKu.trans (by linarith only [hh,hRoot])
  obtain ⟨_,h1,h2,h3,h4⟩ := endpoint_costs
  have hCost : endpointCost ≤ quietEndpointCost := le_max_left _ _
  refine ⟨ξ,J,B,hR,hPhys,quiet_endpoint_ge,
    lift_jet_diff hσ (hEntry.proj.plain hU).1,
    slope_jet_diff hDS (unstrip hEntry.slow).1,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    have he := (hEntry.proj.jets hU hσ.le) 1 (by decide) x
    have hb := ((blocks_under j).le : (U:ℝ) ≤ p^(0.5:ℝ))
    have hpi : (2:ℝ)*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have H : (2*Real.pi*(U:ℝ))^1*p^(-0.5049:ℝ) ≤ 1/2 := calc
      _ ≤ (8*p^(0.5:ℝ))*p^(-0.5049:ℝ) := by
        rw [pow_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hpi hb hU.le (by norm_num)) (by positivity)
      _ = 8*p^(-0.0049:ℝ) := by
        rw [mul_assoc,← Real.rpow_add (show 0 < p from ht.pos)]
        norm_num
      _ ≤ _ := by linarith only [hExp]
    have hB := abs_le.mp (he.trans H)
    simp only [evalJet,fourierJet_succ,fourierJet_zero] at hB
    rw [liftJet,physicalSlope]
    constructor <;> linarith only [hB.1,hB.2]
  · intro k hk x
    exact (hFast (k+2) (by omega) x).trans (quiet_endpoint_fast ht.one hU (blocks j).P_ge_square
      (norm_nonneg _) hf₁ hk)
  · intro x
    have H := abs_le.mp (hEntry.slow.value_le hDS.le x)
    rw [slope_jet_zero,physicalSlope]
    unfold value at H
    constructor <;> linarith only [H.1,H.2]
  · intro x
    rw [slope_jet_one]
    exact (hEntry.first.value_le hDS.le x).trans (mul_le_mul_of_nonneg_right (h1.trans hCost) (by positivity))
  · intro k hk x
    exact (slow_scaled_jet hK huK ht.pos hEntry.second hk x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h2.trans hCost) (by positivity)) (by positivity))
  · intro x
    have H := h.quiet_basic_jets reg j hfS hDeb' rfl hKL hL hR.chart.good
      (by decide : 2 ≤ 2) (by decide) x
    rw [show (((2:ℕ):ℝ)-r+4)/2=(0.495:ℝ) by norm_num [r]] at H
    have hB : 0 ≤ basicCost 2 := by have := oscillationCost_pos; unfold basicCost; positivity
    exact H.trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hB hf₁).trans (h3.trans hCost)) (by positivity))
  · intro x
    have H := h.quiet_basic_jets reg j hfS hDeb' rfl hKL hL hR.chart.good
      (by decide : 2 ≤ 3) (by decide) x
    rw [show (((3:ℕ):ℝ)-r+4)/2=(0.995:ℝ) by norm_num [r]] at H
    have hB : 0 ≤ basicCost 3 := by have := oscillationCost_pos; unfold basicCost; positivity
    exact H.trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hB hf₁).trans (h4.trans hCost)) (by positivity))

end KAM.III.History
