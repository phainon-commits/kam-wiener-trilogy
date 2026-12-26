import KAM.III.PairQuietModel
import KAM.III.FlowPhysical

/-! Physical derivative bounds retain the actual force size in the quiet reduction. -/
noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Moment KAM.III.Lattice KAM.III.Flow Filter Topology
open Wiener (X proj)

def quietPhysicalFactor : ℝ := 8*single quietGap*quietPartC/directCost

theorem quietPhysicalFactor_pos : 0 < quietPhysicalFactor := by
  have := single_pos quietGap
  have := quietMomentCosts.2.2
  have := directCost_pos
  unfold quietPhysicalFactor
  positivity

variable {ω C t : ℝ} {hw : Irrational ω} {h : Realization hw} {j K L : ℕ}
  {f : X} {ξ : Seq}

theorem QuietPassage.physical_control (w : QuietPassage h j L) (hpos : 0 < (↑(blocks j).P.curr:ℝ))
    (g : QuietLink ω t K L f ξ)
    (a : let p := ((blocks j).P.curr:ℝ); let U := (blocks j).U.curr
      let u := Relative.prefixLift ω f K
      Entry u ξ (Flow.current ω u ξ) U (flowWidth L/2) (Slow.width K) (slowScale p) (earlyCost p)
        (p^(-0.5049:ℝ)) (p^(-1.5049:ℝ)) (p^(-2.0049:ℝ)) (firstRate p) (secondRate p))
    (hPart : let p := ((blocks j).P.curr:ℝ); let U := (blocks j).U.curr
      let u := Relative.prefixLift ω f K
      Control 4 U (flowWidth L/2) (Lattice.drop U (Flow.current ω u ξ)) (quietPartC*U*High.gamma p ‖f‖)) :
    let p := ((blocks j).P.curr:ℝ); let U := (blocks j).U.curr
    let u := Relative.prefixLift ω f K
    let Z := Flow.current ω u ξ
    let B := idirect U ω u ξ Z
    ∀ k : ℕ, k ≤ 3 → ∀ x : ℝ,
      |iteratedDeriv k (value B) x| ≤ jetCost*U^(k+2)*High.gamma p (quietPhysicalFactor*t) := by
  intro p U u Z B k hk x
  let z := quietPartC*U*High.gamma p ‖f‖
  have s : Entry u ξ Z U (flowWidth L/2) (Slow.width K) (slowScale p) (earlyCost p)
      (p^(-0.5049:ℝ)) (p^(-1.5049:ℝ)) z (firstRate p) (secondRate p) :=
    ⟨a.pos,a.start,a.qpos,a.ppos,a.chart,a.all,hPart,a.slow,a.first,a.second,a.room,a.small⟩
  have hr : 0 < 2*quietSpare L := by have := quietSpare_pos w.pos; positivity
  have hB := (w.id_est s).physical_iter w.scale hr (by omega : k ≤ 4) x
  have hΓ : 0 ≤ High.gamma p ‖f‖ := gamma_nn hpos (norm_nonneg _)
  have h₁ := pow_le_pow_right₀ (show 1 ≤ 2*Real.pi by linarith [Real.two_le_pi]) hk
  have h₂ : High.gamma p ‖f‖ ≤ High.gamma p t := by
    unfold High.gamma
    exact mul_le_mul_of_nonneg_right g.budget (Real.rpow_nonneg (by unfold High.H; positivity) _)
  have h₃ : 0 ≤ 8*single quietGap*quietPartC := by
    have := single_pos quietGap
    have := quietMomentCosts.2.2
    positivity
  have hh : High.gamma p (quietPhysicalFactor*t)=quietPhysicalFactor*High.gamma p t := by
    unfold High.gamma
    ring
  have hB' : (2*Real.pi*(U:ℝ))^k*(2*quietDirectBound U z) =
      (2*Real.pi)^k*(U:ℝ)^(k+2)*(8*single quietGap*quietPartC)*High.gamma p ‖f‖ := by
    unfold quietDirectBound z
    rw [pow_add,mul_pow]
    ring
  rw [hB'] at hB
  rw [hh]
  refine hB.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (by positivity)) h₃) hΓ).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans_eq ?_)
  unfold jetCost quietPhysicalFactor
  have hD := directCost_pos
  field_simp

theorem Realization.quiet_physical_model {ω : ℝ} {hw : Irrational ω} (h : Realization hw)
    {C : ℝ} (reg : Shell.Regime ω 2 1 C r) :
    ∀ᶠ j in atTop, (blocks j).loud=false →
      let p := ((blocks j).P.curr:ℝ)
      let t := (blocks j).t
      let U := (blocks j).U.curr
      let K := ⌊High.H p⌋₊
      ∀ {L : ℕ}, K ≤ L → (L:ℝ) ≤ High.M p → ∀ {f : X}, proj L f=f → ‖f‖ ≤ t →
      ∃ ξ J B, QuietReduction ω t U p K L f ξ J B ∧ Physical U ω p (quietPhysicalFactor*t) B := by
  have h₀ := Shell.small_pos 2 reg.positive r
  have hSmall : ∀ᶠ j in atTop, 3*(blocks j).t ≤ Shell.small 2 C r := by
    filter_upwards [blocks_t_zero.eventually (gt_mem_nhds (show 0 < Shell.small 2 C r/3 by positivity))] with j hj
    linarith only [hj]
  filter_upwards [h.quiet_entry_with_part reg,blocks_P_tendsto.eventually quiet_threshold_late,blocks_long,
      hSmall,blocks_t_zero.eventually (gt_mem_nhds zero_lt_one)] with j hE hT hL hS hOne
  intro hq
  dsimp only
  intro L hKL hhi f hF hB
  let p := ((blocks j).P.curr:ℝ)
  let K := ⌊High.H p⌋₊
  have hK : 0 < K := (High.natural_split hT.base.one).1
  have hK' : (K:ℝ) ≤ High.H p := Nat.floor_le (Real.rpow_nonneg hT.base.pos.le _)
  have ht : 0 < (blocks j).t := Real.rpow_pos_of_pos hT.base.pos _
  obtain ⟨ξ,hξ,hEntry,hPart,_,_⟩ := hE hq hKL hhi hF hB hS
  have hAnc := h.quiet_anchor reg j hq hK hK' (by linarith only [hS,hB,ht] : ‖f‖ ≤ Shell.small 2 C r)
  have hAnc' : Anchor ω (Jet.unpack r (proj K f)) (Relative.prefixLift ω f K) (Flow.radius K)
      (firstRate p) (secondRate p) :=
    ⟨hAnc.pos,hAnc.mem,hAnc.deriv,hAnc.small,hAnc.second,
      hAnc.d2.trans (mul_le_of_le_one_right (by have := Slow.constant_pos 2; positivity)
        (hB.trans hOne.le)),hAnc.third,
      hAnc.d3.trans (mul_le_of_le_one_right (by have := Slow.constant_pos 3; positivity)
        (hB.trans hOne.le)),hAnc.eqn⟩
  let w : QuietPassage h j L := ⟨hq,hL,hK.trans_le hKL,hhi⟩
  have hR := w.reduction hT hξ hEntry hAnc'
  exact ⟨ξ,_,_,hR,⟨hR.physical_real,value_periodic _,
    w.physical_control hT.base.pos hξ hEntry hPart,hR.orbit⟩⟩

end KAM.III.History

