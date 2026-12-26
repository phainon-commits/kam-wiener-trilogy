import KAM.III.PairQuietNormalize

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Moment KAM.III.Lattice KAM.III.Flow Filter
open Wiener (X proj)

theorem control_scaled_cost {U H ρ C₀ C₁ A : ℝ} {d : ℕ} {f : Seq}
    (hU : 0 < U) (hH : 0 ≤ H) (hHU : H ≤ 2*U)
    (hAn : 0 ≤ A) (hC : 0 ≤ C₁)
    (h₀ : Mem ρ f ∧ size ρ f ≤ C₀*A)
    (h₁ : Mem ρ (Slow.jet d f) ∧ size ρ (Slow.jet d f) ≤ C₁*H^d*A) :
    Control d U ρ f ((2^d*(C₀+C₁))*A) := by
  have hπ := Real.pi_gt_three
  have hD : 0 < 2*Real.pi*U := by positivity
  have hH' : H ≤ 2*Real.pi*U := hHU.trans (by nlinarith only [hπ,hU])
  have hpow : ((2*Real.pi*U)⁻¹)^d*H^d ≤ 1 := by
    rw [← mul_pow]
    have hh : (2*Real.pi*U)⁻¹*H ≤ 1 := by rw [← div_eq_inv_mul]; exact (div_le_one₀ hD).2 hH'
    exact pow_le_one₀ (mul_nonneg (inv_nonneg.mpr hD.le) hH) hh
  apply (control_of_jets hU h₀.1 h₀.2 h₁.1 h₁.2).weaken
  have hh := mul_le_of_le_one_left (mul_nonneg hC hAn) hpow
  have he : ((2*Real.pi*U)⁻¹)^d*(C₁*H^d*A) ≤ C₁*A := by linarith only [hh]
  have ht := mul_le_mul_of_nonneg_left (add_le_add_left he (C₀*A)) (by positivity : 0 ≤ (2:ℝ)^d)
  linarith only [ht]

def quietChartC : ℝ := 2^5*(Relative.relCost 0+Relative.relCost 5)
def quietCurrentC : ℝ := 2^5*((1+2*Flow.edgeCost quietMovement Flow.drive)+zFiveCost)
def quietPartC : ℝ := 2^4*(offJetCost 0+offJetCost 4)

theorem quietMomentCosts : 0 < quietChartC ∧ 0 < quietCurrentC ∧ 0 < quietPartC := by
  have := Relative.relCost_pos 0
  have := Relative.relCost_pos 5
  have := Flow.edgeCost_pos quietMovement_pos.le Flow.drive_pos.le
  have := Flow.drive_pos
  have := quiet_cost_positive.1
  unfold quietChartC quietCurrentC quietPartC offJetCost Flow.forcingCost
  constructor
  · positivity
  constructor <;> positivity

theorem Realization.quiet_entry_with_part {ω : ℝ} {hw : Irrational ω} (h : Realization hw) {C : ℝ} (reg : Shell.Regime ω 2 1 C r) :
    ∀ᶠ j in atTop, (blocks j).loud=false →
      let p := ((blocks j).P.curr:ℝ)
      let U := (blocks j).U.curr
      let t := (blocks j).t
      let K := ⌊High.H p⌋₊
      ∀ {L : ℕ}, K ≤ L → (L:ℝ) ≤ High.M p → ∀ {f : X}, proj L f=f → ‖f‖ ≤ t →
      3*t ≤ Shell.small 2 C r → ∃ ξ,
        QuietLink ω t K L f ξ ∧
        Flow.Entry (Relative.prefixLift ω f K) ξ (Flow.current ω (Relative.prefixLift ω f K) ξ)
          U (flowWidth L/2) (Slow.width K) (Flow.slowScale p) (earlyCost p)
          (p^(-0.5049:ℝ)) (p^(-1.5049:ℝ)) (p^(-2.0049:ℝ)) (Flow.firstRate p) (Flow.secondRate p) ∧
        Control 4 U (flowWidth L/2)
          (Lattice.drop U (Flow.current ω (Relative.prefixLift ω f K) ξ))
          (quietPartC*U*High.gamma p ‖f‖) ∧
        Control 5 U (flowWidth L/2) ξ (quietChartC*p^2*High.gamma p ‖f‖) ∧
        Control 5 U (flowWidth L/2) (Flow.current ω (Relative.prefixLift ω f K) ξ)
          (quietCurrentC*p*High.gamma p ‖f‖) := by
  have ht := blocks_t_zero.eventually (gt_mem_nhds zero_lt_one)
  have hd := blocks_P_tendsto.eventually Flow.threshold_late
  have he₁ := blocks_P_tendsto.eventually (Flow.Under.late quietMomentCosts.1.le (by norm_num [slack] : (0:ℝ)<slack))
  have he₂ := blocks_P_tendsto.eventually (Flow.Under.late quietMomentCosts.2.1.le (by norm_num [slack] : (0:ℝ)<slack))
  have he₃ := blocks_P_tendsto.eventually (Flow.Under.late quietMomentCosts.2.2.le (by norm_num [slack] : (0:ℝ)<slack))
  have hsmall : ∀ᶠ j in atTop, 2*High.costD 0*(blocks j).t ≤ 1/512 := by
    have hD := High.costD_pos 0
    have h₀ : 0 < 1/(512*(2*High.costD 0)) := by positivity
    filter_upwards [blocks_t_zero.eventually (gt_mem_nhds h₀)] with j h
    have h' := (lt_div_iff₀ (by positivity : 0 < 512*(2*High.costD 0))).mp h
    linarith only [h']
  filter_upwards [h.quiet_field_jets reg,h.quiet_off_field reg,ht,hd,he₁,he₂,he₃,hsmall] with
    j hA hA' ht hD he₁ he₂ he₃ hsmall
  intro hq
  dsimp only
  intro L hKL hl f hf hft htS
  let p := ((blocks j).P.curr:ℝ)
  let U := (blocks j).U.curr
  let t := (blocks j).t
  let K := ⌊High.H p⌋₊
  let u := Relative.prefixLift ω f K
  let ρ := flowWidth L/2
  let Γ := High.gamma p ‖f‖
  have hp := hD.one
  have hp' := hD.pos
  have hU : 0 < U := (blocks j).U_valid.1.trans_le (blocks j).U_valid.2
  have hV : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  have hK : 0 < K := (High.natural_split hp).1
  have hL := hK.trans_le hKL
  have ht₀ : 0 < t := Real.rpow_pos_of_pos hp' _
  have hΓ : 0 ≤ Γ := Flow.gamma_nn hp' (norm_nonneg f)
  have hH : 0 < High.H p := Real.rpow_pos_of_pos hp' _
  have hH' := (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (0.49999:ℝ)≤1/2)).trans (blocks j).half_scale
  have hKu : (K:ℝ) ≤ High.H p := Nat.floor_le hH.le
  have hρ := half_pos (flowWidth_pos hL)
  have hρ₁ : ρ ≤ flowWidth L := by unfold ρ; linarith [flowWidth_pos hL]
  have hρ₂ : ρ ≤ Relative.narrow L := by
    unfold ρ flowWidth Relative.narrow
    push_cast
    nth_rw 1 [div_div]
    have he : (8*(L:ℝ))*2=(L:ℝ)*16 := by ring
    rw [he,← div_div]
    exact div_le_self (by positivity) (by norm_num)
  have hfS : ‖f‖ ≤ Shell.small 2 C r := by linarith only [hft,ht₀,htS]
  have ht₁ : t ≤ 1 := ht.le
  have hf₁ := hft.trans ht₁
  obtain ⟨ξ,hξ,_,hZ,_⟩ := hA hq hKL hl hf hft htS
  obtain ⟨ζ,hζ,hOff⟩ := hA' hq hKL hl hf hft htS
  have hSame := hζ.unique (hw:=hw) reg hK hKL hfS hξ
  rw [hSame] at hOff
  let Z := Flow.current ω u ξ
  have hSmall : 2*High.costD 0*‖f‖ ≤ 1/512 :=
    (mul_le_mul_of_nonneg_left hft (by have := High.costD_pos 0; positivity)).trans hsmall
  have hRel (d : ℕ) (hd : d ≤ 5) := h.relative_jets reg j hfS hSmall (K:=K) rfl hKL hl hd hξ.good
  have ha₀ := hRel 0 (by norm_num)
  have ha₁ := hRel 5 le_rfl
  have hX : Control 5 U ρ ξ (quietChartC*p^2*Γ) := by
    have hb₁ := ha₀.1.restrict hρ₂
    have hb₂ := ha₁.1.restrict hρ₂
    have haB₀ : size ρ ξ ≤ Relative.relCost 0*(p^2*Γ) :=
      hb₁.2.trans (ha₀.2.trans_eq (by simp only [pow_zero,mul_one]; ring))
    have haB₁ : size ρ (Slow.jet 5 ξ) ≤ Relative.relCost 5*(High.H p)^5*(p^2*Γ) :=
      hb₂.2.trans (ha₁.2.trans_eq (by ring))
    exact (control_scaled_cost hV hH.le hH' (by positivity) (Relative.relCost_pos 5).le
      ⟨hb₁.1,haB₀⟩ ⟨hb₂.1,haB₁⟩).weaken (le_of_eq (by unfold quietChartC; ring))
  have hY : Control 5 U ρ Z (quietCurrentC*p*Γ) := by
    have hb₁ := (hZ 0 (by norm_num)).1.restrict hρ₁
    have hb₂ := (hZ 5 le_rfl).1.restrict hρ₁
    have hE := Flow.edgeCost_pos quietMovement_pos.le Flow.drive_pos.le
    have haB₀ : size ρ Z ≤ (1+2*Flow.edgeCost quietMovement Flow.drive)*(p*Γ) :=
      hb₁.2.trans ((hZ 0 (by norm_num)).2.trans_eq (by simp only [pow_zero,one_mul,mul_one]; ring))
    have haB₁ : size ρ (Slow.jet 5 Z) ≤ zFiveCost*(High.H p)^5*(p*Γ) :=
      hb₂.2.trans ((hZ 5 le_rfl).2.trans_eq (by unfold zFiveCost; ring))
    exact (control_scaled_cost hV hH.le hH' (by positivity) quiet_cost_positive.1.le
      ⟨hb₁.1,haB₀⟩ ⟨hb₂.1,haB₁⟩).weaken (le_of_eq (by unfold quietCurrentC; ring))
  have hW : Control 4 U ρ (Lattice.drop U Z) (quietPartC*U*Γ) := by
    have hf₀ := hOff 0 (by norm_num)
    have hf₁ := hOff 4 le_rfl
    have hIn : size ρ (Lattice.drop U Z) ≤ offJetCost 0*((U:ℝ)*Γ) :=
      hf₀.2.trans_eq (by simp only [pow_zero,mul_one]; ring)
    have hOut : size ρ (Slow.jet 4 (Lattice.drop U Z)) ≤ offJetCost 4*(High.H p)^4*((U:ℝ)*Γ) := by
      rw [jet_drop]
      exact hf₁.2.trans_eq (by ring)
    have hf₁' : Mem ρ (Slow.jet 4 (Lattice.drop U Z)) := by
      rw [jet_drop]
      exact hf₁.1
    have hC : 0 ≤ offJetCost 4 := by
      have := Flow.edgeCost_pos quietMovement_pos.le Flow.drive_pos.le
      have := Flow.drive_pos
      unfold offJetCost Flow.forcingCost
      positivity
    exact (control_scaled_cost hV hH.le hH' (by positivity) hC
      ⟨hf₀.1,hIn⟩ ⟨hf₁',hOut⟩).weaken (le_of_eq (by unfold quietPartC; ring))
  have hG := Flow.Under.gamma hp (norm_nonneg f) hf₁
  have hUnderU : Flow.Under p U 0.5 := ⟨hp,hV.le,by
    rw [show (0.5:ℝ)=1/2 by norm_num,← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt hV.le hp'.le).mpr (blocks j).P_ge_square⟩
  have hX' := (((he₁.mul ((Flow.Under.base hp).pow 2)).mul hG).relax
    (by norm_num [slack] : slack+1*2 - 2.5049499 ≤ -0.5049)).le
  have hY' := (((he₂.mul (Flow.Under.base hp)).mul hG).relax
    (by norm_num [slack] : slack+1 - 2.5049499 ≤ -1.5049)).le
  have hW' := (((he₃.mul hUnderU).mul hG).relax
    (by norm_num [slack] : slack+0.5 - 2.5049499 ≤ -2.0049)).le
  have hR : ρ ≤ Flow.reach L := by
    have he : ρ=(1/65536:ℝ)/(L:ℝ) := by unfold ρ flowWidth Relative.narrow; push_cast; ring
    rw [he,Flow.reach,Flow.c₁]
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  have hRoom := hD.room hK hKL hKu (by simpa only [show (0.5:ℝ)=1/2 by norm_num] using (blocks j).half_scale) (Flow.Under.power hp (-0.5049))
  have hRoom' : ρ+5/(U:ℝ)+p^(-0.5049:ℝ) ≤ Slow.width K :=
    (add_le_add (add_le_add hR le_rfl) le_rfl).trans hRoom
  have hAnc := h.quiet_anchor reg j hq hK hKu hfS
  have hAeq : 8*Flow.radius K=Slow.width K := by unfold Flow.radius; ring
  have hSlow : Bound (weight (Slow.width K)) (D u) (1/8) := by
    rw [← hAeq]; exact strip hAnc.deriv (hAnc.small.trans (by norm_num))
  have hF₁ : Bound (weight (Slow.width K)) (D (D u)) (Flow.firstRate p) := by
    rw [← hAeq]; exact strip hAnc.second (hAnc.d2.trans (mul_le_of_le_one_right
      (mul_nonneg (Slow.constant_pos 2).le (by positivity)) hf₁))
  have hF₂ : Bound (weight (Slow.width K)) (D (D (D u))) (Flow.secondRate p) := by
    rw [← hAeq]; exact strip hAnc.third (hAnc.d3.trans (mul_le_of_le_one_right
      (mul_nonneg (Slow.constant_pos 3).le (by positivity)) hf₁))
  exact ⟨ξ,hξ,⟨hU,hρ.le,Real.rpow_pos_of_pos hp' _,Real.rpow_pos_of_pos hp' _,hX.weaken hX',hY.weaken hY',
     hW.weaken hW',hSlow,hF₁,hF₂,hRoom',hD.slope_budget⟩,hW,hX,hY⟩

theorem Realization.quiet_entry {ω : ℝ} {hw : Irrational ω} (h : Realization hw) {C : ℝ} (reg : Shell.Regime ω 2 1 C r) :
    ∀ᶠ j in atTop, (blocks j).loud=false →
      let p := ((blocks j).P.curr:ℝ)
      let U := (blocks j).U.curr
      let t := (blocks j).t
      let K := ⌊High.H p⌋₊
      ∀ {L : ℕ}, K ≤ L → (L:ℝ) ≤ High.M p → ∀ {f : X}, proj L f=f → ‖f‖ ≤ t →
      3*t ≤ Shell.small 2 C r → ∃ ξ,
        QuietLink ω t K L f ξ ∧
        Flow.Entry (Relative.prefixLift ω f K) ξ (Flow.current ω (Relative.prefixLift ω f K) ξ)
          U (flowWidth L/2) (Slow.width K) (Flow.slowScale p) (earlyCost p)
          (p^(-0.5049:ℝ)) (p^(-1.5049:ℝ)) (p^(-2.0049:ℝ)) (Flow.firstRate p) (Flow.secondRate p) := by
  filter_upwards [h.quiet_entry_with_part reg] with j he
  intro hq
  dsimp only
  intro L hKL hL f hF ht hS
  obtain ⟨ξ,hξ,hEntry,_⟩ := he hq hKL hL hF ht hS
  exact ⟨ξ,hξ,hEntry⟩

end KAM.III.History
