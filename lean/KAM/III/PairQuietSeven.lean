import KAM.III.PairQuietModel
import KAM.III.FlowFastSeven

/-! Seven lattice derivatives using the real gain of a small signed rotation. -/
noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Moment KAM.III.Lattice KAM.III.Flow Filter Topology
open Wiener (X proj)

variable {ω C t : ℝ} {hw : Irrational ω} {h : Realization hw} {j K L : ℕ}
  {f : X} {ξ : Seq}

def quietZCost : ℝ := 2*sFiveCost+quietCurrentC+quietPartC
def quietECost : ℝ := 2^6*16*quietZCost
def quietVCost : ℝ := 2*quietECost+quietChartC

theorem quietFastCosts : 0 < quietZCost ∧ 0 < quietECost ∧ 0 < quietVCost := by
  have := quiet_cost_positive.2
  have := quietMomentCosts.1
  have := quietMomentCosts.2.1
  have := quietMomentCosts.2.2
  unfold quietVCost quietECost quietZCost
  refine ⟨by positivity,by positivity,by positivity⟩

theorem quiet_spare_price {p : ℝ} (b : Threshold p) {L : ℕ} (hL : (L:ℝ) ≤ High.M p) :
    Under p (quietSpare L)⁻¹ 0.7101 := by
  have h₁ := b.fee (by norm_num : (0:ℝ) ≤ 262144) (by norm_num)
  have h₂ := (Under.power b.one 0.71).lower (Nat.cast_nonneg L) hL
  rw [quietSpare,quietGap,inv_div]
  convert (h₁.mul h₂).relax (by norm_num [slack] : slack+0.71 ≤ 0.7101) using 1
  ring

theorem quiet_spare_pair {p V : ℝ} (b : Threshold p) {L : ℕ}
    (hV : p^(0.5:ℝ) ≤ 2*V) (hL : (L:ℝ) ≤ High.M p) :
    (quietSpare L)⁻¹^2 ≤ V*p := by
  have he := (((quiet_spare_price b hL).pow 2).relax
    (by norm_num : (0.7101:ℝ)*((2:ℕ):ℝ) ≤ 0.4999+1)).le
  rw [Real.rpow_add b.pos,Real.rpow_one] at he
  exact he.trans (mul_le_mul_of_nonneg_right (b.bottom hV) b.pos.le)

theorem quiet_spare_triple {p V : ℝ} (b : Threshold p) {L : ℕ}
    (hV : p^(0.5:ℝ) ≤ 2*V) (hL : (L:ℝ) ≤ High.M p) :
    (quietSpare L)⁻¹^3 ≤ V^3*p := by
  have he := (((quiet_spare_price b hL).pow 3).relax
    (by norm_num : (0.7101:ℝ)*((3:ℕ):ℝ) ≤ 0.4999*((3:ℕ):ℝ)+1)).le
  rw [Real.rpow_add b.pos,Real.rpow_one,Real.rpow_mul b.pos.le,Real.rpow_natCast] at he
  exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (Real.rpow_nonneg b.pos.le _) (b.bottom hV) 3) b.pos.le)

theorem quiet_conduct_price {p V : ℝ} (b : Threshold p) {L : ℕ}
    (hV : p^(0.5:ℝ) ≤ 2*V) (hL : (L:ℝ) ≤ High.M p) :
    firstRate p*(1+(quietSpare L)⁻¹*p^(-0.5049:ℝ)) ≤ V := by
  have h₁ := b.fee (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  have he := b.curvature.mul (h₁.plus ((quiet_spare_price b hL).mul (Under.power b.one (-0.5049))) b.two)
  exact (he.relax (by norm_num [slack])).le.trans (b.bottom hV)

end KAM.III.History

namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Moment KAM.III.Lattice KAM.III.Flow Filter Topology
open Wiener (X proj)

theorem Realization.quiet_seven {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) :
    ∀ᶠ j in atTop, (blocks j).loud=false →
      let p := ((blocks j).P.curr:ℝ)
      let U := (blocks j).U.curr
      let t := (blocks j).t
      let K := ⌊High.H p⌋₊
      ∀ {L : ℕ}, K ≤ L → (L:ℝ) ≤ High.M p → ∀ {f : X}, proj L f=f → ‖f‖ ≤ t →
      3*t ≤ Shell.small 2 C r → ∃ ξ, QuietLink ω t K L f ξ ∧
        Jets 7 (frequency U) (keep U ξ) (quietVCost*p^2*High.gamma p ‖f‖) := by
  filter_upwards [h.quiet_entry_with_part reg,h.quiet_field_jets reg,
    blocks_P_tendsto.eventually Flow.threshold_late] with j hEntry hField hb
  intro hq
  dsimp only
  intro L hKL hL f hf hft htS
  let p := ((blocks j).P.curr:ℝ)
  let U := (blocks j).U.curr
  let K := ⌊High.H p⌋₊
  let t := (blocks j).t
  let ρ := flowWidth L/2
  let τ := quietSpare L
  let Γ := High.gamma p ‖f‖
  let u := Relative.prefixLift ω f K
  obtain ⟨ξ,g,a,hPart,hChart,hCurrent⟩ := hEntry hq hKL hL hf hft htS
  obtain ⟨ζ,g',_,_,hSource⟩ := hField hq hKL hL hf hft htS
  have hp := hb.pos
  have hU : 0 < U := (blocks j).U_valid.1.trans_le (blocks j).U_valid.2
  have hU₁ : 1 ≤ (U:ℝ) := Nat.one_le_cast.mpr hU
  have hV : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  have hH : p^(0.5:ℝ) ≤ 2*(U:ℝ) := by simpa only [show (0.5:ℝ)=1/2 by norm_num] using (blocks j).half_scale
  have hK : 0 < K := (High.natural_split hb.one).1
  have hL₀ : 0 < L := hK.trans_le hKL
  have hΓ : 0 ≤ Γ := gamma_nn hp (norm_nonneg _)
  have hτ : 0 < τ := quietSpare_pos hL₀
  have hρ : ρ=4*τ := quiet_room_eq _
  have hPr : 0 < ρ := by linarith only [hρ,hτ]
  have ht : 0 < t := Real.rpow_pos_of_pos hp _
  have hfS : ‖f‖ ≤ Shell.small 2 C r := by linarith only [hft,ht,htS]
  have he := g'.unique (hw:=hw) reg hK hKL hfS g
  rw [he] at hSource
  let Z := current ω u ξ
  have ha := unit_real.plus (a.composed_real (Relative.prefix_real ω f K) g.good.real).1
  have hZR : RealSeq Z := (ha.times (ha.translated ω)).times ((g.good.real.translated ω).minus g.good.real)
  have hSourceStep (x : ℝ) :
      |evalJet Z 5 (x+ω)-evalJet Z 5 x| ≤ frequency U^5*(sFiveCost*Γ) := by
    rw [← backward_jet hPr (hCurrent.plain hV).1,evalJet,← jets_eq]
    have hs := (hSource 5 (by norm_num)).2 (x+ω:ℝ) (by
      change |((↑(x+ω:ℝ)):ℂ).im| ≤ flowWidth L
      simpa using (flowWidth_pos hL₀).le)
    refine ((Complex.abs_re_le_norm _).trans hs).trans ?_
    have hF : High.H p ≤ frequency U :=
      (Real.rpow_le_rpow_of_exponent_le hb.one (by norm_num : (0.49999:ℝ)≤0.5)).trans
        (hH.trans (mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi]) hV.le))
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) hF 5)
      (mul_nonneg quiet_cost_positive.2.le hΓ)
    change 65536^5*forcingCost quietMovement drive*(High.H p)^5*Γ ≤ _
    unfold sFiveCost at hh ⊢
    exact (le_of_eq (by unfold High.H p; ring)).trans hh
  let v := CF.pair hw (uIndex j)
  have hv : v.q=U := (h.U j).symm
  have hpv : (v.Q:ℝ)=p := congrArg (fun k : ℕ => (k:ℝ)) (show v.Q=(blocks j).P.curr from (h.P j).symm)
  have ht₂ : ((2:ℕ):ℝ)*τ ≤ ρ := by push_cast; linarith only [hρ,hτ]
  have ht₃ : ((3:ℕ):ℝ)*τ ≤ ρ := by push_cast; linarith only [hρ,hτ]
  have hfq := unit_le_frequency hU₁
  have hsix (x : ℝ) :
      |evalJet (keep U Z) 6 x| ≤ frequency U^6*(2*p*(sFiveCost*Γ)+quietCurrentC*p*Γ) := by
    have hExtra := (hCurrent.project (scaled_pos hV) (multiples U)).extra hV hτ 2 ht₂
    rw [← hv] at hExtra hSourceStep
    have H := full_gain v hPr (hCurrent.plain hV).1 hZR hSourceStep hExtra x
    rw [hv,hpv] at H
    rw [hv] at hSourceStep
    exact H.trans (component_five hU₁ hp (mul_nonneg quiet_cost_positive.2.le hΓ)
      (hCurrent.jets hV hPr.le).nn (quiet_spare_pair hb hH hL))
  have hOff (x : ℝ) :
      |evalJet (Lattice.drop U Z) 6 x| ≤ frequency U^6*(p*(quietPartC*Γ)) := by
    have hh := hPart.extra hV hτ 2 ht₂ x
    have h₀ : 0 ≤ quietPartC*Γ := mul_nonneg quietMomentCosts.2.2.le hΓ
    refine hh.trans ((le_of_eq ?_).trans (off_six hU₁ hp h₀ (quiet_spare_pair hb hH hL)))
    unfold frequency
    ring
  have hCurrent₆ : Jets 6 (frequency U) Z (quietZCost*p*Γ) := by
    have hY : quietCurrentC*p*Γ ≤ quietZCost*p*Γ := by
      apply mul_le_mul_of_nonneg_right _ hΓ
      apply mul_le_mul_of_nonneg_right _ hp.le
      unfold quietZCost
      linarith only [quietMomentCosts.2.2.le,quiet_cost_positive.2.le]
    refine ((hCurrent.jets hV hPr.le).weaken
      (hV.le.trans (le_frequency hV.le)) hY).extend ?_
    intro x
    rw [jet_split (U:=U) hPr (hCurrent.plain hV).1]
    exact (abs_add_le ..).trans ((add_le_add (hsix x) (hOff x)).trans_eq (by unfold quietZCost frequency U; ring))
  have hτρ : τ < ρ := by linarith only [hρ,hτ]
  have hd := a.conduct_jets hτ hτρ (quiet_conduct_price hb hH hL) ω
  have hr := recip_real a.strip_a a.start (a.composed_real (Relative.prefix_real ω f K) g.good.real).1
  have hCR : RealSeq (conduct ω u ξ) := hr.times (hr.translated ω)
  have hJ := hd.product hCurrent₆ (hV.le.trans (le_frequency hV.le)) hPr
    ((a.full_coefficient ω).plain hV).1 (hCurrent.plain hV).1 hCR
  rw [conduct_cancel a.start ω (a.chart.plain hV).1 a.strip_a] at hJ
  have hEdge : Jets 6 (frequency U) (edge ω ξ) (quietECost*p*Γ) := by
    change Jets 6 (frequency U) (edge ω ξ) (2^6*(16*(quietZCost*p*Γ))) at hJ
    convert hJ using 1
    unfold quietECost
    ring
  have hStep {n : ℕ} (hn : n ≤ 6) (x : ℝ) :
      |evalJet ξ n (x+ω)-evalJet ξ n x| ≤ frequency U^n*(quietECost*p*Γ) := by
    rw [← evalJet_edge (hChart.plain hV).1 hPr]
    exact hEdge n hn x
  have hv₅ := hChart.project (scaled_pos hV) (multiples U)
  have h₁ : 0 ≤ quietECost*p*Γ := mul_nonneg (mul_nonneg quietFastCosts.2.1.le hp.le) hΓ
  have h₀ := (hv₅.jets hV hPr.le).nn
  have heq : 2*p*(quietECost*p*Γ)+quietChartC*p^2*Γ=quietVCost*p^2*Γ := by
    unfold quietVCost
    ring
  have hfee := (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hp.le) h₁)).trans_eq heq
  refine ⟨ξ,g,(((hv₅.jets hV hPr.le).weaken (hV.le.trans (le_frequency hV.le)) hfee).extend ?_).extend ?_⟩
  · intro x
    have H := full_gain v hPr (hChart.plain hV).1 g.good.real (hStep (by decide : 5 ≤ 6))
      (by rw [hv]; exact hv₅.extra hV hτ 2 ht₂) x
    rw [hv,hpv] at H
    exact H.trans ((component_five hU₁ hp h₁ h₀ (quiet_spare_pair hb hH hL)).trans_eq (by rw [heq]; rfl))
  · intro x
    have H := full_gain v hPr (hChart.plain hV).1 g.good.real (hStep (by decide : 6 ≤ 6))
      (by rw [hv]; exact hv₅.extra hV hτ 3 ht₃) x
    rw [hv,hpv] at H
    exact H.trans ((component_six hU₁ hp h₁ h₀ (quiet_spare_triple hb hH hL)).trans_eq (by rw [heq]; rfl))

end KAM.III.History
