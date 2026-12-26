import KAM.III.ProfileBackground
import KAM.III.ProfileShiftCoefficients
import KAM.III.ProfileRetainedColumnScore
import KAM.III.ProfileRealizationCarrier
import KAM.III.ProfileRealizationMerge

/-! The actual high-profile same-observation lower bound and the complete lower branch. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II Finset Filter
open Wiener (X proj)
open scoped Topology

theorem high_profile_realization_eventually {ω Creg t₀ : ℝ} {hw : Irrational ω}
    (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 Creg r)
    (ht₀ : t₀ ≤ 1) (ht₀' : t₀ ≤ Shell.small 2 Creg r) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ j in atTop, ∀ N : ℕ, N+1 ≤ h.Q j →
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
      let P : ℝ := h.P j
      let Q : ℝ := h.Q j
      let T := clusterBudget P Q t
      C T ≠ W → gain r P Q ((N:ℝ)+1) < C T*Q^(2-r) →
      ∃ f g : X, ‖f‖ ≤ t ∧ ‖g‖ ≤ t ∧ proj N f=proj N g ∧
        2*t*Q^(2-r)*(C T-E*P^(-c₀)) ≤
          4*Real.pi^2*‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨A,F,E,hA,hF,hE,hBg⟩ := true_phase_backgrounds h reg ht₀'
  let Cb := 4*Real.pi^2*1962*Shell.conversion 0*testInverseConstant^2*
    Real.exp (4*Real.pi)*Shell.K 2 Creg r*F
  let Ct := 4*Real.pi^2*realizationConstant
  let Cp := 8+12*(E+4)+12*(126*(1+A)+512)+Cb
  let CA := E+12*E+Cp+Ct
  have hCb : 0 ≤ Cb := by unfold Cb; positivity [(Shell.K_pos 2 reg.positive r).le,(Shell.conversion_pos (p:=0) le_rfl).le]
  have hCt : 0 ≤ Ct := by unfold Ct; positivity [realizationConstant_nonneg]
  have hCp : 0 ≤ Cp := by unfold Cp; positivity
  refine ⟨CA,by unfold CA; positivity,?_⟩
  have hpTop := Flow.p_top h
  have hT₁ := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.7199)).comp hpTop).eventually
    (eventually_ge_atTop (8*(1+A)))
  have hT₂ := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.719)).comp hpTop).eventually
    (eventually_ge_atTop (8:ℝ))
  have hT₃ := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.001)).comp hpTop).eventually
    (eventually_ge_atTop (2:ℝ))
  have hT₄ := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.01)).comp hpTop).eventually
    (eventually_ge_atTop (512:ℝ))
  have hT₅ := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.00002)).comp hpTop).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [hBg,hT₁,hT₂,hT₃,hT₄,hT₅] with j hj hj₁ hj₂ hj₃ hj₄ hj₅
  intro N hN t ht ht₁
  dsimp only
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let T := clusterBudget P Q t
  intro hCW hGain
  change C T ≠ W at hCW
  change gain r P Q ((N:ℝ)+1) < C T*Q^(2-r) at hGain
  change 8*(1+A) ≤ P^(0.7199:ℝ) at hj₁
  change 8 ≤ P^(0.719:ℝ) at hj₂
  change 2 ≤ P^(0.001:ℝ) at hj₃
  change 512 ≤ P^(0.01:ℝ) at hj₄
  change 2 ≤ P^(0.00002:ℝ) at hj₅
  let H := ⌊P^(0.001:ℝ)⌋₊
  let ε := P^(-0.00002:ℝ)
  let ξ := 2*(1+A)*P^(-0.7199:ℝ)
  let δ := 8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden))
  let η := E*P^(-0.0007:ℝ)
  let S := Icc (-(H:ℤ)) (H:ℤ)
  obtain ⟨D₀,L,b,p,G,hD,hLInt,hL,hLc,hLQ,hGproj,hG,hGmass,hPaid,hPayoff,hPhase⟩ :=
    hj N hN t ht ht₁ hCW hGain
  have hP₀ : 0 < h.P j := SparsePairs.den_pos hw _
  have hQ₀ : 0 < h.Q j := SparsePairs.den_pos hw _
  have hp : 0 < P := Nat.cast_pos.mpr hP₀
  have hP : 1 ≤ P := Nat.one_le_cast.mpr hP₀
  have hq : 0 < Q := Nat.cast_pos.mpr hQ₀
  have hpq : P ≤ Q := Nat.cast_le.mpr (den_mono hw (Nat.le_succ _))
  have hL₀ : 0 < L := Nat.cast_pos.mp (hq.trans_le hL)
  have hLN : N < L := hN.trans (Nat.cast_le.mp hL)
  let test : Hidden N := ⟨L,hLN,1,norm_one⟩
  have hGP : proj L G=G := by simpa only [hGproj] using proj_embed hLN.le G
  have hfit := hG.trans (ht₁.trans ht₀')
  have hδ := realization_theta_error h j
  have hδ₁ : δ ≤ 1 := hδ.2.trans (by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv,div_le_one₀ (by positivity)]
    exact hj₄)
  have hξ : 0 ≤ ξ := by unfold ξ; positivity
  have hξ₁ : ξ ≤ 1/4 := by
    unfold ξ
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith only [hj₁]
  have hHP : (H:ℝ)*P ≤ Q/4 := by
    have hH' := Nat.floor_le (show 0≤P^(0.001:ℝ) by positivity)
    have h₁ := mul_le_mul_of_nonneg_right hH' hp.le
    have h₂ := mul_le_mul_of_nonneg_left hj₂ (show 0≤P^(1.001:ℝ) by positivity)
    rw [← Real.rpow_add hp,show (1.001:ℝ)+0.719=1.72 by norm_num] at h₂
    have h₃ : (H:ℝ)*P ≤ P^(1.001:ℝ) := h₁.trans_eq (by
      calc
        _ = P^(0.001:ℝ)*P^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hp]; norm_num)
    have hQlow : P^(1.72:ℝ)/2 ≤ Q := (h.Q_bounds j).1
    linarith only [h₃,h₂,hQlow]
  have hBand : ∀ n ∈ S, (h.Q j:ℤ)+n*(h.P j:ℤ) ∈ centralRows L := by
    refine retained_rows_central hL₀ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hL)]
    have hLe : (L:ℝ)-Q ≤ Q*ξ := by
      change (L:ℝ) ≤ Q*(1+ξ) at hLc
      rw [mul_add,mul_one] at hLc
      linarith only [hLc]
    have H := hLe.trans (mul_le_mul_of_nonneg_left hξ₁ hq.le)
    linarith only [H,hHP,hL]
  have hH : 0 < H := by
    have H' := Nat.lt_floor_add_one (P^(0.001:ℝ))
    change P^(0.001:ℝ)<(H:ℝ)+1 at H'
    exact Nat.cast_pos.mp (by linarith only [H',hj₃] : (0:ℝ)<H)
  have hHcost : 4/(H:ℝ) ≤ 8*P^(-0.001:ℝ) := by
    have H' := Nat.lt_floor_add_one (P^(0.001:ℝ))
    change P^(0.001:ℝ)<(H:ℝ)+1 at H'
    have H'' : P^(0.001:ℝ)/2 ≤ (H:ℝ) := by linarith only [H',hj₃]
    refine (div_le_div_of_nonneg_left (by norm_num) (show 0<P^(0.001:ℝ)/2 by positivity) H'').trans_eq ?_
    rw [Real.rpow_neg hp.le]
    ring
  have hε : 0 < ε := by unfold ε; positivity
  have hε₁ : ε ≤ 1/2 := by
    unfold ε
    rw [Real.rpow_neg hp.le,inv_eq_one_div,div_le_iff₀ (by positivity)]
    linarith only [hj₅]
  have hη : 0 ≤ η := by unfold η; positivity
  have hAxis := History.Loud.full_axis h.data reg hfit
  have hc : Continuous (Shell.realLift (axis ω r 0 G)) :=
    continuous_id.add (Complex.continuous_re.comp (hAxis.mem.continuous_eval le_rfl))
  have hco (n : ℤ) (_ : n ∈ S) : ‖unitCoeff (phaseExp p) (n-b)‖-(η+4*ε) ≤
      ‖carrier (L:ℤ) (axis ω r 0 G) ((h.Q j:ℤ)+n*(h.P j:ℤ))‖ := by
    have hLne : shiftedCarrier (h.P j) (h.Q j) D₀ b ≠ 0 := by rw [← hLInt]; exact_mod_cast hL₀.ne'
    have hph := coefficient_from_shifted_lift hP₀ hD hε hε₁ hη b n p hc hLne (by
      rw [← hLInt,Int.cast_natCast]
      exact hPhase)
    rw [axis_carrier_coeff h.data reg hfit, hLInt]
    exact hph
  have hRatio := carrier_relative_power hq hL hξ (hξ₁.trans (by norm_num)) hLc hδ.1 hδ₁
  have hSlope := (finite_prefix reg hw le_rfl hL₀ hfit hGP).2
  have hSbound : size ((1/32:ℝ)/L) (D (axis ω r 0 G)) ≤ Shell.K 2 Creg r*F*P^(-0.1499:ℝ) :=
    hSlope.trans ((mul_le_mul_of_nonneg_left hGmass (Shell.K_pos 2 reg.positive r).le).trans_eq (by ring))
  have hCb' : 4*Real.pi^2*(1962*Shell.conversion 0*(testInverseConstant*Q)^2*Real.exp (4*Real.pi)*
      (L:ℝ)^(-r)*size ((1/32:ℝ)/L) (D (axis ω r 0 G))) ≤ Q^(2-r)*(Cb*P^(-0.1499:ℝ)) := by
    have hNL := Real.rpow_le_rpow_of_nonpos hq hL (by norm_num [r] : -r ≤ 0)
    have H := mul_le_mul hNL hSbound (size_nonneg _ _) (Real.rpow_nonneg hq.le _)
    calc
      _ ≤ 4*Real.pi^2*(1962*Shell.conversion 0*(testInverseConstant*Q)^2*Real.exp (4*Real.pi)*
          (Q^(-r)*(Shell.K 2 Creg r*F*P^(-0.1499:ℝ)))) := by
        have H := mul_le_mul_of_nonneg_left H (show
          0 ≤ 4*Real.pi^2*(1962*Shell.conversion 0*(testInverseConstant*Q)^2*Real.exp (4*Real.pi)) by
            positivity [(Shell.conversion_pos (p:=0) le_rfl).le])
        nlinarith only [H]
      _ = _ := by
        unfold Cb
        rw [show (testInverseConstant*Q)^2= testInverseConstant^2*Q^2 by ring,
          show Q^(2-r)=Q^2*Q^(-r) by rw [← Real.rpow_two Q,← Real.rpow_add hq,sub_eq_add_neg]]
        ring
  have hErr₁ : 0 ≤ 63*ξ+δ := add_nonneg (mul_nonneg (by norm_num) hξ) hδ.1
  have hColumn := retained_column_score h j reg test hLQ G hfit hGP p b hH
    (add_nonneg hη (by positivity)) hErr₁ (by positivity) hBand hco hδ₁ hRatio hCb'
  have hColErr : 4/(H:ℝ)+12*(η+4*ε)+12*(63*ξ+δ)+Cb*P^(-0.1499:ℝ) ≤ Cp*P^(-c₀) := by
    have hw (v : ℝ) (hv : v ≤ -c₀) : P^v ≤ P^(-c₀) := Real.rpow_le_rpow_of_exponent_le hP hv
    have H₁ := hHcost.trans (mul_le_mul_of_nonneg_left (hw _ (by norm_num [c₀])) (by norm_num))
    have H₂ := mul_le_mul_of_nonneg_left (hw (-0.0007) (by norm_num [c₀])) hE
    have H₃ := hw (-0.00002) (by norm_num [c₀])
    have H₄ := mul_le_mul_of_nonneg_left (hw (-0.7199) (by norm_num [c₀]))
      (show 0≤2*(1+A) by positivity)
    have H₅ := hδ.2.trans (mul_le_mul_of_nonneg_left (hw _ (by norm_num [c₀])) (by norm_num))
    have H₆ := mul_le_mul_of_nonneg_left (hw (-0.1499) (by norm_num [c₀])) hCb
    unfold η ε ξ Cp
    nlinarith only [H₁,H₂,H₃,H₄,H₅,H₆]
  have hNorm : Q^(2-r)*(B b p-Cp*P^(-c₀)) ≤ 4*Real.pi^2*‖Hidden.v ω r 0 G test‖ :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hColErr _) (by positivity)).trans hColumn
  obtain ⟨f,g,hf,hg,hfg,hgap⟩ := high_realization_gap h reg j N ht (ht₁.trans ht₀') test hL hLQ
    G hG hGproj p b (by positivity) (by positivity) (by positivity) hPaid hPayoff hNorm
  have hw (v : ℝ) (hv : v ≤ -c₀) : P^v ≤ P^(-c₀) := Real.rpow_le_rpow_of_exponent_le hP hv
  have hTestErr : Ct*t*Q^(3-r) ≤ Ct*P^(-c₀) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity : 0≤Q^(3-r))
      (ht₁.trans ht₀)).trans ?_) hCt
    exact (Real.rpow_le_rpow_of_nonpos hp hpq (by norm_num [r])).trans (hw _ (by norm_num [r,c₀]))
  have hAll : E*P^(-0.00003:ℝ)+12*(E*P^(-0.0048:ℝ))+Cp*P^(-c₀)+Ct*t*Q^(3-r) ≤ CA*P^(-c₀) := by
    have H₁ := mul_le_mul_of_nonneg_left (hw (-0.00003) (by norm_num [c₀])) hE
    have H₂ := mul_le_mul_of_nonneg_left (hw (-0.0048) (by norm_num [c₀])) hE
    unfold CA
    linarith only [H₁,H₂,hTestErr]
  exact ⟨f,g,hf,hg,hfg,((mul_le_mul_of_nonneg_left (sub_le_sub_left hAll _)
    (show 0≤2*t*Q^(2-r) by positivity))).trans hgap⟩

theorem physical_cluster_realization {ω Creg t₀ : ℝ} {hw : Irrational ω}
    (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 Creg r)
    (ht₀ : t₀ ≤ 1) (ht₀' : t₀ ≤ Shell.small 2 Creg r) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ j in atTop, ∀ N : ℕ, h.P j ≤ N+1 → N+1 ≤ h.Q j →
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
      let P : ℝ := h.P j
      let Q : ℝ := h.Q j
      let T := clusterBudget P Q t
      ∃ f g : X, ‖f‖ ≤ t ∧ ‖g‖ ≤ t ∧ proj N f=proj N g ∧
        2*(t*clusterLambda P Q N (C T))*(1-E*clusterNonlinearError P N) ≤
          4*Real.pi^2*‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨A,hA,hHigh⟩ := high_profile_realization_eventually h reg ht₀ ht₀'
  refine merge_physical_realization h reg ht₀ ht₀' hA ?_
  filter_upwards [hHigh] with j hj
  intro N _ hN t ht ht₁
  exact hj N hN t ht ht₁

end KAM.III.Profile
