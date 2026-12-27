import KAM.Supplement.WideShiftWitness
import KAM.Supplement.WideShiftBackground
import KAM.Supplement.WideShiftLimits
import KAM.Supplement.ShiftThreshold
import KAM.Supplement.RiskPair

/-! Logarithmic real-force tests uniformly to a fixed fraction of the bandwidth deficit. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III KAM.III.Profile Filter Set
open Wiener (X proj)
open scoped Topology

set_option maxHeartbeats 1200000 in
theorem wide_shift_fixed_offset_lower {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (b : ℤ) (p : Phase) {d : ℕ} (hd : 0 < d) (hp : degree d p) {z : ℝ} (hz : z < B b p) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ j in atTop, ∀ s : ℕ, 0 < s →
      (s:ℝ) ≤ c*rad (h.P j)*(h.P j:ℝ) →
      ∃ f g D : X, early (h.P j) ((h.P j-s)*d) D ∧
        Sparse ⌈K*Real.log (h.P j)⌉₊ D ∧ ‖f‖ ≤ rad (h.P j) ∧ ‖g‖ ≤ rad (h.P j) ∧
        proj (cut (h.P j)) f=D ∧ proj (cut (h.P j)) g=D ∧
        2*scale (h.P j) (h.Q j)*z ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨C,_,hsmall,hreg⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) h.γ_pos r
  let reg := hreg h.data
  let Δ := B b p-z
  have hΔ : 0 < Δ := sub_pos.mpr hz
  let κ := min (1:ℝ) (Δ/100)
  have hκ : 0 < κ := lt_min zero_lt_one (by positivity)
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκ₂ : κ ≤ Δ/100 := min_le_right _ _
  obtain ⟨H,hH⟩ := exists_nat_gt (16/Δ)
  have hH₀ : 0 < H := Nat.cast_pos.mp ((show 0 < 16/Δ by positivity).trans hH)
  have hHFee : 4/(H:ℝ) < Δ/4 := (div_lt_iff₀ (Nat.cast_pos.mpr hH₀)).mpr (by
    nlinarith only [(div_lt_iff₀ hΔ).mp hH])
  obtain ⟨ε,hε,hε',hεFee⟩ := wide_shift_small_collar h.H p (show 0 < Δ/4 by positivity)
  obtain ⟨K₀,B₀,hK₀,hB₀,hBg⟩ := wide_shift_log_background h.data reg hε (hε'.trans (by norm_num))
  let c := κ/(16*(1+B₀))
  let K := K₀+d
  have hc : 0 < c := by unfold c; positivity
  have hK : 0 < K := by unfold K; positivity
  have hcκ : 4*B₀*c ≤ κ/4 := by
    unfold c
    apply (le_div_iff₀ (show 0<(4:ℝ) by norm_num)).mpr
    field_simp [show 0 < 1+B₀ by positivity |>.ne']
    nlinarith only [hκ.le]
  have hc₁ : 4*c ≤ 1/4 := by
    unfold c
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [hκ₁,hB₀.le]
  refine ⟨c,K,hc,hK,?_⟩
  let P (j : ℕ) : ℝ := h.P j
  let Q (j : ℕ) : ℝ := h.Q j
  let t (j : ℕ) := rad (h.P j)
  let E (j : ℕ) := B₀*((P j)^(-10:ℝ)+t j*(P j)^(-4:ℝ))
  let ξb (j : ℕ) := |(b:ℝ)| *(P j/Q j)
  let ξ (j : ℕ) := ξb j+2*c*t j+(Q j)⁻¹/2
  let δ (j : ℕ) := 8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden))
  let τ (j : ℕ) := 2*Real.pi*(P j)^r/(Q j/2)^3*p.cost
  have htlim := wide_shift_rad_zero h
  have hξblim : Tendsto ξb atTop (𝓝 0) := by
    simpa only [mul_zero] using (wide_shift_p_over_q h).const_mul |(b:ℝ)|
  have hξlim : Tendsto ξ atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div,add_zero] using
      ((hξblim.add (htlim.const_mul (2*c))).add ((wide_shift_q_inverse h).div_const 2))
  have hRet : Tendsto (fun j => (H:ℝ)*(P j/Q j)+ξ j) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using ((wide_shift_p_over_q h).const_mul (H:ℝ)).add hξlim
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have he := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.01)).comp h.p_top).const_mul 512
    rw [mul_zero] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun j => (wide_realization_theta_error h j).1) (fun j => (wide_realization_theta_error h j).2)
  have hTestLim : Tendsto (fun j => wide_shiftTestConstant h.H*(Q j)^(3-r)) atTop (𝓝 0) := by
    have he := ((tendsto_rpow_neg_atTop (show 0 < r-3 by norm_num [r])).comp (wide_shift_q_top h)).const_mul (wide_shiftTestConstant h.H)
    simpa only [mul_zero,neg_sub,Function.comp_def,Q] using he
  have hTargetLim : Tendsto (fun j => 12*wide_shiftPhaseFee h.H C (P j) (Q j) (t j) (E j) (2*ε) d p+
      12*(63*ξ j+δ j)+wide_shiftSlopeConstant h.H C*t j+wide_shiftTestConstant h.H*(Q j)^(3-r)) atTop
      (𝓝 (12*wide_shiftCollarFee h.H (2*ε) p)) := by
    simpa only [mul_zero,add_zero] using
      (((((wide_shift_fee_limit h hB₀.le (2*ε) d p).const_mul 12).add
        (((hξlim.const_mul 63).add hδlim).const_mul 12)).add (htlim.const_mul (wide_shiftSlopeConstant h.H C))).add hTestLim)
  have hTargetLate := hTargetLim.eventually (eventually_lt_nhds (show 12*wide_shiftCollarFee h.H (2*ε) p < Δ-4/(H:ℝ)-12*κ by
    linarith only [hεFee,hHFee,hκ₂,hΔ]))
  have hBudgetLim : Tendsto (fun j => B₀*((Q j)⁻¹/t j)+τ j/t j) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((wide_shift_q_rad_inverse h).const_mul B₀).add (wide_shift_phase_cost_top h p)
  have hOffsetLim : Tendsto (fun j => (2*(d:ℝ)*c)*t j) atTop (𝓝 0) := by
    simpa only [mul_zero] using htlim.const_mul (2*(d:ℝ)*c)
  have hLogLim : Tendsto (fun j => K₀*(Real.log (P j)/P j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (wide_shift_log_over_p h).const_mul K₀
  have hCutLim : Tendsto (fun j => (d+1:ℝ)*(P j/(crossoverK (P j):ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (wide_shift_p_over_cut h).const_mul (d+1:ℝ)
  have hLate := h.p_top.eventually hBg
  have hQHalf := (wide_shift_cut_over_q h).eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [hLate,hTargetLate,h.crossover_bracket,hQHalf,
    htlim.eventually (eventually_lt_nhds hsmall),htlim.eventually (eventually_lt_nhds zero_lt_one),
    hRet.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4)),
    hδlim.eventually (eventually_lt_nhds zero_lt_one),
    hBudgetLim.eventually (eventually_lt_nhds (show 0<κ/2 by positivity)),
    (wide_shift_q_rad_inverse h).eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)),
    hOffsetLim.eventually (eventually_lt_nhds zero_lt_one),
    hLogLim.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)),
    hCutLim.eventually (eventually_lt_nhds zero_lt_one),
    h.p_top.eventually (eventually_ge_atTop (Real.exp 1))] with j hBg' hFee hBracket hkQ hFit ht₁
      hRet' hδ₁ hPay hInv hOffset hLog hCut hExp
  intro s hs hsUp
  have hp₀ : 0 < P j := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hq₀ : 0 < Q j := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have ht₀ : 0 < t j := Real.rpow_pos_of_pos hp₀ _
  have hξ₀ : 0 ≤ ξ j := by unfold ξ ξb; positivity
  have hξ₁ : ξ j ≤ 1/4 := (le_add_of_nonneg_left (show 0 ≤ (H:ℝ)*(P j/Q j) by positivity)).trans hRet'.le
  have hRatio : (s:ℝ)/P j ≤ c*t j := (div_le_iff₀ hp₀).mpr hsUp
  have hDem : (d:ℝ)*(s:ℝ) < P j/2 := by
    have hh := mul_le_mul_of_nonneg_left hsUp (Nat.cast_nonneg (α:=ℝ) d)
    have he := mul_lt_mul_of_pos_right hOffset hp₀
    nlinarith only [hh,he]
  have hsHalf : (s:ℝ) < P j/2 := (le_mul_of_one_le_left (Nat.cast_nonneg s) (Nat.one_le_cast.mpr hd)).trans_lt hDem
  have hsP : s < h.P j := Nat.cast_lt.mp (hsHalf.trans (half_lt_self hp₀))
  have hdsP : d*s < h.P j := by
    have hh : (d:ℝ)*(s:ℝ) < (h.P j:ℝ) := hDem.trans (half_lt_self hp₀)
    exact_mod_cast hh
  have hGeo : |(b:ℝ)| *(P j)/(Q j)+2*((s:ℝ)/P j)+1/(2*(Q j)) ≤ ξ j := by
    unfold ξ ξb
    have hh := mul_le_mul_of_nonneg_left hRatio (by norm_num : (0:ℝ)≤2)
    have he : 1/(2*Q j)=(Q j)⁻¹/2 := by ring
    rw [mul_div_assoc,he]
    linarith only [hh]
  have hGeo' : |(b:ℝ)| *(P j)/(Q j) ≤ 1 := by
    have hh : ξb j ≤ ξ j := by
      unfold ξ
      exact (le_add_of_nonneg_right (by positivity : 0≤2*c*t j)).trans
        (le_add_of_nonneg_right (by positivity : 0≤(Q j)⁻¹/2))
    rw [mul_div_assoc]
    exact hh.trans (hξ₁.trans (by norm_num))
  let J := shiftTarget (h.P j) (h.Q j) b
  let L := shiftCarrier (h.P j) J s
  let ampl := shiftAmplitude (h.P j) J s
  obtain ⟨hClose,hL,hLQ,hAmpl⟩ := shift_carrier_window (Nat.cast_pos.mp hp₀) (Nat.cast_pos.mp hq₀) b s
    hGeo' hGeo (hξ₁.trans (by norm_num))
  have hAmpl' : |ampl|/t j ≤ 4*c+(Q j)⁻¹/t j := by
    apply (div_le_iff₀ ht₀).mpr
    refine hAmpl.trans ((add_le_add (mul_le_mul_of_nonneg_left hRatio (by norm_num : (0:ℝ)≤4)) le_rfl).trans_eq ?_)
    change 4*(c*t j)+(Q j)⁻¹=(4*c+(Q j)⁻¹/t j)*t j
    rw [add_mul,div_mul_cancel₀ _ ht₀.ne']
    ring
  have hAmplFit : |ampl| ≤ t j := (div_le_one₀ ht₀).mp (hAmpl'.trans (by linarith only [hc₁,hInv]))
  obtain ⟨G,M,hM,hGM,hGC,_,hGnear⟩ := hBg' hAmplFit
  have hMhalf : (M:ℝ) < P j/2 := hM.trans_lt (by
    have hh := (div_lt_iff₀ hp₀).mp (by simpa only [← mul_div_assoc] using hLog : K₀*Real.log (P j)/P j < 1/2)
    linarith only [hh])
  have hMP : M < h.P j := Nat.cast_lt.mp (hMhalf.trans (half_lt_self hp₀))
  have hMD : M ≤ h.P j-s := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_sub hsP.le]
    change (M:ℝ) ≤ P j-(s:ℝ)
    linarith only [hMhalf,hsHalf]
  let S := h.P j*d
  have hMS : M ≤ S := (Nat.le_of_lt hMP).trans (by simpa [S] using Nat.mul_le_mul_left (h.P j) hd)
  have hSN : S ≤ cut (h.P j) := by
    have hk₀ : 0 < crossoverK (P j) := (Nat.cast_pos.mp hp₀).trans_le hBracket.1
    have hKreal : 0 < (crossoverK (P j):ℝ) := Nat.cast_pos.mpr hk₀
    have hh := (div_lt_iff₀ hKreal).mp (by simpa only [← mul_div_assoc] using hCut :
      (d+1:ℝ)*P j/(crossoverK (P j):ℝ)<1)
    have hSlt : S < crossoverK (P j) := by
      have he : (d:ℝ)*P j < (crossoverK (P j):ℝ) := by nlinarith only [hh,hp₀]
      have he' : (h.P j:ℝ)*(d:ℝ) < (crossoverK (h.P j):ℝ) := by simpa only [P,mul_comm] using he
      change h.P j*d < crossoverK (h.P j)
      exact_mod_cast he'
    exact Nat.le_sub_one_of_lt hSlt
  have hSQ : S ≤ h.Q j := hSN.trans ((Nat.sub_le _ _).trans hBracket.2)
  have hNL : (cut (h.P j):ℝ)<(L:ℝ) := by
    have hh := (div_lt_iff₀ hq₀).mp hkQ
    have he : (cut (h.P j):ℝ) ≤ (crossoverK (P j):ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    linarith only [hh,he,hL]
  have hScale : (L:ℝ) ≤ Q j*(1+ξ j) := by
    have hh := (le_abs_self ((L:ℝ)-Q j)).trans hClose
    rw [mul_add,mul_one]
    linarith only [hh]
  have hBand : (H:ℝ)*P j+|(L:ℝ)-Q j| ≤ (L:ℝ)/2 := by
    have hh := mul_le_mul_of_nonneg_left hRet'.le hq₀.le
    rw [mul_add,← mul_assoc,show (Q j)*(H:ℝ)*(P j/Q j)=(H:ℝ)*P j by field_simp] at hh
    linarith only [hh,hL,hClose]
  have hPaid : (‖G‖+τ j)/t j ≤ κ := by
    have hh := div_le_div_of_nonneg_right hGC ht₀.le
    rw [mul_div_assoc] at hh
    have he := mul_le_mul_of_nonneg_left hAmpl' hB₀.le
    rw [add_div]
    nlinarith only [hh,he,hPay,hcκ,hκ]
  have hNear (x : ℝ) (hx : Int.fract x ∈ Icc (2*ε) (1-2*ε)) :
      |Shell.realLift (axis ω r 0 G) x-shiftAffine ampl x| ≤ E j :=
    (hGnear x hx).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hAmplFit (Real.rpow_nonneg hp₀.le _))) hB₀.le)
  have hErr : err ω (h.P j:ℤ) ≤ (Q j)⁻¹ := by
    have hPair := History.PairError_left (CF.pair hw (h.index j+1))
    exact ((round_le (P j*ω) (CF.num hw (h.index j+1))).trans hPair.le).trans_eq (one_div _)
  have hCost : (M+d:ℝ) ≤ K*Real.log (P j) := by
    have hLog₁ : 1 ≤ Real.log (P j) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) hExp
    unfold K
    nlinarith only [hM,mul_le_mul_of_nonneg_left hLog₁ (Nat.cast_nonneg (α:=ℝ) d)]
  have hBoundM : M ≤ (h.P j-s)*d := hMD.trans (by simpa using Nat.mul_le_mul_left (h.P j-s) hd)
  obtain ⟨f,g,D,hD,hSparse,hf,hg,hfp,hgp,hGap⟩ := wide_shift_band_witness h j reg
    (Nat.mul_pos (Nat.cast_pos.mp hp₀) hd) hSQ hSN le_rfl hsP hs hdsP b p hp hH₀ hGM hMS hMP hBoundM le_rfl
    ht₀ ht₁.le hFit.le hκ₁ hPaid (show 0<2*ε by positivity) (by linarith only [hε'])
    (show 0≤E j by unfold E; positivity) hξ₀ (hξ₁.trans (by norm_num)) hErr hδ₁.le
    (target:=z) (by unfold Δ at hFee; linarith only [hFee]) hNL hL hLQ hScale hBand hNear
  obtain ⟨A,hA,hCover⟩ := hSparse
  have hCount : M+d ≤ ⌈K*Real.log (h.P j)⌉₊ := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_add]
    exact hCost.trans (Nat.le_ceil _)
  exact ⟨f,g,D,hD,⟨A,hA.trans hCount,hCover⟩,hf,hg,hfp,hgp,hGap⟩

theorem wide_shift_offset_littleo_lower {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (b : ℤ) (p : Phase) {d : ℕ} (hd : 0 < d) (hp : degree d p) {z : ℝ} (hz : z < B b p)
    (s : ℕ → ℕ) (hs : ∀ᶠ j in atTop, 0 < s j)
    (hsmall : Tendsto (fun j => (s j:ℝ)/(rad (h.P j)*(h.P j:ℝ))) atTop (𝓝 0)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∃ f g D : X, early (h.P j) ((h.P j-s j)*d) D ∧
        Sparse ⌈K*Real.log (h.P j)⌉₊ D ∧ ‖f‖ ≤ rad (h.P j) ∧ ‖g‖ ≤ rad (h.P j) ∧
        proj (cut (h.P j)) f=D ∧ proj (cut (h.P j)) g=D ∧
        2*scale (h.P j) (h.Q j)*z ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨c,K,hc,hK,hLate⟩ := wide_shift_fixed_offset_lower h b p hd hp hz
  refine ⟨K,hK,?_⟩
  filter_upwards [hLate,hs,hsmall.eventually (eventually_lt_nhds hc)] with j hj hsj hsc
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have ht : 0 < rad (h.P j) := Real.rpow_pos_of_pos hp _
  have hb := (div_le_iff₀ (mul_pos ht hp)).mp hsc.le
  exact hj (s j) hsj (hb.trans_eq (by ring))

theorem wide_shift_fixed_band_lower {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (b : ℤ) (p : Phase) {d : ℕ} (hd : 0 < d) (hp : degree d p) {z : ℝ} (hz : z < B b p) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ j in atTop, ∀ m : ℕ,
      (d:ℝ)*(h.P j:ℝ)-(m:ℝ) ≤ c*rad (h.P j)*(h.P j:ℝ) →
      ∃ f g D : X, early (h.P j) m D ∧ Sparse ⌈K*Real.log (h.P j)⌉₊ D ∧
        ‖f‖ ≤ rad (h.P j) ∧ ‖g‖ ≤ rad (h.P j) ∧
        proj (cut (h.P j)) f=D ∧ proj (cut (h.P j)) g=D ∧
        2*scale (h.P j) (h.Q j)*z ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨c,K,hc,hK,hLate⟩ := wide_shift_fixed_offset_lower h b p hd hp hz
  let cBand := (d:ℝ)*c/2
  have hBand : 0 < cBand := by unfold cBand; positivity
  refine ⟨cBand,K,hBand,hK,?_⟩
  have ht := wide_shift_t_mul_p_top h
  have ht₀ := wide_shift_rad_zero h
  filter_upwards [hLate,ht.eventually (eventually_ge_atTop (2/c)),
    ht₀.eventually (eventually_lt_nhds (inv_pos.mpr hc))] with j hj hScale hRad
  intro m hm
  let P : ℝ := h.P j
  let t := rad (h.P j)
  let s := shiftWidth d (h.P j) m
  have hp : 0 < P := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have ht₀ : 0 < t := Real.rpow_pos_of_pos hp _
  have hU : 0 ≤ c*t*P/2 := by positivity
  have hU₁ : 1 ≤ c*t*P/2 := by
    have hh := (div_le_iff₀ hc).mp hScale
    change 2 ≤ (t*P)*c at hh
    nlinarith only [hh]
  have he : (d:ℝ)*P-m ≤ (d:ℝ)*(c*t*P/2) := by
    unfold cBand at hm
    convert hm using 1
    ring
  have hs : (s:ℝ) ≤ c*t*P := by
    have hh := shiftWidth_bound hd hU he
    change (s:ℝ) ≤ 1+c*t*P/2 at hh
    linarith only [hh,hU₁]
  have hsP : s ≤ h.P j := by
    have hct : c*t ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left hRad.le hc.le
      change c*t ≤ c*c⁻¹ at hh
      rwa [mul_inv_cancel₀ hc.ne'] at hh
    exact Nat.cast_le.mp (hs.trans (mul_le_of_le_one_left hp.le hct))
  have hDegree := shiftWidth_degree hd hsP
  obtain ⟨f,g,D,hD,hSparse,hf,hg,hfp,hgp,hGap⟩ := hj s (shiftWidth_pos d (h.P j) m) hs
  exact ⟨f,g,D,⟨shift_band_mono (by simpa only [Nat.mul_comm] using hDegree) hD.1,hD.2⟩,
    hSparse,hf,hg,hfp,hgp,hGap⟩

theorem wide_shift_Zd_lower {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    {d : ℕ} (hd : 0 < d) {z : ℝ} (hz : z < Zd d) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ j in atTop, ∀ m : ℕ,
      (d:ℝ)*(h.P j:ℝ)-(m:ℝ) ≤ c*rad (h.P j)*(h.P j:ℝ) →
      ∃ f g D : X, early (h.P j) m D ∧ Sparse ⌈K*Real.log (h.P j)⌉₊ D ∧
        ‖f‖ ≤ rad (h.P j) ∧ ‖g‖ ≤ rad (h.P j) ∧
        proj (cut (h.P j)) f=D ∧ proj (cut (h.P j)) g=D ∧
        2*scale (h.P j) (h.Q j)*z ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨x,⟨b,p,hp,rfl⟩,hx⟩ := (lt_csSup_iff (Zd_candidates_bdd d) (Zd_candidates_nonempty d)).mp hz
  exact wide_shift_fixed_band_lower h b p hd hp hx

theorem wide_shift_Zd_band_littleo_lower {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    {d : ℕ} (hd : 0 < d) {z : ℝ} (hz : z < Zd d) (m : ℕ → ℕ)
    (hsmall : Tendsto (fun j => max ((d:ℝ)*(h.P j:ℝ)-(m j:ℝ)) 0/(rad (h.P j)*(h.P j:ℝ))) atTop (𝓝 0)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∃ f g D : X, early (h.P j) (m j) D ∧ Sparse ⌈K*Real.log (h.P j)⌉₊ D ∧
        ‖f‖ ≤ rad (h.P j) ∧ ‖g‖ ≤ rad (h.P j) ∧
        proj (cut (h.P j)) f=D ∧ proj (cut (h.P j)) g=D ∧
        2*scale (h.P j) (h.Q j)*z ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨c,K,hc,hK,hLate⟩ := wide_shift_Zd_lower h hd hz
  refine ⟨K,hK,?_⟩
  filter_upwards [hLate,hsmall.eventually (eventually_lt_nhds hc)] with j hj hm
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have ht : 0 < rad (h.P j) := Real.rpow_pos_of_pos hp _
  have hb := (div_le_iff₀ (mul_pos ht hp)).mp hm.le
  exact hj (m j) ((le_max_left _ _).trans (hb.trans_eq (by ring)))

theorem wide_shift_below_first_resonance {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    {z : ℝ} (hz : z < Zd 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∃ f g D : X, early (h.P j) (h.P j-1) D ∧ Sparse ⌈K*Real.log (h.P j)⌉₊ D ∧
        ‖f‖ ≤ rad (h.P j) ∧ ‖g‖ ≤ rad (h.P j) ∧
        proj (cut (h.P j)) f=D ∧ proj (cut (h.P j)) g=D ∧
        2*scale (h.P j) (h.Q j)*z ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨c,K,hc,hK,hLate⟩ := wide_shift_Zd_lower h Nat.zero_lt_one hz
  refine ⟨K,hK,?_⟩
  filter_upwards [hLate,(wide_shift_t_mul_p_top h).eventually (eventually_ge_atTop c⁻¹)] with j hj hb
  have hP : 0 < h.P j := ReadyPairs.den_pos hw _
  have hA := mul_le_mul_of_nonneg_left hb hc.le
  rw [mul_inv_cancel₀ hc.ne'] at hA
  apply hj (h.P j-1)
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hP.ne')]
  simp only [Nat.cast_one,one_mul,sub_sub_cancel]
  exact hA.trans_eq (by ring)

theorem wide_shift_Zd_early_pairGap_eventually {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    {d : ℕ} (hd : 0 < d) {z : ℝ} (hz : z < Zd d) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ j in atTop, ∀ m : ℕ,
      (d:ℝ)*(h.P j:ℝ)-(m:ℝ) ≤ c*rad (h.P j)*(h.P j:ℝ) →
      ∀ ok : X → Prop, (∀ G : X, early (h.P j) m G → Sparse ⌈K*Real.log (h.P j)⌉₊ G → ok G) →
      pairGap ω (h.P j) (h.Q j) ok z := by
  obtain ⟨c,K,hc,hK,hLate⟩ := wide_shift_Zd_lower h hd hz
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [hLate] with j hj
  intro m hm ok hok
  obtain ⟨f,g,D,hD,hS,hf,hg,hfp,hgp,hGap⟩ := hj m hm
  exact ⟨D,f,g,hok D hD hS,hf,hg,hfp,hgp,hGap⟩

end KAM.Supplement
