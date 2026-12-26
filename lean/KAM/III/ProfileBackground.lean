import KAM.III.ProfilePhysicalScale
import KAM.III.ProfilePastDenominator
import KAM.III.ProfilePreliminaryForce
import KAM.III.ProfileRealizationObserve
import KAM.III.ProfileRealizationChoice

/-! The observed, paid phase backgrounds at the actual sparse pairs. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II Filter
open Wiener (X proj)
open scoped Topology

theorem true_phase_backgrounds {ω Creg t₀ : ℝ} {hw : Irrational ω}
    (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 Creg r) (ht₀' : t₀ ≤ Shell.small 2 Creg r) :
    ∃ A F E : ℝ, 0 ≤ A ∧ 0 ≤ F ∧ 0 ≤ E ∧ ∀ᶠ j in atTop, ∀ N : ℕ, N+1 ≤ h.Q j →
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
      let P : ℝ := h.P j
      let Q : ℝ := h.Q j
      let T := clusterBudget P Q t
      C T ≠ W → gain r P Q ((N:ℝ)+1) < C T*Q^(2-r) →
      ∃ (D L : ℕ) (b : ℤ) (p : Phase) (G : X),
        0 < D ∧ (L:ℤ)=shiftedCarrier (h.P j) (h.Q j) D b ∧ Q ≤ L ∧
        (L:ℝ) ≤ Q*(1+2*(1+A)*P^(-0.7199:ℝ)) ∧ (L:ℝ) ≤ 2*Q ∧
        proj N G=G ∧ ‖G‖ ≤ t ∧ ‖G‖ ≤ F*P^(-0.1499:ℝ) ∧
        ‖G‖/t ≤ 2*Real.pi*p.cost/T+E*P^(-0.0048:ℝ) ∧
        C T-E*P^(-0.00003:ℝ) ≤ (1-2*Real.pi*p.cost/T)*B b p ∧
        ∀ x : ℝ,
          |2*Real.pi*(L:ℝ)*(Shell.realLift (axis ω r 0 G) x-
            (x+testDisplacement (P^(-0.00002:ℝ)) (h.P j) (h.Q j) D b x))-
              p.val (P*x)| ≤ E*P^(-0.0007:ℝ) := by
  obtain ⟨A,E₀,hA,hE₀,hChoice⟩ := test_profile_eventually
  let B₀ := 8*A+2
  have hB₀ : 0 ≤ B₀ := by unfold B₀; positivity
  obtain ⟨R,hR,hForce⟩ := preliminary_force_eventually hB₀
  let F := phaseInputConstant A R
  let Epay := 8*R/onset
  let Epre := Window.stripFactor r 0 1*((128*Real.pi)^2+1)*R
  let K₀ := Shell.K 2 Creg r*F
  let C₁ := testInverseConstant^2*(Real.exp (4*Real.pi)*(2*Real.pi))
  let C₂ := (A+3)*Epre+(A+3)*B₀/2+240*(A+3)*C₁*A+K₀/128
  let Ephase := 8*Real.pi*Epre+4*Real.pi*C₁*A*(1960*K₀+120*C₂)
  let E := E₀+Epay+Ephase
  have hF : 0 ≤ F := by unfold F phaseInputConstant; positivity
  have hEpay : 0 ≤ Epay := by unfold Epay; positivity [onset_pos]
  have hEpre : 0 ≤ Epre := by
    unfold Epre
    positivity [(Window.stripFactor_pos h.data).le]
  have hK₀ : 0 ≤ K₀ := mul_nonneg (Shell.K_pos 2 reg.positive r).le hF
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have hC₂ : 0 ≤ C₂ := by unfold C₂; positivity
  have hEphase : 0 ≤ Ephase := by unfold Ephase; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨A,F,E,hA.le,hF,hE,?_⟩
  have hpTop := Flow.p_top h
  have hPast := eventually_atTop.mp (realization_past_denominator h)
  obtain ⟨j₀,hPast⟩ := hPast
  have hLarg := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.7199)).comp hpTop).eventually
    (eventually_ge_atTop (2*(1+A)))
  have hSBound := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.7199)).comp hpTop).eventually
    (eventually_ge_atTop (A+3))
  have hPay := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.0048)).comp hpTop).eventually
    (eventually_ge_atTop (2*Epay))
  have hSmallLimit : Tendsto (fun j => F*(h.P j:ℝ)^(-0.1499:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      (Filter.Tendsto.const_mul F
        ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.1499)).comp hpTop))
  have hSmall := hSmallLimit.eventually (eventually_lt_nhds (Shell.small_pos 2 reg.positive r))
  filter_upwards [hpTop.eventually hChoice,hpTop.eventually hForce,hpTop.eventually (high_profile_observation hA.le),
    eventually_ge_atTop (j₀+1),hLarg,hSBound,hPay,hSmall] with j hjChoice hjForce hjObs hjPast hjL hjS hjPay hjSmall
  intro N hN t ht ht₁
  dsimp only
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let T := clusterBudget P Q t
  intro hCW hGain
  change C T ≠ W at hCW
  change gain r P Q ((N:ℝ)+1) < C T*Q^(2-r) at hGain
  have hP₀ : 0 < h.P j := SparsePairs.den_pos hw _
  have hQ₀ : 0 < h.Q j := SparsePairs.den_pos hw _
  have hp : 0 < P := Nat.cast_pos.mpr hP₀
  have hP : 1 ≤ P := Nat.one_le_cast.mpr hP₀
  have hq : 0 < Q := Nat.cast_pos.mpr hQ₀
  obtain ⟨hQ,hQ'⟩ := h.Q_bounds j
  have hT : 0 < T := by unfold T clusterBudget; positivity
  have hjP := hPast (j-1) (by omega)
  rw [show j-1+1=j by omega] at hjP
  obtain ⟨i,_,_,hi,hi',hid⟩ := hjP
  let D := CF.den hw i
  have hD : 0 < D := SparsePairs.den_pos hw _
  obtain ⟨b,p,hb,hz,hdeg,hprice,hpayoff⟩ := hjChoice T hT
  let L₀ := shiftedCarrier (h.P j) (h.Q j) D b
  let L := L₀.toNat
  let a := -(testShift (h.P j) D b:ℝ)/(L₀:ℝ)
  let ε := P^(-0.00002:ℝ)
  let M := ⌊P^(0.8:ℝ)⌋₊
  let S := ⌈(A+2)*P^(1.0001:ℝ)⌉₊
  let D₁ := ⌊A*P^(0.0001:ℝ)⌋₊
  obtain ⟨hL₀,hLE,ha⟩ := carrier_scale hA.le hP hQ hi hi' hb
  have hLInt : (L:ℤ)=L₀ := Int.toNat_of_nonneg (by exact_mod_cast hq.le.trans hL₀)
  have hLReal : (L:ℝ)=(L₀:ℝ) := by exact_mod_cast hLInt
  have hL : Q ≤ (L:ℝ) := by rw [hLReal]; exact hL₀
  have hL' : (L:ℝ)≤Q*(1+2*(1+A)*P^(-0.7199:ℝ)) := by rw [hLReal]; exact hLE
  have hLPos : 0 < (L:ℝ) := hq.trans_le hL
  have hx : 2*(1+A)*P^(-0.7199:ℝ) ≤ 1 := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv,div_le_one₀ (by positivity)]
    exact hjL
  have hLQ : (L:ℝ) ≤ 2*Q := hL'.trans (by linarith only [mul_le_mul_of_nonneg_left hx hq.le])
  obtain ⟨F₀,hF₀,hTail,hFE⟩ := hjForce (CF.num hw i) a hi hi' ha (by simpa only [one_div] using hid)
  let G₀ := proj M F₀
  have hG₀ : ‖G₀‖ ≤ R*P^(-0.1548:ℝ) := (Wiener.proj_norm _ _).trans hF₀
  have hM₀ : proj M G₀=G₀ := Wiener.proj_idem _ _
  obtain ⟨hS₀,hSN,hSu,hMS⟩ := hjObs (N:=N) hQ ht hGain
  have hSQ : (S:ℝ) ≤ 2*Q := by
    refine hSu.trans ?_
    change A+3 ≤ P^(0.7199:ℝ) at hjS
    have H := mul_le_mul_of_nonneg_right hjS (show 0≤P^(1.0001:ℝ) by positivity)
    rw [← Real.rpow_add hp,show (0.7199:ℝ)+1.0001=1.72 by norm_num] at H
    exact H.trans (by linarith only [hQ])
  have hDS : h.P j*D₁ ≤ S := by
    have H : (D₁:ℝ) ≤ A*P^(0.0001:ℝ) := Nat.floor_le (by positivity)
    have H₂ := mul_le_mul_of_nonneg_left H hp.le
    have H₃ : P*(A*P^(0.0001:ℝ)) ≤ (A+2)*P^(1.0001:ℝ) := by
      have he : P*(A*P^(0.0001:ℝ)) = A*P^(1.0001:ℝ) := by
        calc
          _ = A*(P^(1:ℝ)*P^(0.0001:ℝ)) := by rw [Real.rpow_one]; ring
          _ = _ := by rw [← Real.rpow_add hp]; norm_num
      rw [he]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have HS : (A+2)*P^(1.0001:ℝ) ≤ (S:ℝ) := Nat.le_ceil _
    have HH : (h.P j:ℝ)*(D₁:ℝ) ≤ (S:ℝ) := H₂.trans (H₃.trans HS)
    exact_mod_cast HH
  have hD₁ (k : ℤ) (hk : D₁ < k.natAbs) : p.seq k=0 := by
    by_contra! hn
    have HH := hdeg k hn
    rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at HH
    exact (not_le_of_gt hk) ((Nat.le_floor_iff (by positivity : 0≤A*P^(0.0001:ℝ))).mpr HH)
  have hErr : err ω (h.P j:ℤ) ≤ Q⁻¹ := by
    have H := History.PairError_left (CF.pair hw (h.index j+1))
    exact ((round_le (P*ω) (CF.num hw (h.index j+1))).trans H.le).trans_eq (one_div _)
  have hTfloor := realization_budget_floor hp hq hQ' ht hCW
  have hPaySmall : Epay*P^(-0.0048:ℝ) ≤ 1/2 := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    change 2*Epay ≤ P^(0.0048:ℝ) at hjPay
    linarith only [hjPay]
  have hF₀fit : ‖F₀‖ ≤ t := by
    have HF := phase_payment_bound hP hq ht hR hF₀ hTfloor (A:=‖F₀‖) (z:=0) (by simp)
    exact (div_le_one₀ ht).mp (HF.trans (by simpa [Epay] using hPaySmall.trans (by norm_num : (1/2:ℝ)≤1)))
  have hInit (x : ℝ) : |Shell.realLift (axis ω r 0 G₀) x-preliminaryLift a ε D x| ≤ Epre*P^(-8:ℝ) := by
    have H := preliminary_axis (M:=M) hD (Real.rpow_pos_of_pos hp (-0.00002:ℝ)) h.data reg ht (ht₁.trans ht₀') hF₀fit hFE x
    exact H.trans ((mul_le_mul_of_nonneg_left hTail (by positivity [(Window.stripFactor_pos h.data).le])).trans_eq
      (by unfold Epre; ring))
  have hMass := phase_input_bound hP hQ hA.le hR p.cost_nonneg hz hG₀
  have hFit := hMass.trans hjSmall.le
  have hMass' := mul_le_mul_of_nonneg_left hMass (Shell.K_pos 2 reg.positive r).le
  obtain ⟨hc₁,hc₂⟩ := test_prefix_cost h j S hS₀ hSQ
  obtain ⟨G,hGS,hG,hPhase⟩ := realized_profile_phase (A:=K₀*P^(-0.1499:ℝ))
    (B:=Epre*P^(-8:ℝ)) reg hw hP₀ hq hL hS₀ hDS hMS hErr p hD₁
    hM₀ (by positivity) hInit hFit (by simpa only [K₀,mul_assoc] using hMass') hc₁ hc₂
  have hPaid := phase_payment_bound hP hq ht hR hG₀ hTfloor hG
  have hGfit : ‖G‖ ≤ t := (div_le_one₀ ht).mp (hPaid.trans (by linarith only [hprice,hPaySmall]))
  refine ⟨D,L,b,p,G,hD,hLInt,hL,hL',hLQ,?_,hGfit,hG.trans hMass,?_,?_,?_⟩
  · simpa only [hGS] using proj_embed hSN G
  · exact hPaid.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by unfold E; linarith) (by positivity)) _)
  · exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (by unfold E; linarith) (by positivity)) _).trans hpayoff
  · intro x
    have H := hPhase x
    have ha' : |a| /2 ≤ (B₀*P^(-1.0009:ℝ))/2 := div_le_div_of_nonneg_right ha (by norm_num)
    have hSPos : 0 < (S:ℝ) := Nat.cast_pos.mpr hS₀
    have H'' := phase_error_bound hP hQ hQ' hLPos hLQ hSPos hSu hA.le hB₀
      (by linarith) hEpre hK₀ p.cost_nonneg hz (J:=testInverseConstant*Q) rfl
    have he : preliminaryLift a ε D x =
        x+testDisplacement ε (h.P j) (h.Q j) D b x := rfl
    have hPhaseEq : 2*Real.pi*(L:ℝ) *
          (Shell.realLift (axis ω r 0 G) x-preliminaryLift a ε D x-p.val (P*x)/(2*Real.pi*(L:ℝ))) =
        2*Real.pi*(L:ℝ) *
          (Shell.realLift (axis ω r 0 G) x-(x+testDisplacement ε (h.P j) (h.Q j) D b x))-p.val (P*x) := by
      rw [he]
      rw [mul_sub,show (2*Real.pi*(L:ℝ))*(p.val (P*x)/(2*Real.pi*(L:ℝ)))=p.val (P*x) by
        rw [mul_comm,div_mul_cancel₀ _ (by positivity : (2*Real.pi*(L:ℝ))≠0)]]
    rw [← hPhaseEq,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi*(L:ℝ))]
    have hEphase_le : Ephase ≤ E := by
      change Ephase ≤ E₀+Epay+Ephase
      linarith only [hE₀,hEpay]
    refine (mul_le_mul_of_nonneg_left H (by positivity)).trans ?_
    refine (le_trans ?_ H'').trans (mul_le_mul_of_nonneg_right hEphase_le (by positivity))
    let J := testInverseConstant*Q
    let M₁ := (Real.exp (4*Real.pi)*(2*Real.pi)/Q^3)*p.cost
    let V₀ := Epre*P^(-8:ℝ)+|a|/2+120*J^2*M₁+((1/128:ℝ)/S)*(K₀*P^(-0.1499:ℝ))
    let V₁ := Epre*P^(-8:ℝ)+B₀*P^(-1.0009:ℝ)/2+120*J^2*M₁+((1/128:ℝ)/S)*(K₀*P^(-0.1499:ℝ))
    have hV : V₀ ≤ V₁ := by
      dsimp [V₀,V₁]
      linarith only [ha']
    change 2*Real.pi*(L:ℝ)*(Epre*P^(-8:ℝ)+J^2*M₁*(1960*(K₀*P^(-0.1499:ℝ))+120*(S:ℝ)*V₀)) ≤
      2*Real.pi*(L:ℝ)*(Epre*P^(-8:ℝ)+J^2*M₁*(1960*(K₀*P^(-0.1499:ℝ))+120*(S:ℝ)*V₁))
    have hV' := mul_le_mul_of_nonneg_left hV (show 0 ≤ 120*(S:ℝ) by positivity)
    have hS' := add_le_add (le_refl (1960*(K₀*P^(-0.1499:ℝ)))) hV'
    have hJ' := mul_le_mul_of_nonneg_left hS' (show 0 ≤ J^2*M₁ by
      unfold M₁
      positivity [p.cost_nonneg])
    exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hJ') (by positivity)

end KAM.III.Profile
