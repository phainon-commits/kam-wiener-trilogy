import KAM.Supplement.DelayedEarly
import KAM.Supplement.DelayedTail
import KAM.Supplement.ColumnLoss
import KAM.Supplement.ShiftDelay

/-! The exact bounded-delay linear law on the original cutoff. -/
noncomputable section
namespace KAM.III.ReadyPairs
open KAM.I KAM.I.Strip KAM.II KAM.III.Profile KAM.Supplement
open Filter Topology Real

variable {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)

theorem lambda_to_W :
    Tendsto (fun j => clusterLambda (h.P j) (h.Q j) (cut (h.P j)) W /
      (h.Q j:ℝ)^(2-r)) atTop (𝓝 W) := by
  have hY := h.crossover_lambda_limit _ W tendsto_const_nhds
    (le_trans (by norm_num : (1:ℝ) ≤ 6.85) peak_lower)
  have hh₀ : ContinuousAt (fun x : ℝ => x^(2-r)) 1 :=
    Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
  have hZ : Tendsto (fun j => ((h.Q j:ℝ)/(h.P j:ℝ)^(1.72:ℝ))^(2-r)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Real.one_rpow] using hh₀.tendsto.comp h.sparse_Q_scale
  have hh := hY.div hZ one_ne_zero
  rw [div_one] at hh
  refine hh.congr fun j => ?_
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hq : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  simp only [Pi.div_apply,cut]
  rw [← normalized_outer_scale hp hq, div_div_div_cancel_right₀ (by positivity)]

theorem delay_score_nonneg (j : ℕ) : 0 ≤ shiftDelayScore (h.Q j) (h.U (j+1)) := by
  unfold shiftDelayScore
  positivity

theorem delay_score_le (j : ℕ) : shiftDelayScore (h.Q j) (h.U (j+1)) ≤ h.H := by
  unfold shiftDelayScore
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)) _)).2
    (h.delay_eq j)

theorem delayed_tail_factor_to_one :
    Tendsto (fun j => delayedTailFactor (h.Q j)) atTop (𝓝 1) := by
  have hx : Tendsto (fun j => ((h.Q j:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h.q_top
  have ha := (hx.const_mul 2).const_add 1
  have hb := ((hx.pow 2).const_mul 3).const_sub 1
  rw [mul_zero,add_zero] at ha
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,sub_zero] at hb
  have hc := (ha.div hb one_ne_zero).pow 2
  simpa only [delayedTailFactor,div_eq_mul_inv,one_mul,inv_pow,one_div,
    inv_one,one_pow,Pi.mul_apply,Pi.inv_apply] using hc

theorem delayed_early_cap_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, clusterLambda (h.P j) (h.Q j) (cut (h.P j)) W ≤
        (h.Q j:ℝ)^(2-r)*(W+ε) ∧
      ∀ i : ℕ, cut (h.P j) < i → i < 2*h.Q j+h.P j →
        4*Real.pi^2*Strip.K ω r i ≤ (h.Q j:ℝ)^(2-r)*(W+ε) := by
  have he' := h.crossover_error_zero (by norm_num : (0:ℝ)<0.01)
  have hf := h.lambda_to_W.mul ((he'.const_mul 8192).const_add 1)
  rw [mul_zero,add_zero,mul_one] at hf
  have hP := h.p_top.eventually (eventually_ge_atTop (4:ℝ))
  have hA := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.72)).comp h.p_top).eventually
    (eventually_ge_atTop (2048:ℝ))
  have hR := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.01)).comp h.p_top).eventually
    (eventually_le_nhds (by norm_num : (0:ℝ)<1/1024))
  filter_upwards [hP,hA,hR,h.crossover_bracket,
    hf.eventually (eventually_le_nhds (lt_add_of_pos_right W he))] with j hj ha hr hk hlim
  let P := h.P j
  let Q := h.Q j
  have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hq : 0 < (Q:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hPQ : 1024*(P:ℝ) ≤ Q := by
    have H := (h.Q_bounds j).1
    have HH := mul_le_mul_of_nonneg_right ha hp.le
    have heP : (P:ℝ)^(0.72:ℝ)*P=(P:ℝ)^(1.72:ℝ) := by
      calc
        _ = (P:ℝ)^(0.72:ℝ)*(P:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hp]; norm_num
    change 2048*(P:ℝ) ≤ (P:ℝ)^(0.72:ℝ)*P at HH
    rw [heP] at HH
    linarith only [H,HH]
  have heq : cut P+1 = crossoverK P :=
    Nat.sub_add_cancel ((ReadyPairs.den_pos hw (h.index j+1)).trans hk.1)
  have heq' : (cut P:ℝ)+1 = (crossoverK P:ℝ) := by exact_mod_cast heq
  let A := clusterLambda P Q (cut P) W
  have hPos := clusterLambda_pos hp hq (cut P) W
  have hErr : 0 ≤ clusterLinearError P (cut P) := by unfold clusterLinearError; positivity
  have hb : A*(1+8192*clusterLinearError P (cut P)) ≤ (Q:ℝ)^(2-r)*(W+ε) := by
    rw [mul_comm ((Q:ℝ)^(2-r)), ← div_le_iff₀ (by positivity : 0 < (Q:ℝ)^(2-r)),
      mul_div_right_comm,clusterLinearError,heq']
    exact hlim
  refine ⟨(le_mul_of_one_le_right hPos.le (by linarith)).trans hb, ?_⟩
  intro i hi hi'
  exact (h.linear_early_cluster_upper j (cut P) i hj hPQ hr hi hi').trans hb

theorem delayed_row_cap_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, rowCap ω (h.P j) (h.Q j)
      (max W (shiftDelayScore (h.Q j) (h.U (j+1)))+ε) := by
  have HH : 0 < h.H := zero_lt_one.trans_le h.H_ge
  have hBound := h.delayed_tail_factor_to_one.eventually
    (eventually_le_nhds (lt_add_of_pos_right (1:ℝ) (div_pos he HH)))
  have hQ := h.q_top.eventually (eventually_ge_atTop (10:ℝ))
  filter_upwards [h.delayed_early_cap_eventually he,hQ,hBound] with j hE hq hB
  let Q : ℝ := h.Q j
  let U : ℝ := h.U (j+1)
  let D := shiftDelayScore (h.Q j) (h.U (j+1))
  have hq₀ : 0 < Q := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hscale : 0 < Q^(2-r) := by positivity
  have hW : Q^(2-r)*(W+ε) ≤ Q^(2-r)*(max W D+ε) :=
    mul_le_mul_of_nonneg_left (by linarith only [le_max_left W D]) hscale.le
  refine ⟨hE.1.trans hW, fun i hi => ?_⟩
  by_cases hi' : i < 2*h.Q j+h.P j
  · exact (hE.2 i hi hi').trans hW
  have hlate := h.delayed_late_cluster_rows j i (by exact_mod_cast hq) (le_of_not_gt hi')
  refine hlate.trans (max_le ?_ ?_)
  · rw [mul_comm W]
    exact mul_le_mul_of_nonneg_left
      ((le_max_left W D).trans (le_add_of_nonneg_right he.le)) hscale.le
  have hFee : D*(ε/h.H) ≤ ε := by
    have ht := mul_le_mul_of_nonneg_right (h.delay_score_le j) (div_nonneg he.le HH.le)
    exact ht.trans_eq (by field_simp [HH.ne'])
  have hResult : D*delayedTailFactor Q ≤ max W D+ε := by
    calc
      _ ≤ D*(1+ε/h.H) := mul_le_mul_of_nonneg_left hB (h.delay_score_nonneg j)
      _ = D+D*(ε/h.H) := by ring
      _ ≤ _ := add_le_add (le_max_right _ _) hFee
  calc
    U^(4-r)*delayedTailFactor Q = Q^(2-r)*(D*delayedTailFactor Q) := by
      change U^(4-r)*delayedTailFactor Q = Q^(2-r)*((U^(4-r)/Q^(2-r))*delayedTailFactor Q)
      field_simp [hscale.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hResult hscale.le

theorem normalized_rho_le_of_row_cap (j : ℕ) {x : ℝ} (hc : rowCap ω (h.P j) (h.Q j) x) :
    4*Real.pi^2*rho ω r (cut (h.P j))/(h.Q j:ℝ)^(2-r) ≤ x := by
  have hq : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have ht : 0 < (h.Q j:ℝ)^(2-r) := by positivity
  have hπ : 0 < 4*Real.pi^2 := by positivity
  have hB : 0 ≤ (h.Q j:ℝ)^(2-r)*x :=
    (clusterLambda_pos hp hq (cut (h.P j)) W).le.trans hc.1
  have hρ := KAM.II.rho_le (ω:=ω) (A:=r) (N:=cut (h.P j)) (div_nonneg hB hπ.le)
    (fun i hi => (le_div_iff₀ hπ).2 (by rw [mul_comm]; exact hc.2 i hi))
  apply (div_le_iff₀ ht).2
  calc
    _ = rho ω r (cut (h.P j))*(4*Real.pi^2) := mul_comm _ _
    _ ≤ (h.Q j:ℝ)^(2-r)*x := (le_div_iff₀ hπ).1 hρ
    _ = _ := mul_comm _ _

theorem normalized_row_le_rho (j i : ℕ) (hi : cut (h.P j) < i) :
    4*Real.pi^2*Strip.K ω r i/(h.Q j:ℝ)^(2-r) ≤
      4*Real.pi^2*rho ω r (cut (h.P j))/(h.Q j:ℝ)^(2-r) := by
  have hb : BddAbove (Set.range (Strip.K ω r)) := by simpa only [sub_zero] using h.data.bdd
  have hrow := Strip.le_phi hb (x:=(cut (h.P j):ℝ)+1) (q:=i) (by exact_mod_cast hi)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrow (by positivity)) (by positivity)

theorem normalized_rho_ge_delay_eventually :
    ∀ᶠ j in atTop, shiftDelayScore (h.Q j) (h.U (j+1)) ≤
      4*Real.pi^2*rho ω r (cut (h.P j))/(h.Q j:ℝ)^(2-r) := by
  filter_upwards [h.crossover_bracket] with j hc
  let U := h.U (j+1)
  let u := CF.pair hw (h.index (j+1))
  have hk : 0 < crossoverK (h.P j) := (ReadyPairs.den_pos hw _).trans hc.1
  have hHidden : cut (h.P j) < U := by
    have hqu : h.Q j ≤ U := den_mono hw (h.separated j)
    have hcut : cut (h.P j)+1 = crossoverK (h.P j) := Nat.sub_add_cancel hk
    omega
  have hu₂ : (u.q:ℝ)^2 ≤ u.Q := by exact_mod_cast (h.P_bounds (j+1)).1
  have hu : u.q < u.Q := by
    have hIdx : h.index (j+1)-1+1 = h.index (j+1) := by
      have := h.index_ge (j+1)
      omega
    have hS := (CF.pair hw (h.index (j+1)-1)).step_strict hw
    change CF.den hw (h.index (j+1)-1+1) < CF.den hw ((h.index (j+1)-1+1)+1) at hS
    rw [hIdx] at hS
    exact hS
  have hd := shift_delay_linear hw u hu₂ hu
  have hmain := div_le_div_of_nonneg_right hd (show 0 ≤ (h.Q j:ℝ)^(2-r) by positivity)
  exact hmain.trans (h.normalized_row_le_rho j U hHidden)

theorem normalized_rho_ge_W_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, W-ε ≤
      4*Real.pi^2*rho ω r (cut (h.P j))/(h.Q j:ℝ)^(2-r) := by
  have hW : 0 < W := (by norm_num : (0:ℝ)<6.85).trans_le peak_lower
  have hR := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.01)).comp h.p_top).eventually
    (eventually_le_nhds (show 0 < ε/(512*W) by positivity))
  filter_upwards [h.crossover_bracket,hR] with j hc hRj
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let R := P^(-0.01:ℝ)
  let u := CF.pair hw (h.index j+1)
  let E := P/Q+|clusterTheta u-golden|/(1-golden)
  have hq : 0 < Q := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hR₀ : 0 ≤ R := by unfold R; positivity
  obtain ⟨ha,_,hb⟩ := h.sparse_cluster_small_errors j
  change P/Q ≤ 2*R at ha
  change |clusterTheta u-golden| ≤ 16*R at hb
  have hτ : (0.3:ℝ) < 1-golden := by linarith [golden_bounds.2]
  have hc' : |clusterTheta u-golden|/(1-golden) ≤ (160/3:ℝ)*R := by
    refine (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num : (0:ℝ)<0.3) hτ.le).trans ?_
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<0.3)]
    linarith only [hb]
  have hE : 8*E ≤ 512*R := by unfold E; linarith only [ha,hc',hR₀]
  have hFee : W*(8*E) ≤ ε := by
    have h₁ := mul_le_mul_of_nonneg_left hE hW.le
    have h₂ := (le_div_iff₀ (show 0 < 512*W by positivity)).1 hRj
    change R*(512*W) ≤ ε at h₂
    nlinarith only [h₁,h₂]
  have hLo : W-ε ≤ W*(1-8*E) := by linarith only [hFee]
  have hpow : 0 < Q^(2-r) := by positivity
  have hGolden := (div_le_div_of_nonneg_right (h.Q_add_P_test j) hpow.le)
  have hGolden' : W*(1-8*E) ≤
      4*Real.pi^2*Strip.K ω r (h.Q j+h.P j)/Q^(2-r) := by
    apply le_trans (b:= (Q^(2-r)*W*(1-8*E))/Q^(2-r)) ?_ hGolden
    rw [mul_assoc,mul_div_cancel_left₀ _ hpow.ne']
  have hcut : cut (h.P j) + 1 = crossoverK (h.P j) :=
    Nat.sub_add_cancel ((ReadyPairs.den_pos hw _).trans hc.1)
  exact hLo.trans (hGolden'.trans (h.normalized_row_le_rho j (h.Q j+h.P j) (by omega)))

theorem delayed_linear_comparison :
    Tendsto (fun j => 4*Real.pi^2*rho ω r (cut (h.P j))/(h.Q j:ℝ)^(2-r) -
      max W (shiftDelayScore (h.Q j) (h.U (j+1)))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε/2 := by positivity
  filter_upwards [h.delayed_row_cap_eventually he',h.normalized_rho_ge_W_eventually he',
    h.normalized_rho_ge_delay_eventually] with j hj hW hD
  have hu := h.normalized_rho_le_of_row_cap j hj
  rw [dist_zero_right,Real.norm_eq_abs]
  apply lt_of_le_of_lt ?_ (show ε/2 < ε by linarith)
  apply abs_le.mpr
  refine ⟨?_,by linarith only [hu]⟩
  rcases le_total W (shiftDelayScore (h.Q j) (h.U (j+1))) with hWD|hDW
  · rw [max_eq_right hWD]
    linarith only [hD,he]
  · rw [max_eq_left hDW]
    linarith only [hW]

end KAM.III.ReadyPairs
