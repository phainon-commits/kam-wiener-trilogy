import KAM.Supplement.WideWitnessScore
import KAM.Supplement.WideShiftDirectForce
import KAM.Supplement.ShiftDirectLower

/-! Every fixed sparse phase is realized by a paid real observation at the original lattice. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III KAM.III.Profile
open Wiener (X proj)
open Filter Set
open scoped Topology

theorem wide_shift_p_over_q {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    Tendsto (fun j => (h.P j:ℝ)/(h.Q j:ℝ)) atTop (𝓝 0) := by
  have hneg := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.72)).comp h.p_top
  have hlim := hneg.div h.sparse_Q_scale one_ne_zero
  rw [zero_div] at hlim
  refine hlim.congr fun j => ?_
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hq : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  change (h.P j:ℝ)^(-0.72:ℝ)/((h.Q j:ℝ)/(h.P j:ℝ)^(1.72:ℝ)) = _
  rw [div_div_eq_mul_div,← Real.rpow_add hp,show (-0.72:ℝ)+1.72=1 by norm_num,Real.rpow_one]

theorem wide_shift_cut_over_q {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    Tendsto (fun j => (crossoverK (h.P j):ℝ)/(h.Q j:ℝ)) atTop (𝓝 0) := by
  have hp := (tendsto_rpow_neg_atTop (show 0 < (1.72:ℝ)-alpha by norm_num [alpha])).comp h.p_top
  have ht := (h.crossover_scale.mul hp).div h.sparse_Q_scale one_ne_zero
  rw [one_mul,zero_div] at ht
  refine ht.congr fun j => ?_
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  have hp : 0 < P := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hq : 0 < Q := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hP : P^(-((1.72:ℝ)-alpha))*P^(1.72:ℝ)=kStar P := by
    unfold kStar
    rw [← Real.rpow_add hp]
    congr 1
    ring
  change (((crossoverK P:ℝ)/kStar P)*P^(-((1.72:ℝ)-alpha)))/(Q/P^(1.72:ℝ)) = _
  calc
    _ = ((crossoverK P:ℝ)*(P^(-((1.72:ℝ)-alpha))*P^(1.72:ℝ)))/(kStar P*Q) := by
      field_simp [(kStar_pos hp).ne',hq.ne',(Real.rpow_pos_of_pos hp (1.72:ℝ)).ne']
    _ = (crossoverK P:ℝ)/Q := by rw [hP]; field_simp [(kStar_pos hp).ne',hq.ne']

theorem wide_shift_p_over_cut {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    Tendsto (fun j => (h.P j:ℝ)/(crossoverK (h.P j):ℝ)) atTop (𝓝 0) := by
  have hlim := ((tendsto_rpow_neg_atTop (show 0 < alpha-1 by norm_num [alpha])).comp
    h.p_top).div h.crossover_scale one_ne_zero
  rw [zero_div] at hlim
  refine hlim.congr fun j => ?_
  let P : ℝ := h.P j
  have hp : 0 < P := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  change P^(-(alpha-1))/((crossoverK P:ℝ)/kStar P) = _
  rw [div_div_eq_mul_div]
  unfold kStar
  rw [← Real.rpow_add hp,show -(alpha-1)+alpha=1 by ring,Real.rpow_one]

theorem wide_shift_q_top {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    Tendsto (fun j => (h.Q j:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.cast_le.mpr (den_mono hw (Nat.le_succ _))) h.p_top

theorem wide_shift_phase_cost_top {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) (p : Phase) :
    Tendsto (fun j => (2*Real.pi*(h.P j:ℝ)^r/((h.Q j:ℝ)/2)^3*p.cost)/rad (h.P j))
      atTop (𝓝 0) := by
  have hlim := ((tendsto_inv_atTop_zero.comp h.crossover_budget_top).const_mul (16*Real.pi*p.cost))
  rw [mul_zero] at hlim
  refine hlim.congr fun j => ?_
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hq : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have ht : 0 < rad (h.P j) := Real.rpow_pos_of_pos hp _
  change (16*Real.pi*p.cost)*(clusterBudget (h.P j) (h.Q j) (rad (h.P j)))⁻¹ = _
  unfold clusterBudget
  field_simp [hq.ne',ht.ne', (Real.rpow_pos_of_pos hp r).ne']
  ring

set_option maxHeartbeats 1000000 in
/-- A strict score below any fixed finite phase occurs with exact common observed force
on the undisturbed P-lattice. The frequency degree can be fixed independently of P. -/
theorem wide_shift_direct_pair_profile_eventually {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (b : ℤ) (p : Phase) {d : ℕ} (hpdeg : degree d p) {x : ℝ} (hx : x < B b p) :
    ∀ᶠ j in atTop, ∃ (G f g : X), band (d*h.P j) G ∧
      (∀ k : ℤ, ¬(h.P j:ℤ) ∣ k → G.val k=0) ∧
      (∀ k : ℤ, p.seq k=0 → G.val (k*(h.P j:ℤ))=0) ∧
      ‖f‖ ≤ rad (h.P j) ∧ ‖g‖ ≤ rad (h.P j) ∧
      proj (cut (h.P j)) f=G ∧ proj (cut (h.P j)) g=G ∧
      2*scale (h.P j) (h.Q j)*x ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  obtain ⟨C,_,hsmall,hreg⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2)
    h.γ_pos r
  let reg := hreg h.data
  let Pd (j : ℕ) : ℝ := h.P j
  let Qd (j : ℕ) : ℝ := h.Q j
  let k (j : ℕ) : ℝ := crossoverK (h.P j)
  let t (j : ℕ) := rad (h.P j)
  let Sn (j : ℕ) := h.P j*max d 1
  let S (j : ℕ) : ℝ := Sn j
  let F (j : ℕ) := 2*Real.pi*(Pd j)^r/(Qd j/2)^3*p.cost
  let κ (j : ℕ) := F j/t j
  let A (j : ℕ) := Shell.K 2 C r*F j
  let ξ (j : ℕ) := |(b:ℝ)| *(Pd j/Qd j)
  let δ (j : ℕ) := 8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden))
  let U := (wideTestInverseConstant h.H)^2*Real.exp (4*Real.pi)*(16*Real.pi)*p.cost
  let η (j : ℕ) := 4*Real.pi*U*(1960*A j+120*(120*U*(S j/Qd j)+A j/128))
  let Δ := B b p-x
  have hΔ : 0 < Δ := sub_pos.mpr hx
  let ε := min (1/4:ℝ) (Δ/384)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε₁ : ε ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨H,hH⟩ := exists_nat_gt (16/Δ)
  have hH₀ : 0 < H := Nat.cast_pos.mp ((show 0 < 16/Δ by positivity).trans hH)
  have hHP : 4/(H:ℝ)+12*(4*ε) < Δ := by
    have hh := (div_lt_iff₀ hΔ).mp hH
    have hh' : 4/(H:ℝ) < Δ/4 := (div_lt_iff₀ (Nat.cast_pos.mpr hH₀)).mpr (by nlinarith only [hh])
    have hh'' : ε ≤ Δ/384 := min_le_right _ _
    linarith only [hh',hh'',hΔ]
  have hP (j : ℕ) : 0 < Pd j := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hQ (j : ℕ) : 0 < Qd j := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hF (j : ℕ) : 0 ≤ F j := by unfold F; positivity [(hQ j).le,p.cost_nonneg]
  have ht (j : ℕ) : 0 < t j := Real.rpow_pos_of_pos (hP j) _
  have hκlim : Tendsto κ atTop (𝓝 0) := wide_shift_phase_cost_top h p
  have htlim : Tendsto t atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.004)).comp h.p_top
  have hFlim : Tendsto F atTop (𝓝 0) := by
    refine (by simpa only [zero_mul] using hκlim.mul htlim : Tendsto (fun j => κ j*t j) atTop (𝓝 0)).congr fun j => ?_
    exact div_mul_cancel₀ _ (ht j).ne'
  have hAlim : Tendsto A atTop (𝓝 0) := by simpa only [mul_zero] using hFlim.const_mul (Shell.K 2 C r)
  have hpq := wide_shift_p_over_q h
  have hkq := wide_shift_cut_over_q h
  have hpk := wide_shift_p_over_cut h
  have hξlim : Tendsto ξ atTop (𝓝 0) := by simpa only [mul_zero] using hpq.const_mul |(b:ℝ)|
  have hSlim : Tendsto (fun j => S j/Qd j) atTop (𝓝 0) := by
    convert hpq.const_mul (max d 1:ℝ) using 1
    · ext j
      unfold S Sn Qd
      push_cast
      ring
    · rw [mul_zero]
  have hηlim : Tendsto η atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div,add_zero] using
      (((hAlim.const_mul 1960).add (((hSlim.const_mul (120*U)).add (hAlim.div_const 128)).const_mul 120)).const_mul (4*Real.pi*U))
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have he := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.01)).comp h.p_top).const_mul 512
    rw [mul_zero] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun j => (wide_realization_theta_error h j).1) (fun j => (wide_realization_theta_error h j).2)
  have hTestLim : Tendsto (fun j => wide_shiftTestConstant h.H*(Qd j)^(3-r)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (show 0 < r-3 by norm_num [r])).comp (wide_shift_q_top h)).const_mul (wide_shiftTestConstant h.H)
    simpa only [mul_zero,neg_sub,Function.comp_def,Qd] using h
  have hTargLim : Tendsto (fun j => 12*η j+12*(63*ξ j+δ j)+
      wide_shiftSlopeConstant h.H C*t j+wide_shiftTestConstant h.H*(Qd j)^(3-r)+12*κ j) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((((hηlim.const_mul 12).add
      (((hξlim.const_mul 63).add hδlim).const_mul 12)).add (htlim.const_mul (wide_shiftSlopeConstant h.H C))).add
      hTestLim).add (hκlim.const_mul 12)
  have hTarg := hTargLim.eventually (eventually_lt_nhds (show 0 < Δ-(4/(H:ℝ)+12*(4*ε)) by linarith only [hHP]))
  have hBandLim : Tendsto (fun j => (H:ℝ)*(Pd j/Qd j)+ξ j) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hpq.const_mul (H:ℝ)).add hξlim
  have hCutLim : Tendsto (fun j => (d+1:ℝ)*(Pd j/k j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpk.const_mul (d+1:ℝ)
  filter_upwards [hTarg,htlim.eventually (eventually_lt_nhds hsmall),
    htlim.eventually (eventually_lt_nhds zero_lt_one),hκlim.eventually (eventually_lt_nhds zero_lt_one),
    hξlim.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4)),
    hδlim.eventually (eventually_lt_nhds zero_lt_one),
    hBandLim.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4)),
    hkq.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)),
    hCutLim.eventually (eventually_lt_nhds zero_lt_one),
    hSlim.eventually (eventually_lt_nhds zero_lt_one)] with j hj hfit ht₁ hκ₁ hξ₁ hδ₁ hBand hN hCut hS
  let J : ℤ := (h.Q j:ℤ)+b*(h.P j:ℤ)
  let L : ℕ := J.toNat
  let N := cut (h.P j)
  have hJn : (J:ℝ)=Qd j+(b:ℝ)*Pd j := by unfold J Pd Qd; push_cast; rfl
  have hAbs : |(J:ℝ)-Qd j|=Qd j*ξ j := by
    rw [hJn,add_sub_cancel_left,abs_mul,abs_of_pos (hP j)]
    unfold ξ
    field_simp [(hQ j).ne']
  have hξ₀ : 0 ≤ ξ j := by unfold ξ; positivity [(hP j).le,(hQ j).le]
  have hClose := mul_le_mul_of_nonneg_left hξ₁.le (hQ j).le
  have hTwo := abs_le.mp (hAbs.trans_le hClose)
  have hJL : Qd j/2 ≤ (J:ℝ) := by linarith only [hTwo.1,(hQ j).le]
  have hJU : (J:ℝ) ≤ 2*Qd j := by linarith only [hTwo.2,(hQ j).le]
  have hJpos : 0 < (J:ℝ) := (half_pos (hQ j)).trans_le hJL
  have hLInt : (L:ℤ)=J := Int.toNat_of_nonneg (by exact_mod_cast hJpos.le)
  have hLR : (L:ℝ)=(J:ℝ) := by exact_mod_cast hLInt
  have hLp : 0 < L := Nat.cast_pos.mp (hLR.symm ▸ hJpos)
  have hNL : N < L := by
    have hkL : k j < (L:ℝ) := by
      have hh := (div_lt_iff₀ (hQ j)).mp hN
      linarith only [hh,hJL,hLR]
    exact (Nat.sub_le _ _).trans_lt (Nat.cast_lt.mp hkL)
  have hDG : h.P j*d ≤ N := by
    have hk : 0 < k j := by
      have h' : 0 ≤ k j := Nat.cast_nonneg _
      by_contra! hz
      have he : k j=0 := le_antisymm hz h'
      rw [he,div_zero,mul_zero] at hCut
      have hx : (1:ℝ) ≤ h.P j := Nat.one_le_cast.mpr (Nat.cast_pos.mp (hP j))
      have hα : 1 ≤ kStar (Pd j) := Real.one_le_rpow hx (by norm_num [alpha])
      have hf := crossover_nearest (hP j)
      change |k j-kStar (Pd j)| ≤ (1/2:ℝ) at hf
      rw [he,zero_sub,abs_neg,abs_of_nonneg (zero_le_one.trans hα)] at hf
      linarith only [hf,hα]
    have hh := (div_lt_iff₀ hk).mp (by simpa only [← mul_div_assoc] using hCut)
    change (d+1:ℝ)*Pd j < 1*k j at hh
    have hNat : (d+1)*h.P j < crossoverK (h.P j) := by
      have hReal : ((d:ℝ)+1)*(h.P j:ℝ) < (crossoverK (h.P j):ℝ) := by simpa only [one_mul] using hh
      exact_mod_cast hReal
    unfold N cut
    rw [Nat.mul_comm (h.P j) d]
    rw [add_mul,one_mul] at hNat
    omega
  have hDS : h.P j*d ≤ Sn j := Nat.mul_le_mul_left _ (le_max_left _ _)
  have hSn : 0 < Sn j := Nat.mul_pos (Nat.cast_pos.mp (hP j)) (zero_lt_one.trans_le (le_max_right _ _))
  have hSQ : S j ≤ 2*Qd j := by linarith only [(div_lt_iff₀ (hQ j)).mp hS,(hQ j).le]
  have hMass : F j ≤ t j := (div_le_one₀ (ht j)).mp hκ₁.le
  have hErr : err ω (h.P j:ℤ) ≤ (Qd j)⁻¹ := by
    have H := History.PairError_left (CF.pair hw (h.index j+1))
    exact ((round_le (Pd j*ω) (CF.num hw (h.index j+1))).trans H.le).trans_eq (one_div _)
  obtain ⟨hc₁,hc₂⟩ := wide_test_prefix_cost h j (Sn j) hSn hSQ
  obtain ⟨G,hG,hGdeg,hGn,hV⟩ := wide_shift_direct_force reg hw (Nat.cast_pos.mp (hP j)) (hQ j)
    (hJL.trans_eq hLR.symm) hSn hDS hErr p hpdeg (hMass.trans hfit.le) hc₁ hc₂
  have hGnp := hGn.trans hMass
  have hGp : proj N G=G := by simpa only [hGdeg] using proj_embed hDG G
  let i : Hidden N := ⟨L,hNL,1,norm_one⟩
  have hjm : ((wideTestInverseConstant h.H)*Qd j)^2*
      ((Real.exp (4*Real.pi)*(2*Real.pi)/(Qd j/2)^3)*p.cost) = U/Qd j := by
    unfold U
    field_simp [(hQ j).ne']
    ring
  have hPhase (y : ℝ) : |2*Real.pi*(L:ℝ)*(Shell.realLift (axis ω r 0 G) y-y)-p.val (Pd j*y)| ≤ η j := by
    have hu : 0 ≤ U := by unfold U; positivity [p.cost_nonneg]
    have ha : 0 ≤ A j := mul_nonneg (Shell.K_pos 2 reg.positive r).le (hF j)
    have hE : (1960*A j+120*S j*(120*(U/Qd j)+((1/128:ℝ)/S j)*A j)) =
        (1960*A j+120*(120*U*(S j/Qd j)+A j/128)) := by
      have hSpos : 0 < S j := Nat.cast_pos.mpr hSn
      rw [mul_assoc (120:ℝ) (S j),mul_add (S j) (120*(U/Qd j))]
      rw [show S j*((1/128:ℝ)/S j*A j)=A j/128 by field_simp [hSpos.ne']]
      ring
    have hh : |Shell.realLift (axis ω r 0 G) y-y-p.val (Pd j*y)/(2*Real.pi*L)| ≤
        (U/Qd j)*(1960*A j+120*(120*U*(S j/Qd j)+A j/128)) := by
      have hh := hV y
      dsimp only at hh
      rw [mul_assoc (120:ℝ) (((wideTestInverseConstant h.H)*(h.Q j:ℝ))^2)] at hh
      change _ ≤ (((wideTestInverseConstant h.H)*Qd j)^2*
        ((Real.exp (4*Real.pi)*(2*Real.pi)/(Qd j/2)^3)*p.cost))*
        (1960*A j+120*S j*(120*(((wideTestInverseConstant h.H)*Qd j)^2*
          ((Real.exp (4*Real.pi)*(2*Real.pi)/(Qd j/2)^3)*p.cost))+((1/128:ℝ)/S j)*A j)) at hh
      rwa [hjm,hE] at hh
    have hll : 2*Real.pi*(L:ℝ) ≤ 4*Real.pi*Qd j := by
      linarith only [mul_le_mul_of_nonneg_left (hLR.trans_le hJU) (show 0 ≤ 2*Real.pi by positivity)]
    have hll₀ : 0 < 2*Real.pi*(L:ℝ) := by positivity
    have hIdent : 2*Real.pi*(L:ℝ)*(Shell.realLift (axis ω r 0 G) y-y)-p.val (Pd j*y) =
        2*Real.pi*(L:ℝ)*(Shell.realLift (axis ω r 0 G) y-y-p.val (Pd j*y)/(2*Real.pi*L)) := by
      field_simp [hll₀.ne']
    rw [hIdent,abs_mul,abs_of_pos hll₀]
    refine (mul_le_mul hll hh (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold η
    field_simp [(hQ j).ne']
  have hAxis := History.Loud.full_axis h.data reg (hGnp.trans hfit.le)
  have hCont : Continuous (Shell.realLift (axis ω r 0 G)) :=
    continuous_id.add (Complex.continuous_re.comp (hAxis.mem.continuous_eval le_rfl))
  have hη : 0 ≤ η j := (abs_nonneg _).trans (hPhase 0)
  have hCoe (n : ℤ) (_ : n ∈ Finset.Icc (-(H:ℤ)) (H:ℤ)) :
      ‖unitCoeff (phaseExp p) (n-b)‖-(η j+4*ε) ≤
        ‖carrier (i.L:ℤ) (axis ω r 0 G) ((h.Q j:ℤ)+n*(h.P j:ℤ))‖ := by
    rw [wide_axis_carrier_coeff h.data reg (hGnp.trans hfit.le)]
    exact shift_good_phase_coefficient (Nat.cast_pos.mp (hP j)) hε hε₁ hη b n p hCont
      (ζ:=1) norm_one (f₀:=id) (fun y _ => by change wave (L:ℤ) y=1*wave J y; rw [hLInt,one_mul])
      (fun y _ => hPhase y)
  have hScale : (L:ℝ) ≤ Qd j*(1+ξ j) := by
    have hh := (le_abs_self ((J:ℝ)-Qd j)).trans_eq hAbs
    rw [hLR,mul_add,mul_one]
    linarith only [hh]
  have hBand' : (H:ℝ)*Pd j+|(L:ℝ)-Qd j| ≤ (L:ℝ)/2 := by
    have hb := mul_le_mul_of_nonneg_left hBand.le (hQ j).le
    rw [mul_add,← mul_assoc,show Qd j*(H:ℝ)*(Pd j/Qd j)=(H:ℝ)*Pd j by
      field_simp [(hQ j).ne']] at hb
    rw [hLR,hAbs]
    linarith only [hb,hJL]
  have hPaid : ‖G‖/t j ≤ κ j := div_le_div_of_nonneg_right hGn (ht j).le
  obtain ⟨f,g,hf,hg,hfp,hgp,hgap⟩ := wide_shift_score_physical h j reg i (hJL.trans_eq hLR.symm)
    (hLR.trans_le hJU) (ht j) ht₁.le hfit.le G hGnp hGp p b hH₀ (by positivity)
    hξ₀ (hξ₁.le.trans (by norm_num)) hScale hBand' hPaid hCoe hδ₁.le
    (target:=x) (by dsimp only [δ,Qd,t] at hj ⊢; unfold Δ at hj; linarith only [hj])
  refine ⟨G,f,g,?_,?_,?_,hf,hg,hfp,hgp,hgap⟩
  · intro a ha
    have hh : Jet.unpack r (proj (h.P j*d) G) a=Jet.unpack r G a := congrFun (congrArg (Jet.unpack r) hGdeg) a
    have hh' : Jet.unpack r (proj (h.P j*d) G) a=if a.natAbs ≤ h.P j*d then Jet.unpack r G a else 0 :=
      Wiener.coeff_proj _ _ _ _
    rw [if_neg (by simpa only [Nat.mul_comm] using not_le_of_gt ha),hh] at hh'
    change (G.val a)/(↑(Wiener.weight r a):ℂ)=0 at hh'
    exact (div_eq_zero_iff.mp hh').resolve_right (Complex.ofReal_ne_zero.mpr (Wiener.weight_pos r a).ne')
  · intro a ha
    have hh := congrFun hG a
    rw [Jet.delta_coeff,phaseDisplacement,if_neg ha,mul_zero] at hh
    change (G.val a)/(↑(Wiener.weight r a):ℂ)=0 at hh
    exact (div_eq_zero_iff.mp hh).resolve_right (Complex.ofReal_ne_zero.mpr (Wiener.weight_pos r a).ne')
  · intro a ha
    have hh := congrFun hG (a*(h.P j:ℤ))
    rw [Jet.delta_coeff,phaseDisplacement_row (Nat.cast_pos.mp (hP j)),ha,zero_div,mul_zero] at hh
    change (G.val (a*(h.P j:ℤ)))/(↑(Wiener.weight r (a*(h.P j:ℤ))):ℂ)=0 at hh
    exact (div_eq_zero_iff.mp hh).resolve_right (Complex.ofReal_ne_zero.mpr (Wiener.weight_pos r _).ne')

theorem wide_shift_direct_pair_eventually {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (b : ℤ) (p : Phase) {d : ℕ} (hpdeg : degree d p) {x : ℝ} (hx : x < B b p) :
    ∀ᶠ j in atTop, ∃ (G f g : X), band (d*h.P j) G ∧
      (∀ k : ℤ, ¬(h.P j:ℤ) ∣ k → G.val k=0) ∧
      ‖f‖ ≤ rad (h.P j) ∧ ‖g‖ ≤ rad (h.P j) ∧
      proj (cut (h.P j)) f=G ∧ proj (cut (h.P j)) g=G ∧
      2*scale (h.P j) (h.Q j)*x ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  filter_upwards [wide_shift_direct_pair_profile_eventually h b p hpdeg hx] with j hj
  obtain ⟨G,f,g,hG,hLat,_,hf,hg,hfp,hgp,hgap⟩ := hj
  exact ⟨G,f,g,hG,hLat,hf,hg,hfp,hgp,hgap⟩

theorem wide_shift_sparse_pair_eventually {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (b : ℤ) (p : Phase) {d s : ℕ} (hpdeg : degree d p) (hsp : sparse s p) {x : ℝ} (hx : x < B b p) :
    ∀ᶠ j in atTop, ∃ (G f g : X), band (d*h.P j) G ∧ Sparse s G ∧
      (∀ k : ℤ, ¬(h.P j:ℤ) ∣ k → G.val k=0) ∧
      ‖f‖ ≤ rad (h.P j) ∧ ‖g‖ ≤ rad (h.P j) ∧
      proj (cut (h.P j)) f=G ∧ proj (cut (h.P j)) g=G ∧
      2*scale (h.P j) (h.Q j)*x ≤ ‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  filter_upwards [wide_shift_direct_pair_profile_eventually h b p hpdeg hx] with j hj
  obtain ⟨G,f,g,hG,hLat,hModes,hf,hg,hfp,hgp,hgap⟩ := hj
  obtain ⟨A,hA,hCover⟩ := hsp
  refine ⟨G,f,g,hG,?_,hLat,hf,hg,hfp,hgp,hgap⟩
  refine ⟨A.image (fun k => k*h.P j),Finset.card_image_le.trans hA,?_⟩
  intro k hk hNz
  have hD : (h.P j:ℤ) ∣ (k:ℤ) := by
    by_contra hn
    exact hNz (hLat k hn)
  obtain ⟨a,ha⟩ := Int.natCast_dvd_natCast.mp hD
  have ha₀ : 0 < a := by
    by_contra! hbad
    have he : a=0 := by omega
    simp [he] at ha
    omega
  have hn : p.seq (a:ℤ)≠0 := by
    intro hzero
    apply hNz
    have hGzero := hModes a hzero
    have he : (k:ℤ)=(a:ℤ)*(h.P j:ℤ) := by rw [ha,Nat.cast_mul,mul_comm]
    rwa [he]
  exact Finset.mem_image.mpr ⟨a,hCover a ha₀ hn,by rw [ha,mul_comm]⟩

end KAM.Supplement
