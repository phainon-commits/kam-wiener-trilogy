import KAM.III.ProfileMiddleRows
import KAM.III.ProfileClusterAsymptotic

/-! The sharp linear tail for actual sparse pairs. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II Filter

theorem linear_cluster_upper_of_ready {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (j N i : ℕ) (hP : 4 ≤ (h.P j:ℝ)) (hPQ : 1024*(h.P j:ℝ) ≤ (h.Q j:ℝ))
    (hRsmall : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hi : N < i) :
    4*Real.pi^2*Strip.K ω r i ≤ clusterLambda (h.P j) (h.Q j) N W*
      (1+8192*clusterLinearError (h.P j) N) := by
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let k : ℝ := (N:ℝ)+1
  let I : ℝ := i
  let R := P^(-0.01:ℝ)
  let u := CF.pair hw (h.index j+1)
  let Λ := clusterLambda P Q N W
  have hP₀ : 0 < P := u.qpos
  have hQ₀ : 0 < Q := u.Qpos
  have hP₁ : 1 ≤ P := by linarith [hP]
  have hk : 0 < k := by unfold k; positivity
  have hki : k ≤ I := by dsimp [k,I]; exact_mod_cast hi
  have hR : 0 ≤ R := by unfold R; positivity
  change R ≤ 1/1024 at hRsmall
  have hQ₁₀ : 10 ≤ h.Q j := by
    have H : (10:ℝ) ≤ (h.Q j:ℝ) := by linarith [hP,hPQ]
    exact_mod_cast H
  obtain ⟨ha,hb,hc⟩ := sparse_cluster_small_errors h j
  change P/Q ≤ 2*R at ha
  change 1/Q^2 ≤ 4*R at hb
  change |clusterTheta u-golden| ≤ 16*R at hc
  have hΛ : 0 < Λ := clusterLambda_pos hP₀ hQ₀ _ _
  have hG : gain r P Q k ≤ Λ := le_max_left _ _
  have hW : W*Q^(2-r) ≤ Λ := le_max_right _ _
  have hWb : Q^(2-r) ≤ W*Q^(2-r) := le_mul_of_one_le_left (by positivity)
    ((by norm_num : (1:ℝ)≤6.85).trans peak_lower)
  have hE : 0 ≤ clusterLinearError P N := by unfold clusterLinearError; positivity
  have hR' : R ≤ clusterLinearError P N := le_add_of_nonneg_right (by positivity)
  have lift (b : ℝ) (hb : b ≤ 8192*clusterLinearError P N) (hb' : 0 ≤ 1+b)
      (a : ℝ) (ha : a ≤ Λ) (hmain : 4*Real.pi^2*Strip.K ω r i ≤ a*(1+b)) :
      4*Real.pi^2*Strip.K ω r i ≤ Λ*(1+8192*clusterLinearError P N) :=
    hmain.trans ((mul_le_mul_of_nonneg_right ha hb').trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hb 1) hΛ.le))
  change _ ≤ Λ*(1+8192*clusterLinearError P N)
  by_cases hIQ : h.Q j ≤ i
  · by_cases hlate : 2*h.Q j+h.P j ≤ i
    · exact lift 0 (by positivity) (by norm_num) _ hW
        (by simpa only [add_zero,mul_one] using sparse_late_cluster_rows h j i hQ₁₀ hlate)
    · have he : 64*R ≤ 1/16 := by linarith [hRsmall]
      have hD : (0.3:ℝ) ≤ 1-golden := by linarith [golden_bounds.2]
      have hc' : |clusterTheta u-golden| ≤ (1-golden)*(64*R) := hc.trans
        (by nlinarith only [mul_le_mul_of_nonneg_right hD (show 0 ≤ 64*R by positivity),hR])
      have hb' : 3/Q^2 ≤ 64*R := by rw [← mul_one_div]; linarith only [hb,hR]
      have hr : 12*(64*R) ≤ 8192*clusterLinearError P N := by linarith only [hR',hR]
      exact lift _ hr (by positivity) _ hW
        (upper_golden_bracket h j i hQ₁₀ hIQ (lt_of_not_ge hlate) (by positivity) he
          (by linarith only [ha,hR]) hc' hb')
  · by_cases hhalf : Q/2 ≤ I
    · have hθ : 1/2 ≤ clusterTheta u := by
        have H := (abs_le.mp hc).1
        have hs : R ≤ 1/1024 := hRsmall
        linarith only [H,hs,golden_bounds.1]
      exact lift 0 (by positivity) (by norm_num) _ hW
        (by simpa only [add_zero,mul_one] using
          middle_cluster_rows h j i hP hPQ hθ hhalf (lt_of_not_ge hIQ))
    · have hiQ : I ≤ Q/2 := le_of_not_ge hhalf
      by_cases hline : (u.q:ℤ) ∣ (i:ℤ)
      · obtain ⟨n,hnEq⟩ := Int.natCast_dvd_natCast.mp hline
        have hn : 0 < n := by
          by_contra! h
          rw [Nat.eq_zero_of_le_zero h,mul_zero] at hnEq
          omega
        have HH := low_aligned_row hw u ((by norm_num : (2:ℝ)≤4).trans hP) (hnEq.trans (Nat.mul_comm _ _)) hn hiQ
        change _ ≤ gain r P Q I*((1+P/Q)/(1-3/P^2))^2 at HH
        have hMono : gain r P Q I ≤ gain r P Q k :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hk hki (by norm_num [r])) (by positivity)
        have hSmall : 3/P^2 ≤ 3*R := by
          rw [← mul_one_div,one_div,← Real.rpow_two,← Real.rpow_neg hP₀.le]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num)) (by norm_num)
        have hb₀ : 0 < 1-3/P^2 := by
          have hs : R ≤ 1/1024 := hRsmall
          linarith only [hSmall,hs]
        have hfrac : (1+P/Q)/(1-3/P^2) ≤ 1+10*R := by
          apply (div_le_iff₀ hb₀).2
          have hB1 : 1+10*R ≤ 2 := by linarith [hRsmall]
          have H := mul_le_mul hB1 hSmall (show 0 ≤ 3/P^2 by positivity)
            (by norm_num : 0 ≤ (2:ℝ))
          nlinarith only [ha,H,hR]
        have hs : R ≤ 1/1024 := hRsmall
        have Hsq : ((1+P/Q)/(1-3/P^2))^2 ≤ 1+21*R :=
          (pow_le_pow_left₀ (by positivity) hfrac 2).trans
            (by nlinarith only [mul_le_mul_of_nonneg_right hs hR,hR])
        have hmain := HH.trans (mul_le_mul (hMono.trans hG) Hsq (sq_nonneg _) hΛ.le)
        exact lift _ (by linarith only [hR,hR']) (by positivity) _ le_rfl hmain
      · have H := low_nonaligned_row u hk hki hiQ hline
        change _ ≤ min (64*(k/Q)^2*gain r P Q k) (64*P^2*I^(-r)) at H
        by_cases hshort : k ≤ Q*P^(-0.02:ℝ)
        · have hx : (k/Q)^2 ≤ R := by
            have H := (div_le_iff₀ hQ₀).2 (by simpa only [mul_comm Q] using hshort)
            refine (pow_le_pow_left₀ (by positivity) H 2).trans ?_
            rw [← Real.rpow_natCast (P^(-0.02:ℝ)) 2,← Real.rpow_mul hP₀.le]
            exact Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num)
          have HH := H.trans (min_le_left _ _)
          have hxx : 64*(k/Q)^2*gain r P Q k ≤ 64*R*gain r P Q k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num))
              (show 0 ≤ gain r P Q k by unfold gain; positivity)
          have hgg := mul_le_mul_of_nonneg_left hG (show 0 ≤ 64*R by positivity)
          refine (HH.trans (hxx.trans hgg)).trans ?_
          have h₁ : 64*R ≤ 1+8192*clusterLinearError P N := by linarith only [hR,hR']
          exact (mul_le_mul_of_nonneg_right h₁ hΛ.le).trans_eq (mul_comm _ _)
        · have hs : Q*P^(-0.02:ℝ) ≤ I := (le_of_not_ge hshort).trans hki
          have Hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < Q*P^(-0.02:ℝ)) hs
            (by norm_num [r] : -r ≤ 0)
          rw [Real.mul_rpow hQ₀.le (by positivity),← Real.rpow_mul hP₀.le] at Hpow
          have HP : P^2*P^((-0.02:ℝ)*(-r)) ≤ 4*Q^2*R := by
            have Hq := (h.Q_bounds j).1
            change P^(1.72:ℝ)/2 ≤ Q at Hq
            have Hq' : P^(3.44:ℝ) ≤ 4*Q^2 := by
              have H := pow_le_pow_left₀ (by positivity) (show P^(1.72:ℝ) ≤ 2*Q by linarith) 2
              rw [← Real.rpow_natCast (P^(1.72:ℝ)) 2,← Real.rpow_mul hP₀.le] at H
              norm_num at H
              nlinarith only [H]
            have Hexp : P^2*P^((-0.02:ℝ)*(-r)) ≤ P^(3.44:ℝ)*R := by
              unfold R
              rw [← Real.rpow_two,← Real.rpow_add hP₀,← Real.rpow_add hP₀]
              exact Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num [r])
            exact Hexp.trans (mul_le_mul_of_nonneg_right Hq' hR)
          have HH := H.trans (min_le_right _ _)
          have hFinal : 64*P^2*I^(-r) ≤ 256*R*Q^(2-r) := by
            have hmul := mul_le_mul_of_nonneg_left Hpow (show 0 ≤ 64*P^2 by positivity)
            have hMul := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right HP (show 0 ≤ Q^(-r) by positivity)) (by norm_num : (0:ℝ)≤64)
            rw [show 2-r=2 + -r by ring,Real.rpow_add hQ₀,Real.rpow_two]
            nlinarith only [hmul,hMul]
          refine (HH.trans (hFinal.trans (mul_le_mul_of_nonneg_left (hWb.trans hW) (by positivity)))).trans ?_
          have h₁ : 256*R ≤ 1+8192*clusterLinearError P N := by linarith only [hR,hR']
          exact (mul_le_mul_of_nonneg_right h₁ hΛ.le).trans_eq (mul_comm _ _)

theorem linear_cluster_rows_eventually {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) :
    ∀ᶠ j in atTop, ∀ N : ℕ, N+1 ≤ h.Q j →
      (∀ q : ℕ, N < q → 4*Real.pi^2*Strip.K ω r q ≤ clusterLambda (h.P j) (h.Q j) N W*
        (1+8192*clusterLinearError (h.P j) N)) ∧
      (∃ q : ℕ, N < q ∧ clusterLambda (h.P j) (h.Q j) N W*
        (1-8192*clusterLinearError (h.P j) N) ≤ 4*Real.pi^2*Strip.K ω r q) := by
  have hP := (Flow.p_top h).eventually (eventually_ge_atTop (4:ℝ))
  have hA := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.72)).comp (Flow.p_top h)).eventually
    (eventually_ge_atTop (2048:ℝ))
  have hR := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.01)).comp (Flow.p_top h)).eventually
    (eventually_le_nhds (by norm_num : (0:ℝ)<1/1024))
  filter_upwards [hP,hA,hR] with j hj ha hr
  intro N hN
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  have hp : 0 < P := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hQ : 1024*P ≤ Q := by
    have H := (h.Q_bounds j).1
    have HH := mul_le_mul_of_nonneg_right ha hp.le
    have he : P^(0.72:ℝ)*P=P^(1.72:ℝ) := by
      calc
        _ = P^(0.72:ℝ)*P^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hp]; norm_num
    change 2048*P ≤ P^(0.72:ℝ)*P at HH
    rw [he] at HH
    linarith only [H,HH]
  refine ⟨fun q hq => linear_cluster_upper_of_ready h j N q hj hQ hr hq,?_⟩
  obtain ⟨q,hq,hb⟩ := linear_cluster_lower h j N hN
  have hE : 0 ≤ clusterLinearError P N := by unfold clusterLinearError; positivity
  exact ⟨q,hq,(mul_le_mul_of_nonneg_left (by linarith only [hE])
    (clusterLambda_pos hp (Nat.cast_pos.mpr (SparsePairs.den_pos hw _)) N W).le).trans hb⟩

theorem linear_cluster_asymptotic {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) :
    ∀ᶠ j in atTop, ∀ N : ℕ, N+1 ≤ h.Q j →
      |4*Real.pi^2*rho ω r N/clusterLambda (h.P j) (h.Q j) N W-1| ≤
        8192*clusterLinearError (h.P j) N := by
  filter_upwards [linear_cluster_rows_eventually h] with j hj
  intro N hN
  obtain ⟨hu,hl⟩ := hj N hN
  have hP : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hQ : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hb : BddAbove (Set.range (Strip.K ω r)) := by simpa only [sub_zero] using h.data.bdd
  exact cluster_linear_from_rows (e := 8192*clusterLinearError (h.P j) N) hP hQ
    (by unfold clusterLinearError; positivity) hb hu hl

end KAM.III.Profile
