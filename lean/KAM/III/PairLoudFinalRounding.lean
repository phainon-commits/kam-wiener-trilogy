import KAM.III.PairLoudKappa

noncomputable section
namespace KAM.III.History
open Loud LoudPhase Filter

theorem Realization.loud_rounding {ω : ℝ} {hw : Irrational ω} (h : Realization hw)
    (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ j in atTop, ∀ hq : (blocks j).loud=true,
      let b := blocks j
      let d := b.loudCenters hq A
      ∃ K L : ℕ, ∃ T : Tuning, d.M ∣ (K:ℤ) ∧ d.P ∣ (L:ℤ) ∧
        T.U=d.U ∧ T.m=d.m ∧ T.L=L ∧ T.ratio=d.ratio ∧ T.κ=h.loudKappa j hq A ∧ T.K₂=K ∧
        0<T.b ∧ (b.k:ℝ)<L ∧ (L:ℝ)<3*b.k ∧ L<b.Q.curr ∧ |T.Lstar-T.L|≤(d.P:ℝ)/2 := by
  let e₀ := l₀-2*χ-mu
  let C := 1800*A^2*(2*(2:ℝ)^mu)
  have he : 0 < e₀ := by norm_num [e₀,l₀,χ,a,mu,alpha]
  have hbig := tendsto_atTop.mp ((tendsto_rpow_atTop he).comp blocks_U_tendsto) C
  filter_upwards [center_small_eventually A hA,h.loud_kappa_bounds A hA,cubic_bracket_eventually,hbig]
    with j hSmall hκ hbr hr hq
  let b := blocks j
  let d := b.loudCenters hq A
  let U := (b.U.curr:ℝ)
  let m := (d.m:ℝ)
  let κ := h.loudKappa j hq A
  let C' := 2*U*m*(1+κ)/(3*(1-d.ratio))
  have hU : 0 < U := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have hm : 0 < m := by change (0:ℝ)<(d.m:ℝ); exact_mod_cast d.mpos
  have hM : 0 < (d.M:ℝ) := by exact_mod_cast d.Mpos
  obtain ⟨hPk,hRat,_,_⟩ := hSmall hq
  have hr₁ : d.ratio < 1 := hRat.trans_lt (by norm_num)
  have hκ₁ : 0 < 1+κ := by linarith only [(abs_le.mp (hκ hq).2).1]
  have hκ₂ : 1+κ ≤ 3/2 := by linarith only [(abs_le.mp (hκ hq).2).2]
  have hC' : 0 < C' := by dsimp [C']; positivity
  have hC'₂ : C' ≤ 2*U*m := by
    apply (div_le_iff₀ (show 0 < 3*(1-d.ratio) by positivity)).mpr
    change 2*U*m*(1+κ) ≤ (2*U*m)*(3*(1-d.ratio))
    change d.ratio ≤ 1/2 at hRat
    exact mul_le_mul_of_nonneg_left (by linarith only [hκ₂,hRat]) (by positivity)
  have hv : d.V ≤ d.U := Int.ofNat_le.mpr b.U_valid.2
  have hMb := (d.M_scale hA hv rfl).2
  change (d.M:ℝ) ≤ 3*A*U^(1+χ) at hMb
  have hmb := (Loud.Block.loud_m_bounds b hq).2
  change m ≤ 2*(2:ℝ)^mu*U^mu at hmb
  have hRK : (10*(d.M:ℝ))^2*C' ≤ 2*b.k := by
    calc
      _ ≤ (10*(3*A*U^(1+χ)))^2*(2*U*(2*(2:ℝ)^mu*U^mu)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hMb (by norm_num)) 2)
          (hC'₂.trans (mul_le_mul_of_nonneg_left hmb (by positivity))) (by positivity) (by positivity)
      _ = C*U^(2*(1+χ)+1+mu) := by
        rw [show (10*(3*A*U^(1+χ)))^2*(2*U*(2*(2:ℝ)^mu*U^mu))=
          C*((U^(1+χ))^2*U*U^mu) by dsimp [C]; ring,← Real.rpow_two,← Real.rpow_mul hU.le,
          show (1+χ)*2=2*(1+χ) by ring]
        congr 1
        calc
          _ = U^(2*(1+χ))*U^(1:ℝ)*U^mu := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hU,← Real.rpow_add hU]
      _ ≤ U^lengthPower := by
        change C ≤ U^e₀ at hr
        have H := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hU.le (2*(1+χ)+1+mu))
        rwa [← Real.rpow_add hU,show e₀+(2*(1+χ)+1+mu)=lengthPower by dsimp [e₀,lengthPower]; ring] at H
      _ ≤ _ := by linarith only [b.carrier_power_bounds.1]
  have hlarge : 10*(d.M:ℝ) ≤ Real.sqrt (2*(b.k:ℝ)/C') :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr ((le_div_iff₀ hC').mpr hRK)
  have hk : 0 < (b.k:ℝ) := (div_pos (kStar_pos (Nat.cast_pos.mpr
    (b.P_valid.1.trans_le b.P_valid.2))) (by norm_num)).trans_le b.k_bounds.1
  have hPk' : (d.P:ℝ) ≤ (b.k:ℝ)/10 := by
    rw [b.loudCenters_P hq A]
    exact hPk
  obtain ⟨K,L,T,hK,hL,hTU,hmT,hTL,hRatio,hκT,hTK,hb,hlo,hhi,herr⟩ :=
    tuning_exists d hr₁ hκ₁ hk hlarge hPk'
  have hQQ : (8:ℝ)*b.k < b.Q.curr := by exact_mod_cast hbr.2
  refine ⟨K,L,T,hK,hL,hTU,hmT,hTL,hRatio,hκT,hTK,hb,hlo,hhi,?_,herr⟩
  exact_mod_cast (show (L:ℝ) < b.Q.curr by linarith only [hhi,hQQ,hk])

end KAM.III.History
