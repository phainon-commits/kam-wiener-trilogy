import KAM.Supplement.WideReady
import KAM.III.ProfileClusterAsymptotic

/-! Crossover scales are unchanged by bounded delay or a finite continued-fraction prefix. -/
noncomputable section
namespace KAM.III.ReadyPairs
open KAM.I KAM.II KAM.III.Profile Filter
open scoped Topology

theorem sparse_Q_scale {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    Tendsto (fun j => (h.Q j:ℝ)/(h.P j:ℝ)^(1.72:ℝ)) atTop (𝓝 1) := by
  have bound (j : ℕ) :
      |(h.Q j:ℝ)/(h.P j:ℝ)^(1.72:ℝ)-1| ≤ (h.P j:ℝ)^(-0.72:ℝ) := by
    let P : ℝ := h.P j
    let A := P^(0.72:ℝ)
    have hP : 0 < P := Nat.cast_pos.mpr (ReadyPairs.den_pos hw (h.index j+1))
    have hA : 0 < A := by unfold A; positivity
    have hU₀ : 0 ≤ (h.U j:ℝ) := Nat.cast_nonneg _
    have hU₁ : (h.U j:ℝ) ≤ P := Nat.cast_le.mpr (den_mono hw (Nat.le_succ _))
    have hq : (h.Q j:ℝ) = (⌊A⌋₊:ℝ)*P+(h.U j:ℝ) := by
      rw [h.Q_eq,Nat.cast_add,Nat.cast_mul]
      congr 2
      norm_num [A,P]
    have hpow : A*P=P^(1.72:ℝ) := by
      unfold A
      conv_lhs => arg 2; rw [← Real.rpow_one P]
      rw [← Real.rpow_add hP]
      norm_num
    have hfloor₀ : (⌊A⌋₊:ℝ) ≤ A := Nat.floor_le hA.le
    have hfloor₁ : A < (⌊A⌋₊:ℝ)+1 := Nat.lt_floor_add_one A
    change |(h.Q j:ℝ)/P^(1.72:ℝ)-1| ≤ P^(-0.72:ℝ)
    rw [← hpow,hq,Real.rpow_neg hP.le]
    change |((⌊A⌋₊:ℝ)*P+(h.U j:ℝ))/(A*P)-1| ≤ A⁻¹
    have h₁ : 0 < A*P := mul_pos hA hP
    have he : ((⌊A⌋₊:ℝ)*P+(h.U j:ℝ))/(A*P)-1 =
        (((⌊A⌋₊:ℝ)-A)*P+(h.U j:ℝ))/(A*P) := by field_simp [hA.ne',hP.ne']; ring
    rw [he,abs_div,abs_of_pos h₁,div_le_iff₀ h₁,
      show A⁻¹*(A*P)=P by field_simp [hA.ne']]
    have hL := mul_le_mul_of_nonneg_right (show -1 ≤ (⌊A⌋₊:ℝ)-A by linarith) hP.le
    have hR := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfloor₀) hP.le
    exact abs_le.mpr ⟨by linarith only [hL,hU₀],by linarith only [hR,hU₁]⟩
  have ht : Tendsto (fun j => (h.P j:ℝ)^(-0.72:ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.72)).comp h.p_top
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.mp ht δ hδ
  refine ⟨J,fun j hj => ?_⟩
  rw [Real.dist_eq]
  have H := hJ j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at H
  exact (bound j).trans_lt H

theorem crossover_scale {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    Tendsto (fun j => (crossoverK (h.P j):ℝ)/kStar (h.P j)) atTop (𝓝 1) := by
  have ht : Tendsto (fun j => (h.P j:ℝ)^(-alpha)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num [alpha] : 0<alpha)).comp h.p_top
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.mp ht δ hδ
  refine ⟨J,fun j hj => ?_⟩
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw (h.index j+1))
  have hK := kStar_pos hp
  rw [Real.dist_eq,
    show (crossoverK (h.P j):ℝ)/kStar (h.P j)-1 =
      ((crossoverK (h.P j):ℝ)-kStar (h.P j))/kStar (h.P j) by field_simp [hK.ne'],
    abs_div,abs_of_pos hK]
  refine (div_le_div_of_nonneg_right ((crossover_nearest hp).trans (by norm_num : (1:ℝ)/2 ≤ 1))
    hK.le).trans_lt ?_
  have H := hJ j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at H
  simpa only [one_div,kStar,Real.rpow_neg hp.le] using H

theorem crossover_bracket {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    ∀ᶠ j in atTop, h.P j ≤ crossoverK (h.P j) ∧ crossoverK (h.P j) ≤ h.Q j := by
  have h₁ := ((tendsto_rpow_atTop (by norm_num [alpha] : 0 < alpha-1)).comp
    h.p_top).eventually (eventually_ge_atTop (2:ℝ))
  have h₂ := ((tendsto_rpow_atTop (by norm_num [alpha] : 0 < (1.72:ℝ)-alpha)).comp
    h.p_top).eventually (eventually_ge_atTop (4:ℝ))
  filter_upwards [h₁,h₂] with j h₁ h₂
  let P : ℝ := h.P j
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw (h.index j+1))
  have hp := zero_lt_one.trans_le hP
  have hs := abs_le.mp (crossover_nearest hp)
  have hK : 1 ≤ kStar P := Real.one_le_rpow hP (by norm_num [alpha])
  have hlow : 2*P ≤ kStar P := by
    have H := mul_le_mul_of_nonneg_left h₁ hp.le
    change P*2 ≤ P*P^(alpha-1) at H
    have he : P*P^(alpha-1)=P^alpha := by
      calc
        _ = P^(1:ℝ)*P^(alpha-1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hp,show (1:ℝ)+(alpha-1)=alpha by ring]
    rw [he] at H
    simpa [kStar,mul_comm P] using H
  have hhigh : 4*kStar P ≤ P^(1.72:ℝ) := by
    have H := mul_le_mul_of_nonneg_left h₂ (kStar_pos hp).le
    change kStar P*4 ≤ kStar P*P^(1.72-alpha) at H
    unfold kStar at H ⊢
    rw [← Real.rpow_add hp,show alpha+(1.72-alpha)=(1.72:ℝ) by ring] at H
    simpa only [mul_comm (P^alpha) 4] using H
  have hQ := (h.Q_bounds j).1
  exact ⟨Nat.cast_le.mp (show P ≤ (crossoverK P:ℝ) by linarith [hs.1]),
    Nat.cast_le.mp (show (crossoverK P:ℝ) ≤ (h.Q j:ℝ) by
      change P^(1.72:ℝ)/2 ≤ (h.Q j:ℝ) at hQ
      linarith [hs.2])⟩

theorem crossover_budget_top {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    Tendsto (fun j => clusterBudget (h.P j) (h.Q j) (crossoverT (h.P j))) atTop atTop := by
  have H := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.146)).comp h.p_top
  have HD : Tendsto (fun j : ℕ => (h.P j:ℝ)^(0.146:ℝ)/8) atTop atTop :=
    H.atTop_div_const (by norm_num)
  refine tendsto_atTop_mono (fun j => ?_) HD
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  have hp : 0 < P := Nat.cast_pos.mpr (ReadyPairs.den_pos hw (h.index j+1))
  have hq : P^(1.72:ℝ)/2 ≤ Q := (h.Q_bounds j).1
  have hx : (P^(1.72:ℝ)/2)^3 ≤ Q^3 := pow_le_pow_left₀ (by positivity) hq 3
  have he : (P^(1.72:ℝ))^3 = P^(5.16:ℝ) := by
    rw [← Real.rpow_natCast (P^(1.72:ℝ)) 3,← Real.rpow_mul hp.le]
    norm_num
  unfold clusterBudget crossoverT
  change P^(0.146:ℝ)/8 ≤ P^(-0.004:ℝ)*Q^3/P^r
  calc
    _ = P^(-0.004:ℝ)*(P^(1.72:ℝ)/2)^3/P^r := by
      rw [div_pow,he,show (2:ℝ)^3=8 by norm_num]
      rw [← mul_div_assoc,div_right_comm,← Real.rpow_add hp,← Real.rpow_sub hp]
      norm_num [r]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)

theorem crossover_profile_limit {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    Tendsto (fun j => C (clusterBudget (h.P j) (h.Q j) (crossoverT (h.P j)))) atTop (𝓝 K) :=
  profile_tendsto_K.comp (crossover_budget_top h)

private theorem tendsto_rpow_one {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1)) (a : ℝ) :
    Tendsto (fun j => (f j)^a) atTop (𝓝 1) := by
  have hc : ContinuousAt (fun x : ℝ => x^a) 1 :=
    Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
  simpa only [Function.comp_def,Real.one_rpow] using hc.tendsto.comp hf

theorem crossover_lambda_limit {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (c : ℕ → ℝ) (c₀' : ℝ) (hc : Tendsto c atTop (𝓝 c₀')) (hc₀ : 1 ≤ c₀') :
    Tendsto (fun j => clusterLambda (h.P j) (h.Q j) (crossoverK (h.P j)-1) (c j) /
      (h.P j:ℝ)^(-5.1772:ℝ)) atTop (𝓝 c₀') := by
  have hQ := sparse_Q_scale h
  have hk := crossover_scale h
  have hg := (tendsto_rpow_one hQ r).mul (tendsto_rpow_one hk (-r-2))
  rw [one_mul] at hg
  have hout := tendsto_rpow_one hQ (2-r)
  have hm := hg.max hc
  rw [max_eq_right hc₀] at hm
  have hl := hm.mul hout
  rw [mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [crossover_bracket h] with j hj
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let k := crossoverK P
  have hp : 0 < P := Nat.cast_pos.mpr (ReadyPairs.den_pos hw (h.index j+1))
  have hq : 0 < Q := Nat.cast_pos.mpr (ReadyPairs.den_pos hw (h.index j+2))
  have hkN : 0 < k := (ReadyPairs.den_pos hw (h.index j+1)).trans hj.1
  have hkR : 0 < (k:ℝ) := Nat.cast_pos.mpr hkN
  have hnk : ((k-1:ℕ):ℝ)+1 = (k:ℝ) := by exact_mod_cast Nat.sub_add_cancel hkN
  have hscale := normalized_outer_scale hp hq
  change max ((Q/P^(1.72:ℝ))^r*((k:ℝ)/kStar P)^(-r-2)) (c j) *
    (Q/P^(1.72:ℝ))^(2-r) = clusterLambda P Q (k-1) (c j)/P^(-5.1772:ℝ)
  rw [← normalized_gain hp hq hkR,← hscale]
  unfold clusterLambda
  rw [hnk,← mul_div_assoc,max_mul_of_nonneg _ _ (by positivity : 0 ≤ Q^(2-r)),
    div_mul_cancel₀ _ (by positivity : Q^(2-r) ≠ 0)]

theorem crossover_error_zero {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    {e : ℝ} (he : 0 < e) :
    Tendsto (fun j => (h.P j:ℝ)^(-e)+(h.P j:ℝ)/(crossoverK (h.P j):ℝ)) atTop (𝓝 0) := by
  have hf := (tendsto_rpow_neg_atTop he).comp h.p_top
  have hg := (tendsto_rpow_neg_atTop (show 0 < alpha-1 by norm_num [alpha])).comp h.p_top
  have hd := hg.div (crossover_scale h) one_ne_zero
  rw [zero_div] at hd
  have ht := hf.add hd
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [crossover_bracket h] with j _
  let P : ℝ := h.P j
  let k := crossoverK P
  have hp : 0 < P := Nat.cast_pos.mpr (ReadyPairs.den_pos hw (h.index j+1))
  change P^(-e)+P^(-(alpha-1))/((k:ℝ)/kStar P) = _
  rw [div_div_eq_mul_div]
  have hprod : P^(-(alpha-1))*kStar P=P := by
    unfold kStar
    rw [← Real.rpow_add hp,show -(alpha-1)+alpha=(1:ℝ) by ring,Real.rpow_one]
  rw [hprod]

end KAM.III.ReadyPairs
