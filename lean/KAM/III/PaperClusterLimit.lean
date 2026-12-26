import KAM.III.PaperCluster

/-! Crossovers with arbitrary asymptotic cutoffs and radius sequences. -/
noncomputable section

namespace KAM.III.Profile
open KAM.I KAM.II Set Filter Topology

variable {ω : ℝ} {hw : Irrational ω}

private theorem crossover_rpow {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1)) (a : ℝ) :
    Tendsto (fun j => (f j)^a) atTop (𝓝 1) := by
  have hc : ContinuousAt (fun x : ℝ => x^a) 1 :=
    Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
  simpa only [Function.comp_def, Real.one_rpow] using hc.tendsto.comp hf

private theorem crossover_unit {f e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, |f j-1| ≤ e j) : Tendsto f atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨a, ha⟩ := Metric.tendsto_atTop.mp he ε hε
  obtain ⟨b, hb⟩ := eventually_atTop.mp h
  refine ⟨max a b, fun j hj => ?_⟩
  have hl := ha j ((le_max_left a b).trans hj)
  rw [Real.dist_eq, sub_zero] at hl
  rw [Real.dist_eq]
  exact (hb j ((le_max_right a b).trans hj)).trans_lt ((le_abs_self _).trans_lt hl)

theorem thm_cluster_crossover_general (h : SparsePairs hw) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (N : ℕ → ℕ) (t : ℕ → ℝ),
      Tendsto (fun j => ((N j:ℝ)+1)/kStar (h.P j)) atTop (𝓝 1) →
      (∀ᶠ j in atTop, 0 < t j ∧ t j ≤ t₀) →
      (∀ T₁ : ℝ, 0 ≤ T₁ →
        Tendsto (fun j => clusterBudget (h.P j) (h.Q j) (t j)) atTop (𝓝 T₁) →
        Tendsto (fun j => actualJ ω r 0 (N j) (fun _ => True) (t j)/
          (t j*rho ω r (N j))) atTop (𝓝 (C T₁/W))) ∧
      (Tendsto (fun j => clusterBudget (h.P j) (h.Q j) (t j)) atTop atTop →
        Tendsto (fun j => actualJ ω r 0 (N j) (fun _ => True) (t j)/
          (t j*rho ω r (N j))) atTop (𝓝 (K/W))) := by
  obtain ⟨t₀, A, j₀, ht₀, _, hest, hcont, _, htop, _, _, _, _⟩ := thm_cluster h
  refine ⟨t₀, ht₀, fun N t hk ht => ?_⟩
  let P (j : ℕ) : ℝ := h.P j
  let Q (j : ℕ) : ℝ := h.Q j
  let k (j : ℕ) : ℝ := (N j:ℝ)+1
  let T (j : ℕ) : ℝ := clusterBudget (P j) (Q j) (t j)
  let R (j : ℕ) : ℝ := rho ω r (N j)
  let J (j : ℕ) : ℝ := actualJ ω r 0 (N j) (fun _ => True) (t j)
  let a : ℝ := 4*Real.pi^2
  let D (j : ℕ) : ℝ := Q j^(2-r)
  let Λ (b : ℕ → ℝ) (j : ℕ) : ℝ := clusterLambda (P j) (Q j) (N j) (b j)
  have hp (j : ℕ) : 0 < P j := Nat.cast_pos.mpr (SparsePairs.den_pos hw (h.index j+1))
  have hq (j : ℕ) : 0 < Q j := Nat.cast_pos.mpr (SparsePairs.den_pos hw (h.index j+2))
  have hkpos (j : ℕ) : 0 < k j := by dsimp [k]; positivity
  have hQs : Tendsto (fun j => Q j/(P j)^(1.72:ℝ)) atTop (𝓝 1) := sparse_Q_scale h
  change Tendsto (fun j => k j/kStar (P j)) atTop (𝓝 1) at hk
  have hp_small : Tendsto (fun j => P j/k j) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (show 0 < alpha-1 by norm_num [alpha])).comp
      (Flow.p_top h)).div hk one_ne_zero
    rw [zero_div] at h
    refine h.congr (fun j => ?_)
    change (P j)^(-(alpha-1))/(k j/kStar (P j)) = _
    rw [div_div_eq_mul_div]
    unfold kStar
    rw [← Real.rpow_add (hp j), show -(alpha-1)+alpha=(1:ℝ) by ring, Real.rpow_one]
  have hk_small : Tendsto (fun j => k j/Q j) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop
      (show 0 < (1.72:ℝ)-alpha by norm_num [alpha])).comp (Flow.p_top h)
    have hlim := (hk.mul hpow).div hQs one_ne_zero
    rw [one_mul, zero_div] at hlim
    refine hlim.congr (fun j => ?_)
    change (k j/kStar (P j)*(P j)^(-((1.72:ℝ)-alpha))) /
      (Q j/(P j)^(1.72:ℝ)) = _
    have hP : (P j)^(-((1.72:ℝ)-alpha))*(P j)^(1.72:ℝ) = kStar (P j) := by
      unfold kStar
      rw [← Real.rpow_add (hp j)]
      congr 1
      ring
    calc
      _ = (k j*((P j)^(-((1.72:ℝ)-alpha))*(P j)^(1.72:ℝ))) /
          (kStar (P j)*Q j) := by
        field_simp [(kStar_pos (hp j)).ne', (hq j).ne',
          (Real.rpow_pos_of_pos (hp j) (1.72:ℝ)).ne'] <;> ring
      _ = k j/Q j := by
        rw [hP]
        field_simp [(kStar_pos (hp j)).ne', (hq j).ne']
  have hbracket : ∀ᶠ j in atTop, h.P j ≤ N j+1 ∧ N j+1 ≤ h.Q j := by
    filter_upwards [(tendsto_order.mp hp_small).2 1 zero_lt_one,
      (tendsto_order.mp hk_small).2 1 zero_lt_one] with j hleft hright
    have hl := (div_lt_iff₀ (hkpos j)).1 hleft
    have hr := (div_lt_iff₀ (hq j)).1 hright
    rw [one_mul] at hl hr
    have hl' : (h.P j:ℝ) ≤ ((N j+1:ℕ):ℝ) := by simpa [P, k] using hl.le
    have hr' : ((N j+1:ℕ):ℝ) ≤ (h.Q j:ℝ) := by simpa [Q, k] using hr.le
    exact ⟨Nat.cast_le.mp hl', Nat.cast_le.mp hr'⟩
  have herr (e : ℝ) (he : 0 < e) :
      Tendsto (fun j => A*((P j)^(-e)+P j/k j)) atTop (𝓝 0) := by
    have he' := (((tendsto_rpow_neg_atTop he).comp (Flow.p_top h)).add hp_small).const_mul A
    simpa using he'
  have hE : ∀ᶠ j in atTop,
      |a*R j/Λ (fun _ => W) j-1| ≤ A*clusterLinearError (P j) (N j) ∧
      |a*J j/(t j*Λ (fun i => C (T i)) j)-1| ≤ A*clusterNonlinearError (P j) (N j) := by
    filter_upwards [eventually_ge_atTop j₀, hbracket, ht] with j hj hb htj
    have he := hest j hj (N j) hb.1 hb.2 (t j) htj.1 htj.2
    exact ⟨he.1, he.2.1⟩
  have hR : Tendsto (fun j => a*R j/Λ (fun _ => W) j) atTop (𝓝 1) :=
    crossover_unit (herr 0.01 (by norm_num)) (hE.mono fun _ he => he.1)
  have hJ : Tendsto (fun j => a*J j/(t j*Λ (fun i => C (T i)) j)) atTop (𝓝 1) :=
    crossover_unit (herr c₀ (by norm_num [c₀])) (hE.mono fun _ he => he.2)
  have hnorm (b : ℕ → ℝ) (B : ℝ) (hb : Tendsto b atTop (𝓝 B)) (hB : 1 ≤ B) :
      Tendsto (fun j => Λ b j / D j) atTop (𝓝 B) := by
    have hg := (crossover_rpow hQs r).mul (crossover_rpow hk (-r-2))
    rw [one_mul] at hg
    have hm := hg.max hb
    rw [max_eq_right hB] at hm
    refine hm.congr (fun j => ?_)
    change max ((Q j/(P j)^(1.72:ℝ))^r*(k j/kStar (P j))^(-r-2)) (b j) = Λ b j / D j
    rw [← normalized_gain (hp j) (hq j) (hkpos j)]
    have hd : 0 < D j := Real.rpow_pos_of_pos (hq j) _
    change _ = max (gain r (P j) (Q j) (k j)) (b j * D j) / D j
    rw [← max_div_div_right hd.le _ _, mul_div_cancel_right₀ _ hd.ne']
  have hW : 1 ≤ W := (by norm_num : (1:ℝ) ≤ 6.85).trans peak_lower
  have hratio (B : ℝ) (hb : Tendsto (fun j => C (T j)) atTop (𝓝 B)) (hB : 1 ≤ B) :
      Tendsto (fun j => J j/(t j * R j)) atTop (𝓝 (B/W)) := by
    have hnJ := hJ.mul (hnorm _ _ hb hB)
    have hnR := hR.mul (hnorm (fun _ => W) W tendsto_const_nhds hW)
    rw [one_mul] at hnJ hnR
    have hl := hnJ.div hnR (zero_lt_one.trans_le hW).ne'
    refine hl.congr (fun j => ?_)
    change (a*J j/(t j*Λ (fun i => C (T i)) j)*(Λ (fun i => C (T i)) j / D j)) /
      (a*R j/Λ (fun _ => W) j*(Λ (fun _ => W) j / D j)) = J j/(t j*R j)
    have ha : a ≠ 0 := by unfold a; positivity
    have hd : D j ≠ 0 := (Real.rpow_pos_of_pos (hq j) _).ne'
    have hf : Λ (fun i => C (T i)) j ≠ 0 := (clusterLambda_pos (hp j) (hq j) _ _).ne'
    have hg : Λ (fun _ => W) j ≠ 0 := (clusterLambda_pos (hp j) (hq j) _ _).ne'
    rw [← div_div (a*J j) (t j), div_mul_div_cancel₀ hf, div_mul_div_cancel₀ hg,
      div_div_div_cancel_right₀ hd, div_div, mul_left_comm (t j) a (R j), mul_div_mul_left _ _ ha]
  constructor
  · intro T₁ hT₁ hT
    have hmem : ∀ᶠ j in atTop, T j ∈ Ici 0 := ht.mono fun j htj => by
      change 0 ≤ clusterBudget (P j) (Q j) (t j)
      unfold clusterBudget
      have htpos := htj.1
      have hPpos := hp j
      have hQpos := hq j
      positivity
    have hwithin : Tendsto T atTop (𝓝[Ici 0] T₁) :=
      tendsto_nhdsWithin_iff.mpr ⟨hT, hmem⟩
    exact hratio _ ((hcont T₁ hT₁).tendsto.comp hwithin) (hW.trans (W_le_C hT₁))
  · intro hT
    have hK : 1 ≤ K := hW.trans (by simpa only [B_zero, W] using B_le_K 1 Phase.zero)
    exact hratio _ (htop.comp hT) hK

end KAM.III.Profile
