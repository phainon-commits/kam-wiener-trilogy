import KAM.III.SlowDen
import KAM.Supplement.WidePrevious

/-! Past record weights with a bounded delay and arbitrary fixed prefix. -/
noncomputable section
namespace KAM.III.Slow

open KAM.I KAM.I.Strip KAM.II

def budgetR (d δ : ℝ) : Prop :=
  budget d δ ∧ 0.000001 ≤ δ ∧
    0.167775*(max 0 (d-r+4)/3.44) ≤ δ ∧
    0.167775*(max 0 (d-r+3.44)/1.72) ≤ δ

theorem budget_twoR : budgetR 2 0.0484 := by norm_num [budgetR,budget,r,max_def]
theorem budget_threeR : budgetR 3 0.14 := by norm_num [budgetR,budget,r,max_def]
theorem budget_fourR : budgetR 4 0.496 := by norm_num [budgetR,budget,r,max_def]

theorem past_powerR {p q y d δ σ e : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hy : 0 ≤ y) (he : 0 < e)
    (hQ : q^e ≤ 2*p^(0.167775:ℝ)) (hσ : y ≤ 2*q^σ)
    (hc : max 0 (d-r+2*σ)/e ≤ 2)
    (hb : (0.167775)*(max 0 (d-r+2*σ)/e) ≤ δ) :
    y^2 ≤ 16 * p^δ * q^(r-d) := by
  have hp' := zero_lt_one.trans_le hp
  have hq' := zero_lt_one.trans_le hq
  let a := max 0 (d-r+2*σ)/e
  have ha : 0 ≤ a := div_nonneg (le_max_left _ _) he.le
  have heq : e*a = max 0 (d-r+2*σ) := mul_div_cancel₀ _ he.ne'
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hq'.le _) hQ ha
  rw [← Real.rpow_mul hq'.le,Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul hp'.le] at h
  have h' : q^(e*a) ≤ (2:ℝ)^2*p^δ := by
    refine h.trans (mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hp hb)
      (by positivity) (by norm_num))
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
  have he' : σ*2 ≤ e*a+(r-d) := by rw [heq]; linarith [le_max_right 0 (d-r+2*σ)]
  calc
    y^2 ≤ (2*q^σ)^2 := pow_le_pow_left₀ hy hσ _
    _ = (2:ℝ)^2*q^(σ*2) := by rw [mul_pow,Real.rpow_mul hq'.le,Real.rpow_two]
    _ ≤ (2:ℝ)^2*q^(e*a+(r-d)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq he') (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_add hq']
      have hm := mul_le_mul_of_nonneg_right h' (Real.rpow_nonneg hq'.le (r-d))
      linarith only [hm]

variable {ω : ℝ} {hw : Irrational ω} {d δ : ℝ}

theorem past_QR (h : ReadyPairs hw) {k j : ℕ} (hk : h.index k < h.index (j+1)) :
    (h.Q k:ℝ) ≤ (h.P (j+1):ℝ)^(0.167775:ℝ) := by
  have h' : k ≤ j := by
    by_contra! hc
    exact hk.not_ge (h.index_mono hc)
  exact le_trans (Nat.cast_le.mpr (den_mono hw (Nat.add_le_add_right (h.index_mono h') 2)))
    (h.previous_Q j)

private theorem past_firstR (h : ReadyPairs hw) {j k i : ℕ}
    (hk : h.index k < h.index (j+1)) (hi : (CF.den hw i:ℝ) ≤ h.U k)
    (hstep : (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ)^(2:ℝ)) (hb : budgetR d δ) :
    (CF.den hw (i+1):ℝ)^2 ≤ 16*(h.P (j+1):ℝ)^δ*(CF.den hw i:ℝ)^(r-d) := by
  have hp : (1:ℝ) ≤ h.P (j+1) := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hq : (1:ℝ) ≤ CF.den hw i := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw i)
  have hy := Nat.cast_nonneg (α := ℝ) (CF.den hw (i+1))
  have hQ := past_QR h hk
  have hP : (CF.den hw i:ℝ)^2 ≤ h.P k :=
    (pow_le_pow_left₀ (by positivity) hi 2).trans (by exact_mod_cast (h.P_bounds k).1)
  refine past_powerR (σ:=2) (e:=3.44) hp hq hy (by norm_num) ?_ hstep ?_ ?_
  · rw [show (3.44:ℝ) = 2*1.72 by norm_num,Real.rpow_mul (by positivity),Real.rpow_two]
    have H := Real.rpow_le_rpow (sq_nonneg _) hP (by norm_num : (0:ℝ) ≤ 1.72)
    exact H.trans (by linarith only [(h.Q_bounds k).1,hQ])
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3.44)]
    exact max_le (by norm_num) (by unfold r; linarith [hb.1.2.1])
  · simpa only [mul_comm (2:ℝ),show (2:ℝ)*2=4 by norm_num] using hb.2.2.1

theorem past_denR (h : ReadyPairs hw) (j i : ℕ) (hi : i < h.index (j+1)) (hb : budgetR d δ) :
    (CF.den hw (i+1):ℝ)^2 ≤ 16 * (h.P (j+1):ℝ)^δ * (CF.den hw i:ℝ)^(r-d) := by
  have hp : (1:ℝ) ≤ h.P (j+1) := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hq : (1:ℝ) ≤ CF.den hw i := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw i)
  have hy := Nat.cast_nonneg (α := ℝ) (CF.den hw (i+1))
  by_cases hprefix : i < h.index 0
  · rcases h.successor_split i with hstep|hstep
    · exact past_firstR h (k:=0)
        (by have hg := h.separated j; have hm := h.index_mono (Nat.zero_le j); omega)
        (Nat.cast_le.mpr (den_mono hw hprefix.le)) hstep hb
    · have hH := h.H_small (j+1)
      have hH' : h.H ≤ (h.P (j+1):ℝ)^(0.0000001:ℝ) := hH
      have hiδ : (CF.den hw (i+1):ℝ)^2 ≤ (h.P (j+1):ℝ)^δ := by
        refine (pow_le_pow_left₀ hy (hstep.trans hH') 2).trans ?_
        rw [← Real.rpow_two,← Real.rpow_mul (zero_le_one.trans hp)]
        exact Real.rpow_le_rpow_of_exponent_le hp (by linarith only [hb.2.1])
      have hqr : 1 ≤ (CF.den hw i:ℝ)^(r-d) :=
        Real.one_le_rpow hq (by unfold r; linarith only [hb.1.2.1])
      calc
        _ ≤ (h.P (j+1):ℝ)^δ := hiδ
        _ ≤ 16*(h.P (j+1):ℝ)^δ := le_mul_of_one_le_left (by positivity) (by norm_num)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hqr
  · have hstart : h.index 0 ≤ i := le_of_not_gt hprefix
    by_cases he : ∃ k, i = h.index k ∨ i = h.index k+1
    · obtain ⟨k,hk|hk⟩ := he
      · subst i
        exact past_firstR h hi le_rfl (h.successor_sharp _ (h.index_mono (Nat.zero_le k))) hb
      · subst i
        have hQ := past_QR h (show h.index k < h.index (j+1) by omega)
        refine past_powerR (σ:=1.72) (e:=1.72) hp hq hy (by norm_num) ?_ (h.Q_bounds k).2 ?_ ?_
        · change (h.P k:ℝ)^(1.72:ℝ) ≤ _
          linarith only [(h.Q_bounds k).1,hQ]
        · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1.72)]
          exact max_le (by norm_num) (by unfold r; linarith [hb.1.2.1])
        · convert hb.2.2.2 using 1
          norm_num
    · refine ordinary_power hp hq hy hb.1 ?_ ?_
      · have ha := (Nat.pow_le_pow_left (den_mono hw hi.le) 2).trans (h.P_bounds (j+1)).1
        exact_mod_cast ha
      · rw [h.ordinary i hstart (fun k => ⟨fun e => he ⟨k,.inl e⟩,fun e => he ⟨k,.inr e⟩⟩),
          Nat.cast_add,two_mul]
        exact add_le_add le_rfl (Nat.cast_le.mpr (den_mono hw (Nat.sub_le i 1)))

theorem past_smallR (h : ReadyPairs hw) (j k : ℕ) (hk : 0 < k) (ht : k < h.U (j+1))
    (hb : budgetR d δ) :
    (chord ω k)⁻¹ ^ 2 ≤ 16 * (h.P (j+1):ℝ)^δ * (k:ℝ)^(r-d) := by
  obtain ⟨i,hi,hi'⟩ := CF.bracket hw hk
  have hs : i < h.index (j+1) := by
    by_contra! hh
    exact ht.not_ge ((den_mono hw hh).trans hi)
  let u := CF.pair hw i
  have hlu : u.q < u.Q := hi.trans_lt hi'
  have hh := (u.chord_pair hlu).1.trans
    (mul_le_mul_of_nonneg_left (u.chord_best hlu hk hi') u.Qpos.le)
  have hc := chord_pos hw (by exact_mod_cast hk.ne' : (k:ℤ) ≠ 0)
  have ht' : (chord ω k)⁻¹ ≤ (CF.den hw (i+1):ℝ) :=
    (inv_le_iff_one_le_mul₀ hc).mpr (le_trans (by norm_num : (1:ℝ) ≤ 2) hh)
  refine (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) ht' 2).trans ((past_denR h j i hs hb).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr hi) (by unfold r; linarith [hb.1.2.1])) (by positivity)

end KAM.III.Slow
