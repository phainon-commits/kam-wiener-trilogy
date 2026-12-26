import KAM.III.SlowPowers

/-! All earlier jumps enter through the last completed pair. -/
noncomputable section
namespace KAM.III.Slow
open KAM.I KAM.I.Strip KAM.II

variable {ω : ℝ} {hw : Irrational ω} {d δ : ℝ}

theorem past_Q (h : SparsePairs hw) {k j : ℕ} (hk : h.index k < h.index (j+1)) :
    (h.Q k:ℝ) ≤ (h.P (j+1):ℝ)^(101/602:ℝ) := by
  have hm : Monotone h.index := monotone_nat_of_le_succ fun i =>
    (Nat.le_add_right _ 2).trans (h.separated i)
  have h' : k ≤ j := by
    by_contra! hc
    exact hk.not_ge (hm hc)
  exact le_trans (Nat.cast_le.mpr (den_mono hw (Nat.add_le_add_right (hm h') 2))) (h.previous_Q j)

theorem past_den (h : SparsePairs hw) (j i : ℕ) (hi : i < h.index (j+1)) (hb : budget d δ) :
    (CF.den hw (i+1):ℝ)^2 ≤ 16 * (h.P (j+1):ℝ)^δ * (CF.den hw i:ℝ)^(r-d) := by
  have hp : (1:ℝ) ≤ h.P (j+1) := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hq : (1:ℝ) ≤ CF.den hw i := Nat.one_le_cast.mpr (SparsePairs.den_pos hw i)
  have hy := Nat.cast_nonneg (α := ℝ) (CF.den hw (i+1))
  by_cases he : ∃ k, i = h.index k ∨ i = h.index k+1
  · obtain ⟨k,hk|hk⟩ := he
    · subst i
      have hQ := past_Q h hi
      have hP : (h.U k:ℝ)^2 ≤ h.P k := by exact_mod_cast (h.P_bounds k).1
      have hP' : (h.P k:ℝ) ≤ 2*(h.U k:ℝ)^2 := by exact_mod_cast (h.P_bounds k).2
      rw [← Real.rpow_two] at hP'
      refine past_power (σ := 2) (e := 3.44) hp hq hy (by norm_num) ?_ hP' ?_ ?_
      · rw [show (3.44:ℝ) = 2*1.72 by norm_num,
          Real.rpow_mul (by positivity), Real.rpow_two]
        have H := Real.rpow_le_rpow (sq_nonneg _) hP (by norm_num : (0:ℝ) ≤ 1.72)
        exact H.trans (by linarith [(h.Q_bounds k).1])
      · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3.44)]
        exact max_le (by norm_num) (by unfold r; linarith [hb.2.1])
      · convert hb.2.2.2.2.1 using 1; norm_num
    · subst i
      have hQ := past_Q h (show h.index k < h.index (j+1) by omega)
      refine past_power (σ := 1.72) (e := 1.72) hp hq hy (by norm_num) ?_ (h.Q_bounds k).2 ?_ ?_
      · change (h.P k:ℝ)^(1.72:ℝ) ≤ _
        linarith [(h.Q_bounds k).1]
      · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1.72)]
        exact max_le (by norm_num) (by unfold r; linarith [hb.2.1])
      · convert hb.2.2.2.2.2 using 1; norm_num
  · refine ordinary_power hp hq hy hb ?_ ?_
    · have ha := (Nat.pow_le_pow_left (den_mono hw hi.le) 2).trans (h.P_bounds (j+1)).1
      exact_mod_cast ha
    · by_cases hz : i=0
      · subst i; rw [h.initial,CF.den_zero]; norm_num
      rw [h.ordinary i (by omega) (fun k => ⟨fun e => he ⟨k,.inl e⟩,fun e => he ⟨k,.inr e⟩⟩),
        Nat.cast_add,two_mul]
      exact add_le_add le_rfl (Nat.cast_le.mpr (den_mono hw (Nat.sub_le i 1)))

theorem past_small (h : SparsePairs hw) (j k : ℕ) (hk : 0 < k) (ht : k < h.U (j+1))
    (hb : budget d δ) :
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
  refine (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) ht' 2).trans ((past_den h j i hs hb).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr hi) (by unfold r; linarith [hb.2.1])) (by positivity)

end KAM.III.Slow
