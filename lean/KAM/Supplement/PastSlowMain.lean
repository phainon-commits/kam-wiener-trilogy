import KAM.III.SlowMain
import KAM.Supplement.PastSlowDen

/-! The slow moments through the original slow cutoff on the wider history. -/
noncomputable section
namespace KAM.III.Slow

open KAM.I KAM.I.Strip KAM.II
open Wiener (X proj)

variable {ω : ℝ} {hw : Irrational ω} {C S d δ : ℝ}

theorem half_scaleR (h : ReadyPairs hw) (j : ℕ) :
    (h.U j:ℝ) ≤ (h.P j:ℝ)^(1/2:ℝ) ∧ (h.P j:ℝ)^(1/2:ℝ) ≤ 2*h.U j := by
  have hp := h.P_bounds j
  rw [← Real.sqrt_eq_rpow]
  constructor
  · exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hp.1)
  · apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have hn : (h.P j:ℝ) ≤ 2*(h.U j:ℝ)^2 := by exact_mod_cast hp.2
    nlinarith [sq_nonneg (h.U j:ℝ)]

theorem late_global_pointR (h : ReadyPairs hw) (j i : ℕ) (hi : 0 < i)
    (hu : h.U j ≤ i) : (chord ω i)⁻¹ ^ 2 ≤ (i:ℝ)^(4:ℝ) := by
  obtain ⟨n,hn,hQ⟩ := CF.bracket hw hi
  have hi₀ : (i:ℤ) ≠ 0 := by exact_mod_cast hi.ne'
  have hn₀ : h.index j ≤ n := by
    by_contra! ht
    have he : n+1 ≤ h.index j := by omega
    exact hQ.not_ge ((den_mono hw he).trans hu)
  have hU : (CF.den hw (n+1):ℝ) ≤ 2*(i:ℝ)^2 := by
    have h := h.successor_sharp n ((h.index_mono (Nat.zero_le j)).trans hn₀)
    rw [Real.rpow_two] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hn) 2)
      (by norm_num))
  let p := CF.pair hw n
  have hpq : p.q < p.Q := hn.trans_lt hQ
  have h := (p.chord_pair hpq).1.trans (mul_le_mul_of_nonneg_left
    (p.chord_best hpq hi hQ) p.Qpos.le)
  change 2 ≤ (CF.den hw (n+1):ℝ)*chord ω i at h
  have hc := chord_pos hw hi₀
  have hm := mul_le_mul_of_nonneg_right hU hc.le
  have hinv : (chord ω i)⁻¹ ≤ (i:ℝ)^2 :=
    (inv_le_iff_one_le_mul₀ hc).mpr (by nlinarith only [h,hm])
  refine (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hinv 2).trans_eq ?_
  rw [← pow_mul,← Real.rpow_natCast]
  norm_num

theorem slow_prefixR (h : ReadyPairs hw) (j : ℕ)
    (hs : 1 ≤ S) (hS : S ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) (hd : budgetR d δ) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M (fixedGap+4) ∧
      M^2 * S^(d-r) ≤ spacingConstant * gapCost fixedGap * (h.P (j+1):ℝ)^δ := by
  let p : ℝ := h.P (j+1)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  have hs' := zero_lt_one.trans_le hs
  have hg := gapCost_pos gap_ge
  have hc (i : ℕ) (hi : 0 < i) : (chord ω i)⁻¹ ^ 2 ≤
      gapCost fixedGap * p^δ * S^(r-d) * (1+(i:ℝ)/S)^((fixedGap+4):ℝ) := by
    by_cases hu : i < h.U (j+1)
    · have hr : 0 ≤ r-d := by unfold r; linarith [hd.1.2.1]
      have hy : (1:ℝ) ≤ 1+(i:ℝ)/S := le_add_of_nonneg_right (by positivity)
      have he : (i:ℝ) ≤ S*(1+(i:ℝ)/S) := by
        have hh : S*((i:ℝ)/S) = i := by field_simp
        rw [mul_add,mul_one,hh]
        exact le_add_of_nonneg_left hs'.le
      refine (past_smallR h j i hi hu hd).trans ?_
      rw [mul_assoc (gapCost fixedGap*p^δ)]
      apply mul_le_mul (mul_le_mul_of_nonneg_right (gapCost_ge gap_ge) (by positivity)) ?_
        (by positivity) (by positivity)
      refine (Real.rpow_le_rpow (by positivity) he hr).trans ?_
      rw [Real.mul_rpow hs'.le (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy
        (by unfold r; linarith [hd.1.1,gap_long])) (by positivity)
    · exact (late_global_pointR h (j+1) i hi (le_of_not_gt hu)).trans (slow_cross gap_ge gap_long hp (half_scaleR h (j+1)).2 hs hS
        (Nat.cast_le.mpr (le_of_not_gt hu)) hd.1)
  obtain ⟨M,hM,hm,he⟩ := prefix_of_point hw hs' (by positivity) (by linarith [gap_sum]) hc
  refine ⟨M,hM,hm,le_of_eq ?_⟩
  rw [he,← mul_assoc,← mul_assoc,mul_assoc _ (S^(r-d)),← Real.rpow_add hs',sub_add_sub_cancel,
    sub_self,Real.rpow_zero,mul_one]

theorem slow_momentR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) {N : ℕ}
    (hN : (N:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ))
    {m : ℕ} (hd : budgetR m δ) :
    Mem (width N) (jet m (axis ω r 0 (proj N f))) ∧
    size (width N) (jet m (axis ω r 0 (proj N f))) ≤
      constant m * (h.P (j+1):ℝ)^δ * ‖f‖ := by
  have hm : m ≤ 7 := by
    have he : (m:ℝ) ≤ 7 := by linarith [hd.1.2.1]
    exact_mod_cast he
  have h₁ (i : ℕ) (hi : 0 < i) (hi' : i ≤ N) :=
    slow_prefixR h j (Nat.one_le_cast.mpr hi) ((Nat.cast_le.mpr hi').trans hN) hd
  obtain ⟨hu,hv⟩ := prefix_moment h.data reg le_rfl hf hm (by linarith [gap_sum]) h₁
  refine ⟨hu,hv.trans ?_⟩
  rw [← mul_assoc (512^m*cost (fixedGap+4))]
  exact mul_le_mul_of_nonneg_left (Wiener.proj_norm _ _)
    (mul_nonneg (constant_pos m).le (by positivity))

end KAM.III.Slow
