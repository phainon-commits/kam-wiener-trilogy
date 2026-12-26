import KAM.III.PairQuietArith

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Slow
open Wiener (X proj)

variable {ω : ℝ} {hw : Irrational ω} (h : Realization hw)

include h

theorem Realization.below_U_quiet (j k : ℕ) (hq : (blocks j).loud=false)
    (hk : 0 < k) (hu : k < (blocks j).U.curr) :
    (chord ω k)⁻¹ ≤ ((blocks j).before.curr:ℝ)+(k:ℝ) := by
  have hc := chord_pos hw (by exact_mod_cast hk.ne' : (k:ℤ) ≠ 0)
  by_cases he : k < (blocks j).before.curr
  · have hw' : k < CF.den hw (words j).length := by rwa [← h.previous j]
    have hb := High.before_den hw hk hw'
    rw [← h.previous j] at hb
    have hh := inv_nonneg.mpr hc.le
    have h₁ : (chord ω k)⁻¹ ≤ ((blocks j).before.curr:ℝ) := by
      by_contra! hn
      exact (not_lt_of_ge hb) (pow_lt_pow_left₀ hn (by positivity) (by decide))
    exact h₁.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨i,hi,hi'⟩ := CF.bracket hw hk
  have hstart : (words j).length ≤ i := by
    by_contra! ht
    exact hi'.not_ge ((den_mono hw (Nat.succ_le_of_lt ht)).trans (by
      rw [← h.previous j]
      exact le_of_not_gt he))
  have hend : i < uIndex j := by
    by_contra! ht
    exact hu.not_ge ((by rw [h.U j]; exact den_mono hw ht :
      (blocks j).U.curr ≤ CF.den hw i).trans hi)
  let v := CF.pair hw i
  have hh := (v.chord_pair (hi.trans_lt hi')).1.trans
    (mul_le_mul_of_nonneg_left (v.chord_best (hi.trans_lt hi') hk hi') v.Qpos.le)
  have hInv : (chord ω k)⁻¹ ≤ (CF.den hw (i+1):ℝ)/2 := by
    apply (inv_le_iff_one_le_mul₀ hc).2
    change 2 ≤ (CF.den hw (i+1):ℝ)*chord ω k at hh
    linarith
  have hm := h.quiet_ordinary j i hq hstart hend
  have hiR : (CF.den hw i:ℝ) ≤ k := Nat.cast_le.mpr hi
  have hp : 0 ≤ ((blocks j).before.curr:ℝ) := by positivity
  linarith

theorem Realization.quiet_small (j k : ℕ) (hq : (blocks j).loud=false)
    (hk : 0 < k) (hu : k < (blocks j).U.curr) {d δ : ℝ} (hb : budget d δ)
    (hd : d=1 ∨ 0.01 ≤ δ) :
    (chord ω k)⁻¹ ^ 2 ≤ 16*((blocks j).P.curr:ℝ)^δ*(k:ℝ)^(r-d) := by
  obtain ⟨i,hi,hi'⟩ := CF.bracket hw hk
  have hend : i < uIndex j := by
    by_contra! ht
    exact hu.not_ge ((by rw [h.U j]; exact den_mono hw ht :
      (blocks j).U.curr ≤ CF.den hw i).trans hi)
  let v := CF.pair hw i
  have hh := (v.chord_pair (hi.trans_lt hi')).1.trans
    (mul_le_mul_of_nonneg_left (v.chord_best (hi.trans_lt hi') hk hi') v.Qpos.le)
  have hc := chord_pos hw (by exact_mod_cast hk.ne' : (k:ℤ)≠0)
  have hInv : (chord ω k)⁻¹ ≤ (CF.den hw (i+1):ℝ) :=
    (inv_le_iff_one_le_mul₀ hc).2 ((by norm_num : (1:ℝ)≤2).trans hh)
  refine (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hInv 2).trans
    ((h.past_moment_quiet j i hq hend hb hd).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr hi) (by linarith only [hb.2.1,show 4≤r by norm_num [r]])) (by positivity)

theorem Realization.global_point (i : ℕ) (hi : 0 < i) :
    (chord ω i)⁻¹ ^ 2 ≤ (i:ℝ)^(4:ℝ) := by
  have hi' : (i:ℤ)≠0 := by exact_mod_cast hi.ne'
  have hh := h.data.divisor i hi'
  change 1 ≤ chord ω i*|((i:ℤ):ℝ)|^(2:ℝ) at hh
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),Real.rpow_two,mul_comm] at hh
  have hc := chord_pos hw hi'
  exact (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) ((inv_le_iff_one_le_mul₀ hc).2 hh) 2).trans_eq
    (by rw [← pow_mul,← Real.rpow_natCast]; norm_num)

omit h in
theorem Block.half_scale (b : Block) : (b.P.curr:ℝ)^(1/2:ℝ) ≤ 2*(b.U.curr:ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hh := b.D_square
  have hU := b.U_valid.2
  have hq := Nat.le_mul_of_pos_left b.U.curr (b.U_valid.1.trans_le b.U_valid.2)
  have hp : (b.P.curr:ℝ) ≤ 2*(b.U.curr:ℝ)^2 := by
    exact_mod_cast (show b.P.curr ≤ 2*b.U.curr^2 by
      change b.U.curr*b.U.curr+b.U.prev ≤ _
      rw [pow_two]
      omega)
  nlinarith only [hp,sq_nonneg (b.U.curr:ℝ)]

theorem Realization.quiet_prefix (j : ℕ) (hq : (blocks j).loud=false)
    {S d δ : ℝ} (hS₁ : 1 ≤ S) (hS : S ≤ ((blocks j).P.curr:ℝ)^(0.49999:ℝ))
    (hd : budget d δ) (hd' : d=1 ∨ 0.01 ≤ δ) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M (fixedGap+4) ∧
      M^2*S^(d-r) ≤ spacingConstant*gapCost fixedGap*((blocks j).P.curr:ℝ)^δ := by
  let b := blocks j
  let p := (b.P.curr:ℝ)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hs := zero_lt_one.trans_le hS₁
  have hG := gapCost_pos gap_ge
  have hc (i : ℕ) (hi : 0 < i) : (chord ω i)⁻¹ ^ 2 ≤
      gapCost fixedGap*p^δ*S^(r-d)*(1+(i:ℝ)/S)^(fixedGap+4) := by
    by_cases hu : i < b.U.curr
    · have hr : 0 ≤ r-d := by linarith only [hd.2.1,show 4≤r by norm_num [r]]
      have hy : (1:ℝ) ≤ 1+(i:ℝ)/S := le_add_of_nonneg_right (by positivity)
      have he : (i:ℝ) ≤ S*(1+(i:ℝ)/S) := by
        have hf : S*((i:ℝ)/S)=i := by field_simp
        rw [mul_add,mul_one,hf]
        exact le_add_of_nonneg_left hs.le
      refine (h.quiet_small j i hq hi hu hd hd').trans ?_
      rw [mul_assoc (gapCost fixedGap*p^δ)]
      apply mul_le_mul (mul_le_mul_of_nonneg_right (gapCost_ge gap_ge) (by positivity)) ?_
        (by positivity) (by positivity)
      refine (Real.rpow_le_rpow (by positivity) he hr).trans ?_
      rw [Real.mul_rpow hs.le (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy
        (by unfold r; linarith [hd.1,gap_long])) (by positivity)
    · exact (h.global_point i hi).trans (slow_cross gap_ge gap_long hp b.half_scale hS₁ hS
        (Nat.cast_le.mpr (le_of_not_gt hu)) hd)
  obtain ⟨M,hM,hm,he⟩ := prefix_of_point hw hs (by positivity) (by linarith [gap_sum]) hc
  refine ⟨M,hM,hm,le_of_eq ?_⟩
  rw [he,← mul_assoc,← mul_assoc,mul_assoc _ (S^(r-d)),← Real.rpow_add hs,sub_add_sub_cancel,
    sub_self,Real.rpow_zero,mul_one]

theorem Realization.quiet_moment (j : ℕ) (hq : (blocks j).loud=false)
    {C : ℝ} (reg : Shell.Regime ω 2 1 C r) {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    {N : ℕ} (hN : (N:ℝ) ≤ ((blocks j).P.curr:ℝ)^(0.49999:ℝ))
    {m : ℕ} {δ : ℝ} (hd : budget m δ) (hd' : (m:ℝ)=1 ∨ 0.01 ≤ δ) :
    Mem (Slow.width N) (jet m (axis ω r 0 (proj N f))) ∧
    size (Slow.width N) (jet m (axis ω r 0 (proj N f))) ≤
      constant m*((blocks j).P.curr:ℝ)^δ*‖f‖ := by
  have hm : m ≤ 7 := by
    have he : (m:ℝ) ≤ 7 := by linarith [hd.2.1]
    exact_mod_cast he
  have h₁ (i : ℕ) (hi : 0 < i) (hi' : i ≤ N) :=
    h.quiet_prefix j hq (Nat.one_le_cast.mpr hi) ((Nat.cast_le.mpr hi').trans hN) hd hd'
  obtain ⟨hu,hv⟩ := prefix_moment h.data reg le_rfl hf hm (by linarith [gap_sum]) h₁
  refine ⟨hu,hv.trans ?_⟩
  rw [← mul_assoc (512^m*cost (fixedGap+4))]
  exact mul_le_mul_of_nonneg_left (Wiener.proj_norm _ _)
    (mul_nonneg (constant_pos m).le (by positivity))

end KAM.III.History
