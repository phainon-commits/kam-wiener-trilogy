import KAM.III.PairQuietCellData
import KAM.III.SlowCoarse

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Slow KAM.III.Flow KAM.III.Moment
open Wiener (X proj)

theorem Realization.quiet_tail_prefix {ω : ℝ} {hw : Irrational ω} (h : Realization hw)
    (j : ℕ) (hq : (blocks j).loud=false) {S : ℝ} (hS₁ : 1 ≤ S)
    (hS : S ≤ ((blocks j).P.curr:ℝ)^(0.49999:ℝ)) :
    let p := ((blocks j).P.curr:ℝ)
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M (fixedGap+4) ∧
      M^2=spacingConstant*(gapCost fixedGap*(ceiling p S)^2) := by
  dsimp only
  let b := blocks j
  let p := (b.P.curr:ℝ)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hs := zero_lt_one.trans_le hS₁
  have hCeil := ceiling_pos (zero_lt_one.trans_le hp) S
  have hg := gapCost_pos gap_ge
  apply prefix_of_point hw hs (by positivity) (by linarith [gap_sum])
  intro i hi
  by_cases hU : i < b.U.curr
  · let y := 1+(i:ℝ)/S
    have hy : 1 ≤ y := le_add_of_nonneg_right (by positivity)
    have hprev : (b.before.curr:ℝ) ≤ ceiling p S := b.previous_bound.trans
      ((Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (0.005:ℝ) ≤ 101/602)).trans (le_max_left _ _))
    have hSi : (i:ℝ) ≤ S*y := by
      dsimp [y]
      rw [mul_add,mul_one,mul_div_cancel₀ _ hs.ne']
      linarith only [hs]
    have hSi' := hSi.trans (mul_le_mul_of_nonneg_right (le_max_right (p^(101/602:ℝ)) S)
      (zero_le_one.trans hy))
    have hprev' := hprev.trans (le_mul_of_one_le_right hCeil.le hy)
    have hInv := (h.below_U_quiet j i hq hi hU).trans (add_le_add hprev' hSi')
    have hInv₀ : 0 ≤ (chord ω i)⁻¹ :=
      inv_nonneg.mpr (chord_pos hw (by exact_mod_cast hi.ne' : (i:ℤ)≠0)).le
    refine (pow_le_pow_left₀ hInv₀ hInv 2).trans ?_
    change (ceiling p S*y+ceiling p S*y)^2 ≤ _
    rw [show (ceiling p S*y+ceiling p S*y)^2=4*(ceiling p S)^2*y^(2:ℝ) by rw [Real.rpow_two]; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [gapCost_ge gap_ge]) (sq_nonneg _))
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith [gap_sum])) (by positivity) (by positivity)
  · exact (h.global_point i hi).trans (tail_cross hp b.half_scale hS₁ hS
      (Nat.cast_le.mpr (le_of_not_gt hU)))

theorem Realization.quiet_tail_moment {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hq : (blocks j).loud=false)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (ho : ‖f‖ ≤ 1)
    {K L : ℕ} (hK : (K:ℝ) ≤ ((blocks j).P.curr:ℝ)^(0.49999:ℝ))
    (hL : L=⌊cutoff (blocks j).P.curr⌋₊) (hl : L ≤ K) {d : ℕ} (hd : d ≤ 2) :
    Mem (Slow.width K) (jet d (band ω r 0 f L K)) ∧
      size (Slow.width K) (jet d (band ω r 0 f L K)) ≤ tailCharge d (blocks j).P.curr := by
  let p := ((blocks j).P.curr:ℝ)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  let δ := (-0.0256+0.11999*((d:ℝ)-2):ℝ)
  have h₁ (i : ℕ) (hi : L < i) (hi' : i ≤ K) :
      ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω i M (fixedGap+4) ∧
        M^2 * (i:ℝ)^((d:ℝ)-r) ≤ spacingConstant*gapCost fixedGap*p^δ := by
    have ho' : cutoff p < (i:ℝ) := Nat.lt_of_floor_lt (hL ▸ hi)
    obtain ⟨M,hM,hm,he⟩ := h.quiet_tail_prefix j hq (Nat.one_le_cast.mpr (by omega : 0 < i))
      ((Nat.cast_le.mpr hi').trans hK)
    refine ⟨M,hM,hm,?_⟩
    rw [he,← mul_assoc,mul_assoc (spacingConstant*gapCost fixedGap)]
    exact mul_le_mul_of_nonneg_left (tail_price hp ho'.le (by exact_mod_cast hd))
      (mul_nonneg spacingConstant_pos.le (gapCost_pos gap_ge).le)
  have h₂ := band_moment h.data reg hl le_rfl hf (show d ≤ 7 by omega) (by linarith [gap_sum]) h₁
  have h₃ : ‖proj K f‖-‖proj L f‖ ≤ 1 :=
    (sub_le_self _ (norm_nonneg _)).trans ((Wiener.proj_norm _ _).trans ho)
  refine ⟨h₂.1,h₂.2.trans ?_⟩
  rw [← mul_assoc (512^d*cost (fixedGap+4))]
  exact mul_le_of_le_one_right (mul_nonneg (constant_pos d).le (by positivity)) h₃

end KAM.III.History
