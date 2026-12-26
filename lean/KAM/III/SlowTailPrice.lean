import KAM.III.SlowTailGap

/-! Power savings above the lower cutoff, uniform up to the last slow shell. -/
noncomputable section
namespace KAM.III.Slow
open KAM.I KAM.I.Strip KAM.II
open Wiener (X proj)

variable {ω p x V S t C : ℝ} {hw : Irrational ω} {f : X} {j K L : ℕ}


theorem tail_cost (hp : 1 ≤ p) (hs : cutoff p ≤ S) :
    ceiling p S ^ 2 * S^((2:ℝ)-r) ≤ p^(-0.0256:ℝ) := by
  have h₀ := zero_lt_one.trans_le hp
  have h₁ : 0 < cutoff p := Real.rpow_pos_of_pos h₀ _
  have h₂ := h₁.trans_le hs
  unfold ceiling
  rcases le_total (p^(101/602:ℝ)) S with h|h
  · rw [max_eq_right h,← Real.rpow_two,← Real.rpow_add h₂]
    refine (Real.rpow_le_rpow_of_nonpos h₁ hs (by norm_num [r] : (2:ℝ)+(2-r) ≤ 0)).trans ?_
    rw [cutoff,← Real.rpow_mul h₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num [r])
  · rw [max_eq_left h,← Real.rpow_two,← Real.rpow_mul h₀.le]
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos h₁ hs (by norm_num [r] : (2:ℝ)-r ≤ 0)) (by positivity)).trans ?_
    rw [cutoff,← Real.rpow_mul h₀.le,← Real.rpow_add h₀]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num [r])

theorem tail_price {d : ℝ} (hp : 1 ≤ p) (hs : cutoff p ≤ S) (hd : d ≤ 2) :
    ceiling p S ^ 2 * S^(d-r) ≤ p^(-0.0256+0.11999*(d-2):ℝ) := by
  have h₀ := zero_lt_one.trans_le hp
  have h₁ : 0 < cutoff p := Real.rpow_pos_of_pos h₀ _
  have h₂ := h₁.trans_le hs
  have he := mul_le_mul (tail_cost hp hs)
    (Real.rpow_le_rpow_of_nonpos h₁ hs (sub_nonpos.mpr hd)) (by positivity) (by positivity)
  rwa [mul_assoc,← Real.rpow_add h₂, show (2:ℝ)-r+(d-2) = d-r by ring,
    cutoff,← Real.rpow_mul h₀.le,← Real.rpow_add h₀] at he

theorem tail_moment (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ho : ‖f‖ ≤ 1)
    (hK : (K:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ))
    (hL : L = ⌊cutoff (h.P (j+1))⌋₊) (hl : L ≤ K) {d : ℕ} (hd : d ≤ 2) :
    Mem (width K) (jet d (band ω r 0 f L K)) ∧
      size (width K) (jet d (band ω r 0 f L K)) ≤
      constant d * (h.P (j+1):ℝ)^(-0.0256+0.11999*((d:ℝ)-2):ℝ) := by
  let p := (h.P (j+1):ℝ)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  let δ := (-0.0256+0.11999*((d:ℝ)-2):ℝ)
  have h₁ (i : ℕ) (hi : L < i) (hi' : i ≤ K) :
      ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω i M (fixedGap+4) ∧
        M^2 * (i:ℝ)^((d:ℝ)-r) ≤ spacingConstant * gapCost fixedGap * p^δ := by
    have ho' : cutoff p < (i:ℝ) := Nat.lt_of_floor_lt (hL ▸ hi)
    obtain ⟨M,hM,hm,he⟩ := tail_prefix h j (Nat.one_le_cast.mpr (by omega : 0 < i))
      ((Nat.cast_le.mpr hi').trans hK)
    refine ⟨M,hM,hm,?_⟩
    rw [he,← mul_assoc,mul_assoc (spacingConstant * gapCost fixedGap)]
    exact mul_le_mul_of_nonneg_left (tail_price hp ho'.le (by exact_mod_cast hd))
      (mul_nonneg spacingConstant_pos.le (gapCost_pos gap_ge).le)
  have h₂ := band_moment h.data reg hl le_rfl hf (show d ≤ 7 by omega) (by linarith [gap_sum]) h₁
  have h₃ : ‖proj K f‖-‖proj L f‖ ≤ 1 :=
    (sub_le_self _ (norm_nonneg _)).trans ((Wiener.proj_norm _ _).trans ho)
  refine ⟨h₂.1,h₂.2.trans ?_⟩
  rw [← mul_assoc (512^d*cost (fixedGap+4))]
  exact mul_le_of_le_one_right (mul_nonneg (constant_pos d).le (by positivity)) h₃

end KAM.III.Slow
