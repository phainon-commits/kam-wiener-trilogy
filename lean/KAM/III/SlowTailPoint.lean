import KAM.III.SlowMain

/-! The last completed large denominator and the ordinary scale bound all earlier small divisors. -/
noncomputable section
namespace KAM.III.Slow
open KAM.I KAM.I.Strip KAM.II
open Wiener (X proj)

variable {ω p x V S t C : ℝ} {hw : Irrational ω} {f : X} {j K L : ℕ}


def cutoff (p : ℝ) := p^(0.11999:ℝ)
def ceiling (p S : ℝ) := max (p^(101/602:ℝ)) S

theorem ceiling_pos (hp : 0 < p) (S : ℝ) : 0 < ceiling p S :=
  (Real.rpow_pos_of_pos hp _).trans_le (le_max_left _ _)

theorem previous_order (h : SparsePairs hw) (j i : ℕ) (hi : i < h.index (j+1)) :
    (CF.den hw (i+1):ℝ) ≤ (h.P (j+1):ℝ)^(101/602:ℝ) ∨
    (CF.den hw (i+1):ℝ) ≤ 2*CF.den hw i := by
  by_cases he : ∃ k, i = h.index k ∨ i = h.index k+1
  · left
    obtain ⟨k,hk⟩ := he
    have h₀ : h.index k < h.index (j+1) := by omega
    exact (Nat.cast_le.mpr (den_mono hw (by omega : i+1 ≤ h.index k+2))).trans (past_Q h h₀)
  · right
    by_cases hz : i = 0
    · subst i; rw [h.initial,CF.den_zero]; norm_num
    rw [h.ordinary i (by omega) (fun k => ⟨fun e => he ⟨k,.inl e⟩,fun e => he ⟨k,.inr e⟩⟩),
      Nat.cast_add,two_mul]
    exact add_le_add le_rfl (Nat.cast_le.mpr (den_mono hw (Nat.sub_le i 1)))

theorem earlier_inv (h : SparsePairs hw) (j k : ℕ) (hk : 0 < k) (ht : k < h.U (j+1)) :
    (chord ω k)⁻¹ ≤ (h.P (j+1):ℝ)^(101/602:ℝ) ∨ (chord ω k)⁻¹ ≤ 2*k := by
  obtain ⟨i,hi,hi'⟩ := CF.bracket hw hk
  have hs : i < h.index (j+1) := by
    by_contra! hh
    exact ht.not_ge ((den_mono hw hh).trans hi)
  let u := CF.pair hw i
  have hlu : u.q < u.Q := hi.trans_lt hi'
  have hh := (u.chord_pair hlu).1.trans
    (mul_le_mul_of_nonneg_left (u.chord_best hlu hk hi') u.Qpos.le)
  have hc := chord_pos hw (by exact_mod_cast hk.ne' : (k:ℤ) ≠ 0)
  have ha : (chord ω k)⁻¹ ≤ (CF.den hw (i+1):ℝ) :=
    (inv_le_iff_one_le_mul₀ hc).mpr (le_trans (by norm_num : (1:ℝ) ≤ 2) hh)
  rcases previous_order h j i hs with he|he
  · exact Or.inl (ha.trans he)
  · exact Or.inr (ha.trans (he.trans (by gcongr)))

theorem past_scale (hp : 1 ≤ p) (hs : 1 ≤ S) (hx : 0 ≤ x) {R : ℝ}
    (hr : 0 ≤ R) (hb : R ≤ p^(101/602:ℝ) ∨ R ≤ 2*x) :
    R^2 ≤ gapCost fixedGap * (ceiling p S)^2 * (1+x/S)^(fixedGap+4) := by
  let y := 1+x/S
  have hs' := zero_lt_one.trans_le hs
  have hV := ceiling_pos (zero_lt_one.trans_le hp) S
  have hl : S ≤ ceiling p S := le_max_right _ _
  have hy : 1 ≤ y := le_add_of_nonneg_right (by positivity)
  have he : x ≤ S*y := by
    dsimp [y]
    rw [mul_add,mul_one,mul_div_cancel₀ _ hs'.ne']
    linarith
  have h₁ : R ≤ 2*ceiling p S*y := by
    rcases hb with hc|hc
    · have h₀ : R ≤ ceiling p S := hc.trans (le_max_left _ _)
      exact (h₀.trans (by linarith : ceiling p S ≤ 2*ceiling p S)).trans
        (le_mul_of_one_le_right (by positivity) hy)
    · rw [mul_assoc]
      exact hc.trans (mul_le_mul_of_nonneg_left (he.trans
        (mul_le_mul_of_nonneg_right hl (zero_le_one.trans hy))) (by norm_num))
  refine (pow_le_pow_left₀ hr h₁ 2).trans ?_
  rw [mul_pow,mul_pow,← Real.rpow_two y]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [gapCost_ge gap_ge]) (sq_nonneg _))
    (Real.rpow_le_rpow_of_exponent_le hy (by linarith [gap_sum]))
    (by positivity) (mul_nonneg (gapCost_pos gap_ge).le (sq_nonneg _))

end KAM.III.Slow
