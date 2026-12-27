import KAM.III.SlowTailPrice
import KAM.Supplement.PastSlowMain
import KAM.Supplement.WideTail

/-! The logarithmic-curvature tail with a widened previous-pair scale. -/
noncomputable section
namespace KAM.III.Slow

open KAM.I KAM.I.Strip KAM.II
open Wiener (X proj)

variable {ω p x V S C : ℝ} {hw : Irrational ω} {f : X} {K L : ℕ}

def ceilingR (p S : ℝ) := max (p^(0.167775:ℝ)) S

theorem ceiling_posR (hp : 0 < p) (S : ℝ) : 0 < ceilingR p S :=
  (Real.rpow_pos_of_pos hp _).trans_le (le_max_left _ _)

theorem previous_orderR (h : ReadyPairs hw) (j i : ℕ) (hi : i < h.index (j+1)) :
    (CF.den hw (i+1):ℝ) ≤ (h.P (j+1):ℝ)^(0.167775:ℝ) ∨
      (CF.den hw (i+1):ℝ) ≤ 2*CF.den hw i := by
  by_cases hPrefix : i < h.index 0
  · left
    have he : i+1 ≤ h.index 0+2 := by omega
    have h01 : h.index 0 + 2 ≤ h.index 1 := by simpa using h.separated 0
    have hm := h.index_mono (show 1 ≤ j+1 by omega)
    exact (Nat.cast_le.mpr (den_mono hw he)).trans
      (past_QR h (by omega : h.index 0 < h.index (j+1)))
  · by_cases he : ∃ k, i=h.index k ∨ i=h.index k+1
    · left
      obtain ⟨k,hk⟩ := he
      have h₀ : h.index k < h.index (j+1) := by omega
      exact (Nat.cast_le.mpr (den_mono hw (by omega : i+1 ≤ h.index k+2))).trans (past_QR h h₀)
    · right
      exact h.ordinary_successor i (le_of_not_gt hPrefix)
        (fun k => ⟨fun e => he ⟨k,.inl e⟩,fun e => he ⟨k,.inr e⟩⟩)

theorem earlier_invR (h : ReadyPairs hw) (j k : ℕ) (hk : 0 < k) (ht : k < h.U (j+1)) :
    (chord ω k)⁻¹ ≤ (h.P (j+1):ℝ)^(0.167775:ℝ) ∨ (chord ω k)⁻¹ ≤ 2*k := by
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
  rcases previous_orderR h j i hs with he|he
  · exact Or.inl (ha.trans he)
  · exact Or.inr (ha.trans (he.trans (by gcongr)))

theorem past_scaleR (hp : 1 ≤ p) (hs : 1 ≤ S) (hx : 0 ≤ x) {R : ℝ}
    (hr : 0 ≤ R) (hb : R ≤ p^(0.167775:ℝ) ∨ R ≤ 2*x) :
    R^2 ≤ gapCost fixedGap * (ceilingR p S)^2 * (1+x/S)^(fixedGap+4) := by
  let y := 1+x/S
  have hs' := zero_lt_one.trans_le hs
  have hV := ceiling_posR (zero_lt_one.trans_le hp) S
  have hl : S ≤ ceilingR p S := le_max_right _ _
  have hy : 1 ≤ y := le_add_of_nonneg_right (by positivity)
  have he : x ≤ S*y := by
    dsimp [y]
    rw [mul_add,mul_one,mul_div_cancel₀ _ hs'.ne']
    linarith
  have h₁ : R ≤ 2*ceilingR p S*y := by
    rcases hb with hc|hc
    · have h₀ : R ≤ ceilingR p S := hc.trans (le_max_left _ _)
      exact (h₀.trans (by linarith : ceilingR p S ≤ 2*ceilingR p S)).trans
        (le_mul_of_one_le_right (by positivity) hy)
    · rw [mul_assoc]
      exact hc.trans (mul_le_mul_of_nonneg_left (he.trans
        (mul_le_mul_of_nonneg_right hl (zero_le_one.trans hy))) (by norm_num))
  refine (pow_le_pow_left₀ hr h₁ 2).trans ?_
  rw [mul_pow,mul_pow,← Real.rpow_two y]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [gapCost_ge gap_ge]) (sq_nonneg _))
    (Real.rpow_le_rpow_of_exponent_le hy (by linarith [gap_sum]))
    (by positivity) (mul_nonneg (gapCost_pos gap_ge).le (sq_nonneg _))

theorem tail_crossR (hp : 1 ≤ p) (hu : p^(1/2:ℝ) ≤ 2*V)
    (hs : 1 ≤ S) (hS : S ≤ p^(0.49999:ℝ)) (hx : V ≤ x) :
    x^(4:ℝ) ≤ gapCost fixedGap * (ceilingR p S)^2 * (1+x/S)^(fixedGap+4) := by
  let y := 1+x/S
  have hp' := zero_lt_one.trans_le hp
  have hs' := zero_lt_one.trans_le hs
  have hx' : 0 < x := by linarith [Real.rpow_pos_of_pos hp' (1/2:ℝ)]
  have hy : 1 ≤ y := le_add_of_nonneg_right (by positivity)
  have hy' := zero_lt_one.trans_le hy
  have hg : p^(0.00001:ℝ) ≤ 2*y := by
    have he := mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hp'.le (0.00001:ℝ))
    rw [← Real.rpow_add hp',show (0.00001:ℝ)+0.49999=1/2 by norm_num] at he
    have hf := (le_div_iff₀ hs').mpr (show p^(0.00001:ℝ)*S ≤ 2*x by linarith)
    unfold y
    rw [mul_div_assoc] at hf
    linarith
  have hxy : x ≤ S*y := by
    unfold y
    have hxe : S*(x/S) = x := by field_simp
    rw [mul_add,mul_one,hxe]
    exact le_add_of_nonneg_left hs'.le
  have hn := ceiling_posR hp' S
  have hg' : S^(2:ℝ) ≤ gapCost fixedGap*y^fixedGap := by
    have he := Real.rpow_le_rpow (Real.rpow_nonneg hp'.le _) hg gap_ge
    rw [← Real.rpow_mul hp'.le,Real.mul_rpow (by norm_num) hy'.le] at he
    refine (Real.rpow_le_rpow hs'.le hS (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← Real.rpow_mul hp'.le]
    refine ((Real.rpow_le_rpow_of_exponent_le hp (by linarith [gap_long])).trans he).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by norm_num)) (by positivity)
  calc
    x^(4:ℝ) ≤ (S*y)^(4:ℝ) := Real.rpow_le_rpow hx'.le hxy (by norm_num)
    _ = S^(2:ℝ) * S^2 * y^(4:ℝ) := by
      rw [Real.mul_rpow hs'.le hy'.le,Real.rpow_two,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      ring
    _ ≤ (gapCost fixedGap*y^fixedGap) * (ceilingR p S)^2 * y^(4:ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hg'
        (pow_le_pow_left₀ hs'.le (le_max_right _ _) 2)
        (sq_nonneg _) (mul_nonneg (gapCost_pos gap_ge).le (by positivity))) (by positivity)
    _ = _ := by
      change _ = gapCost fixedGap * (ceilingR p S)^2 * y^(fixedGap+4)
      rw [Real.rpow_add hy']
      ring

theorem tail_prefixR (h : ReadyPairs hw) (j : ℕ)
    (hs : 1 ≤ S) (hS : S ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M (fixedGap+4) ∧
      M^2 = spacingConstant * (gapCost fixedGap * (ceilingR (h.P (j+1)) S)^2) := by
  let p : ℝ := h.P (j+1)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hv := ceiling_posR (zero_lt_one.trans_le hp) S
  have hg := gapCost_pos gap_ge
  apply prefix_of_point hw (zero_lt_one.trans_le hs) (by positivity) (by linarith [gap_sum])
  intro i hi
  by_cases hu : i < h.U (j+1)
  · exact past_scaleR hp hs (Nat.cast_nonneg _) (inv_nonneg.mpr
      (chord_pos hw (by exact_mod_cast hi.ne' : (i:ℤ) ≠ 0)).le) (earlier_invR h j i hi hu)
  · exact (late_global_pointR h (j+1) i hi (le_of_not_gt hu)).trans (tail_crossR hp (half_scaleR h (j+1)).2 hs hS
      (Nat.cast_le.mpr (le_of_not_gt hu)))

theorem tail_costR (hp : 1 ≤ p) (hs : cutoff p ≤ S) :
    ceilingR p S ^ 2 * S^((2:ℝ)-r) ≤ p^(-0.0256:ℝ) := by
  have h₀ := zero_lt_one.trans_le hp
  have h₁ : 0 < cutoff p := Real.rpow_pos_of_pos h₀ _
  have h₂ := h₁.trans_le hs
  unfold ceilingR
  rcases le_total (p^(0.167775:ℝ)) S with h|h
  · rw [max_eq_right h,← Real.rpow_two,← Real.rpow_add h₂]
    refine (Real.rpow_le_rpow_of_nonpos h₁ hs (by norm_num [r] : (2:ℝ)+(2-r) ≤ 0)).trans ?_
    rw [cutoff,← Real.rpow_mul h₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num [r])
  · rw [max_eq_left h,← Real.rpow_two,← Real.rpow_mul h₀.le]
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos h₁ hs (by norm_num [r] : (2:ℝ)-r ≤ 0)) (by positivity)).trans ?_
    rw [cutoff,← Real.rpow_mul h₀.le,← Real.rpow_add h₀]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num [r])

theorem tail_priceR {d : ℝ} (hp : 1 ≤ p) (hs : cutoff p ≤ S) (hd : d ≤ 2) :
    ceilingR p S ^ 2 * S^(d-r) ≤ p^(-0.0256+0.11999*(d-2):ℝ) := by
  have h₀ := zero_lt_one.trans_le hp
  have h₁ : 0 < cutoff p := Real.rpow_pos_of_pos h₀ _
  have h₂ := h₁.trans_le hs
  have he := mul_le_mul (tail_costR hp hs)
    (Real.rpow_le_rpow_of_nonpos h₁ hs (sub_nonpos.mpr hd)) (by positivity) (by positivity)
  rwa [mul_assoc,← Real.rpow_add h₂, show (2:ℝ)-r+(d-2) = d-r by ring,
    cutoff,← Real.rpow_mul h₀.le,← Real.rpow_add h₀] at he

theorem tail_momentR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ho : ‖f‖ ≤ 1)
    (hK : (K:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ))
    (hL : L = ⌊cutoff (h.P (j+1))⌋₊) (hl : L ≤ K) {d : ℕ} (hd : d ≤ 2) :
    Mem (width K) (jet d (band ω r 0 f L K)) ∧
      size (width K) (jet d (band ω r 0 f L K)) ≤
      constant d * (h.P (j+1):ℝ)^(-0.0256+0.11999*((d:ℝ)-2):ℝ) := by
  let p := (h.P (j+1):ℝ)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  let δ := (-0.0256+0.11999*((d:ℝ)-2):ℝ)
  have h₁ (i : ℕ) (hi : L < i) (hi' : i ≤ K) :
      ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω i M (fixedGap+4) ∧
        M^2 * (i:ℝ)^((d:ℝ)-r) ≤ spacingConstant * gapCost fixedGap * p^δ := by
    have ho' : cutoff p < (i:ℝ) := Nat.lt_of_floor_lt (hL ▸ hi)
    obtain ⟨M,hM,hm,he⟩ := tail_prefixR h j (Nat.one_le_cast.mpr (by omega : 0 < i))
      ((Nat.cast_le.mpr hi').trans hK)
    refine ⟨M,hM,hm,?_⟩
    rw [he,← mul_assoc,mul_assoc (spacingConstant * gapCost fixedGap)]
    exact mul_le_mul_of_nonneg_left (tail_priceR hp ho'.le (by exact_mod_cast hd))
      (mul_nonneg spacingConstant_pos.le (gapCost_pos gap_ge).le)
  have h₂ := band_moment h.data reg hl le_rfl hf (show d ≤ 7 by omega) (by linarith [gap_sum]) h₁
  have h₃ : ‖proj K f‖-‖proj L f‖ ≤ 1 :=
    (sub_le_self _ (norm_nonneg _)).trans ((Wiener.proj_norm _ _).trans ho)
  refine ⟨h₂.1,h₂.2.trans ?_⟩
  rw [← mul_assoc (512^d*cost (fixedGap+4))]
  exact mul_le_of_le_one_right (mul_nonneg (constant_pos d).le (by positivity)) h₃

end KAM.III.Slow
