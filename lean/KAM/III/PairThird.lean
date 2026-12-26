import KAM.III.PairSecond

noncomputable section
namespace KAM.III.SparsePairs
open KAM.I KAM.II
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
include h

theorem gap_strict (j : ℕ) : h.Q j < h.U (j+1) := by
  have hm : h.Q j ≤ h.U (j+1) := KAM.II.den_mono hw (h.separated j)
  by_contra! hn
  have he := congrArg (fun z : ℕ => (z:ℝ)) (le_antisymm hm hn)
  have hd := h.delay_eq j
  rw [← he] at hd
  have hqq : (1:ℕ) < h.Q j :=
    (by omega : 1 ≤ h.index j+1).trans_lt (CF.den_gt hw (h.index j+1))
  have hq : (1:ℝ) < h.Q j := by exact_mod_cast hqq
  exact (not_lt_of_ge hd) (Real.rpow_lt_rpow_of_exponent_lt hq (by norm_num [r]))

theorem gap_ordinary (j i : ℕ) (hl : h.index j+2 ≤ i) (hr : i < h.index (j+1)) :
    ∀ a, i ≠ h.index a ∧ i ≠ h.index a+1 := by
  intro a
  by_cases he : a ≤ j
  · have hh := h.index_mono he
    omega
  · have hh := h.index_mono (show j+1≤a by omega)
    omega

theorem gap_bracket (j k : ℕ) (hl : h.Q j ≤ k) (hr : k ≤ h.U (j+1)) :
    ∃ i, h.index j+2 ≤ i ∧ i < h.index (j+1) ∧
      CF.den hw i ≤ k ∧ k ≤ CF.den hw (i+1) := by
  let m := if k = h.U (j+1) then k-1 else k
  have hm₁ : h.Q j ≤ m := by
    unfold m
    split <;> rename_i he
    · have hh := h.gap_strict j; omega
    · exact hl
  have hm₂ : m < h.U (j+1) := by
    unfold m
    split <;> rename_i he
    · have hh := h.gap_strict j; omega
    · omega
  obtain ⟨i,hi,hi'⟩ := CF.bracket hw ((den_pos hw (h.index j+2)).trans hm₁)
  have hlow : h.index j+2 ≤ i := by
    by_contra! hlt
    have hh := KAM.II.den_mono hw (show i+1 ≤ h.index j+2 by omega)
    change CF.den hw (i+1) ≤ h.Q j at hh
    omega
  have hhigh : i < h.index (j+1) := by
    by_contra! hle
    exact (not_le_of_gt hm₂) ((KAM.II.den_mono hw hle).trans hi)
  refine ⟨i,hlow,hhigh,?_,?_⟩
  · exact hi.trans (by unfold m; split <;> omega)
  · unfold m at hi'
    split at hi' <;> omega

theorem gap_star (j i k : ℕ) (hi : i < h.index (j+1)) (hiQ : h.index j+2 ≤ i)
    (hk : k ≤ CF.den hw (i+1)) (hk₀ : 0 < k) :
    (h.U (j+1):ℝ)^(4-r) ≤ Fixed.star hw r i ∧
    Fixed.star hw r i ≤ 4*h.thirdProfile j k := by
  have hb : BddAbove (Set.range (Strip.K ω r)) := by simpa using h.data.bdd
  refine ⟨(h.W_U (j+1)).trans (Fixed.le_star hw hb hi),Fixed.star_le hw ?_⟩
  intro d hd
  by_cases hD : d < h.index (j+1)
  · have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk₀
    have hle : (k:ℝ) ≤ CF.den hw d := Nat.cast_le.mpr (hk.trans (KAM.II.den_mono hw hd))
    exact (h.denW_ordinary d (by omega) (h.gap_ordinary j d (by omega) hD)).trans
      (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_nonpos hp hle (by norm_num [r])).trans (le_max_left _ _))
        (by norm_num))
  · have hle : (h.U (j+1):ℝ) ≤ CF.den hw d := Nat.cast_le.mpr
      (KAM.II.den_mono hw (le_of_not_gt hD))
    exact (h.denW_global d).trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (den_pos hw _)) hle (by norm_num [r])).trans
        (le_max_right _ _)) (by norm_num))

omit h in
theorem ordinary_gain {p q k : ℝ} (hk : 0 < k) (hp : 0 < p)
    (hpk : p ≤ k) (hkq : k ≤ q) (hq : q ≤ 2*p) :
    k^(2-r)/4 ≤ gain r p q k ∧ gain r p q k ≤ 4*k^(2-r) := by
  have h₁ : k^2/2 ≤ p*q := by
    have hh := mul_le_mul (show k/2 ≤ p by linarith) hkq hk.le hp.le
    nlinarith only [hh]
  have h₂ : p*q ≤ 2*k^2 := by
    have hu := mul_le_mul hpk (hq.trans (by linarith : 2*p ≤ 2*k))
      (hk.trans_le hkq).le hk.le
    nlinarith only [hu]
  have hPow : k^2*k^2*k^(-r-2) = k^(2-r) := by
    rw [← Real.rpow_two k,← Real.rpow_add hk,← Real.rpow_add hk]
    congr 1
    ring
  unfold gain
  constructor
  · have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ 2)
      (Real.rpow_nonneg hk.le (-r-2))
    refine le_trans (le_of_eq ?_) hh
    rw [← hPow]
    ring
  · have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hp.le (hk.trans_le hkq).le) h₂ 2)
      (Real.rpow_nonneg hk.le (-r-2))
    apply hh.trans_eq
    rw [← hPow]
    ring

theorem third_range (j k : ℕ) {t : ℝ} (ht : t ≤ 1/4)
    (hl : h.Q j ≤ k) (hr : k ≤ h.U (j+1)) :
    h.thirdProfile j k ≤ 4*envelope hw k t ∧ envelope hw k t ≤ 8*h.thirdProfile j k := by
  have hk : 0 < k := (den_pos hw (h.index j+2)).trans hl
  obtain ⟨n,hn,hn',hp,hq⟩ := h.gap_bracket j k hl hr
  have hk₁ : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hpk : Fixed.P hw n ≤ k := Nat.cast_le.mpr hp
  have hkq : (k:ℝ) ≤ Fixed.Q hw n := Nat.cast_le.mpr hq
  have hpp := Fixed.Ppos hw n
  have hqp : Fixed.Q hw n ≤ 2*Fixed.P hw n := h.ordinary_successor n (by omega) (h.gap_ordinary j n hn hn')
  rw [h.envelope_block hk₁ ht hpk hkq]
  obtain ⟨hG₁,hG₂⟩ := ordinary_gain hk₁ hpp hpk hkq hqp
  obtain ⟨hS₁,hS₂⟩ := h.gap_star j n k hn' hn hq hk
  let W := (CF.pair hw n).W r
  let g := gain r (Fixed.P hw n) (Fixed.Q hw n) k
  have hg : 0 ≤ g := by unfold g gain; positivity
  have hY : t*(k:ℝ)*W ≤ 2 := by
    calc
      _ ≤ ((1/4:ℝ)*(2*Fixed.P hw n))*W := by
        apply mul_le_mul_of_nonneg_right _ ((CF.pair hw n).W_pos r).le
        exact mul_le_mul ht (hkq.trans hqp) hk₁.le (by norm_num)
      _ = (1/2:ℝ)*(Fixed.P hw n*W) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (h.W_budget n) (by norm_num : (0:ℝ)≤1/2)).trans_eq (by norm_num)
  have hA : g ≤ active hw k t n := le_mul_of_one_le_right hg (le_max_left _ _)
  have hB : active hw k t n ≤ 2*g := by
    unfold active
    apply (mul_le_mul_of_nonneg_left _ hg).trans_eq (mul_comm _ _)
    exact max_le (by norm_num) ((Real.sqrt_le_sqrt hY).trans (by
      have hh := Real.sqrt_le_sqrt (by norm_num : (2:ℝ)≤2^2)
      rwa [Real.sqrt_sq (by norm_num : (0:ℝ)≤2)] at hh))
  let Z := h.thirdProfile j k
  have hZ : 0 ≤ Z := (Real.rpow_nonneg hk₁.le (2-r)).trans (le_max_left _ _)
  constructor
  · apply max_le
    · have hh := hG₁.trans (hA.trans (le_max_left _ (Fixed.star hw r n)))
      linarith
    · have hh := hS₁.trans (le_max_right (active hw k t n) _)
      have he := hg.trans (hA.trans (le_max_left _ (Fixed.star hw r n)))
      linarith
  · apply max_le
    · refine hB.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      linarith only [hG₂]
    · exact hS₂.trans (by linarith)

end KAM.III.SparsePairs



