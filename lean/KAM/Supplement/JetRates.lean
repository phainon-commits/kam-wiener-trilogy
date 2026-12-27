import KAM.Supplement.JetLinear
import KAM.III.ProfileTestPrefix

/-! Uniform prefix arithmetic for the two derivative comparisons. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III

theorem jet_single_mono {ω σ J K : ℝ} (hσ : 0 < σ) (h : SingleCost ω σ J)
    (hJK : J ≤ K) : SingleCost ω σ K := by
  intro ρ M f hρ hρ' hf hM
  obtain ⟨ha,hb⟩ := h hρ hρ' hf hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hσ.trans hρ))
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right hJK hM0),
    hb.trans (mul_le_mul_of_nonneg_right hJK hM0)⟩

theorem jet_global_majorant {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    {S : ℝ} (hS : 0 < S) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M 4 ∧ M^2 = spacingConstant*S^4 := by
  refine Slow.prefix_of_point hw hS (by positivity) (by norm_num) ?_
  intro i hi
  have hX : (i:ℝ) ≤ S*(1+(i:ℝ)/S) := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ hS.ne']
    linarith
  refine (Slow.global_point h i hi).trans ?_
  calc
    (i:ℝ) ^ (4:ℝ) ≤ (S*(1+(i:ℝ)/S))^(4:ℝ) :=
      Real.rpow_le_rpow (by positivity) hX (by norm_num)
    _ = S^4 * (1+(i:ℝ)/S)^(4:ℝ) := by
      rw [Real.mul_rpow hS.le (by positivity),← Real.rpow_natCast]
      norm_num

theorem jet_long_prefix_power {P S x : ℝ} (hP : 1 ≤ P) (hS : 0 < S)
    (hSP : S ≤ P^(0.9999:ℝ)) (hx : P ≤ x) :
    x^(4:ℝ) ≤ P^2 * (1+x/S)^(25000:ℝ) := by
  have hp0 := zero_lt_one.trans_le hP
  have hx0 := hp0.trans_le hx
  have hA : S^25000 ≤ P^24998 := by
    have h := Real.rpow_le_rpow hS.le hSP (by norm_num : (0:ℝ) ≤ 25000)
    rw [← Real.rpow_mul hp0.le] at h
    have he := h.trans (Real.rpow_le_rpow_of_exponent_le hP
      (by norm_num : (0.9999:ℝ)*25000 ≤ 24998))
    simpa only [show (25000:ℝ)=((25000:ℕ):ℝ) by norm_num,
      show (24998:ℝ)=((24998:ℕ):ℝ) by norm_num, Real.rpow_natCast] using he
  have hB : S^25000 ≤ P^2*x^24996 := by
    refine hA.trans ?_
    rw [show (24998:ℕ)=2+24996 by decide,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0.le hx _) (sq_nonneg _)
  have hratio : x/S ≤ 1+x/S := le_add_of_nonneg_left zero_le_one
  rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,show (25000:ℝ)=((25000:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,Real.rpow_natCast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _)
    (sq_nonneg P))
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    x^4 * S^25000 ≤ x^4 * (P^2*x^24996) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = P^2*x^25000 := by
      rw [show (25000:ℕ)=4+24996 by decide,pow_add]
      ring

theorem jet_below_majorant {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (j : ℕ) {S : ℝ} (hS : 0 < S) (hSP : S ≤ (h.P j:ℝ)^(0.9999:ℝ)) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M 25000 ∧
      M^2 = spacingConstant * (h.P j:ℝ)^2 := by
  have hP : (1:ℝ) ≤ h.P j := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  refine Slow.prefix_of_point hw hS (by positivity) (by norm_num) ?_
  intro i hi
  by_cases hip : i < h.P j
  · exact (High.before_den (k:=h.index j+1) hw hi hip).trans
      (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow
        (le_add_of_nonneg_right (by positivity)) (by norm_num)))
  · exact (Slow.global_point h i hi).trans
      (jet_long_prefix_power hP hS hSP (Nat.cast_le.mpr (le_of_not_gt hip)))

def jetScale (P Q L : ℕ) : ℝ :=
  if (L:ℝ) ≤ (P:ℝ)^(0.9999:ℝ) then min ((L:ℝ)^2) (P:ℝ) else (Q:ℝ)

theorem jetScale_nonneg (P Q L : ℕ) : 0 ≤ jetScale P Q L := by
  unfold jetScale
  split
  · exact le_min (sq_nonneg _) (by positivity)
  · positivity

theorem jet_global_single {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, 0 < L →
      SingleCost ω (c/(L:ℝ)) (K*(L:ℝ)^2) := by
  refine ⟨prefixSingleFactor 4 c * Real.sqrt spacingConstant,
    mul_pos (prefixSingleFactor_pos (by norm_num) hc)
      (Real.sqrt_pos_of_pos spacingConstant_pos),?_⟩
  intro L hL
  have hL0 : (0:ℝ) < L := Nat.cast_pos.mpr hL
  obtain ⟨M,hM,hp,hM2⟩ := jet_global_majorant h hL0
  have hE : M = Real.sqrt spacingConstant*(L:ℝ)^2 := by
    calc
      M = Real.sqrt (M^2) := (Real.sqrt_sq hM.le).symm
      _ = _ := by rw [hM2,Real.sqrt_mul spacingConstant_pos.le,show (4:ℕ)=2*2 by norm_num,
        pow_mul,Real.sqrt_sq (sq_nonneg _)]
  have H : SingleCost ω (c/(L:ℝ)) (prefixSingleFactor 4 c*M) :=
    hp.singleCost hw (Nat.one_le_cast.mpr hL) hM (by norm_num) hc
  rw [hE,← mul_assoc] at H
  exact @H

theorem jet_refined_single {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) :
    ∃ K : ℝ, 0 < K ∧ ∀ j L : ℕ, 0 < L → (L:ℝ) ≤ 2*(h.Q j:ℝ) →
      SingleCost ω ((1/512:ℝ)/(L:ℝ)) (K * jetScale (h.P j) (h.Q j) L) := by
  obtain ⟨K₁,hK₁,hg⟩ := jet_global_single h (c := 1/512) (by norm_num)
  let K₂ := prefixSingleFactor 25000 (1/512) * Real.sqrt spacingConstant
  let K₃ := Profile.testInverseConstant
  let K := max K₁ (max K₂ K₃)
  refine ⟨K,hK₁.trans_le (le_max_left _ _),?_⟩
  intro j L hL hLQ
  have hL0 : (0:ℝ) < L := Nat.cast_pos.mpr hL
  have hc : 0 < (1/512:ℝ)/L := by positivity
  intro ρ E f hρ hρ' hf hEbound
  by_cases hs : (L:ℝ) ≤ (h.P j:ℝ)^(0.9999:ℝ)
  · rw [jetScale,if_pos hs]
    rcases le_or_gt ((L:ℝ)^2) (h.P j:ℝ) with hle|hgt
    · rw [min_eq_left hle]
      exact jet_single_mono hc (hg L hL)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hρ hρ' hf hEbound
    · rw [min_eq_right hgt.le]
      obtain ⟨M,hM,hp,hM2⟩ := jet_below_majorant h j hL0 hs
      have hE : M = Real.sqrt spacingConstant*(h.P j:ℝ) := by
        calc
          M = Real.sqrt (M^2) := (Real.sqrt_sq hM.le).symm
          _ = _ := by rw [hM2,Real.sqrt_mul spacingConstant_pos.le,Real.sqrt_sq (by positivity)]
      have H : SingleCost ω ((1/512:ℝ)/L) (prefixSingleFactor 25000 (1/512)*M) :=
        hp.singleCost hw (Nat.one_le_cast.mpr hL) hM (by norm_num)
        (show 0 < (1/512:ℝ) by norm_num)
      have H' : SingleCost ω ((1/512:ℝ)/L) (K₂*(h.P j:ℝ)) := by
        rw [hE,← mul_assoc] at H
        exact @H
      exact jet_single_mono hc H'
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity))
          hρ hρ' hf hEbound
  · rw [jetScale,if_neg hs]
    exact jet_single_mono hc (Profile.test_prefix_cost h j L hL hLQ).2
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity))
        hρ hρ' hf hEbound

end KAM.Supplement
