import KAM.Supplement.WideWitnessPrefix
import KAM.Supplement.PastSlowMain
import KAM.Supplement.JetRates
import KAM.II.PrefixTheorem

/-! Three ranges for the true prefix inverse with constants uniform in the pair index. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}

theorem jet_below_majorantR {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (j : ℕ) {S : ℝ} (hS : 0 < S) (hSP : S ≤ (h.P j:ℝ)^(0.9999:ℝ)) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M 25000 ∧
      M^2 = spacingConstant * (h.P j:ℝ)^2 := by
  have hP : (1:ℝ) ≤ h.P j := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  refine Slow.prefix_of_point hw hS (by positivity) (by norm_num) ?_
  intro i hi
  by_cases hip : i < h.P j
  · exact (High.before_den (k:=h.index j+1) hw hi hip).trans
      (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow
        (le_add_of_nonneg_right (by positivity)) (by norm_num)))
  · exact (Slow.late_global_pointR h j i hi
      ((den_mono hw (Nat.le_succ (h.index j))).trans (le_of_not_gt hip))).trans
      (jet_long_prefix_power hP hS hSP (Nat.cast_le.mpr (le_of_not_gt hip)))

theorem jet_global_singleR {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, 0 < L →
      SingleCost ω (c/(L:ℝ)) (K*(L:ℝ)^2) := by
  obtain ⟨C,_,_,hC⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) h.γ_pos r
  have reg := hC h.data
  refine ⟨C*c⁻¹^2,mul_pos reg.positive (by positivity),?_⟩
  intro L hL
  have hs : 0 < c/(L:ℝ) := by positivity
  have hb : SingleCost ω (c/L) (KAM.I.Newton.scale 2 C (c/L)) := reg.bounds _ hs
  have he : KAM.I.Newton.scale 2 C (c/L) = C*c⁻¹^2*(L:ℝ)^2 := by
    unfold KAM.I.Newton.scale
    rw [Real.rpow_neg hs.le,Real.rpow_two,← inv_pow,inv_div]
    field_simp
  rw [he] at hb
  exact @hb

theorem jet_refined_singleR {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    ∃ K : ℝ, 0 < K ∧ ∀ j L : ℕ, 0 < L → (L:ℝ) ≤ 2*(h.Q j:ℝ) →
      SingleCost ω ((1/512:ℝ)/(L:ℝ)) (K * jetScale (h.P j) (h.Q j) L) := by
  obtain ⟨K₁,hK₁,hg⟩ := jet_global_singleR h (c := 1/512) (by norm_num)
  let K₂ := prefixSingleFactor 25000 (1/512) * Real.sqrt spacingConstant
  let K₃ := wideTestInverseConstant h.H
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
      obtain ⟨M,hM,hp,hM2⟩ := jet_below_majorantR h j hL0 hs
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
    exact jet_single_mono hc (wide_test_prefix_cost h j L hL hLQ).2
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity))
        hρ hρ' hf hEbound


end KAM.Supplement
