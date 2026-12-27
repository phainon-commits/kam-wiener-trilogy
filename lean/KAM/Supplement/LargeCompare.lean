import KAM.Supplement.LargeFirst

/-! Comparison of the two linear responses in the second case. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


lemma jetBTerm_nonneg (ω : ℝ) (G : X) (j : ℕ) : 0 ≤ jetBTerm ω G j := by
  have := jetMass_nonneg G (j+1)
  unfold jetBTerm
  positivity

lemma jetB_nonneg (ω : ℝ) (G : X) (N : ℕ) : 0 ≤ jetB ω G N :=
  Finset.sum_nonneg fun i _ => jetBTerm_nonneg ω G i

lemma compare_jet_term (h : SlopeWindow ω P Q N) (G : X) (j : ℕ) :
    jetATerm ω G j ≤ 2 * (P:ℝ)^(0.085:ℝ) * jetCTerm ω G j +
      (P:ℝ)^(-0.495:ℝ) * jetBTerm ω G j := by
  have hp := zero_lt_one.trans_le h.large
  have hm := jetMass_nonneg G (j+1)
  have hd : 0 ≤ (chord ω (j+1:ℕ))⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  by_cases hj : (↑(j+1:ℕ):ℝ) ≤ (P:ℝ)^(0.495:ℝ)
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (jetBTerm_nonneg _ _ _))
    have hl := h.older (j+1) (by omega) hj
    rw [show (↑(j+1:ℕ):ℝ) = (j+1:ℝ) by norm_num] at hl
    unfold jetATerm jetCTerm
    linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg hm hd)]
  · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (jetCTerm_nonneg _ _ _)) ?_
    have hh : 1 ≤ (P:ℝ)^(-0.495:ℝ) * (j+1:ℝ) := by
      rw [Real.rpow_neg hp.le, show (j+1:ℝ) = (↑(j+1:ℕ):ℝ) by norm_num]
      exact (one_le_inv_mul₀ (by positivity)).mpr (le_of_not_ge hj)
    unfold jetATerm jetBTerm
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hm (sq_nonneg (chord ω (j+1:ℕ))⁻¹))]

theorem compare_jet_sum (h : SlopeWindow ω P Q N) (G : X) :
    jetA ω G N ≤ 2 * (P:ℝ)^(0.085:ℝ) * jetC ω G N +
      (P:ℝ)^(-0.495:ℝ) * jetB ω G N := by
  unfold jetA jetB jetC
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => compare_jet_term h G j

theorem compare_edge (h : SlopeWindow ω P Q N)
    (he : (P:ℝ)^(-0.002:ℝ) ≤ 1/2)
    (hb : jetB ω G N ≤ (P:ℝ)^(0.493:ℝ) * jetA ω G N) :
    jetA ω G N ≤ 4 * (P:ℝ)^(0.085:ℝ) * jetC ω G N := by
  have hp := zero_lt_one.trans_le h.large
  have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ (P:ℝ)^(-0.495:ℝ) by positivity)
  rw [← mul_assoc, ← Real.rpow_add hp, show (-0.495:ℝ) + 0.493 = -0.002 by norm_num] at hc
  linarith only [compare_jet_sum h G, hc, mul_le_mul_of_nonneg_right he (jetA_nonneg ω G N)]

end KAM.Supplement
