import KAM.Supplement.LargeCompare

/-! A weighted product estimate for the shifted derivative tail. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


lemma edge_weight {p q d f : ℝ} (hp : 1 ≤ p) (hq : p^(0.48:ℝ) ≤ q)
    (hf : 0 ≤ f) :
    q * f * d ≤ p^(-0.6:ℝ) * (q * f * d^2) +
      p^(-1.3248:ℝ) * (q^r * f) := by
  have hp' := zero_lt_one.trans_le hp
  have hq' := lt_of_lt_of_le (Real.rpow_pos_of_pos hp' _) hq
  by_cases hl : d ≤ p^(0.6:ℝ)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have hh := Real.rpow_le_rpow_of_nonpos (by positivity) hq (by norm_num [r] : 1-r ≤ 0)
    calc
      _ ≤ q * f * p^(0.6:ℝ) := by gcongr
      _ = p^(0.6:ℝ) * q^(1-r) * (q^r * f) := by
        rw [Real.rpow_sub hq', Real.rpow_one]; field_simp
      _ ≤ p^(0.6:ℝ) * (p^(0.48:ℝ))^(1-r) * (q^r * f) := by gcongr
      _ = _ := by rw [← Real.rpow_mul hp'.le, ← Real.rpow_add hp']; norm_num [r]
  · have hd := (lt_of_not_ge hl)
    have hd0 := (Real.rpow_pos_of_pos hp' _).trans hd
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [Real.rpow_neg hp'.le, le_inv_mul_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hd.le (show 0 ≤ q * f * d by positivity)]

theorem drop_edge_sum (h : SlopeWindow ω P Q N) (hg : ‖G‖ ≤ rad P) :
    dropped true ω G N (retainSlope P true) ≤
      (P:ℝ)^(-0.6:ℝ) * jetB ω G N + (P:ℝ)^(-1.3288:ℝ) := by
  have hp := zero_lt_one.trans_le h.large
  calc
    _ ≤ ∑ j ∈ Finset.range N, ((P:ℝ)^(-0.6:ℝ) * jetBTerm ω G j +
          (P:ℝ)^(-1.3248:ℝ) * (((j+1:ℕ):ℝ)^r * jetMass G (j+1))) := by
      apply Finset.sum_le_sum
      intro j _
      have hm := jetMass_nonneg G (j+1)
      split
      · have := jetBTerm_nonneg ω G j
        positivity
      · rename_i hr
        have hj : slopeDegree P true < j+1 := by
          apply lt_of_not_ge
          intro he
          refine hr ⟨he,Or.inl (he.trans ?_)⟩
          apply Nat.floor_mono
          exact Real.rpow_le_rpow_of_exponent_le h.large (by norm_num)
        have ha : (P:ℝ)^(0.48:ℝ) ≤ (↑(j+1:ℕ):ℝ) := (Nat.lt_of_floor_lt hj).le
        change jetCTerm _ _ _ ≤ _
        unfold jetCTerm jetBTerm
        rw [show (j+1:ℝ) = (↑(j+1:ℕ):ℝ) by norm_num]
        exact edge_weight h.large ha hm
    _ = (P:ℝ)^(-0.6:ℝ) * jetB ω G N + (P:ℝ)^(-1.3248:ℝ) * ‖proj N G‖ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, jetMass_sum]
      rfl
    _ ≤ (P:ℝ)^(-0.6:ℝ) * jetB ω G N + (P:ℝ)^(-1.3248:ℝ) * (P:ℝ)^(-0.004:ℝ) :=
      add_le_add_right (mul_le_mul_of_nonneg_left ((Wiener.proj_norm _ _).trans hg)
        (by positivity)) _
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

end KAM.Supplement
