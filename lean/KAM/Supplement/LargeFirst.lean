import KAM.Supplement.LargeSelect
import KAM.Supplement.LargeArith

/-! The high-degree and off-lattice tails in the displacement derivative. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}

lemma weighted_jet_term {p q b a c d f : ℝ} (hp : 1 ≤ p) (hq : p^a ≤ q)
    (hf : 0 ≤ f) (hd : d^2 ≤ 4 * p^b) (hc : b + a * (1-r) ≤ c) :
    q * f * d^2 ≤ 4 * p^c * (q^r * f) := by
  have hp' := zero_lt_one.trans_le hp
  have hq' := lt_of_lt_of_le (Real.rpow_pos_of_pos hp' _) hq
  have hh := Real.rpow_le_rpow_of_nonpos (by positivity) hq (by norm_num [r] : 1-r ≤ 0)
  calc
    _ = q^(1-r) * d^2 * (q^r * f) := by
      rw [Real.rpow_sub hq', Real.rpow_one]; field_simp
    _ ≤ (p^a)^(1-r) * (4 * p^b) * (q^r * f) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hh hd (sq_nonneg _) (by positivity))
        (by positivity)
    _ = 4 * p^(b + a * (1-r)) * (q^r * f) := by
      rw [Real.rpow_add hp', Real.rpow_mul hp'.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp hc) (by norm_num)) (by positivity)

theorem drop_flat_term (h : SlopeWindow ω P Q N) (G : X) {j : ℕ} (hj : j < N)
    (hd : ¬ retainSlope P false (j+1)) :
    jetBTerm ω G j ≤ 4 * (P:ℝ)^(-0.69:ℝ) * (((j+1:ℕ):ℝ)^r * jetMass G (j+1)) := by
  have hp := h.large
  have hp' := zero_lt_one.trans_le hp
  have hm := jetMass_nonneg G (j+1)
  unfold jetBTerm
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  by_cases hq : j+1 ≤ slopeDegree P false
  · have hl : slopeLow P < j+1 :=
      lt_of_not_ge (fun h' => hd ⟨hq,Or.inl h'⟩)
    have ho : ¬ P ∣ j+1 := fun h' => hd ⟨hq,Or.inr h'⟩
    have ha : (P:ℝ)^(0.8:ℝ) ≤ (↑(j+1:ℕ):ℝ) := (Nat.lt_of_floor_lt hl).le
    refine weighted_jet_term hp ha hm (b := 2) ?_ (by norm_num [r])
    rw [Real.rpow_two]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (h.off _ hj ho) 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  · have ha : (P:ℝ)^(1.03:ℝ) ≤ (↑(j+1:ℕ):ℝ) :=
      (Nat.lt_of_floor_lt (lt_of_not_ge hq)).le
    refine weighted_jet_term hp ha hm (b := 3.44) ?_ (by norm_num [r])
    refine (h.universal _ (Nat.succ_pos j) hj).trans
      ((pow_le_pow_left₀ (by positivity) h.upper 2).trans_eq ?_)
    rw [mul_pow, ← Real.rpow_mul_natCast hp'.le]
    norm_num

theorem drop_flat_sum (h : SlopeWindow ω P Q N) (hg : ‖G‖ ≤ rad P) :
    dropped false ω G N (retainSlope P false) ≤ 4 * (P:ℝ)^(-0.694:ℝ) := by
  have hp := zero_lt_one.trans_le h.large
  calc
    _ ≤ ∑ j ∈ Finset.range N, 4 * (P:ℝ)^(-0.69:ℝ) *
        (((j+1:ℕ):ℝ)^r * jetMass G (j+1)) := by
      apply Finset.sum_le_sum
      intro j hj
      split
      · have := jetMass_nonneg G (j+1)
        positivity
      · exact drop_flat_term h G (Finset.mem_range.mp hj) ‹_›
    _ = 4 * (P:ℝ)^(-0.69:ℝ) * ‖proj N G‖ := by rw [← Finset.mul_sum, jetMass_sum]
    _ ≤ 4 * (P:ℝ)^(-0.69:ℝ) * (P:ℝ)^(-0.004:ℝ) :=
      mul_le_mul_of_nonneg_left ((Wiener.proj_norm _ _).trans hg) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hp]; norm_num

end KAM.Supplement
