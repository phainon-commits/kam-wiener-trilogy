import KAM.I.NewtonStepTheorem
import KAM.I.WienerProject

open scoped BigOperators
namespace KAM.II
open I I.Strip I.Newton

/-- The squared inverse-divisor cost on symmetric Fourier prefixes.
The zero row contributes zero by the inverse convention. -/
def PrefixMajorant (ω L M b : ℝ) : Prop :=
  ∀ B : ℕ, 1 ≤ B →
    (∑ k ∈ Wiener.indices B, ((chord ω k)⁻¹)^2) ≤ M^2*(1+(B : ℝ)/L)^b

noncomputable def prefixSingleFactor (b c : ℝ) : ℝ :=
  blockFactor b 1 * (1+2/c)^(b/2)

theorem prefixSingleFactor_pos {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    0 < prefixSingleFactor b c := by
  unfold prefixSingleFactor
  exact mul_pos (blockFactor_pos hb zero_lt_one) (Real.rpow_pos_of_pos (by positivity) _)
theorem PrefixMajorant.row {ω L M b : ℝ} (h : PrefixMajorant ω L M b) {k : ℤ}
    (hk : k ≠ 0) :
    ((chord ω k)⁻¹)^2 ≤ M^2 * (1+|(k : ℝ)|/L)^b := by
  have hkB : k ∈ Wiener.indices k.natAbs := (Wiener.mem_indices _ _).mpr le_rfl
  have hab : |(k : ℝ)| = (k.natAbs : ℝ) := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact (Finset.single_le_sum (f := fun i => ((chord ω i)⁻¹)^2) (fun i _ => sq_nonneg _) hkB).trans
    (by simpa only [hab] using h k.natAbs (Int.natAbs_pos.mpr hk))

/-- Cost at a fixed fraction of the carrier width, uniform in the
length of the controlled prefix and in the Diophantine separations. -/
theorem PrefixMajorant.singleCost {ω L M b c : ℝ} (h : PrefixMajorant ω L M b)
    (hω : Irrational ω) (hL : 1 ≤ L) (hM : 0 < M) (hb : 0 ≤ b) (hc : 0 < c) :
    SingleCost ω (c/L) (prefixSingleFactor b c * M) := by
  let σ := c/L
  let D := (1+2/c)^(b/2)*M
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hσ : 0 < σ := div_pos hc hL0
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hM
  have hSep : Separated ω b (1/σ) D {k | k ≠ 0} := by
    intro j i _ _ k hk hq
    let J := (j : ℝ)+1
    have hJ : 1 ≤ J := by dsimp [J]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hJ0 := zero_lt_one.trans_le hJ
    have hqL : |(k : ℝ)|/L ≤ (2/c)*J := by
      apply (div_le_iff₀ hL0).mpr
      calc
        _ ≤ 2*(J*(1/σ)) := hq
        _ = _ := by dsimp [σ]; field_simp
    have hw : 1+|(k : ℝ)|/L ≤ (1+2/c)*J := by linarith
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 1+|(k : ℝ)|/L) hw hb
    have he : ((chord ω k)⁻¹)^2 ≤ (D*J^(b/2))^2 := by
      refine ((h.row hk).trans (mul_le_mul_of_nonneg_left hpow (sq_nonneg _))).trans_eq ?_
      rw [Real.mul_rpow (by positivity) hJ0.le]
      dsimp [D]
      rw [mul_pow,mul_pow,rpow_half_sq (by positivity),rpow_half_sq hJ0.le]
      ring
    exact (inv_le_iff_one_le_mul₀ (chord_pos hω hk)).mp (le_of_sq_le_sq he (by positivity))
  intro ρ e f hρ _ hf hg
  have hE := energy_open (hσ.trans hρ) (fun r _ hr => (hf.restrict hr.le).1) hg
  have hL' : 0 < 1/σ := by positivity
  have hσ' : (1:ℝ)/(1/σ) ≤ σ := by simp
  have hCost (back : Bool) := (hSep.inverse_all hb zero_lt_one hL' hD hσ' hE back).2
  have heq : blockFactor b 1 * D = prefixSingleFactor b c * M := by unfold prefixSingleFactor D; ring
  rw [heq] at hCost
  exact ⟨hCost false,hCost true⟩

end KAM.II
