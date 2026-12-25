import KAM.I.CoeffKernel
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped BigOperators
namespace KAM.I.Coeff

section
variable {ι : Type*} [DecidableEq ι]

/-- Proper unmarked blocks in one product of the marked expansion.
The family partitions the labels other than the mark. -/
structure MarkedPartition (S : Finset ι) (m : ι) where
  blocks : Finset (Finset ι)
  disjoint : (blocks : Set (Finset ι)).PairwiseDisjoint id
  cover : blocks.biUnion id = S.erase m

theorem MarkedPartition.block_subset {S : Finset ι} {m : ι}
    (p : MarkedPartition S m) {B : Finset ι} (hb : B ∈ p.blocks) : B ⊆ S.erase m := by
  intro x hx
  rw [← p.cover]
  exact Finset.mem_biUnion.mpr ⟨B,hb,hx⟩

theorem MarkedPartition.block_card_lt {S : Finset ι} {m : ι}
    (p : MarkedPartition S m) (hm : m ∈ S) {B : Finset ι} (hb : B ∈ p.blocks) :
    B.card < S.card := by
  have h := Finset.card_le_card (p.block_subset hb)
  rw [Finset.card_erase_of_mem hm] at h
  have hs := Finset.card_pos.mpr ⟨m,hm⟩
  omega

noncomputable def kernelLabelProduct (τ : ℝ) (size : ι → ℝ) (j : ℕ) (S : Finset ι) :=
  ∏ i ∈ S, (size i)^(labelExponent τ j)

/-- A derivative contributes at most one power to each label on its block.
This bound is used for both differentiated and undifferentiated factors. -/
noncomputable def markedBlockCost (size : ι → ℝ) (U : Finset ι → ℝ) (B : Finset ι) :=
  |U B| * ∏ i ∈ B, size i

theorem marked_blocks_product {S : Finset ι} {m : ι} (p : MarkedPartition S m)
    (hm : m ∈ S) (τ C : ℝ) (hC : 0 ≤ C) (size : ι → ℝ) (hx : ∀ i, 1 ≤ size i)
    (U : Finset ι → ℝ)
    (ih : ∀ B ⊂ S, |U B| ≤ C^B.card * kernelLabelProduct τ size B.card B) :
    (∏ B ∈ p.blocks, markedBlockCost size U B) ≤
      C^(S.card-1) * kernelLabelProduct τ size S.card (S.erase m) := by
  calc
    _ ≤ ∏ B ∈ p.blocks, C^B.card * kernelLabelProduct τ size S.card B := by
      apply Finset.prod_le_prod
      · intro B _
        exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg (fun i _ => by linarith [hx i]))
      · intro B hb
        have hcard := p.block_card_lt hm hb
        have hsub : B ⊂ S :=
          Finset.ssubset_iff_subset_ne.mpr ⟨(p.block_subset hb).trans (Finset.erase_subset _ _), fun e => by rw [e] at hcard; omega⟩
        have hB := ih B hsub
        unfold markedBlockCost kernelLabelProduct at *
        have hw : (∏ i ∈ B, (size i)^(labelExponent τ B.card)) * (∏ i ∈ B, size i)
              ≤ ∏ i ∈ B, (size i)^(labelExponent τ S.card) := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_le_prod
          · intro i _
            exact mul_nonneg (Real.rpow_nonneg (by linarith [hx i]) _) (by linarith [hx i])
          · intro i _
            have hi : 0 < size i := by linarith [hx i]
            calc
              _ = (size i)^(labelExponent τ B.card)*(size i)^(1 : ℝ) := by rw [Real.rpow_one]
              _ = (size i)^(labelExponent τ B.card+1) := (Real.rpow_add hi _ _).symm
              _ ≤ _ := unmarked_label_weight τ _ (hx i) hcard 1 le_rfl
        calc
          _ ≤ (C^B.card * ∏ i ∈ B, (size i)^(labelExponent τ B.card)) *
              ∏ i ∈ B, size i :=
            mul_le_mul_of_nonneg_right hB (Finset.prod_nonneg (fun i _ => by linarith [hx i]))
          _ = C^B.card * ((∏ i ∈ B, (size i)^(labelExponent τ B.card)) * ∏ i ∈ B, size i) := by
            rw [mul_assoc]
          _ ≤ _ := mul_le_mul_of_nonneg_left hw (pow_nonneg hC _)
    _ = _ := by
      unfold kernelLabelProduct
      have hsum : (∑ B ∈ p.blocks, B.card) = (S.erase m).card := by
        rw [← p.cover]
        exact (Finset.card_biUnion p.disjoint).symm
      have hprod : (∏ B ∈ p.blocks, ∏ i ∈ B, (size i)^(labelExponent τ S.card)) =
          ∏ i ∈ S.erase m, (size i)^(labelExponent τ S.card) := by
        rw [← p.cover]
        exact (Finset.prod_biUnion p.disjoint).symm
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum, hprod,
        Finset.card_erase_of_mem hm]

/-- Uniform induction from a marked product expansion. The hypothesis on
each nonempty S gives a sum of products of coefficients on proper blocks,
together with the local marked factor D and a bound on the number of terms.
The output exponent has no inductive hypothesis on the coefficient at S. -/
theorem coefficient_kernel_of_marked_expansion
    (τ C D : ℝ) (K : ℕ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hCD : (K : ℝ)*D ≤ C)
    (size : ι → ℝ) (hx : ∀ i, 1 ≤ size i) (U : Finset ι → ℝ) (h0 : |U ∅| ≤ 1)
    (decomp : ∀ S : Finset ι, S.Nonempty →
      ∃ (m : ι), ∃ (_hm : m ∈ S), ∃ (count : ℕ), ∃ (term : Fin count → MarkedPartition S m),
        count ≤ K ∧ |U S| ≤
          (∑ t : Fin count,
            D*(size m)^(labelExponent τ S.card)*
              ∏ B ∈ (term t).blocks, markedBlockCost size U B)) :
    ∀ S, |U S| ≤ C^S.card * kernelLabelProduct τ size S.card S := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨m,hm,count,term,hcount,hUS⟩ := decomp S hS
      refine le_trans hUS ?_
      have hp : 0 ≤ kernelLabelProduct τ size S.card S :=
        Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (by linarith [hx i]) _)
      have hmark : 0 ≤ (size m)^(labelExponent τ S.card) := Real.rpow_nonneg (by linarith [hx m]) _
      have he : (size m)^(labelExponent τ S.card) * kernelLabelProduct τ size S.card (S.erase m) =
          kernelLabelProduct τ size S.card S := by
        unfold kernelLabelProduct
        rw [mul_comm, Finset.prod_erase_mul _ _ hm]
      calc
        _ ≤ ∑ _ : Fin count, D * C^(S.card-1) * kernelLabelProduct τ size S.card S := by
          apply Finset.sum_le_sum
          intro t _
          have ht := marked_blocks_product (term t) hm τ C hC size hx U ih
          calc
            _ ≤ (D*(size m)^(labelExponent τ S.card)) *
                  (C^(S.card-1)*kernelLabelProduct τ size S.card (S.erase m)) :=
              mul_le_mul_of_nonneg_left ht (mul_nonneg hD hmark)
            _ = _ := by rw [← he]; ring
        _ = ((count : ℝ)*D) * (C^(S.card-1) * kernelLabelProduct τ size S.card S) := by
          simp [nsmul_eq_mul, mul_assoc]
        _ ≤ C * (C^(S.card-1) * kernelLabelProduct τ size S.card S) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg hC _) hp)
          exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hD) hCD
        _ = _ := by
          obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Finset.card_pos.mpr hS))
          rw [hn, Nat.succ_sub_one, pow_succ]
          ring
    · have h : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      simpa [kernelLabelProduct] using h0

end
end KAM.I.Coeff
