import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.Card

open scoped BigOperators
namespace KAM.I.Coeff

/-- A fixed point of an operator carrying at least one independent label on
each summand is zero. The endomorphisms may fail to commute. Only the scalar
labels commute and square to zero. -/
theorem squarezero_labels_fixed_zero {K X ι : Type*} [CommRing K] [AddCommGroup X]
    [Module K X] [Fintype ι] [DecidableEq ι] (t : ι → K) (A : ι → X →ₗ[K] X)
    (ht : ∀ i, t i*t i=0) (v : X) (hv : v=∑ i, (t i) • A i v) :
    v=0 := by
  classical
  have aux (J : Finset ι) : (∏ j ∈ Finset.univ \ J, t j) • v=0 := by
    induction J using Finset.strongInductionOn with
    | _ J ih =>
      conv_lhs => rw [hv]
      rw [Finset.smul_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [smul_smul]
      by_cases hi : i ∈ J
      · have hn : i ∉ Finset.univ \ J := by simp [hi]
        have he : insert i (Finset.univ \ J) = Finset.univ \ J.erase i := by
          ext j
          by_cases hji : j=i
          · subst j
            simp
          · simp [hji]
        have hp : (∏ j ∈ Finset.univ \ J.erase i, t j) =
            (∏ j ∈ Finset.univ \ J, t j)*t i := by
          rw [← he, Finset.prod_insert hn, mul_comm]
        have hz := ih (J.erase i) (Finset.erase_ssubset hi)
        rw [← hp, ← map_smul, hz, map_zero]
      · have hm : i ∈ Finset.univ \ J := by simp [hi]
        rw [← Finset.prod_erase_mul _ t hm, mul_assoc, ht, mul_zero, zero_smul]
  simpa using aux Finset.univ


/-- After as many recursive differences as there are labels the
differences are zero. The endomorphisms may vary at every step. -/
theorem squarezero_labels_iterated_zero {K X ι : Type*} [CommRing K] [AddCommGroup X]
    [Module K X] [Fintype ι] [DecidableEq ι] (t : ι → K) (A : ℕ → ι → X →ₗ[K] X)
    (ht : ∀ i, t i*t i=0) (v : ℕ → X)
    (hv : ∀ j, v (j+1)=∑ i, (t i) • A j i (v j)) :
    v (Fintype.card ι+1)=0 := by
  classical
  have aux (q : ℕ) (J : Finset ι) (hJ : J.card < q) :
      (∏ j ∈ Finset.univ \ J, t j) • v q=0 := by
    induction q generalizing J with
    | zero => omega
    | succ q ih =>
      rw [hv, Finset.smul_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [smul_smul]
      by_cases hi : i ∈ J
      · have hn : i ∉ Finset.univ \ J := by simp [hi]
        have he : insert i (Finset.univ \ J) = Finset.univ \ J.erase i := by
          ext j
          by_cases hji : j=i
          · subst j
            simp
          · simp [hji]
        have hp : (∏ j ∈ Finset.univ \ J.erase i, t j) =
            (∏ j ∈ Finset.univ \ J, t j)*t i := by
          rw [← he, Finset.prod_insert hn, mul_comm]
        have hc : (J.erase i).card < q := by
          rw [Finset.card_erase_of_mem hi]
          have hp := Finset.card_pos.mpr ⟨i,hi⟩
          omega
        have hz := ih (J.erase i) hc
        rw [← hp, ← map_smul, hz, map_zero]
      · have hm : i ∈ Finset.univ \ J := by simp [hi]
        rw [← Finset.prod_erase_mul _ t hm, mul_assoc, ht, mul_zero, zero_smul]
  simpa using aux (Fintype.card ι+1) Finset.univ (by simp)

end KAM.I.Coeff

