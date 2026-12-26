import KAM.III.ProfileProjection
import KAM.III.ProfileTransitionBudget

/-! The real mean-zero polynomial built from the integrated resonant columns. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory
open scoped ComplexConjugate

def resonantBand (H : ℕ) : Finset ℤ :=
  (Finset.Icc (-(H:ℤ)) (H:ℤ)).erase 0

theorem mem_resonantBand (H : ℕ) (n : ℤ) :
    n ∈ resonantBand H ↔ 0 < n.natAbs ∧ n.natAbs ≤ H := by
  simp only [resonantBand,Finset.mem_erase,Finset.mem_Icc]
  omega

theorem integrated_resonant_real {ι : Type*} (J : Finset ι) (A : ι → ℝ → Seq) (m : ι → ℝ)
    (hA : ∀ j ∈ J, ∀ x, RealSeq (A j x)) :
    RealSeq (fun n => ∑ j ∈ J, ∫ x in (0:ℝ)..m j, A j x n) := by
  intro n
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [hA j hj _ n]
  rcases le_total 0 (m j) with h|h
  · rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h]
    exact integral_conj
  · rw [intervalIntegral.integral_of_ge h,intervalIntegral.integral_of_ge h,map_neg]
    exact congrArg Neg.neg integral_conj

theorem integrated_resonant_phase {ι : Type*} (H : ℕ) (J : Finset ι)
    (A : ι → ℝ → Seq) (m : ι → ℝ) {M : ℝ}
    (hReal : ∀ j ∈ J, ∀ x, RealSeq (A j x))
    (hm : ∀ j ∈ J, 0 ≤ m j)
    (hcont : ∀ j ∈ J, ∀ n ∈ resonantBand H, Continuous (fun x => A j x n))
    (hcost : ∀ j ∈ J, ∀ x ∈ Set.Icc 0 (m j),
      (∑ n ∈ resonantBand H, KAM.I.Wiener.weight s n*‖A j x n‖) ≤ M) :
    ∃ p : Phase, p.cost ≤ M*(∑ j ∈ J, m j) ∧
      ∀ n, p.seq n = if n ∈ resonantBand H then ∑ j ∈ J, ∫ x in (0:ℝ)..m j, A j x n else 0 := by
  let a := fun n => ∑ j ∈ J, ∫ x in (0:ℝ)..m j, A j x n
  let p := projectPhase H a (integrated_resonant_real J A m hReal)
  have hp (n : ℤ) : p.seq n = if n ∈ resonantBand H then a n else 0 := by
    change phaseProjection H a n = _
    simp only [phaseProjection,mem_resonantBand]
  have hc : p.cost = ∑ n ∈ resonantBand H, KAM.I.Wiener.weight s n*‖a n‖ := by
    unfold Phase.cost KAM.I.Wiener.size
    rw [tsum_eq_sum (s:=resonantBand H) (fun n hn => by rw [hp,if_neg hn,norm_zero,mul_zero])]
    exact Finset.sum_congr rfl (fun n hn => by rw [hp,if_pos hn])
  exact ⟨p,hc.trans_le (integrated_column_budget (resonantBand H) J A m hm hcont hcost),hp⟩

end KAM.III.Profile
