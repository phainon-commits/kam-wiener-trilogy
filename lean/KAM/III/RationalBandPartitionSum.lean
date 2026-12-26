import KAM.III.RationalBandPartition

noncomputable section
namespace KAM.III
open Finset Polynomial Set

theorem RationalBandPartition.regular_sites {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    {boundary : Finset ℝ} {grid : ℤ → ℝ} {l r : ℤ}
    (part : RationalBandPartition p B t Q boundary grid l r) {q : ℚ} (hq : q ∈ Q) :
    let S := (Finset.Icc l r).filter
      (fun i => grid i ∉ rationalBandGridCuts p (B q) t boundary ∧ |p.eval (grid i)-B q| ≤ t)
    S = (part.parts.filter (fun k => k.1=q)).biUnion (fun k => Finset.Icc (part.lo k) (part.hi k)) := by
  dsimp only
  ext i
  constructor
  · intro hi
    obtain ⟨hi₀,hi₁,hi₂⟩ := mem_filter.mp hi
    obtain ⟨k,hkp,hkq,hki⟩ := part.cover q hq i hi₀ hi₁ hi₂
    exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨hkp,hkq⟩,hki⟩
  · intro hi
    obtain ⟨k,hk,hi⟩ := mem_biUnion.mp hi
    obtain ⟨hkp,hkq⟩ := mem_filter.mp hk
    rw [← part.exact_fiber k hkp,hkq] at hi
    obtain ⟨hi₀,hi₁,_,hi₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi₀,hi₁,hi₂⟩

theorem RationalBandPartition.regular_sum {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    {boundary : Finset ℝ} {grid : ℤ → ℝ} {l r : ℤ}
    (part : RationalBandPartition p B t Q boundary grid l r) {q : ℚ} (hq : q ∈ Q)
    (f : ℤ → ℂ) :
    let S := (Finset.Icc l r).filter
      (fun i => grid i ∉ rationalBandGridCuts p (B q) t boundary ∧ |p.eval (grid i)-B q| ≤ t)
    ∑ i ∈ S, f i =
      ∑ k ∈ part.parts.filter (fun k => k.1=q), ∑ i ∈ Finset.Icc (part.lo k) (part.hi k), f i := by
  dsimp only
  rw [part.regular_sites hq,Finset.sum_biUnion]
  intro j hj k hk hne
  apply Finset.disjoint_left.mpr
  intro i hi' hk'
  have hi := Finset.mem_Icc.mp hi'
  have Hk := Finset.mem_Icc.mp hk'
  rcases part.disjoint j (mem_filter.mp hj).1 k (mem_filter.mp hk).1 hne with H|H
  · exact H.not_ge (Hk.1.trans hi.2)
  · exact H.not_ge (hi.1.trans Hk.2)

end KAM.III
