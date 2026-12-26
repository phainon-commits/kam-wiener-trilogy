import KAM.III.RationalBandRouting

noncomputable section
namespace KAM.III
open Classical Set Finset Polynomial

theorem RationalBandPartition.filtered_regular_sum {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ}
    {Q : Finset ℚ} {boundary : Finset ℝ} {grid : ℤ → ℝ} {l r : ℤ}
    (part : RationalBandPartition p B t Q boundary grid l r) {q : ℚ} (hq : q∈Q)
    (R : ℤ → Prop) (f : ℤ → ℂ) :
    let S := (Finset.Icc l r).filter
      (fun n => grid n ∉ rationalBandGridCuts p (B q) t boundary ∧ |p.eval (grid n)-B q| ≤ t)
    (∑ n ∈ S.filter R, f n) =
      ∑ k ∈ part.parts.filter (fun k => k.1=q),
        ∑ n ∈ (Finset.Icc (part.lo k) (part.hi k)).filter R, f n := by
  dsimp only
  simpa only [Finset.sum_filter] using part.regular_sum hq (fun n => if R n then f n else 0)

theorem rational_regular_class_cap {P U : ℕ} {b : ℝ[X]} {i : Fin 8}
    {grid : ℤ → ℝ} {k : ℕ} {l r : ℤ}
    (hg : StrictMono grid) (hgrid : ∀ n, grid n=(n:ℝ)/U)
    (h : (rationalRankFiber (rationalClassCuts b (slowThresholds P)) grid (Finset.Icc l r) k).Nonempty)
    (hclass : let S := rationalRankFiber (rationalClassCuts b (slowThresholds P)) grid (Finset.Icc l r) k
      slowClass P b U (S.min' h)=i) :
    ∀ n ∈ rationalRankFiber (rationalClassCuts b (slowThresholds P)) grid (Finset.Icc l r) k,
      slowClass P b U n=i := by
  let Q := rationalClassCuts b (slowThresholds P)
  let S := rationalRankFiber Q grid (Finset.Icc l r) k
  let a := S.min' h
  let z := S.max' h
  have ha := mem_filter.mp (S.min'_mem h)
  have hz := mem_filter.mp (S.max'_mem h)
  have hOrder : a ≤ z := S.min'_le z (S.max'_mem h)
  have hCuts := cutRank_interval (hg.monotone hOrder) (ha.2.2.trans hz.2.2.symm) hz.2.1
  intro n hn
  have hna := S.min'_le n hn
  have hnz := S.le_max' n hn
  have H := slowClassOf_constant (p:=(P:ℝ)) (b:=b) hCuts
    (x:=grid n) (y:=grid a) ⟨hg.monotone hna,hg.monotone hnz⟩ ⟨le_rfl,hg.monotone hOrder⟩
  rw [hgrid n,hgrid a] at H
  exact H.trans hclass

end KAM.III
