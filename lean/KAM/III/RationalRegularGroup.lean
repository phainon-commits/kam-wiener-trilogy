import KAM.III.RationalRegularLabel
import KAM.III.RationalGroupLags
import KAM.III.RationalPairGroup
import KAM.III.RationalOwnedPairs

noncomputable section
namespace KAM.III
open Classical Finset Set Polynomial KAM.I.Strip

def rationalRegularGroup {P U ν : ℕ} (I : Cells.Arc U) (a : ℝ → ℝ)
    (u v Jd : Seq) (L R w T ell : ℝ) (i : Fin 8) (b : ℕ) (z : ℝ) (g : ℤ×ℤ)
    (p : ℝ[X]) (B : ℚ → ℝ) (t : ℝ) : ℂ :=
  let C := rationalPlanCuts P U p
  let grid := fun n : ℤ => (n:ℝ)/U
  let S := Cells.pairs (Cells.mask P U b (slowClass P p U) i) ν
  ∑ j ∈ rationalGroupShifts P U ν R w T ell i g,
    ∑ n ∈ S.filter (fun n => grid n ∉ rationalBandGridCuts p (B (rationalLabel ν j)) t C ∧
        rationalSameRank (U:=U) C ν n),
      let s := Cells.shift P U ν j
      rationalSlopeMask u v U ν n s (rationalFinalEta P U T ell w i ν j) rationalCutoff z *
        rationalNearKernel I a (Flow.liftJet u 0) v 0 Jd L ν n s z

def rationalPieceLast {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    {boundary : Finset ℝ} {grid : ℤ → ℝ} {l r : ℤ}
    (part : RationalBandPartition p B t Q boundary grid l r) (ν : ℕ) (k : ℚ×ℕ) : ℤ :=
  min (part.hi k) (rationalPieceCap part k-(ν:ℤ))

theorem rational_pieceLast_bound {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    {boundary : Finset ℝ} {grid : ℤ → ℝ} {l r : ℤ}
    (part : RationalBandPartition p B t Q boundary grid l r) (ν : ℕ) (k : ℚ×ℕ) :
    rationalPieceLast part ν k ≤ part.hi k := min_le_left _ _

theorem rational_regular_label_nonempty {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    {boundary : Finset ℝ} {grid : ℤ → ℝ} {l r : ℤ}
    (part : RationalBandPartition p B t Q boundary grid l r) {q : ℚ} (hq : q∈Q)
    {n : ℤ} (hn : n ∈ Finset.Icc l r)
    (hCut : grid n∉rationalBandGridCuts p (B q) t boundary) (hB : |p.eval (grid n)-B q| ≤ t) :
    q∈part.parts.image Prod.fst := by
  obtain ⟨k,hk,hkq,_⟩ := part.cover q hq n hn hCut hB
  exact mem_image.mpr ⟨k,hk,hkq⟩

end KAM.III
