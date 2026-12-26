import KAM.III.RationalPartCutoff
import KAM.III.RationalCandidate

noncomputable section
namespace KAM.III
open KAM.I.Strip Set

theorem rationalShift_cells (P U ν : ℕ) (j : ℤ) :
    Cells.shift P U ν j=rationalShift P U ν j := by
  simp only [Cells.shift,Cells.node_eq,rationalShift,Int.cast_natCast]

theorem rational_masks_unique_on_arc {P U ν : ℕ} {u v : Seq} {C W z η : ℝ}
    (J : Flow.EndpointJets u v U P C) (I : Cells.Arc U) (n : ℤ)
    (hP : 0 < (P:ℝ)) (hU : 0 < (U:ℝ)) (hν : 0 < ν) (hW : 0 < W) (hη : 0 < η)
    (hDom : 16*C^2*(P:ℝ)^(0.0484:ℝ) ≤ W)
    (hGap : 4*η < (((U:ℝ)/(ν:ℝ))*(W/(4*C)))/(P:ℝ))
    (hArc : (∀ x ∈ Icc I.left I.right, W/C ≤ Flow.liftJet v 2 x) ∨
      (∀ x ∈ Icc I.left I.right, Flow.liftJet v 2 x ≤ -(W/C)))
    {χ : ℝ → ℝ} (hZero : ∀ t, 2 ≤ |t| → χ t=0)
    {j k : ℤ}
    (hj : z/(U:ℝ) ∈ I.overlap (Cells.shift P U ν j))
    (hk : z/(U:ℝ) ∈ I.overlap (Cells.shift P U ν k))
    (hwj : rationalSlopeMask u v U ν n (Cells.shift P U ν j) η χ z ≠ 0)
    (hwk : rationalSlopeMask u v U ν n (Cells.shift P U ν k) η χ z ≠ 0) :
    j=k := by
  let x := z/(U:ℝ)
  let a := I.left-x
  let b := I.right-x
  have H (i : ℤ) (hi : x∈I.overlap (Cells.shift P U ν i)) :
      rationalShift P U ν i ∈ Icc a b := by
    rw [← rationalShift_cells]
    exact ⟨by dsimp [a]; linarith only [hi.2.1],by dsimp [b]; linarith only [hi.2.2]⟩
  have Hb (y : ℝ) (hy : y∈Icc a b) : x+y∈Icc I.left I.right :=
    ⟨by dsimp [a] at hy; linarith only [hy.1],by dsimp [b] at hy; linarith only [hy.2]⟩
  have hw (i : ℤ) (hi : rationalSlopeMask u v U ν n (Cells.shift P U ν i) η χ z ≠ 0) :
      |fastSlope (Flow.slopeJet u 0) (Flow.liftJet v 0) (Flow.liftJet v 1)
        U ν ((ν:ℝ)/U) ((n:ℝ)/U) x (rationalShift P U ν i)| ≤ 2*η := by
    by_contra! hh
    apply hi
    unfold rationalSlopeMask
    rw [fastSlopeJet_zero,rationalShift_cells]
    have h : 2 ≤ |fastSlope (Flow.slopeJet u 0) (Flow.liftJet v 0) (Flow.liftJet v 1)
      U ν ((ν:ℝ)/U) ((n:ℝ)/U) x (rationalShift P U ν i)/η| := by
      rw [abs_div,abs_of_pos hη,le_div_iff₀ hη]
      exact hh.le
    rw [hZero _ h,Complex.ofReal_zero]
  exact J.preliminary_label_unique hP hU hν hW hDom
    (hArc.imp (fun h y hy => h _ (Hb y hy)) (fun h y hy => h _ (Hb y hy)))
    (by linarith only [hGap]) (H j hj) (H k hk) (hw j hwj) (hw k hwk)

end KAM.III
