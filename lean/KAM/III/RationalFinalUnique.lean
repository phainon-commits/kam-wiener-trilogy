import KAM.III.RationalFinalSupport
import KAM.III.RationalPartUnique

noncomputable section
namespace KAM.III
open KAM.I.Strip Set

theorem rational_final_kernel_unique {P U ν : ℕ} {u v : Seq} {C W z η : ℝ}
    (J : Flow.EndpointJets u v U P C) (I : Cells.Arc U) (n : ℤ)
    (hP : 0 < (P:ℝ)) (hU : 0 < (U:ℝ)) (hν : 0 < ν) (hW : 0 < W)
    (hDom : 16*C^2*(P:ℝ)^(0.0484:ℝ) ≤ W)
    (hGap : 2*η < (((U:ℝ)/(ν:ℝ))*(W/(4*C)))/(P:ℝ))
    (hArc : (∀ x ∈ Icc I.left I.right, W/C ≤ Flow.liftJet v 2 x) ∨
      (∀ x ∈ Icc I.left I.right, Flow.liftJet v 2 x ≤ -(W/C)))
    {j k : ℤ}
    (hj : z/(U:ℝ) ∈ I.overlap (Cells.shift P U ν j))
    (hk : z/(U:ℝ) ∈ I.overlap (Cells.shift P U ν k))
    (hdj : |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U)
        (Cells.shift P U ν j) 0 z| ≤ η)
    (hdk : |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U)
        (Cells.shift P U ν k) 0 z| ≤ η) :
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
  simp only [fastSlopeJet_zero,rationalShift_cells] at hdj hdk
  exact J.preliminary_label_unique hP hU hν hW hDom
    (hArc.imp (fun h y hy => h _ (Hb y hy)) (fun h y hy => h _ (Hb y hy)))
    hGap (H j hj) (H k hk) hdj hdk

end KAM.III
