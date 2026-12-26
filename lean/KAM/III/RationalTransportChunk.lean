import KAM.III.RationalTransportWeight

noncomputable section
namespace KAM.III
open Classical Set Finset KAM.I.Strip

theorem rational_transport_chunk_bound {U P ν : ℕ} (Jc : Cells.Chunk U)
    {u v Jt Jd : Seq} {C C₀ L w W η z E : ℝ} (a : ℝ → ℝ)
    (J : Flow.EndpointJets u v U P C₀) (hP : 0 < (P:ℝ)) (hU : 0 < (U:ℝ)) (hν : 0 < ν)
    (hW : 0 < W) (hη : 0 < η) (hE : 0 ≤ E)
    (hDom : 16*C₀^2*(P:ℝ)^(0.0484:ℝ) ≤ W)
    (hGap : 4*η < (((U:ℝ)/(ν:ℝ))*(W/(4*C₀)))/(P:ℝ))
    (ha : ∀ x, |a x| ≤ 1) (hχ : ∀ x, |rationalCutoff x| ≤ 1)
    (hArc : (∀ x ∈ Icc Jc.arc.left Jc.arc.right, W/C₀ ≤ Flow.liftJet v 2 x) ∨
      (∀ x ∈ Icc Jc.arc.left Jc.arc.right, Flow.liftJet v 2 x ≤ -(W/C₀)))
    (ht : ∀ j ∈ Cells.nearby P U ν C w, ∀ n ∈ Cells.pairs Jc.members ν,
      |physicalCorrection Jt L U (z/U) ((ν:ℝ)/U) (Cells.shift P U ν j) n| ≤ E) :
    ‖rationalMaskedChunk Jc a u v Jt Jd L P ν C w rationalCutoff (fun _ => η) z-
      rationalMaskedChunk Jc a u v (0:Seq) Jd L P ν C w rationalCutoff (fun _ => η) z‖ ≤
      (((Cells.pairs Jc.members ν).card:ℝ)/U)*(KAM.II.Packet.unitSlope*E) := by
  let V := Cells.nearby P U ν C w
  let N := Cells.pairs Jc.members ν
  let s := Cells.shift P U ν
  let A (j n : ℤ) := rationalKernelWeight (ν:=ν) Jc.arc a u v n (s j) η z
  let φ (j n : ℤ) := fastPurePhase (Flow.liftJet u 0) (Flow.liftJet v 0) L U ((ν:ℝ)/U) ((n:ℝ)/U) (s j) z+
    physicalCorrection Jd L U (z/U) ((ν:ℝ)/U) (s j) n
  let t j n := physicalCorrection Jt L U (z/U) ((ν:ℝ)/U) (s j) n
  have hs (n j k : ℤ) (_hn : n ∈ N) (_hj : j ∈ V) (_hk : k ∈ V)
      (hAj : A j n ≠ 0) (hAk : A k n ≠ 0) : j=k := by
    have hNZ (i : ℤ) (h : A i n ≠ 0) : z/(U:ℝ) ∈ Jc.arc.overlap (s i) ∧
        rationalSlopeMask u v U ν n (s i) η rationalCutoff z ≠ 0 := by
      have hz : z/(U:ℝ) ∈ Jc.arc.overlap (s i) := by
        by_contra hf
        exact h (if_neg hf)
      refine ⟨hz,?_⟩
      intro hk
      exact h (by simp only [A,rationalKernelWeight,if_pos hz,hk,zero_mul])
    exact rational_masks_unique_on_arc J Jc.arc n hP hU hν hW hη hDom hGap hArc
      (fun _ => rationalCutoff_zero) (hNZ j hAj).1 (hNZ k hAk).1 (hNZ j hAj).2 (hNZ k hAk).2
  have H := rational_erase_transmission_pointwise V N A φ t (show 0 ≤ 1/(U:ℝ) by positivity) hE
    (fun j _ n _ => rationalKernelWeight_norm Jc.arc hU ha hχ n (s j) η z) ht
    (fun n hn j hj k hk => hs n j k hn hj hk)
  unfold rationalMaskedChunk
  simp only [rational_kernel_weighted_wave,rational_transport_zero,add_zero]
  exact H.trans_eq (by ring)

end KAM.III
