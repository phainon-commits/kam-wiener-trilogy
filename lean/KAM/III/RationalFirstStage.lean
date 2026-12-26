import KAM.III.RationalFirstKernel
import KAM.III.RationalPartUnique
import KAM.III.RationalFirstCharge

noncomputable section
namespace KAM.III
open KAM.I.Strip Set MeasureTheory Finset

theorem rational_mask_field {u v : Seq} {P C : ℝ} {U ν : ℕ}
    (J : Flow.EndpointJets u v U P C) (hU : 0 < U)
    (n : ℤ) (s η : ℝ) (hχB : ∀ t, |rationalCutoff t| ≤ 1) :
    Cells.Field (rationalSlopeMask u v U ν n s η rationalCutoff) :=
  rationalSlopeMask_field u v U ν n s η rationalCutoff_smooth.continuous hχB
    (continuous_iff_continuousAt.mpr fun z =>
      (fastSlopeJet_hasDeriv (Nat.cast_ne_zero.mpr hU.ne') J.dA J.dψ 0 z).continuousAt)

theorem rational_masked_chunk_field {u v Jt Jd : Seq} {P U ν : ℕ} {C C₀ L w : ℝ}
    (J : Flow.EndpointJets u v U P C₀) (I : Cells.Chunk U) (hU : 0 < U) (η : ℤ → ℝ)
    {a : ℝ → ℝ} (ha : Continuous a) (haB : ∀ z, |a z| ≤ 1)
    (hF : Continuous (Flow.liftJet u 0)) (hv : Continuous (value v))
    (ht : Continuous (value Jt)) (hd : Continuous (value Jd))
    (hχB : ∀ t, |rationalCutoff t| ≤ 1) :
    Cells.Field (rationalMaskedChunk I a u v Jt Jd L P ν C w rationalCutoff η) :=
  Cells.Field.total fun j _ => Cells.Field.total fun n _ =>
    (rational_mask_field J hU n (Cells.shift P U ν j) (η j) hχB).product
      (rationalNearKernel_field I.arc L ν n (Cells.shift P U ν j) hU ha haB hF hv ht hd)

theorem rational_first_chunk_insert {u v Jt Jd : Seq} {P U ν : ℕ} {C C₀ L w R : ℝ}
    (J : Flow.EndpointJets u v U P C₀) (I : Cells.Chunk U) (hU : 0 < U) (η : ℤ → ℝ)
    {a : ℝ → ℝ} (ha : Continuous a) (haB : ∀ z, |a z| ≤ 1)
    (hF : Continuous (Flow.liftJet u 0)) (hv : Continuous (value v))
    (ht : Continuous (value Jt)) (hd : Continuous (value Jd))
    (hχB : ∀ t, |rationalCutoff t| ≤ 1)
    (h : ∀ j ∈ Cells.nearby P U ν C w, ∀ n ∈ Cells.pairs I.members ν,
      let K := rationalNearKernel I.arc a (Flow.liftJet u 0) v Jt Jd L ν n (Cells.shift P U ν j)
      let M := rationalSlopeMask u v U ν n (Cells.shift P U ν j) (η j) rationalCutoff
      ‖∫ z in (0:ℝ)..1, (K z-M z*K z)‖ ≤ R) :
    ‖∫ z in (0:ℝ)..1, (rationalChunkKernel I a (Flow.liftJet u 0) v Jt Jd L P ν C w z-
        rationalMaskedChunk I a u v Jt Jd L P ν C w rationalCutoff η z)‖ ≤
      ((Cells.nearby P U ν C w).card:ℝ)*((Cells.pairs I.members ν).card:ℝ)*R := by
  let K j n := rationalNearKernel I.arc a (Flow.liftJet u 0) v Jt Jd L ν n (Cells.shift P U ν j)
  let M j n := rationalSlopeMask u v U ν n (Cells.shift P U ν j) (η j) rationalCutoff
  have hK j n : Cells.Field (K j n) := rationalNearKernel_field I.arc L ν n _ hU ha haB hF hv ht hd
  have hM j n : Cells.Field (M j n) := rational_mask_field J hU n (Cells.shift P U ν j) (η j) hχB
  unfold rationalMaskedChunk
  refine (rational_chunk_cutoff_error I K (fun j n z => M j n z*K j n z) hK
    (fun j n => (hM j n).product (hK j n)) (fun _ => rfl)).trans ?_
  refine (sum_le_sum (fun j hj => sum_le_sum (fun n hn => h j hj n hn))).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,mul_assoc]

end KAM.III
