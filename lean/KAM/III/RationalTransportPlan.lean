import KAM.III.RationalTransportChunk
import KAM.III.RationalPartErrors
import KAM.III.LedgerRationalTransmission

noncomputable section
namespace KAM.III
open KAM.I.Strip Set Finset MeasureTheory

theorem rational_actual_transmission_phase {P L N μ w s z : ℝ} {U ν : ℕ} {Jt : Seq}
    (tr : Flow.Transmission U P Jt) (n : ℤ)
    (hP : 1 ≤ P) (hU : 0 < U) (hU' : P^(0.5:ℝ) ≤ 2*U)
    (hL : 0 ≤ L) (hL' : L ≤ lStar P) (hN : 0 ≤ N)
    (hν : (ν:ℝ)=P^μ) (hμ : μ ≤ 0.156) (hw : 0 ≤ w)
    (hs : (U:ℝ)*|s| ≤ N*P^(-0.437+μ-w)) :
    |physicalCorrection Jt L U (z/U) ((ν:ℝ)/U) s n| ≤ (2+3*N)*P^(-(0.06:ℝ)) := by
  have H := tr.lag_difference hU n ν (z/U) s
  unfold physicalCorrection
  dsimp only at H ⊢
  rw [abs_mul,abs_of_nonneg hL]
  exact (mul_le_mul_of_nonneg_left H hL).trans
    (transmitted_phase_budget hP (Nat.cast_pos.mpr hU) hU' hL hL' hN hν hμ hw rfl hs)

theorem rational_transport_integrated {ι : Type*} {P U ν : ℕ} {C C₀ L w W η E : ℝ}
    {u v Jt Jd : Seq} (J : Flow.EndpointJets u v U P C₀)
    (V : Finset ι) (I : ι → Cells.Arc U) (cls : ℤ → Fin 8) (c : Fin 8)
    {a : ℝ → ℝ} (hP : 0 < (P:ℝ)) (hU : 0 < U) (hν : 0 < ν)
    (hW : 0 < W) (hη : 0 < η) (hE : 0 ≤ E)
    (hDom : 16*C₀^2*(P:ℝ)^(0.0484:ℝ) ≤ W)
    (hGap : 4*η < (((U:ℝ)/(ν:ℝ))*(W/(4*C₀)))/(P:ℝ))
    (ha : Continuous a) (haB : ∀ z, |a z| ≤ 1)
    (hF : Continuous (Flow.liftJet u 0)) (hv : Continuous (value v))
    (ht : Continuous (value Jt)) (hd : Continuous (value Jd))
    (hχ : ∀ t, |rationalCutoff t| ≤ 1)
    (hArc : ∀ i ∈ V, (∀ x ∈ Icc (I i).left (I i).right, W/C₀ ≤ Flow.liftJet v 2 x) ∨
      (∀ x ∈ Icc (I i).left (I i).right, Flow.liftJet v 2 x ≤ -(W/C₀)))
    (hPhase : ∀ z ∈ Icc (0:ℝ) 1, ∀ j ∈ Cells.nearby P U ν C w, ∀ n : ℤ,
      |physicalCorrection Jt L U (z/U) ((ν:ℝ)/U) (Cells.shift P U ν j) n| ≤ E) :
    let S := Cells.layout P U V
    let G b (z : ℝ) := rationalMaskedChunk (Cells.plan P I cls c b) a u v Jt Jd L P ν C w rationalCutoff (fun _ => η) z
    let H b (z : ℝ) := rationalMaskedChunk (Cells.plan P I cls c b) a u v (0:Seq) Jd L P ν C w rationalCutoff (fun _ => η) z
    (∑ b ∈ S, ‖∫ z in (0:ℝ)..1, (G b z-H b z)‖) ≤ (V.card:ℝ)*(KAM.II.Packet.unitSlope*E) := by
  dsimp only
  let S := Cells.layout P U V
  let N := Cells.plan P I cls c
  let F B b := rationalMaskedChunk (N b) a u v B Jd L P ν C w rationalCutoff (fun _ => η)
  have hZ : Continuous (value (0:Seq)) := by
    rw [show value (0:Seq)=(fun _ => (0:ℝ)) from by funext x; simp [value,eval]]
    exact continuous_const
  have h₀ b : IntervalIntegrable (F Jt b) volume 0 1 :=
    (rational_masked_chunk_field (ν:=ν) (L:=L) (C:=C) (w:=w) J (N b) hU (fun _ => η) ha haB hF hv ht hd hχ).integrate 0 1
  have h₁ b : IntervalIntegrable (F 0 b) volume 0 1 :=
    (rational_masked_chunk_field (ν:=ν) (L:=L) (C:=C) (w:=w) J (N b) hU (fun _ => η) ha haB hF hv hZ hd hχ).integrate 0 1
  refine rational_integrated_discard S (fun b z => F Jt b z-F 0 b z) (fun b _ => (h₀ b).sub (h₁ b)) ?_
  intro z hz
  have hPoint (b : ι×ℕ) (hb : b∈S) := rational_transport_chunk_bound (Jd:=Jd) (P:=P) (ν:=ν) (C:=C) (L:=L) (w:=w) (N b) a J hP (Nat.cast_pos.mpr hU)
    hν hW hη hE hDom hGap haB hχ (hArc b.1 (mem_product.mp hb).1)
    (fun j hj n _ => hPhase z hz j hj n)
  refine (sum_le_sum (fun b hb => hPoint b hb)).trans ?_
  unfold S Cells.layout
  rw [sum_product]
  refine (sum_le_sum (g := fun _ => KAM.II.Packet.unitSlope*E) (fun i _ => ?_)).trans_eq ?_
  · rw [← sum_mul,← Finset.sum_div]
    have hn : (∑ b ∈ Cells.blocks P U, ((Cells.pairs (N (i,b)).members ν).card:ℝ)) ≤ U := by
      exact_mod_cast rational_plan_pairs_total (ν:=ν) I cls c i
    have hB : (∑ b ∈ Cells.blocks P U, ((Cells.pairs (N (i,b)).members ν).card:ℝ))/(U:ℝ) ≤ 1 := by
      exact (div_le_iff₀ (Nat.cast_pos.mpr hU)).2 (by simpa only [one_mul] using hn)
    exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) hE) hB
  · simp only [sum_const,nsmul_eq_mul]

end KAM.III
