import KAM.III.RationalFirstStage

noncomputable section
namespace KAM.III
open Finset KAM.I.Strip MeasureTheory

theorem rational_plan_mask_insert {ι : Type*} {P U ν : ℕ} {u v Jt Jd : Seq}
    {C C₀ L w μ A B E β ζ Λ : ℝ}
    (T : Finset ι) (I : ι → Cells.Arc U) (cls : ℤ → Fin 8) (c : Fin 8)
    (J : Flow.EndpointJets u v U P C₀) (hP : 1 ≤ (P:ℝ)) (hU : 0 < U)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hArc : (T.card:ℝ) ≤ A*(P:ℝ)^(0.00193:ℝ))
    (hNear : ((Cells.nearby P U ν C w).card:ℝ) ≤ (6*C+1)*(P:ℝ)^(rationalA+0.0484+μ-w))
    (hΛ : (P:ℝ)^(0.505-b₀+μ) ≤ Λ)
    (hcases : (β=0.19 ∧ ζ=0.216) ∨ (β=0.27 ∧ ζ=0.011))
    {a : ℝ → ℝ} (ha : Continuous a) (haB : ∀ z, |a z| ≤ 1)
    (hF : Continuous (Flow.liftJet u 0)) (hv : Continuous (value v))
    (ht : Continuous (value Jt)) (hd : Continuous (value Jd))
    (hχ : ∀ t, |rationalCutoff t| ≤ 1)
    (hTerm : ∀ b ∈ Cells.layout P U T, ∀ j ∈ Cells.nearby P U ν C w,
      ∀ n ∈ Cells.pairs ((Cells.plan P I cls c) b).members ν,
      let s := Cells.shift P U ν j
      let K := rationalNearKernel (I b.1) a (Flow.liftJet u 0) v Jt Jd L ν n s
      let M := rationalSlopeMask u v U ν n s ((P:ℝ)^(-β)) rationalCutoff
      ‖∫ z in (0:ℝ)..1, (K z-M z*K z)‖ ≤
      ((B*(P:ℝ)^((0.059+β)/5)+E*(P:ℝ)^ζ)/((P:ℝ)^(-β)*Λ))/(U:ℝ)) :
    let N := Cells.plan P I cls c
    let G b := rationalChunkKernel (N b) a (Flow.liftJet u 0) v Jt Jd L P ν C w
    let F b := rationalMaskedChunk (N b) a u v Jt Jd L P ν C w rationalCutoff (fun _ => (P:ℝ)^(-β))
    (∑ b ∈ Cells.layout P U T, ‖∫ z in (0:ℝ)..1, (G b z-F b z)‖) ≤
      (6*C+1)*A*(B+E)*(P:ℝ)^(-w-0.034) := by
  let N := Cells.plan P I cls c
  let R := ((B*(P:ℝ)^((0.059+β)/5)+E*(P:ℝ)^ζ)/((P:ℝ)^(-β)*Λ))/(U:ℝ)
  dsimp only
  have hCharge := rational_plan_first_charge T I cls c hP hU hC hA hB hE hArc hNear hΛ hcases
    (fun _ _ _ => R) (fun _ _ _ _ _ _ => le_rfl)
  refine le_trans ?_ hCharge
  refine sum_le_sum (fun b hb => ?_)
  have H := rational_first_chunk_insert J (N b) hU (fun _ => (P:ℝ)^(-β))
    ha haB hF hv ht hd hχ (fun j hj n hn => hTerm b hb j hj n hn)
  simpa only [sum_const,nsmul_eq_mul,mul_assoc] using H

end KAM.III
