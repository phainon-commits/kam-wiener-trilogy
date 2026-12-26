import KAM.III.RationalFinePatchHit
import KAM.III.RationalGroupLags

noncomputable section
namespace KAM.III
open Classical KAM.I.Strip Set Finset MeasureTheory

theorem rational_field_sub {F G : ℝ → ℂ} (hF : Cells.Field F) (hG : Cells.Field G) :
    Cells.Field (fun x => F x-G x) := by
  obtain ⟨A,hA⟩ := hF.bounded
  obtain ⟨B,hB⟩ := hG.bounded
  exact ⟨hF.meas.sub hG.meas,A+B,fun x => (norm_sub_le _ _).trans (add_le_add (hA x) (hB x))⟩

theorem rational_fine_difference_field {u v Jd : Seq} {P C : ℝ} {U ν : ℕ}
    (J : Flow.EndpointJets u v U P C) (I : Cells.Arc U) (hU : 0 < U)
    {a : ℝ → ℝ} (ha : Continuous a) (haB : ∀ z, |a z| ≤ 1)
    (hF : Continuous (Flow.liftJet u 0)) (hv : Continuous (value v)) (hd : Continuous (value Jd))
    (hχ : ∀ t, |rationalCutoff t| ≤ 1) (L s η₀ η₁ : ℝ) (n : ℤ) :
    Cells.Field (rationalFineDifference I a u v Jd L ν n s η₀ η₁) := by
  have hz : Continuous (value (0:Seq)) := by
    rw [show value (0:Seq)=(fun _ => (0:ℝ)) from by funext x; simp [value,eval]]
    exact continuous_const
  exact (rational_field_sub (rational_mask_field (ν:=ν) J hU n s η₀ hχ)
    (rational_mask_field (ν:=ν) J hU n s η₁ hχ)).product
    (rationalNearKernel_field I L ν n s hU ha haB hF hv hz hd)

def rationalFineErrorGroup {P U ν : ℕ} (S : Cells.Chunk U) (a : ℝ → ℝ) (u v Jd : Seq)
    (L R w T ell : ℝ) (i : Fin 8) (g : ℤ×ℤ) (z : ℝ) : ℂ :=
  ∑ j ∈ rationalGroupShifts P U ν R w T ell i g, ∑ n ∈ Cells.pairs S.members ν,
    rationalFineDifference S.arc a u v Jd L ν n (Cells.shift P U ν j)
      ((P:ℝ)^(-(0.27:ℝ))) ((P:ℝ)^(-(rationalPlanLedger P w ell g ν).betaExp)) z

theorem rational_fine_error_group_field {P U ν : ℕ} (S : Cells.Chunk U)
    {a : ℝ → ℝ} {u v Jd : Seq} {L R w T ell C : ℝ} (i : Fin 8) (g : ℤ×ℤ)
    (J : Flow.EndpointJets u v U P C) (hU : 0 < U) (ha : Continuous a)
    (haB : ∀ z, |a z| ≤ 1) (hF : Continuous (Flow.liftJet u 0))
    (hv : Continuous (value v)) (hd : Continuous (value Jd)) (hχ : ∀ t, |rationalCutoff t| ≤ 1) :
    Cells.Field (rationalFineErrorGroup (P:=P) (ν:=ν) S a u v Jd L R w T ell i g) :=
  Cells.Field.total fun j _ => Cells.Field.total fun n _ =>
    rational_fine_difference_field J S.arc hU ha haB hF hv hd hχ L (Cells.shift P U ν j) _ _ n

end KAM.III
