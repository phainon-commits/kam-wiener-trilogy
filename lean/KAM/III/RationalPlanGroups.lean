import KAM.III.RationalPart
import KAM.III.RationalPointwise
import KAM.III.RationalSlowClass

noncomputable section
namespace KAM.III
open KAM.I.Strip MeasureTheory Set Finset Polynomial

theorem rational_plan_groups {ι κ : Type*} {U P : ℕ} {w C L C₀ C₁ ell : ℝ}
    (T : Finset ι) (I : ι → Cells.Arc U) (b : ℝ[X]) (i : Fin 8)
    {a F : ℝ → ℝ} {v Jt Jd : Seq}
    (hU : 0 < U) (hP : 1 ≤ (P:ℝ)) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (per : Function.Periodic (value v) (1/(U:ℝ)))
    (ha : Continuous a) (haB : ∀ x, |a x| ≤ 1) (hF : Continuous F)
    (hv : Continuous (value v)) (ht : Continuous (value Jt)) (hd : Continuous (value Jd))
    (groups : Finset κ) (f : ℕ → ι×ℕ → ℝ → ℂ) (err : ℕ → ℝ)
    (parts : κ → ℕ → ι×ℕ → ℝ → ℂ) (discard : ℕ → ι×ℕ → ℝ → ℝ) :
    let D := slowLag P ell i
    let J := Cells.plan P I (slowClass P b U) i
    let S := Cells.layout P U T
    let V := Finset.Ico 1 D
    0 < D →
    (∀ ν ∈ V, ∀ k ∈ S, IntervalIntegrable (f ν k) volume 0 1) →
    (∀ ν ∈ V,
      (∑ k ∈ S, ‖∫ z in (0:ℝ)..1, (rationalChunkKernel (J k) a F v Jt Jd L P ν C w z-f ν k z)‖)
        ≤ err ν) →
    (∑ ν ∈ V, err ν)/(D:ℝ) ≤ C₀*(P:ℝ)^(-w-0.00012) →
    (∀ z ∈ Icc (0:ℝ) 1, ∀ ν ∈ V, ∀ k ∈ S, ‖f ν k z‖ ≤
      discard ν k z+‖∑ g ∈ groups, parts g ν k z‖) →
    (∀ z ∈ Icc (0:ℝ) 1, (∑ ν ∈ V, ∑ k ∈ S, discard ν k z)/(D:ℝ) ≤
      C₁*(P:ℝ)^(-w-0.00012)) →
    (groups.card:ℝ) ≤ C₁*(1+Real.log P)^2 →
    (∀ z ∈ Icc (0:ℝ) 1, ∀ g ∈ groups, (∑ ν ∈ V, ∑ k ∈ S, ‖parts g ν k z‖)/(D:ℝ) ≤
      C₁*(P:ℝ)^(-w-0.00020)) →
    Cells.part S J (fun x => a ((U:ℝ)*x)) (rationalCarrier F v Jt Jd L) P D C w ≤
      (C₀+C₁+C₁^2*(1+4/(0.00020:ℝ))^2)*(P:ℝ)^(-w-0.00008) := by
  dsimp only
  intro hD hInt hInsert hErr hDec hDiscard hGroups hPerGroup
  refine (rational_part_insert _ _ hU hD hP hC₀ per ha haB hF hv ht hd f err hInt hInsert hErr
    (fun z hz => paper_pointwise_grouped hD hP hC₁ _ _ groups (fun g ν k => parts g ν k z)
      (fun ν k => f ν k z) (fun ν k => discard ν k z) (hDec z hz) (hDiscard z hz)
      le_rfl hGroups (hPerGroup z hz))).trans_eq ?_
  ring

end KAM.III
