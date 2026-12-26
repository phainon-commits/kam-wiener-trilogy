import KAM.III.CellBoundary
import KAM.III.RationalFinalPartition
import KAM.III.RationalBrightWeight
import KAM.III.RationalPlanGroups

noncomputable section
namespace KAM.III
open Classical KAM.I.Strip Finset Set MeasureTheory Polynomial

theorem rational_column_eq_carrier {u v Jt Jd : Seq} (L : ℕ) :
    Cells.column L (Cells.model u v Jt Jd)=rationalCarrier (Flow.liftJet u 0) v Jt Jd L := rfl

theorem rational_layer_from_bounds {P U L : ℕ} {p : ℝ[X]} {w T ell C R M K C₀ C₁ : ℝ}
    {u v Jt Jd : Seq} {A : ℝ → ℝ}
    (B : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (J : Flow.EndpointJets u v U P C) (i : Fin 8) (hD : 0 < slowLag P ell i)
    (hU : 0 < U) (hP : 1 ≤ (P:ℝ)) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (per : Function.Periodic (value v) (1/(U:ℝ)))
    (hF : Continuous (Flow.liftJet u 0)) (hv : Continuous (value v))
    (ht : Continuous (value Jt)) (hd : Continuous (value Jd))
    (hχ : ∀ z, |rationalCutoff z| ≤ 1)
    (err : ℕ → ℝ) (discard : ℕ → (Cells.Arc U×ℕ) → ℝ → ℝ) :
    let D := slowLag P ell i
    let a := Bright.normalizedWeight U A
    let Jc := Cells.plan (U:=U) P (id : Cells.Arc U → Cells.Arc U) (slowClass P p U) i
    let V := Cells.layout P U B.arcs
    let G := rationalPlanGroups P U D T R w
    let F ν k := rationalFinalKernel (Jc k) a u v Jd P ν L R w T ell i
    let part g ν k z := rationalFinalGroup (Jc k) a u v Jd P ν L R w T ell i z g
    (∀ ν ∈ Finset.Ico 1 D, (∑ k ∈ V, ‖∫ z in (0:ℝ)..1,
      (rationalChunkKernel (Jc k) a (Flow.liftJet u 0) v Jt Jd L P ν R w z-F ν k z)‖) ≤ err ν) →
    (∑ ν ∈ Finset.Ico 1 D, err ν)/(D:ℝ) ≤ C₀*(P:ℝ)^(-w-0.00012) →
    (∀ z ∈ Icc (0:ℝ) 1, ∀ ν ∈ Finset.Ico 1 D, ∀ k ∈ V,
      ‖rationalFinalRemainder (Jc k) a u v Jd P ν L R w T ell i z‖ ≤ discard ν k z) →
    (∀ z ∈ Icc (0:ℝ) 1, (∑ ν ∈ Finset.Ico 1 D, ∑ k ∈ V, discard ν k z)/(D:ℝ) ≤
      C₁*(P:ℝ)^(-w-0.00012)) →
    (G.card:ℝ) ≤ C₁*(1+Real.log P)^2 →
    (∀ z ∈ Icc (0:ℝ) 1, ∀ g ∈ G, (∑ ν ∈ Finset.Ico 1 D, ∑ k ∈ V, ‖part g ν k z‖)/(D:ℝ) ≤
      C₁*(P:ℝ)^(-w-0.00020)) →
    Cells.part V Jc A (Cells.column L (Cells.model u v Jt Jd)) P D R w ≤
      (C₀+C₁+C₁^2*(1+4/(0.00020:ℝ))^2)*(P:ℝ)^(-w-0.00008) := by
  let a := Bright.normalizedWeight U A
  let Jc := Cells.plan (U:=U) P (id : Cells.Arc U → Cells.Arc U) (slowClass P p U) i
  let F ν k := rationalFinalKernel (Jc k) a u v Jd P ν L R w T ell i
  have ha : Continuous a := B.regular.cont.comp (continuous_id.div_const _)
  have haB : ∀ x, |a x| ≤ 1 := fun x => B.regular.bound (x/U)
  dsimp only
  intro hInsert hErr hDec hDiscard hGroups hPerGroup
  rw [rational_column_eq_carrier]
  conv_lhs =>
    arg 3
    rw [← B.normalized_weight_identity hU]
  refine rational_plan_groups (ell:=ell) (C:=R) (w:=w) B.arcs id p i hU hP hC₀ hC₁
    per ha haB hF hv ht hd (rationalPlanGroups P U (slowLag P ell i) T R w) F err
    (fun g ν k z => rationalFinalGroup (Jc k) a u v Jd P ν L R w T ell i z g) discard
    hD (fun ν _ k _ => ?_) hInsert hErr (fun z hz ν hν k hk => ?_) hDiscard hGroups hPerGroup
  · exact (rational_final_kernel_field (Jc k) i J hU ha haB hF hv hd hχ).integrate _ _
  · change ‖rationalFinalKernel (Jc k) a u v Jd P ν L R w T ell i z‖ ≤ _
    rw [rational_final_group_sum (Jc k) a u v Jd L R w T ell i z hν]
    exact (norm_add_le _ _).trans (by linarith only [hDec z hz ν hν k hk])

end KAM.III
