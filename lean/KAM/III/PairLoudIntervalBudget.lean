import KAM.III.PairLoudInverseBudget
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

noncomputable section
namespace KAM.III.History.Loud
open Filter Set MeasureTheory
open scoped Topology

universe u

theorem interval_budget (n : ℕ) {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ → E → F} {B : ℝ}
    (hf : ∀ t : ℝ, ContDiff ℝ n (f t))
    (hc : ∀ j ≤ n, ∀ x, Continuous (fun t => iteratedFDeriv ℝ j (f t) x))
    (hB : ∀ t ∈ Ioc (0:ℝ) 1, ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j (f t) x‖ ≤ B) :
    IteratedBudget n B (fun x => ∫ t in (0:ℝ)..1, f t x) := by
  have hC₀ (x : E) : Continuous (fun t => f t x) := by
    let Q := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv
    exact Q.continuous.comp (hc 0 (Nat.zero_le n) x)
  have hV (x : E) : ‖∫ t in (0:ℝ)..1, f t x‖ ≤ B := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=1) (C:=B) (f:=fun t => f t x) (fun t ht => by
        have hi : t ∈ Ioc (0:ℝ) 1 := by simpa using ht
        simpa only [norm_iteratedFDeriv_zero] using hB t hi 0 (Nat.zero_le _) x)
    simpa using H
  cases n with
  | zero =>
    refine ⟨contDiff_zero.mpr ?_,fun j hj x => ?_⟩
    · apply intervalIntegral.continuous_of_dominated_interval (bound:=fun _ => B)
        (fun x => (hC₀ x).aestronglyMeasurable) ?_ (continuous_const.intervalIntegrable _ _) ?_
      · exact fun x => ae_of_all _ fun t ht => by
          have hi : t ∈ Ioc (0:ℝ) 1 := by simpa using ht
          simpa only [norm_iteratedFDeriv_zero] using hB t hi 0 le_rfl x
      · exact ae_of_all _ fun t _ => (hf t).continuous
    · rw [Nat.eq_zero_of_le_zero hj,norm_iteratedFDeriv_zero]
      exact hV x
  | succ n =>
    let g := fun t => fderiv ℝ (f t)
    have hf' (t : ℝ) : ContDiff ℝ n (g t) := (hf t).fderiv_right (by rw [Nat.cast_succ])
    have hc' (j : ℕ) (hj : j ≤ n) (x : E) : Continuous (fun t => iteratedFDeriv ℝ j (g t) x) := by
      have H := hc (j+1) (Nat.succ_le_succ hj) x
      let Q := (continuousMultilinearCurryRightEquiv' ℝ j E F).toContinuousLinearEquiv
      have he (t : ℝ) : iteratedFDeriv ℝ j (g t) x=Q (iteratedFDeriv ℝ (j+1) (f t) x) := by
        rw [iteratedFDeriv_succ_eq_comp_right]
        simp [Q,g]
      rw [funext he]
      exact Q.continuous.comp H
    have hG : ∀ t ∈ Ioc (0:ℝ) 1, ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j (g t) x‖ ≤ B := by
      intro t ht j hj x
      rw [show g t = fderiv ℝ (f t) from rfl,norm_iteratedFDeriv_fderiv]
      exact hB t ht _ (Nat.succ_le_succ hj) _
    have hC₁ (x : E) : Continuous (fun t => g t x) := by
      let Q := (continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] F)).toContinuousLinearEquiv
      exact Q.continuous.comp (hc' 0 (Nat.zero_le n) x)
    let G := fun x => ∫ t in (0:ℝ)..1, f t x
    let G' := fun x => ∫ t in (0:ℝ)..1, g t x
    have hF (x : E) : HasFDerivAt G (G' x) x := by
      apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F:=fun x t => f t x) (F':=fun x t => g t x) (s:=univ) (bound:=fun _ => B)
        Filter.univ_mem (Eventually.of_forall (fun x => (hC₀ x).aestronglyMeasurable))
        ((hC₀ x).intervalIntegrable _ _) (hC₁ x).aestronglyMeasurable ?_
        (continuous_const.intervalIntegrable _ _) ?_
      · exact ae_of_all _ fun t ht y _ => by
          have ht' : t ∈ Ioc (0:ℝ) 1 := by simpa using ht
          simpa only [norm_iteratedFDeriv_zero] using hG t ht' 0 (Nat.zero_le n) y
      · exact ae_of_all _ fun t _ y _ =>
          ((hf t).differentiable (by norm_cast) y).hasFDerivAt
    have hDer := interval_budget n hf' hc' hG
    have heq : fderiv ℝ G=G' := funext fun x => (hF x).fderiv
    have hMain : ContDiff ℝ (n+1:ℕ) G := by
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv,heq]
      exact ⟨fun x => (hF x).differentiableAt,by simp,hDer.1⟩
    refine ⟨hMain,fun j hj x => ?_⟩
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hV x
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv,heq]
      exact hDer.2 j (Nat.le_of_succ_le_succ hj) x
termination_by n

end KAM.III.History.Loud
