import KAM.III.PairLoudCoefficients

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Set Filter

def shiftedB (s : ℝ) (x : Angles) := x 0-s*chartPower 1 (x 1)
def shapedX (a : ℝ×ℝ) (x : Angles) := chartPower 1 (x 1)+a.2*chartPower 1 (shiftedB a.1 x)
def shapedY (s : ℝ) (x : Angles) := x 2+s*chartPower 1 (x 1)
def shapedS (a : ℝ×ℝ) (x : Angles) := chartPower 3 (shapedY a.1 x-a.2*chartPower 1 (x 3))

theorem chartPower_int (e : ℕ) (k : ℤ) (x : ℝ) :
    chartPower e (x+k)=chartPower e x := by
  have H : Function.Periodic (chartPower e) 1 := by unfold chartPower extendChart; exact periodize_periodic _
  simpa only [mul_one] using H.int_mul k x

theorem chartMask_int (k : ℤ) (x : ℝ) : chartMask (x+k)=chartMask x := by
  simpa only [chartMask,mul_one] using (periodize_periodic (interior (0.2:ℝ) 0.31 0.59 0.7)).int_mul k x

theorem fastMask_int (k : ℤ) (x : ℝ) : fastMask (x+k)=fastMask x := by
  simpa only [fastMask,mul_one] using (periodize_periodic (interior (0.3:ℝ) 0.4 0.55 0.65)).int_mul k x

theorem shiftedB_int (s : ℝ) (x : Angles) (k : Fin 4 → ℤ) :
    shiftedB s (x+(fun i => (k i:ℝ)))=shiftedB s x+k 0 := by
  unfold shiftedB
  simp only [Pi.add_apply,chartPower_int]
  ring

theorem shapedY_int (s : ℝ) (x : Angles) (k : Fin 4 → ℤ) :
    shapedY s (x+(fun i => (k i:ℝ)))=shapedY s x+k 2 := by
  unfold shapedY
  simp only [Pi.add_apply,chartPower_int]
  ring

theorem shapedX_budget (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1),
      IteratedBudget n C (shapedX a) := by
  apply periodic_iterated_budget (f:=fun z : (ℝ×ℝ)×Angles => shapedX z.1 z.2) (isCompact_Icc.prod isCompact_Icc)
  · have hc := (chartPower_contDiff 1 (n:=n))
    have hD : ContDiff ℝ n (fun z : (ℝ×ℝ)×Angles => z.2 1) :=
      (ContinuousLinearMap.proj (1:Fin 4) : Angles →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have hB : ContDiff ℝ n (fun z : (ℝ×ℝ)×Angles => z.2 0) :=
      (ContinuousLinearMap.proj (0:Fin 4) : Angles →L[ℝ] ℝ).contDiff.comp contDiff_snd
    unfold shapedX shiftedB
    exact (hc.comp hD).add ((contDiff_snd.comp contDiff_fst).mul
      (hc.comp (hB.sub ((contDiff_fst.comp contDiff_fst).mul (hc.comp hD)))))
  · intro a _ x k
    simp [shapedX,shiftedB_int,Pi.add_apply,chartPower_int]

theorem shapedS_budget (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1),
      IteratedBudget n C (shapedS a) := by
  apply periodic_iterated_budget (f:=fun z : (ℝ×ℝ)×Angles => shapedS z.1 z.2) (isCompact_Icc.prod isCompact_Icc)
  · have hc := (chartPower_contDiff 1 (n:=n))
    have hD : ContDiff ℝ n (fun z : (ℝ×ℝ)×Angles => z.2 1) :=
      (ContinuousLinearMap.proj (1:Fin 4) : Angles →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have hE : ContDiff ℝ n (fun z : (ℝ×ℝ)×Angles => z.2 2) :=
      (ContinuousLinearMap.proj (2:Fin 4) : Angles →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have hU : ContDiff ℝ n (fun z : (ℝ×ℝ)×Angles => z.2 3) :=
      (ContinuousLinearMap.proj (3:Fin 4) : Angles →L[ℝ] ℝ).contDiff.comp contDiff_snd
    unfold shapedS shapedY
    exact (chartPower_contDiff 3).comp
      ((hE.add ((contDiff_fst.comp contDiff_fst).mul (hc.comp hD))).sub
        ((contDiff_snd.comp contDiff_fst).mul (hc.comp hU)))
  · intro a _ x k
    unfold shapedS
    rw [shapedY_int]
    simp only [Pi.add_apply,chartPower_int]
    rw [show shapedY a.1 x+(k 2:ℝ)-a.2*chartPower 1 (x 3)=
      shapedY a.1 x-a.2*chartPower 1 (x 3)+(k 2:ℝ) by ring,chartPower_int]

theorem shape_power_budget (m n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ IteratedBudget n C (chartPower m) := by
  let f := chartPower m
  let V (x : ℝ) := ∑ j ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ j f x‖
  have hf : ContDiff ℝ n f := chartPower_contDiff m
  have hV : Continuous V := continuous_finsetSum _ fun j hj =>
    (hf.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj))).norm
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hV.continuousOn
  refine ⟨max 1 C,le_max_left _ _,hf,fun j hj x => ?_⟩
  let y := Int.fract x
  let k := (⌊x⌋:ℤ)
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩
  have hx : x=y+(k:ℝ) := (sub_add_cancel _ _).symm
  rw [hx,iterated_periodic_add (fun x => chartPower_int m k x)]
  calc
    _ ≤ V y := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    _ = ‖V y‖ := (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm
    _ ≤ C := hC _ hy
    _ ≤ _ := le_max_right _ _

end KAM.III.History.LoudPhase
