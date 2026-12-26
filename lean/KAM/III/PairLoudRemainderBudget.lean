import KAM.III.PairLoudShiftBudget

noncomputable section
namespace KAM.III.History.Loud
open Set

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def shiftCost (n : ℕ) (D : ℝ) : ℝ := binomBudget n*n.factorial*(1+D)^n

theorem shiftCost_nonneg (n : ℕ) {D : ℝ} (hD : 0 ≤ D) : 0 ≤ shiftCost n D := by
  unfold shiftCost
  positivity [binomBudget_nonneg n]

/-- The linear Taylor term is subtracted before charging the varying
displacement twice. This applies to all the derivatives at once. -/
theorem IteratedBudget.profile_remainder {n : ℕ} {B D C : ℝ} {f : E → F} {v : E → E}
    (hf : IteratedBudget (n+2) B f) (hv : IteratedBudget n C v) (hC : C ≤ D) (hD : 0 ≤ D)
    (w : E) : IteratedBudget n (binomBudget n*shiftCost n D*B*C^2)
      (fun x => f (x+w+v x)-f (x+w)-fderiv ℝ f (x+w) (v x)) := by
  let H (t : ℝ) (x : E) := (fderiv ℝ f (x+w+t • v x)-fderiv ℝ f (x+w)) (v x)
  have hfc : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_general.1.of_le
    (by exact_mod_cast Nat.le_succ n)
  have hAll : ContDiff ℝ n (fun z : ℝ × E => H z.1 z.2) := by
    unfold H
    exact ((hfc.comp ((contDiff_snd.add contDiff_const).add
      (contDiff_fst.smul (hv.1.comp contDiff_snd)))).sub
      (hfc.comp (contDiff_snd.add contDiff_const))).clm_apply (hv.1.comp contDiff_snd)
  have hsubset (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      IteratedBudget n (binomBudget n*shiftCost n D*B*C^2) (H t) := by
    have hV := (hv.const_smul t).mono (show |t| * C ≤ C from
      mul_le_of_le_one_left hv.nonneg (by simpa only [abs_of_nonneg ht.1.le] using ht.2))
    have h' := (hf.fderiv_general.profile_shift hV hC hD w).clm_apply hv
    have hEq : binomBudget n*(binomBudget n*(n.factorial*(1+D)^n*B)*C)*C =
        binomBudget n*shiftCost n D*B*C^2 := by unfold shiftCost; ring
    rwa [hEq] at h'
  have hI := interval_budget n (f:=H) (fun t => hAll.comp (contDiff_const.prodMk contDiff_id))
    (fun j hj x => slice_iterated_continuous hAll hj x)
    (fun t ht j hj x => (hsubset t ht).2 j hj x)
  have he (x : E) : f (x+w+v x)-f (x+w)-fderiv ℝ f (x+w) (v x)=∫ t in (0:ℝ)..1, H t x := by
    rw [profile_shift_eq (hf.1.of_le (by norm_cast; omega))]
    have hcont : Continuous (fun t : ℝ => fderiv ℝ f (x+w+t • v x) (v x)) :=
      ((hf.1.continuous_fderiv (by norm_cast)).comp
        (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
    simp only [H,sub_apply]
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const,sub_zero,one_smul]
  rwa [funext he]

end KAM.III.History.Loud
