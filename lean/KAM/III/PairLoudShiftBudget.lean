import KAM.III.PairLoudBudgetCalc

noncomputable section
namespace KAM.III.History.Loud
open Set

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem slice_iterated_continuous {f : ℝ × E → F} {n j : ℕ}
    (hf : ContDiff ℝ n f) (hj : j ≤ n) (x : E) :
    Continuous (fun t => iteratedFDeriv ℝ j (fun x => f (t,x)) x) := by
  let L : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  have h (t : ℝ) :
      iteratedFDeriv ℝ j (fun x => f (t,x)) x =
        (iteratedFDeriv ℝ j f (t,x)).compContinuousLinearMap (fun _ => L) := by
    let h := fun w : ℝ × E => f (w+(t,0))
    have hc : ContDiff ℝ n h := hf.comp (contDiff_id.add contDiff_const)
    rw [show (fun x => f (t,x))=h ∘ L by funext y; simp [h,L]]
    rw [L.iteratedFDeriv_comp_right hc x (by exact_mod_cast hj)]
    unfold h
    rw [iteratedFDeriv_comp_add_right]
    simp [L]
  rw [funext h]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (F:=F) (fun _ : Fin j => L)).continuous.comp
    ((hf.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp (continuous_id.prodMk continuous_const))

theorem profile_shift_eq {f : E → F} (hf : ContDiff ℝ 1 f) (x v : E) :
    f (x+v)-f x = ∫ t in (0:ℝ)..1, fderiv ℝ f (x+t • v) v := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (x+s • v)) (fderiv ℝ f (x+t • v) v) t := by
    have hline : HasDerivAt (fun s : ℝ => x+s • v) v t := by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const v).const_add x)
    exact ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t hline
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hc' : Continuous (fun t : ℝ => fderiv ℝ f (x+t • v) v) :=
    (hc.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc'.intervalIntegrable (μ:=MeasureTheory.volume) 0 1)).symm

omit [CompleteSpace F] in
theorem IteratedBudget.fderiv_general {n : ℕ} {f : E → F} {B : ℝ}
    (hf : IteratedBudget (n+1) B f) : IteratedBudget n B (fderiv ℝ f) := by
  refine ⟨hf.1.fderiv_right (by rw [Nat.cast_succ]),fun j hj x => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact hf.2 _ (Nat.succ_le_succ hj) _

/-- A variable displacement incurs its full derivative budget as a
multiplicative factor. The background translation is allowed to be arbitrary. -/
theorem IteratedBudget.profile_shift {n : ℕ} {B D C : ℝ} {f : E → F} {v : E → E}
    (hf : IteratedBudget (n+1) B f) (hv : IteratedBudget n C v) (hC : C ≤ D) (hD : 0 ≤ D)
    (w : E) : IteratedBudget n (binomBudget n*(n.factorial*(1+D)^n*B)*C)
      (fun x => f (x+w+v x)-f (x+w)) := by
  let H (t : ℝ) (x : E) := fderiv ℝ f (x+w+t • v x) (v x)
  have hfc : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_general.1
  have hAll : ContDiff ℝ n (fun z : ℝ × E => H z.1 z.2) := by
    unfold H
    exact (hfc.comp ((contDiff_snd.add contDiff_const).add
      (contDiff_fst.smul (hv.1.comp contDiff_snd)))).clm_apply (hv.1.comp contDiff_snd)
  have hsubset (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      IteratedBudget n (binomBudget n*(n.factorial*(1+D)^n*B)*C) (H t) := by
    have hV := (hv.const_smul t).mono (show |t| * C ≤ D from
      (mul_le_of_le_one_left hv.nonneg (by simpa only [abs_of_nonneg ht.1.le] using ht.2)).trans hC)
    let g : E → E := fun x => x+w+t • v x
    have hg : ContDiff ℝ n g := (contDiff_id.add contDiff_const).add hV.1
    have hb (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ n) (x : E) :
        ‖iteratedFDeriv ℝ j g x‖ ≤ 1+D := by
      let p : E → E := fun y => t • v (y+(-w))
      have hp : IteratedBudget n D p := by
        exact hV.translate (-w)
      have he : g=fun x => ((id : E → E)+p) (x+w) := by
        funext x
        simp [g,p,add_assoc]
      rw [he,iteratedFDeriv_comp_add_right]
      exact hp.add_id_deriv j hj₁ hj₂ _
    exact (hf.fderiv_general.comp hg (by linarith only [hD]) hb).clm_apply hv
  have hI := interval_budget n (f:=H) (fun t => hAll.comp (contDiff_const.prodMk contDiff_id))
    (fun j hj x => slice_iterated_continuous hAll hj x)
    (fun t ht j hj x => (hsubset t ht).2 j hj x)
  have he (x : E) : f (x+w+v x)-f (x+w)=∫ t in (0:ℝ)..1, H t x :=
    profile_shift_eq (hf.1.of_le (by norm_cast; omega)) (x+w) (v x)
  rwa [funext he]

end KAM.III.History.Loud
