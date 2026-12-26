import KAM.III.PairLoudPowerShift
import KAM.III.PairLoudDescend

noncomputable section
namespace KAM.III.History.Loud
open Filter KAM.I KAM.I.Strip

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem profile_inverse_of_budget (n : ℕ) {v : E → ℝ} {B : ℝ} (ν : E)
    (hv : IteratedBudget (n+1) B v) (hsmall : B*‖ν‖ ≤ 1/2) :
    ∃ s : E → ℝ, (∀ x, s x = -v (inverseShift ν s x)) ∧
      ContDiff ℝ (n+1:ℕ) s ∧
      ∀ η : E, (∀ x, v (x+η)=v x) → ∀ x, s (x+η)=s x := by
  have hd := hv.1.differentiable (by norm_cast)
  have hNorm (x : E) : ‖fderiv ℝ v x‖ ≤ B := by
    have h := hv.2 1 (by omega) x
    rwa [norm_iteratedFDeriv_one] at h
  have hDer (x : E) : |fderiv ℝ v x ν| ≤ 1/2 :=
    (((fderiv ℝ v x).le_opNorm ν).trans
      (mul_le_mul_of_nonneg_right (hNorm x) (norm_nonneg _))).trans hsmall
  have hLine (x : E) (s t : ℝ) : |v (x+s • ν)-v (x+t • ν)| ≤ |s-t|/2 := by
    have hh (q : ℝ) : HasDerivAt (fun t => v (x+t • ν)) (fderiv ℝ v (x+q • ν) ν) q := by
      have ha : HasDerivAt (fun t : ℝ => x+t • ν) ν q := by
        simpa only [id_eq,one_smul] using ((hasDerivAt_id q).smul_const ν |>.const_add x)
      exact (hd _).hasFDerivAt.comp_hasDerivAt q ha
    have H := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hh x).hasDerivWithinAt)
      (fun q _ => hDer (x+q • ν)) (Set.mem_univ t) (Set.mem_univ s)
    simpa only [Real.norm_eq_abs, div_eq_mul_inv, one_div, one_mul, mul_comm] using H
  obtain ⟨s,hs,_⟩ := profile_inverse_exists ν v hv.nonneg hv.1.continuous
    (fun x => by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hv.2 0 (Nat.zero_le _) x)
  exact ⟨s,hs,profile_inverse_smooth ν (by norm_cast) hv.1 hs hLine hDer,fun η hp =>
    profile_inverse_periodic ν η hp hs hLine⟩

end

/-- One Fourier sequence for the trace of a real smooth periodic profile. -/
theorem Fourier_profile_real {d : ℕ} {f : (Fin d → ℝ) → ℝ} {B R J : ℝ}
    (hf : IteratedBudget (8*d) B f)
    (hper : ∀ x (k : Fin d → ℤ), f (x+(fun i => (k i:ℝ)))=f x)
    (ν : Fin d → ℤ) (hR : 0 ≤ R) (hr : R ≤ 6) (hJ : 1 ≤ J)
    (hν : ∀ j, |(ν j:ℝ)| ≤ J) :
    ∃ a : Seq, Wiener.Mem (Wiener.weight R) a ∧
      Wiener.size (Wiener.weight R) a ≤ J^R*profileFourierConstant d R*B ∧
      ∀ x : ℝ, eval a x = (f (fun j => (ν j:ℝ)*x):ℂ) := by
  let L := Complex.ofRealCLM
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun x => by rw [one_mul]; exact (Complex.norm_real _).le)
  have h := (hf.linear L).mono (mul_le_of_le_one_left hf.nonneg hL)
  exact real_profile_Fourier h.1.continuous (fun x k => congrArg Complex.ofReal (hper x k))
    ν hf.nonneg hR hr hJ hν h.toJets

end KAM.III.History.Loud
