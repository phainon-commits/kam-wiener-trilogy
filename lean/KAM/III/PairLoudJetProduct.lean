import KAM.III.PairLoudProfileDifferences

noncomputable section
namespace KAM.III.History.Loud

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem BoundedJets.mul {f g : E → ℝ} {B C : ℝ} {n : ℕ}
    (hf : BoundedJets n B f) (hg : BoundedJets n C g) :
    BoundedJets n ((2:ℝ)^n*B*C) (f*g) := by
  induction n generalizing f g B C with
  | zero =>
    intro x
    change |f x*g x| ≤ (2:ℝ)^0*B*C
    rw [abs_mul,pow_zero,one_mul]
    exact mul_le_mul (hf x) (hg x) (abs_nonneg _) ((abs_nonneg _).trans (hf x))
  | succ n ih =>
    have hB : 0 ≤ B := (norm_nonneg _).trans (hf.1 (0:E))
    have hC : 0 ≤ C := (norm_nonneg _).trans (hg.1 (0:E))
    refine ⟨fun x => ?_,hf.2.1.mul hg.2.1,fun d => ?_⟩
    · change |f x*g x| ≤ _
      rw [abs_mul]
      refine (mul_le_mul (hf.1 x) (hg.1 x) (abs_nonneg _) hB).trans ?_
      have hP : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
      calc
        B*C ≤ (2:ℝ)^(n+1)*(B*C) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (mul_nonneg hB hC)
        _ = _ := by ring
    · let fp := fun x => fderiv ℝ f x d
      let gp := fun x => fderiv ℝ g x d
      have he : (fun x => fderiv ℝ (f*g) x d)=fp*g+f*gp := by
        funext x
        have H := ((hf.2.1 x).hasFDerivAt.mul (hg.2.1 x).hasFDerivAt).fderiv
        simpa [Pi.add_def,Pi.mul_apply,mul_comm,add_comm,fp,gp,smul_apply] using congrArg (· d) H
      rw [he]
      have H := (ih (hf.2.2 d) (hg.order (Nat.le_succ n))).add
        (ih (hf.order (Nat.le_succ n)) (hg.2.2 d))
      convert H using 1
      rw [pow_succ]
      ring

theorem BoundedJets.scale {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {B : ℝ} {n : ℕ} (hf : BoundedJets n B f) (c : ℝ) :
    BoundedJets n (|c| *B) (fun x => c • f x) := by
  induction n generalizing f B with
  | zero =>
    intro x
    change ‖c • f x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
  | succ n ih =>
    refine ⟨fun x => by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hf.1 x) (abs_nonneg _),
      hf.2.1.const_smul c,fun d => ?_⟩
    have he : (fun x => fderiv ℝ (fun y => c • f y) x d)=fun x => c • fderiv ℝ f x d := by
      funext x
      have h := ((hf.2.1 x).hasFDerivAt.const_smul c).fderiv
      simpa only [Pi.smul_def,smul_apply] using congrArg (· d) h
    rw [he,mul_assoc]
    exact ih (hf.2.2 d)

end

end KAM.III.History.Loud
