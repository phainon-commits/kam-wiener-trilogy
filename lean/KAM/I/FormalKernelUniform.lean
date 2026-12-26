import KAM.I.FormalKernelMark

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

def UniformKernel (a : ℂ) (τ : ℝ) (n : ℕ) (C : ℝ) : Prop :=
  ∀ (z : ℂˣ) (γ : ℝ), (∀ q : ℤ, q ≠ 0 → (↑(z^q) : ℂ) ≠ 1) →
    ‖(z : ℂ)‖=1 → 0 < γ → FirstDivisorBounds z τ γ →
    ∀ (k : Fin n → ℤ) (u : FormalSolution z a n k), (∀ i, k i ≠ 0) →
      ∀ j, ‖(Mask.all n).coefficient (u.u.coeff j)‖ ≤
        C * ∏ i : Fin n, kernelLabelWeight τ γ k n i

theorem UniformKernel.mono {a : ℂ} {τ : ℝ} {n : ℕ} {A C : ℝ}
    (h : UniformKernel a τ n A) (hAC : A≤C) : UniformKernel a τ n C := by
  intro z γ hz hunit hγ hd k u hk j
  exact (h z γ hz hunit hγ hd k u hk j).trans
    (mul_le_mul_of_nonneg_right hAC (Finset.prod_nonneg (fun i _ => kernelLabelWeight_nonneg τ γ k n i)))

theorem UniformKernel.zero (a : ℂ) (τ : ℝ) : UniformKernel a τ 0 0 := by
  intro z γ hz _ _ _ k u _ j
  have h := u.eq_picard_iterate hz
  change u.u=picard z a k 0 at h
  rw [show picard z a k 0=0 by simp only [picard,forceCompose,compose,Fin.sum_univ_zero,map_zero]] at h
  simp only [h,zero_mul,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,Mask.coefficient_zero,norm_zero,le_rfl]

theorem UniformKernel.succ {a : ℂ} {τ : ℝ} {n : ℕ} {C : ℝ}
    (ha : a ≠ 0) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hPrev : ∀ d≤n, UniformKernel a τ d C) :
    UniformKernel a τ (n+1)
      (markedStepBudget (n+1) C (‖a‖*n*C) * markedOrderFactor a τ n) := by
  classical
  intro z γ hz hunit hγ hdiv k u hk j
  obtain ⟨imax,_,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin (n+1) => |(k i : ℝ)|) Finset.univ_nonempty
  let π : Fin (n+1) ≃ Fin (n+1) := Equiv.swap imax (Fin.last n)
  have hπ : π.symm (Fin.last n)=imax := by simp [π]
  let K := k ∘ π.symm
  have hm (i : Fin (n+1)) : |(K i : ℝ)| ≤ |(K (Fin.last n) : ℝ)| := by
    change |(k (π.symm i) : ℝ)| ≤ |(k (π.symm (Fin.last n)) : ℝ)|
    rw [hπ]
    exact hmax _ (Finset.mem_univ _)
  have hh := (u.permute π).maximal_mark_budget hz hunit ha (fun i => hk _) hm τ γ C hτ hγ hC hdiv
    (fun d hd l v hl q => hPrev d hd z γ hz hunit hγ hdiv l v hl q) j
  rw [u.permute_top π j] at hh
  have hprod : (∏ i : Fin (n+1), kernelLabelWeight τ γ K (n+1) i) =
      ∏ i : Fin (n+1), kernelLabelWeight τ γ k (n+1) i :=
    π.symm.prod_comp (kernelLabelWeight τ γ k (n+1))
  rw [← hprod]
  exact hh

/-- Uniform all-order kernel bound for the actual independent-labelled
Fourier response. The constant is independent of frequencies, rotation,
and the Diophantine divisor constant. -/
theorem uniform_kernel {a : ℂ} {τ : ℝ} (ha : a ≠ 0) (hτ : 0 ≤ τ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ UniformKernel a τ n C := by
  have h (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d≤n, UniformKernel a τ d C := by
    induction n with
    | zero =>
      exact ⟨0, le_rfl, fun d hd => by obtain rfl := Nat.eq_zero_of_le_zero hd; exact UniformKernel.zero a τ⟩
    | succ n ih =>
      obtain ⟨C,hC,hprev⟩ := ih
      let D := markedStepBudget (n+1) C (‖a‖*n*C) * markedOrderFactor a τ n
      have hD : 0 ≤ D := mul_nonneg (markedStepBudget_nonneg _ hC (by positivity))
        (markedOrderFactor_nonneg a τ n)
      refine ⟨C+D,add_nonneg hC hD,?_⟩
      intro d hd
      by_cases ht : d=n+1
      · subst d
        exact (UniformKernel.succ ha hτ hC hprev).mono (by linarith)
      · exact (hprev d (by omega)).mono (by linarith)
  obtain ⟨C,hC,hC'⟩ := h n
  exact ⟨C,hC,hC' n le_rfl⟩

theorem kernelLabelWeight_product (τ γ : ℝ) {n : ℕ} (k : Fin n → ℤ) :
    (∏ i : Fin n, kernelLabelWeight τ γ k n i) =
      (γ⁻¹)^(2*n) * ∏ i : Fin n, |(k i : ℝ)|^(labelExponent τ n) := by
  simp only [kernelLabelWeight, Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,← pow_mul]

end KAM.I.Coeff.Laurent
