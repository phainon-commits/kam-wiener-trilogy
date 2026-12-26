import KAM.I.FormalTailFar

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

theorem TailKernelBound.mono {z : ℂˣ} {a : ℂ} {τ : ℝ} {P : DivisorProfile z τ}
    {n : ℕ} {A C : ℝ} (h : TailKernelBound z a τ P n A) (hAC : A≤C) :
    TailKernelBound z a τ P n C := by
  intro k u hk j
  have hP := P.nonneg (largestMode k)
  have hW : 0 ≤ ∏ i, plainLabelWeight τ k n i :=
    Finset.prod_nonneg (fun i _ => plainLabelWeight_nonneg τ k n i)
  exact (h k u hk j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hP) hW)

theorem TailKernelBound.zero {z : ℂˣ} (a : ℂ) (τ : ℝ) (P : DivisorProfile z τ)
    (hr : ∀ q : ℤ, q ≠ 0 → (↑(z^q) : ℂ) ≠ 1) : TailKernelBound z a τ P 0 0 := by
  intro k u _ j
  have h := u.eq_picard_iterate hr
  change u.u=picard z a k 0 at h
  rw [show picard z a k 0=0 by simp only [picard,forceCompose,compose,Fin.sum_univ_zero,map_zero]] at h
  simp only [h,zero_mul,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,Mask.coefficient_zero,norm_zero,le_rfl]

theorem TailKernelBound.succ {z : ℂˣ} {a : ℂ} {τ γ : ℝ} {P : DivisorProfile z τ} {n : ℕ}
    (hr : ∀ q : ℤ, q ≠ 0 → (↑(z^q) : ℂ) ≠ 1) (hz : ‖(z : ℂ)‖=1)
    (ha : a ≠ 0) (hτ : 0 ≤ τ) (hγ : 0 < γ) (hd : FirstDivisorBounds z τ γ)
    (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hc : ∀ d≤n, RotationKernelBound z a τ d C)
    (hf : ∀ d≤n, TailKernelBound z a τ P d A) :
    ∃ D : ℝ, 0 ≤ D ∧ TailKernelBound z a τ P (n+1) D := by
  obtain ⟨L,hL0,hL⟩ := P.ratio 2 (by norm_num)
  let R := max 1 (2*(n : ℝ))
  obtain ⟨L',_,hL'⟩ := P.ratio R (le_max_left _ _)
  let B := max C (A*L')
  have hBC : C ≤ B := le_max_left _ _
  have hBA : A*L' ≤ B := le_max_right _ _
  have hB : 0 ≤ B := hC.trans hBC
  let U := markedStepBudget (n+1) C (‖a‖*n*C)*markedOrderFactor a τ n*L
  let V := markedStepBudget (n+1) B (‖a‖*n*B)*markedOrderFactor a τ n*γ⁻¹^2
  have hU₀ : 0 ≤ U := mul_nonneg
    (mul_nonneg (markedStepBudget_nonneg _ hC (by positivity)) (markedOrderFactor_nonneg a τ n))
    hL0
  have hV₀ : 0 ≤ V := mul_nonneg
    (mul_nonneg (markedStepBudget_nonneg _ hB (by positivity)) (markedOrderFactor_nonneg a τ n))
    (sq_nonneg _)
  refine ⟨U+V,add_nonneg hU₀ hV₀,?_⟩
  intro k u hk j
  obtain ⟨imax,_,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin (n+1) => |(k i : ℝ)|) Finset.univ_nonempty
  let π : Fin (n+1) ≃ Fin (n+1) := Equiv.swap imax (Fin.last n)
  have hπ : π.symm (Fin.last n)=imax := by simp [π]
  let K := k ∘ π.symm
  have hm (i : Fin (n+1)) : |(K i : ℝ)| ≤ |(K (Fin.last n) : ℝ)| := by
    change |(k (π.symm i) : ℝ)| ≤ |(k (π.symm (Fin.last n)) : ℝ)|
    rw [hπ]
    exact hmax _ (Finset.mem_univ _)
  have hprod : (∏ i : Fin (n+1), plainLabelWeight τ K (n+1) i) =
      ∏ i : Fin (n+1), plainLabelWeight τ k (n+1) i :=
    π.symm.prod_comp (plainLabelWeight τ k (n+1))
  have hK : largestMode K=largestMode k := largestMode_permute k π.symm
  let p := ∏ i : Fin (n+1), plainLabelWeight τ k (n+1) i
  have hp : 0 ≤ p := Finset.prod_nonneg (fun i _ => plainLabelWeight_nonneg τ k _ i)
  by_cases hn : (∑ i : Fin n, |(K i.castSucc : ℝ)|) < |(K (Fin.last n) : ℝ)|/2
  · have hh := (u.permute π).tail_near hr hz ha hτ (fun i => hk _) hm hn P C L hC hL0 hc hL j
    rw [u.permute_top π] at hh
    change _ ≤ _ * P.H (largestMode K) * (∏ i, plainLabelWeight τ K (n+1) i) at hh
    rw [hK,hprod] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV₀) (P.nonneg _)) hp)
  · have hh := (u.permute π).tail_far hr hz ha hτ hγ hd (fun i => hk _) hm (le_of_not_gt hn)
      P C A B L' hC hA hBC hBA hc hf R (le_max_right _ _) hL' j
    rw [u.permute_top π] at hh
    change _ ≤ _ * P.H (largestMode K) * (∏ i, plainLabelWeight τ K (n+1) i) at hh
    rw [hK,hprod] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hU₀) (P.nonneg _)) hp)

/-- All-order fixed-rotation kernel refinement for the actual marked
Laurent solution. The two cases implement a large marked momentum and a
large proper old block, respectively. -/
theorem tail_kernel {z : ℂˣ} {a : ℂ} {τ γ : ℝ}
    (hr : ∀ q : ℤ, q ≠ 0 → (↑(z^q) : ℂ) ≠ 1) (hz : ‖(z : ℂ)‖=1)
    (ha : a ≠ 0) (hτ : 0 ≤ τ) (hγ : 0 < γ) (hd : FirstDivisorBounds z τ γ)
    (P : DivisorProfile z τ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ TailKernelBound z a τ P n C := by
  have h (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d≤n, TailKernelBound z a τ P d C := by
    induction n with
    | zero =>
      refine ⟨0,le_rfl,?_⟩
      intro d hd₀
      obtain rfl := Nat.eq_zero_of_le_zero hd₀
      exact TailKernelBound.zero a τ P hr
    | succ n ih =>
      obtain ⟨C,hC,hPrev⟩ := ih
      obtain ⟨B,hB,hc⟩ := exists_rotation_kernel_bounds hr hz hγ hτ ha hd n
      obtain ⟨D,hD,hd'⟩ := TailKernelBound.succ hr hz ha hτ hγ hd B C hB hC hc hPrev
      refine ⟨C+D,add_nonneg hC hD,?_⟩
      intro d hl
      by_cases he : d=n+1
      · subst d
        exact hd'.mono (le_add_of_nonneg_left hC)
      · exact (hPrev d (by omega)).mono (le_add_of_nonneg_right hD)
  obtain ⟨C,hC,h'⟩ := h n
  exact ⟨C,hC,h' n le_rfl⟩

end KAM.I.Coeff.Laurent
