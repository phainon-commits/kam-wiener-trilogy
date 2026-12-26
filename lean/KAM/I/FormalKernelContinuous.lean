import KAM.I.FormalFourierSum
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

theorem coefficient_update_prod {n : ℕ} [DecidableEq (Fin n)] (W : ℤ → ℝ)
    (f : Fin n → Wiener.L1) (k : Fin n → ℤ) (i : Fin n) (x : Wiener.L1) :
    (∏ l : Fin n, Wiener.coeff W (Function.update f i x l) (k l)) =
      (∏ l ∈ Finset.univ.erase i, Wiener.coeff W (f l) (k l)) *
        Wiener.coeff W x (k i) := by
  have hu : (fun l : Fin n => Wiener.coeff W (Function.update f i x l) (k l)) =
      Function.update (fun l => Wiener.coeff W (f l) (k l)) i (Wiener.coeff W x (k i)) := by
    funext l
    by_cases h : l=i
    · subst l
      rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne h,Function.update_of_ne h]
  rw [hu, Finset.prod_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,mul_comm]

theorem weightedKernelTerm_update_add {n : ℕ} [DecidableEq (Fin n)] {τ s ω : ℝ}
    (hr : ∀ q : ℤ, q ≠ 0 → (↑((rotationUnit ω)^q) : ℂ) ≠ 1) (f : Fin n → Wiener.L1)
    (i : Fin n) (x y : Wiener.L1) (k : Fin n → ℤ) :
    weightedKernelTerm τ s ω hr (Function.update f i (x+y)) k =
      weightedKernelTerm τ s ω hr (Function.update f i x) k +
      weightedKernelTerm τ s ω hr (Function.update f i y) k := by
  unfold weightedKernelTerm
  simp only [coefficient_update_prod]
  have h (W : ℤ → ℝ) : Wiener.coeff W (x+y) (k i)=Wiener.coeff W x (k i)+Wiener.coeff W y (k i) := by
    change (x (k i)+y (k i))/(W (k i) : ℂ)=_
    exact add_div _ _ _
  rw [h,mul_add,mul_add,lp.single_add]

theorem weightedKernelTerm_update_smul {n : ℕ} [DecidableEq (Fin n)] {τ s ω : ℝ}
    (hr : ∀ q : ℤ, q ≠ 0 → (↑((rotationUnit ω)^q) : ℂ) ≠ 1) (f : Fin n → Wiener.L1)
    (i : Fin n) (b : ℂ) (x : Wiener.L1) (k : Fin n → ℤ) :
    weightedKernelTerm τ s ω hr (Function.update f i (b • x)) k =
      b • weightedKernelTerm τ s ω hr (Function.update f i x) k := by
  unfold weightedKernelTerm
  simp only [coefficient_update_prod]
  have h (W : ℤ → ℝ) : Wiener.coeff W (b • x) (k i)=b*Wiener.coeff W x (k i) := by
    change (b*x (k i))/(W (k i) : ℂ)=_
    exact mul_div_assoc _ _ _
  rw [h,← lp.single_smul]
  congr 1
  rw [smul_eq_mul]
  ring

/-- The absolutely convergent kernel sum is multilinear on the full
weighted Wiener chart. -/
noncomputable def weightedKernelMultilinear {n : ℕ} {τ s ω γ : ℝ}
    (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hγ : 0 < γ) (hd : Strip.dioph ω τ γ) :
    MultilinearMap ℂ (fun _ : Fin n => Wiener.L1) Wiener.L1 where
  toFun := weightedKernelSum τ s ω (rotationUnit_nonresonant hd hγ)
  map_update_add' := by
    intro inst f i x y
    obtain ⟨_,_,h⟩ := weightedKernelSum_bound (n := n) hτ hs
    unfold weightedKernelSum
    simp only [weightedKernelTerm_update_add]
    exact ((h hγ hd (Function.update f i x)).1.of_norm).tsum_add
      ((h hγ hd (Function.update f i y)).1.of_norm)
  map_update_smul' := by
    intro inst f i b x
    obtain ⟨_,_,h⟩ := weightedKernelSum_bound (n := n) hτ hs
    unfold weightedKernelSum
    simp only [weightedKernelTerm_update_smul]
    exact ((h hγ hd (Function.update f i x)).1.of_norm).tsum_const_smul b

/-- Continuous extension with the physical norm bound separated from the
choice of fixed rotation. -/
theorem weightedKernelMultilinear_extension {τ s : ℝ} {n : ℕ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ω γ : ℝ} (hγ : 0 < γ) (hd : Strip.dioph ω τ γ),
      ∃ F : ContinuousMultilinearMap ℂ (fun _ : Fin n => Wiener.L1) Wiener.L1,
        (∀ f, F f = weightedKernelSum τ s ω (rotationUnit_nonresonant hd hγ) f) ∧
        ‖F‖ ≤ C*(γ⁻¹)^(2*n) := by
  obtain ⟨C,hC,h⟩ := weightedKernelSum_bound (n := n) hτ hs
  refine ⟨C,hC,?_⟩
  intro ω γ hγ hd
  let F := weightedKernelMultilinear (n := n) hτ hs hγ hd
  let B := C*(γ⁻¹)^(2*n)
  have hB : 0 ≤ B := mul_nonneg hC (pow_nonneg (inv_nonneg.mpr hγ.le) _)
  have hF (f : Fin n → Wiener.L1) : ‖F f‖ ≤ B*∏ i, ‖f i‖ := (h hγ hd f).2
  exact ⟨F.mkContinuous B hF,fun _ => rfl, F.mkContinuous_norm_le hB hF⟩

end KAM.I.Coeff.Laurent
