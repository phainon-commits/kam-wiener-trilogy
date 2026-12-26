import KAM.I.FormalKernelOld
import KAM.I.FormalPermuteSolution

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

def FirstDivisorBounds (z : ℂˣ) (τ γ : ℝ) : Prop :=
  ∀ q : ℤ, ‖forwardSymbol z q‖ ≤ |(q : ℝ)|^τ/γ ∧
    ‖backwardSymbol z q‖ ≤ |(q : ℝ)|^τ/γ

noncomputable def markedOrderFactor (a : ℂ) (τ : ℝ) (n : ℕ) : ℝ :=
  (max 1 ‖a‖)^n * (((n : ℝ)+2)^τ)^2

theorem markedOrderFactor_nonneg (a : ℂ) (τ : ℝ) (n : ℕ) :
    0 ≤ markedOrderFactor a τ n := by unfold markedOrderFactor; positivity

theorem marked_order_exact (a : ℂ) (τ γ M : ℝ) (n : ℕ) (hM : 0 < M) :
    ((((n : ℝ)+2)*M)^τ/γ) * ((((n : ℝ)+2)*M)^τ/γ) * ((max 1 ‖a‖)*M)^n =
      markedOrderFactor a τ n * (γ⁻¹^2 * M^(labelExponent τ (n+1))) := by
  rw [Real.mul_rpow (by positivity : 0 ≤ (n : ℝ)+2) hM.le,mul_pow]
  unfold markedOrderFactor labelExponent
  have hp : (M : ℝ)^τ * M^τ * M^n = M^(2*τ + ((n+1 : ℕ) : ℝ)-1) := by
    rw [← Real.rpow_natCast M n,← Real.rpow_add hM,← Real.rpow_add hM]
    congr 1
    push_cast
    ring
  rw [← hp]
  simp only [div_eq_mul_inv]
  ring

theorem FormalSolution.maximal_mark_budget {n : ℕ} {k : Fin (n+1) → ℤ} {z : ℂˣ} {a : ℂ}
    (hrot : ∀ q : ℤ, q ≠ 0 → (↑(z^q) : ℂ) ≠ 1) (hz : ‖(z : ℂ)‖=1)
    (ha : a ≠ 0) (hk : ∀ i, k i ≠ 0) (hmax : ∀ i, |(k i : ℝ)| ≤ |(k (Fin.last n) : ℝ)|)
    (u : FormalSolution z a (n+1) k)
    (τ γ B : ℝ) (hτ : 0 ≤ τ) (hγ : 0 < γ) (hB : 0 ≤ B)
    (hdiv : FirstDivisorBounds z τ γ)
    (hsmall : ∀ d ≤ n, ∀ (l : Fin d → ℤ) (v : FormalSolution z a d l),
      (∀ i, l i ≠ 0) → ∀ j,
      ‖(Mask.all d).coefficient (v.u.coeff j)‖ ≤
        B * ∏ i : Fin d, kernelLabelWeight τ γ l d i) (j : ℤ) :
    ‖(Mask.all (n+1)).coefficient (u.u.coeff j)‖ ≤
      (markedStepBudget (n+1) B (‖a‖*n*B) * markedOrderFactor a τ n) *
        ∏ i : Fin (n+1), kernelLabelWeight τ γ k (n+1) i := by
  obtain ⟨old⟩ := formal_solution_exists z a hrot ha n
    (fun i => k i.castSucc) (fun i => hk _)
  obtain ⟨hU,hV⟩ := old.old_rows hrot (fun i => hk _) τ γ B hB hsmall
  let m := k (Fin.last n)
  let M := |(m : ℝ)|
  let A := max 1 ‖a‖
  let W := kernelLabelWeight τ γ k (n+1)
  let D := (((n : ℝ)+2)*M)^τ/γ
  have hM : 1 ≤ M := mode_abs_one (hk _)
  have hA : 1 ≤ A := le_max_left _ _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hw (S : Mask (n+1)) :
      |((m+S.momentum k : ℤ) : ℝ)|^τ/γ ≤ D := by
    apply div_le_div_of_nonneg_right _ hγ.le
    apply Real.rpow_le_rpow (abs_nonneg _) _ hτ
    simpa only [Nat.cast_succ,add_assoc,one_add_one_eq_two] using
      abs_momentum_add_bound S k m M le_rfl hmax
  have hAμ : ‖a*(m : ℂ)‖ ≤ A*M := by
    rw [norm_mul,Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 ‖a‖) (abs_nonneg _)
  have hh := old.marked_rows hrot hz ha (hk _) u W
    (kernelLabelWeight_nonneg τ γ k _) B (‖a‖*n*B) (A*M) D D hB (by positivity)
    (one_le_mul_of_one_le_of_one_le hA hM) hD hD hU hV hAμ
    (fun S => (hdiv (m+S.momentum k)).2.trans (hw S))
    (fun S => (hdiv (m+S.momentum k)).1.trans (hw S)) (Mask.all n) j
  change ‖(Mask.all (n+1)).coefficient (u.u.coeff j)‖ ≤ _ at hh
  rw [Mask.weight_all,Mask.productWeight_labelset,Mask.labelset_all] at hh
  rw [Fin.prod_univ_castSucc]
  refine hh.trans_eq ?_
  have he : D*D*(A*M)^n = markedOrderFactor a τ n * W (Fin.last n) :=
    marked_order_exact a τ γ M n (zero_lt_one.trans_le hM)
  change markedStepBudget (n+1) B (‖a‖*n*B)*D*D*(A*M)^n*
    (∏ i : Fin n, W i.castSucc) =
      markedStepBudget (n+1) B (‖a‖*n*B)*markedOrderFactor a τ n*
        ((∏ i : Fin n, W i.castSucc)*W (Fin.last n))
  rw [show markedStepBudget (n+1) B (‖a‖*n*B)*D*D*(A*M)^n =
      markedStepBudget (n+1) B (‖a‖*n*B)*(D*D*(A*M)^n) by ring,he]
  ring

end KAM.I.Coeff.Laurent
