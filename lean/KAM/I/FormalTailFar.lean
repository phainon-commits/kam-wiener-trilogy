import KAM.I.FormalTailNear

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

theorem FormalSolution.tail_far {n : ℕ} {k : Fin (n+1) → ℤ} {z : ℂˣ} {a : ℂ} {τ γ : ℝ}
    (hrot : ∀ j : ℤ, j ≠ 0 → (↑(z^j) : ℂ) ≠ 1) (hz : ‖(z : ℂ)‖=1)
    (ha : a ≠ 0) (hτ : 0 ≤ τ) (hγ : 0 < γ) (hd : FirstDivisorBounds z τ γ)
    (hk : ∀ i, k i ≠ 0) (hmax : ∀ i, |(k i : ℝ)| ≤ |(k (Fin.last n) : ℝ)|)
    (hf : |(k (Fin.last n) : ℝ)|/2 ≤ ∑ i : Fin n, |(k i.castSucc : ℝ)|)
    (u : FormalSolution z a (n+1) k) (P : DivisorProfile z τ)
    (C A B L : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hBC : C ≤ B) (hBA : A*L ≤ B)
    (hc : ∀ d≤n, RotationKernelBound z a τ d C)
    (hrf : ∀ d≤n, TailKernelBound z a τ P d A)
    (R : ℝ) (hR : 2*(n : ℝ) ≤ R)
    (hL : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → x ≤ R*y → P.H y ≤ L*P.H x) (j : ℤ) :
    ‖(Mask.all (n+1)).coefficient (u.u.coeff j)‖ ≤
      (markedStepBudget (n+1) B (‖a‖*n*B)*markedOrderFactor a τ n*γ⁻¹^2) *
        P.H (largestMode k) * ∏ i : Fin (n+1), plainLabelWeight τ k (n+1) i := by
  let m := k (Fin.last n)
  let M := |(m : ℝ)|
  let W := plainLabelWeight τ k (n+1)
  let D := (((n : ℝ)+2)*M)^τ/γ
  have hM : 1 ≤ M := mode_abs_one (hk _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨q,hq⟩ := far_mark_find k (hk _) hf
  have hMq : M ≤ R*|(k q.castSucc : ℝ)| :=
    hq.trans (mul_le_mul_of_nonneg_right hR (abs_nonneg _))
  let W₀ := fun i : Fin (n+1) => (if i=q.castSucc then P.H M else 1)*W i
  have hW₀ (i : Fin (n+1)) : 0 ≤ W₀ i :=
    mul_nonneg (by split_ifs <;> first | exact P.nonneg _ | exact zero_le_one)
      (plainLabelWeight_nonneg τ k _ _)
  have hB := hC.trans hBC
  obtain ⟨old⟩ := formal_solution_exists z a hrot ha n
    (fun i => k i.castSucc) (fun i => hk _)
  obtain ⟨hU,hV⟩ := old.refined_old_rows hrot (fun i => hk _) P C A B L hC hA hBC hBA hc hrf
    q M R hM (by linarith [Nat.cast_nonneg (α := ℝ) n]) hMq hL
  have hU' : WeightedRows (fun i => W₀ i.castSucc) B old.u := by
    simpa only [W₀,W,Fin.castSucc_inj,plainLabelWeight] using hU
  have hV' : WeightedRows (fun i => W₀ i.castSucc) (‖a‖*n*B)
      (derivative (embedScalar n a) old.u) := by
    simpa only [W₀,W,Fin.castSucc_inj,plainLabelWeight] using hV
  have hpow (S : Mask (n+1)) : |((m+S.momentum k : ℤ) : ℝ)|^τ/γ ≤ D := by
    apply div_le_div_of_nonneg_right _ hγ.le
    apply Real.rpow_le_rpow (abs_nonneg _) _ hτ
    simpa only [Nat.cast_succ,add_assoc,one_add_one_eq_two] using
      abs_momentum_add_bound S k m M le_rfl hmax
  have hh := old.marked_top_rows hrot hz ha (hk _) u W₀ hW₀ B D hB hD hU' hV'
    (fun S => (hd _).2.trans (hpow S)) (fun S => (hd _).1.trans (hpow S)) j
  refine hh.trans_eq ?_
  have hprod : (∏ i : Fin n, W₀ i.castSucc) = P.H M*(∏ i : Fin n, W i.castSucc) := by
    simp only [W₀,Fin.castSucc_inj,Finset.prod_mul_distrib]
    have hprod₀ : (∏ i : Fin n, if i=q then P.H M else 1) = P.H M := by
      rw [Finset.prod_eq_single q]
      · rw [if_pos rfl]
      · intro i _ hi
        rw [if_neg hi]
      · exact fun h => (h (Finset.mem_univ q)).elim
    rw [hprod₀]
  rw [Fin.prod_univ_castSucc,largestMode_of_last hmax,hprod]
  have he := marked_order_exact a τ γ M n (zero_lt_one.trans_le hM)
  change markedStepBudget (n+1) B (‖a‖*n*B)*D*D*((max 1 ‖a‖)*M)^n*
    (P.H M*∏ i : Fin n, W i.castSucc)=_
  have hDd : D*D*((max 1 ‖a‖)*M)^n = markedOrderFactor a τ n * (γ⁻¹^2 * W (Fin.last n)) := he
  rw [show markedStepBudget (n+1) B (‖a‖*n*B)*D*D*((max 1 ‖a‖)*M)^n =
    markedStepBudget (n+1) B (‖a‖*n*B)*(D*D*((max 1 ‖a‖)*M)^n) by ring,hDd]
  change _ = markedStepBudget (n+1) B (‖a‖*n*B)*markedOrderFactor a τ n*γ⁻¹^2*
    P.H M*((∏ i : Fin n, W i.castSucc)*W (Fin.last n))
  ring

end KAM.I.Coeff.Laurent
