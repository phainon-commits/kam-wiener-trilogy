import KAM.I.FormalTailOld

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

theorem FormalSolution.marked_top_rows {n : ℕ} {k : Fin (n+1) → ℤ} {z : ℂˣ} {a : ℂ}
    (hrot : ∀ j : ℤ, j ≠ 0 → (↑(z^j) : ℂ) ≠ 1) (hz : ‖(z : ℂ)‖=1)
    (ha : a ≠ 0) (hk : k (Fin.last n) ≠ 0)
    (old : FormalSolution z a n (fun i => k i.castSucc)) (new : FormalSolution z a (n+1) k)
    (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 ≤ w i) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf : WeightedRows (fun i => w i.castSucc) B old.u)
    (hv : WeightedRows (fun i => w i.castSucc) (‖a‖*n*B) (derivative (embedScalar n a) old.u))
    (hDM : ∀ S : Mask (n+1), ‖backwardSymbol z (k (Fin.last n)+S.momentum k)‖ ≤ D)
    (hEP : ∀ S : Mask (n+1), ‖forwardSymbol z (k (Fin.last n)+S.momentum k)‖ ≤ D)
    (j : ℤ) :
    ‖(Mask.all (n+1)).coefficient (new.u.coeff j)‖ ≤
      markedStepBudget (n+1) B (‖a‖*n*B) * D*D * ((max 1 ‖a‖)*|(k (Fin.last n) : ℝ)|)^n *
        (∏ i : Fin n, w i.castSucc) := by
  let m := k (Fin.last n)
  let M := |(m : ℝ)|
  let A := max 1 ‖a‖
  have hM : 1 ≤ M := mode_abs_one hk
  have hA : 1 ≤ A := le_max_left _ _
  have hAμ : ‖a*(m : ℂ)‖ ≤ A*M := by
    rw [norm_mul,Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 ‖a‖) (abs_nonneg _)
  have hh := old.marked_rows hrot hz ha hk new w hw B (‖a‖*n*B) (A*M) D D hB (by positivity)
    (one_le_mul_of_one_le_of_one_le hA hM) hD hD hf hv hAμ hDM hEP (Mask.all n) j
  rw [Mask.weight_all,Mask.productWeight_labelset,Mask.labelset_all] at hh
  exact hh

theorem FormalSolution.tail_near {n : ℕ} {k : Fin (n+1) → ℤ} {z : ℂˣ} {a : ℂ} {τ : ℝ}
    (hrot : ∀ j : ℤ, j ≠ 0 → (↑(z^j) : ℂ) ≠ 1) (hz : ‖(z : ℂ)‖=1)
    (ha : a ≠ 0) (hτ : 0 ≤ τ) (hk : ∀ i, k i ≠ 0)
    (hmax : ∀ i, |(k i : ℝ)| ≤ |(k (Fin.last n) : ℝ)|)
    (hn : (∑ i : Fin n, |(k i.castSucc : ℝ)|) < |(k (Fin.last n) : ℝ)|/2)
    (u : FormalSolution z a (n+1) k) (P : DivisorProfile z τ)
    (C L : ℝ) (hC : 0 ≤ C) (hL0 : 0 ≤ L)
    (hc : ∀ d≤n, RotationKernelBound z a τ d C)
    (hL : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → x ≤ 2*y → P.H y ≤ L*P.H x) (j : ℤ) :
    ‖(Mask.all (n+1)).coefficient (u.u.coeff j)‖ ≤
      (markedStepBudget (n+1) C (‖a‖*n*C)*markedOrderFactor a τ n*L) *
        P.H (largestMode k) * ∏ i : Fin (n+1), plainLabelWeight τ k (n+1) i := by
  let m := k (Fin.last n)
  let M := |(m : ℝ)|
  let W := plainLabelWeight τ k (n+1)
  let D₀ := (((n : ℝ)+2)*M)^τ
  let L₀ := L*P.H M
  let D := D₀*Real.sqrt L₀
  have hM : 1 ≤ M := mode_abs_one (hk _)
  have hL₀ : 0 ≤ L₀ := mul_nonneg hL0 (P.nonneg _)
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hD : 0 ≤ D := mul_nonneg hD₀ (Real.sqrt_nonneg _)
  obtain ⟨old⟩ := formal_solution_exists z a hrot ha n
    (fun i => k i.castSucc) (fun i => hk _)
  obtain ⟨hU,hV⟩ := old.coarse_old_rows hrot (fun i => hk _) C hC hc
  have hBoth (S : Mask (n+1)) :
      ‖forwardSymbol z (m+S.momentum k)‖ ≤ D ∧ ‖backwardSymbol z (m+S.momentum k)‖ ≤ D := by
    let q := m+S.momentum k
    have hq := near_mark_momentum S k hn
    have hq0 : q ≠ 0 := by
      intro hq0
      change M/2 < |(q : ℝ)| at hq
      rw [hq0,Int.cast_zero,abs_zero] at hq
      linarith
    have hqB := mode_abs_one hq0
    have hqR : M ≤ 2*|(q : ℝ)| := by change M/2 < |(q : ℝ)| at hq; linarith
    have hs : P.H |(q : ℝ)| ≤ L₀ := hL M _ hM hqB hqR
    have hPow : |(q : ℝ)|^τ ≤ D₀ := by
      apply Real.rpow_le_rpow (abs_nonneg _) _ hτ
      simpa only [Nat.cast_succ,add_assoc,one_add_one_eq_two] using
        abs_momentum_add_bound S k m M le_rfl hmax
    have hP := mul_le_mul hPow (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _) hD₀
    exact ⟨(P.symbols q hq0).1.trans hP, (P.symbols q hq0).2.trans hP⟩
  have hh := old.marked_top_rows hrot hz ha (hk _) u W (plainLabelWeight_nonneg τ k _) C D hC hD
    hU hV (fun S => (hBoth S).2) (fun S => (hBoth S).1) j
  refine hh.trans_eq ?_
  rw [Fin.prod_univ_castSucc,largestMode_of_last hmax]
  have he := marked_order_exact a τ 1 M n (zero_lt_one.trans_le hM)
  simp only [div_one,inv_one,one_pow,one_mul] at he
  have hD2 : Real.sqrt L₀ * Real.sqrt L₀ = L₀ := Real.mul_self_sqrt hL₀
  change markedStepBudget (n+1) C (‖a‖*n*C)*D*D*((max 1 ‖a‖)*M)^n*
      (∏ i : Fin n, W i.castSucc) = _
  have hDd : D*D*(max 1 ‖a‖*M)^n = markedOrderFactor a τ n * M^(labelExponent τ (n+1))*L₀ := by
    calc
      _ = (D₀*D₀*(max 1 ‖a‖*M)^n)*(Real.sqrt L₀*Real.sqrt L₀) := by dsimp [D]; ring
      _ = _ := by rw [hD2,show D₀*D₀*(max 1 ‖a‖*M)^n = _ from he]
  rw [show markedStepBudget (n+1) C (‖a‖*n*C)*D*D*(max 1 ‖a‖*M)^n =
    markedStepBudget (n+1) C (‖a‖*n*C)*(D*D*(max 1 ‖a‖*M)^n) by ring,hDd]
  unfold W plainLabelWeight
  dsimp [L₀,M,m]
  ring
end KAM.I.Coeff.Laurent
