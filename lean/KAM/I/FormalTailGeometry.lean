import KAM.I.FormalKernelContinuous

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

/-- Divisor tail data consumed by the refined marked-kernel proof.
The comparison is at fixed frequency ratios, all greater than zero. -/
structure DivisorProfile (z : ℂˣ) (τ : ℝ) where
  H : ℝ → ℝ
  nonneg : ∀ x, 0 ≤ H x
  ratio : ∀ R : ℝ, 1 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
    ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → x ≤ R*y → H y ≤ L*H x
  symbols : ∀ q : ℤ, q ≠ 0 →
    ‖forwardSymbol z q‖ ≤ |(q : ℝ)|^τ * Real.sqrt (H |(q : ℝ)|) ∧
    ‖backwardSymbol z q‖ ≤ |(q : ℝ)|^τ * Real.sqrt (H |(q : ℝ)|)

noncomputable def largestMode {n : ℕ} (k : Fin n → ℤ) : ℝ :=
  (Finset.univ.sup (fun i : Fin n => (k i).natAbs) : ℕ)

theorem abs_natAbs_cast (k : ℤ) : |(k : ℝ)|=(k.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem label_le_largestMode {n : ℕ} (k : Fin n → ℤ) (i : Fin n) :
    |(k i : ℝ)| ≤ largestMode k := by
  rw [abs_natAbs_cast]
  unfold largestMode
  exact_mod_cast (show (k i).natAbs ≤ _ from Finset.le_sup (f := fun l => (k l).natAbs) (Finset.mem_univ i))
theorem largestMode_le {n : ℕ} {k : Fin n → ℤ} {X : ℝ} (h : 0 ≤ X)
    (hk : ∀ i, |(k i : ℝ)| ≤ X) : largestMode k ≤ X := by
  unfold largestMode
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty,Nat.bot_eq_zero,Nat.cast_zero] using h
  | insert i s hi ih =>
    rw [Finset.sup_insert]
    change (↑(max (k i).natAbs (s.sup fun i => (k i).natAbs)) : ℝ) ≤ X
    rw [Nat.cast_max]
    exact max_le (by rw [← abs_natAbs_cast]; exact hk i) ih

theorem largestMode_permute {n : ℕ} (k : Fin n → ℤ) (π : Fin n ≃ Fin n) :
    largestMode (k ∘ π) = largestMode k := by
  apply le_antisymm
  · exact largestMode_le (Nat.cast_nonneg _) (fun i => label_le_largestMode k _)
  · apply largestMode_le (Nat.cast_nonneg _)
    intro i
    change |(k i : ℝ)| ≤ largestMode (k ∘ π)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using label_le_largestMode (k ∘ π) (π.symm i)

theorem largestMode_of_last {n : ℕ} {k : Fin (n+1) → ℤ}
    (hmax : ∀ i, |(k i : ℝ)| ≤ |(k (Fin.last n) : ℝ)|) :
    largestMode k = |(k (Fin.last n) : ℝ)| :=
  (largestMode_le (abs_nonneg _) hmax).antisymm (label_le_largestMode k _)

theorem former_momentum_triangle {n : ℕ} (S : Mask n) (k : Fin n → ℤ) :
    |(S.momentum k : ℝ)| ≤ ∑ i : Fin n, |(k i : ℝ)| := by
  induction S with
  | empty => simp [Mask.momentum]
  | snoc S b ih =>
    rw [Fin.sum_univ_castSucc,Mask.momentum_snoc]
    cases b
    · simp only [Bool.false_eq_true,if_false,add_zero]
      exact (ih _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · simp only [if_true,Int.cast_add]
      exact (abs_add_le _ _).trans (add_le_add (ih _) le_rfl)

theorem near_mark_momentum {n : ℕ} (S : Mask (n+1)) (k : Fin (n+1) → ℤ)
    (h : (∑ i : Fin n, |(k i.castSucc : ℝ)|) < |(k (Fin.last n) : ℝ)|/2) :
    |(k (Fin.last n) : ℝ)|/2 < |((k (Fin.last n)+S.momentum k : ℤ) : ℝ)| := by
  cases S with
  | snoc S b =>
    have hq := former_momentum_triangle S (fun i => k i.castSucc)
    have hab : |(S.momentum (fun i => k i.castSucc) : ℝ)| < |(k (Fin.last n) : ℝ)|/2 := hq.trans_lt h
    have hm : 0 ≤ |(k (Fin.last n) : ℝ)| := abs_nonneg _
    cases b
    · simp only [Mask.momentum_snoc,Bool.false_eq_true,if_false,add_zero,Int.cast_add]
      have he := abs_sub_abs_le_abs_sub (k (Fin.last n) : ℝ)
        (-(S.momentum (fun i => k i.castSucc) : ℝ))
      rw [abs_neg,sub_neg_eq_add] at he
      linarith
    · simp only [Mask.momentum_snoc,if_true,Int.cast_add]
      let m := (k (Fin.last n) : ℝ)
      let p := (S.momentum (fun i => k i.castSucc) : ℝ)
      have he := abs_sub_abs_le_abs_sub (2*m) (-p)
      rw [abs_neg,sub_neg_eq_add,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
      rw [show m+(p+m)=2*m+p by ring]
      exact lt_of_lt_of_le (by change |m|/2 < 2*|m|-|p|; linarith) he

theorem far_mark_find {n : ℕ} (k : Fin (n+1) → ℤ) (h0 : k (Fin.last n) ≠ 0)
    (h : |(k (Fin.last n) : ℝ)|/2 ≤ ∑ i : Fin n, |(k i.castSucc : ℝ)|) :
    ∃ i : Fin n, |(k (Fin.last n) : ℝ)| ≤ (2*(n : ℝ))*|(k i.castSucc : ℝ)| := by
  by_contra! hn
  have hnP : 0 < n := by
    by_contra! hz
    have hzero : n=0 := Nat.eq_zero_of_le_zero hz
    subst n
    simp only [Fin.sum_univ_zero] at h
    have hh := mode_abs_one h0
    linarith
  have hc : 0 < 2*(n : ℝ) := by positivity
  have hsum : (∑ i : Fin n, |(k i.castSucc : ℝ)|) <
      ∑ _ : Fin n, |(k (Fin.last n) : ℝ)|/(2*(n : ℝ)) := by
    let hne : Nonempty (Fin n) := ⟨⟨0,hnP⟩⟩
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    exact (lt_div_iff₀ hc).mpr (by simpa only [mul_comm] using hn i)
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have he : (n : ℝ)*(|(k (Fin.last n) : ℝ)|/(2*(n : ℝ)))=|(k (Fin.last n) : ℝ)|/2 := by
    field_simp
  linarith

end KAM.I.Coeff.Laurent
