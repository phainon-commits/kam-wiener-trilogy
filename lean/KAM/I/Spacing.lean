import KAM.I.Chord

/-! A finite spacing argument used for both global and localized strip losses.
The proof removes the nearest point on one half line at a time. -/

noncomputable section
namespace KAM.I.Strip

theorem separated_half {ι : Type*} (s : Finset ι) (x : ι → ℝ) {m : ℝ}
    (hm : 1 ≤ m) (hx : ∀ i ∈ s, m ≤ x i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |x i - x j|) :
    ∑ i ∈ s, (x i)⁻¹ ^ 2 ≤ 2 / m := by
  classical
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · rw [h, Finset.sum_empty]
      exact div_nonneg (by norm_num) (by linarith)
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image x h
    have hm' := hx i hi
    have h1 : 1 ≤ x i := hm.trans hm'
    have hp : 0 < x i := by linarith
    have hnext : ∀ j ∈ s.erase i, x i + 1 ≤ x j := by
      intro j hj
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      have ha := hd j hj i hi hne
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin j hj))] at ha
      linarith
    have hr := ih (s.erase i) (Finset.erase_ssubset hi)
      (show 1 ≤ x i + 1 by linarith) hnext
      (fun j hj k hk => hd j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk))
    rw [← Finset.add_sum_erase _ _ hi]
    apply (add_le_add le_rfl hr).trans
    apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
      (show 0 < m by linarith) hm')
    have ha : 0 < x i + 1 := by linarith
    field_simp
    linarith

theorem separated_full {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 1 ≤ |x i|)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |x i - x j|) :
    ∑ i ∈ s, |x i|⁻¹ ^ 2 ≤ 4 := by
  classical
  let p := fun i => 0 ≤ x i
  have half (t : Finset ι) (ht : t ⊆ s)
      (hs : (∀ i ∈ t, p i) ∨ (∀ i ∈ t, ¬ p i)) :
      ∑ i ∈ t, |x i|⁻¹ ^ 2 ≤ 2 := by
    refine (separated_half t (fun i => |x i|) le_rfl
      (fun i hi => hx i (ht hi)) ?_).trans (by norm_num)
    intro i hi j hj hne
    have h := hd i (ht hi) j (ht hj) hne
    rcases hs with hs|hs
    · rw [abs_of_nonneg (hs i hi), abs_of_nonneg (hs j hj)]
      exact h
    · rw [abs_of_neg (lt_of_not_ge (hs i hi)), abs_of_neg (lt_of_not_ge (hs j hj)),
        neg_sub_neg, abs_sub_comm]
      exact h
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  apply (add_le_add (half _ (Finset.filter_subset _ _) (Or.inl
    (fun _ h => (Finset.mem_filter.mp h).2))) (half _ (Finset.filter_subset _ _) (Or.inr
    (fun _ h => (Finset.mem_filter.mp h).2)))).trans
  norm_num

theorem spaced_chords (ω : ℝ) (s : Finset ℤ) {D : ℝ} (hD : 0 < D)
    (hz : ∀ i ∈ s, 1 ≤ D * chord ω i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ D * chord ω (i-j)) :
    ∑ i ∈ s, (chord ω i)⁻¹ ^ 2 ≤ 4 * (D * (2 * Real.pi)) ^ 2 := by
  let R := D * (2 * Real.pi)
  have hp : 0 < R := by unfold R; positivity
  let x := fun i => R * residue ω i
  have xid (i : ℤ) : |x i| = R * err ω i := by
    rw [show x i = R * residue ω i by rfl, abs_mul, abs_of_pos hp]; rfl
  have cmp (k : ℤ) (hk : 1 ≤ D * chord ω k) : 1 ≤ R * err ω k := by
    unfold R
    rw [mul_assoc]
    exact hk.trans (mul_le_mul_of_nonneg_left (chord_upper ω k) hD.le)
  have hx (i : ℤ) (hi : i ∈ s) : 1 ≤ |x i| := by rw [xid]; exact cmp i (hz i hi)
  have hdiff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |x i - x j| := by
    intro i hi j hj hne
    simp only [x, ← mul_sub, abs_mul, abs_of_pos hp]
    exact (cmp (i-j) (hd i hi j hj hne)).trans (mul_le_mul_of_nonneg_left (err_sub ω i j) hp.le)
  have hb := separated_full s x hx hdiff
  calc
    _ ≤ ∑ i ∈ s, |x i|⁻¹ ^ 2 * R^2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_pow]
      have he : 0 < err ω i := by
        have h : 0 < |x i| := lt_of_lt_of_le zero_lt_one (hx i hi)
        rw [xid] at h
        exact pos_of_mul_pos_right h hp.le
      rw [xid, mul_inv, mul_comm (R⁻¹), mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
      apply pow_le_pow_left₀ (inv_nonneg.mpr (show 0 ≤ chord ω i from norm_nonneg _)) _ 2
      exact inv_anti₀ he (by linarith [chord_lower ω i])
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

end KAM.I.Strip
