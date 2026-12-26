import KAM.I.FormalCutoffTerms

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

theorem weightedKernelSum_cutoff_bounds {ω τ s γ : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hγ : 0 < γ)
    (hd : Strip.dioph ω τ γ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (f : Fin n → Wiener.L1),
      let U := weightedKernelSum τ s ω (rotationUnit_nonresonant hd hγ)
      ‖U f-U (fun i => Wiener.clip N (f i))‖ ≤
        C*Strip.phi ω (2*τ) (N+1)*∏ i, ‖f i‖ ∧
      ‖U f-Wiener.clip N (U f)‖ ≤ C*Strip.phi ω (2*τ) (N+1)*∏ i, ‖f i‖ := by
  obtain ⟨A,hA,h⟩ := weightedKernelTerm_tail_bound hτ hs hγ hd n
  obtain ⟨_,_,hS⟩ := weightedKernelSum_bound (n := n) hτ hs
  let R := (n : ℝ)+1
  have hR : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨D,_,hRatio⟩ := (rotationDivisorProfile hγ hd).ratio R hR
  let B := max A (A*D)
  have hBA : A ≤ B := le_max_left _ _
  have hBD : A*D ≤ B := le_max_right _ _
  have hB : 0 ≤ B := hA.trans hBA
  refine ⟨B,hB,?_⟩
  intro N f
  let hr := rotationUnit_nonresonant hd hγ
  let c := ((N : ℝ)+1)
  let H := physicalTail ω τ c
  have hc : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hH : 0 ≤ H := physicalTail_nonneg hγ hd c
  let U := weightedKernelSum (n := n) τ s ω hr
  let u := weightedKernelTerm τ s ω hr f
  have hu : Summable u := (hS hγ hd f).1.of_norm
  have hφ : H=Strip.phi ω (2*τ) ((N : ℝ)+1) := physicalTail_eq_phi hγ hd hc
  change ‖U f-U (fun i => Wiener.clip N (f i))‖ ≤ B*_*_ ∧
    ‖U f-Wiener.clip N (U f)‖ ≤ B*_*_
  rw [← hφ]
  constructor
  · let v := weightedKernelTerm τ s ω hr (fun i => Wiener.clip N (f i))
    have hv : Summable v := (hS hγ hd (fun i => Wiener.clip N (f i))).1.of_norm
    change ‖(∑' k, u k)-(∑' k, v k)‖ ≤ _
    rw [← hu.tsum_sub hv]
    apply cutoff_sum_le
    intro k
    change ‖u k - weightedKernelTerm τ s ω hr (fun i => Wiener.clip N (f i)) k‖ ≤ _
    rw [inputClip_term hr]
    by_cases hk : ∀ i, (k i).natAbs ≤ N
    · rw [if_pos hk,sub_self,norm_zero]
      exact mul_nonneg (mul_nonneg hB hH) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    · have h' := hk
      push Not at h'
      obtain ⟨i,hi⟩ := h'
      have hiR : c ≤ |(k i : ℝ)| := by
        rw [abs_natAbs_cast]
        have ht := (Nat.succ_le_of_lt hi : N+1 ≤ (k i).natAbs)
        dsimp only [c]
        exact_mod_cast ht
      have hcut : c ≤ largestMode k := hiR.trans (label_le_largestMode k i)
      rw [if_neg hk,sub_zero]
      exact (h f k).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hBA (physicalTail_mono hγ hd hcut) (physicalTail_nonneg hγ hd _) hB)
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
  · have hv : Summable (fun k => complexClip N (u k)) := (complexClip N).summable hu
    change ‖(∑' k, u k)-Wiener.clip N (∑' k, u k)‖ ≤ _
    rw [← complexClip_apply,ContinuousLinearMap.map_tsum _ hu,← hu.tsum_sub hv]
    apply cutoff_sum_le
    intro k
    rw [complexClip_apply]
    change ‖u k - Wiener.clip N (weightedKernelTerm τ s ω hr f k)‖ ≤ _
    rw [outputClip_term hr]
    by_cases hk : ((Mask.all n).momentum k).natAbs ≤ N
    · rw [if_pos hk,sub_self,norm_zero]
      exact mul_nonneg (mul_nonneg hB hH) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    · have hcut := cutoff_output_large N k (lt_of_not_ge hk)
      have hM : 1 ≤ largestMode k := by
        have hm : ∃ i, k i ≠ 0 := by
          by_contra! ht
          have hz : (Mask.all n).momentum k=0 := by
            have hh := (Mask.all n).abs_momentum_bound k 0 (fun i => by simp only [ht i,Int.cast_zero,abs_zero,le_refl])
            rw [mul_zero,abs_nonpos_iff] at hh
            exact_mod_cast hh
          exact hk (by simp [hz])
        obtain ⟨i,hi⟩ := hm
        exact (mode_abs_one hi).trans (label_le_largestMode k i)
      have hLM : c ≤ R*largestMode k := by
        have hR0 : 0 < R := zero_lt_one.trans_le hR
        rw [mul_comm]
        exact (div_le_iff₀ hR0).mp hcut
      have hP : physicalTail ω τ (largestMode k) ≤ D*H := hRatio c _ hc hM hLM
      have hAH : A*physicalTail ω τ (largestMode k) ≤ B*H :=
        (mul_le_mul_of_nonneg_left hP hA).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBD hH)
      rw [if_neg hk,sub_zero]
      exact (h f k).trans (mul_le_mul_of_nonneg_right hAH
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))

end KAM.I.Coeff.Laurent
