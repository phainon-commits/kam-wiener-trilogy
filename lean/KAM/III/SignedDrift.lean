import KAM.III.SignedSecant

noncomputable section
namespace KAM.III
open Set

theorem signed_secant_factor {f d : ℝ → ℝ} {x y : ℝ} (hxy : x ≠ y)
    (hf : ∀ t ∈ Icc (min x y) (max x y), HasDerivAt f (d t) t) :
    ∃ t ∈ Icc (min x y) (max x y), f y-f x=(y-x)*d t := by
  rcases hxy.lt_or_gt with h|h
  · rw [min_eq_left h.le,max_eq_right h.le] at hf ⊢
    obtain ⟨c,hc,H⟩ := exists_deriv_eq_slope f h
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    have hm := Ioo_subset_Icc_self hc
    rw [(hf c hm).deriv] at H
    exact ⟨c,hm,((div_eq_iff (sub_ne_zero.mpr h.ne')).1 H.symm).trans (mul_comm _ _)⟩
  · rw [min_eq_right h.le,max_eq_left h.le] at hf ⊢
    obtain ⟨c,hc,H⟩ := exists_deriv_eq_slope f h
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    have hm := Ioo_subset_Icc_self hc
    rw [(hf c hm).deriv] at H
    have he := (div_eq_iff (sub_ne_zero.mpr h.ne')).1 H.symm
    exact ⟨c,hm,by linarith only [he]⟩

theorem positive_coarse_factor {c B : ℝ} (hB : B ≠ 0) (hc : |c-B| ≤ |B|/2) :
    ∃ t ∈ Set.Icc (1/2:ℝ) 2, c=B*t := by
  let t := c/B
  have ht : B*t=c := by dsimp [t]; field_simp
  have H : |t-1| ≤ 1/2 := by
    dsimp [t]
    rw [show c/B-1=(c-B)/B by field_simp,abs_div,div_le_iff₀ (abs_pos.mpr hB)]
    simpa only [div_eq_mul_inv,one_mul,mul_comm] using hc
  exact ⟨t,⟨by linarith [(abs_le.mp H).1],by linarith [(abs_le.mp H).2]⟩,ht.symm⟩

theorem signed_slope_factor {A c : ℝ → ℝ} {x θ B a M : ℝ}
    (hθ : θ ≠ 0) (hB : B ≠ 0) (ha : 0 ≤ a)
    (hA : ∀ t ∈ Icc (min x (x+θ)) (max x (x+θ)), HasDerivAt A (A t*c t) t)
    (hAc : ∀ t ∈ Icc (min x (x+θ)) (max x (x+θ)),
      A t ∈ Icc a M ∧ |c t-B| ≤ |B|/2) :
    ∃ d ∈ Icc (a/2) (2*M), signedDifference θ A x=B*θ*d := by
  obtain ⟨t,ht,hE⟩ := signed_secant_factor (show x ≠ x+θ by intro h; exact hθ (by linarith)) hA
  obtain ⟨v,hv,hve⟩ := positive_coarse_factor hB (hAc t ht).2
  have hc := (hAc t ht).1
  refine ⟨A t*v,⟨?_,?_⟩,?_⟩
  · calc
      a/2 = a*(1/2) := by ring
      _ ≤ _ := mul_le_mul hc.1 hv.1 (by norm_num) (ha.trans hc.1)
  · calc
      _ ≤ M*2 := mul_le_mul hc.2 hv.2 (by linarith [hv.1]) (ha.trans (hc.1.trans hc.2))
      _ = _ := by ring
  · unfold signedDifference
    rw [hE,hve]
    ring

theorem chordExp_factor {δ B : ℝ} (hδ : 0 < δ) (hB : B ≠ 0) (hb : |δ*B| ≤ 1) :
    ∃ t ∈ Icc (Real.exp (-1)) (Real.exp 1), chordExp δ B=B*t := by
  have hzero : chordExp δ 0=0 := by simp [chordExp]
  obtain ⟨c,hc,hE⟩ := signed_secant_factor (x := 0) (y := B) (Ne.symm hB)
    (fun t _ => hasDerivAt_chordExp (b := t) hδ.ne')
  rw [hzero,sub_zero,sub_zero] at hE
  refine ⟨Real.exp (δ*c),⟨Real.exp_le_exp.mpr ?_,Real.exp_le_exp.mpr ?_⟩,hE⟩
  · calc
      -1 ≤ δ*min 0 B := by
        rcases le_total 0 B with h|h
        · rw [min_eq_left h,mul_zero]; norm_num
        · rw [min_eq_right h]; exact (abs_le.mp hb).1
      _ ≤ _ := mul_le_mul_of_nonneg_left hc.1 hδ.le
  · calc
      _ ≤ δ*max 0 B := mul_le_mul_of_nonneg_left hc.2 hδ.le
      _ ≤ 1 := by
        rcases le_total 0 B with h|h
        · rw [max_eq_right h]; exact (abs_le.mp hb).2
        · rw [max_eq_left h,mul_zero]; norm_num

theorem signed_exp_diff {δ s t : ℝ} (hδ : 0 < δ)
    (hs : |δ*s| ≤ 1) (ht : |δ*t| ≤ 1) :
    |Real.exp (δ*t)-Real.exp (δ*s)| ≤ δ*(Real.exp 1*|t-s|) := by
  have he : Real.exp (δ*t)-Real.exp (δ*s)=δ*(chordExp δ t-chordExp δ s) := by
    unfold chordExp
    field_simp [hδ.ne']
    ring
  rw [he,abs_mul,abs_of_pos hδ]
  exact mul_le_mul_of_nonneg_left (chordExp_lipschitz hδ hs ht) hδ.le

end KAM.III
