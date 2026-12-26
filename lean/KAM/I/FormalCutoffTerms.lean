import KAM.I.FormalTailProfile
import KAM.I.WienerProject

open scoped BigOperators ENNReal
namespace KAM.I.Coeff.Laurent

noncomputable def complexClip (N : ℕ) : Wiener.L1 →L[ℂ] Wiener.L1 :=
  ({ toFun := Wiener.clip N
     map_add' := fun a b => by
       apply lp.ext
       funext j
       simp only [Wiener.clip_apply,lp.coeFn_add,Pi.add_apply]
       split <;> simp
     map_smul' := fun c a => by
       apply lp.ext
       funext j
       simp only [Wiener.clip_apply,RingHom.id_apply,lp.coeFn_smul,Pi.smul_apply]
       split <;> simp } : Wiener.L1 →ₗ[ℂ] Wiener.L1).mkContinuous 1
    (fun a => by rw [one_mul]; exact Wiener.clip_norm N a)

theorem complexClip_apply (N : ℕ) (a : Wiener.L1) : complexClip N a = Wiener.clip N a := rfl

theorem clip_single (N : ℕ) (j : ℤ) (a : ℂ) :
    Wiener.clip N (lp.single (E := fun _ : ℤ => ℂ) 1 j a) =
      if j.natAbs ≤ N then lp.single 1 j a else 0 := by
  apply lp.ext
  funext i
  rw [Wiener.clip_apply]
  by_cases h : i=j
  · subst i
    by_cases hj : j.natAbs ≤ N <;> simp [hj]
  · rw [lp.single_apply_ne _ _ _ h]
    by_cases hj : j.natAbs ≤ N
    · rw [if_pos hj,lp.single_apply_ne _ _ _ h,ite_self]
    · rw [if_neg hj,lp.coeFn_zero,Pi.zero_apply,ite_self]

theorem inputClip_term {n : ℕ} {τ s ω : ℝ}
    (hr : ∀ q : ℤ, q ≠ 0 → (↑((rotationUnit ω)^q) : ℂ) ≠ 1)
    (N : ℕ) (f : Fin n → Wiener.L1) (k : Fin n → ℤ) :
    weightedKernelTerm τ s ω hr (fun i => Wiener.clip N (f i)) k =
      if ∀ i, (k i).natAbs ≤ N then weightedKernelTerm τ s ω hr f k else 0 := by
  classical
  have he (i : Fin n) (hi : (k i).natAbs ≤ N) (r : ℝ) :
      Wiener.coeff (Wiener.weight r) (Wiener.clip N (f i)) (k i) =
      Wiener.coeff (Wiener.weight r) (f i) (k i) := by
    rw [Wiener.coeff,Wiener.coeff,Wiener.clip_apply,if_pos hi]
  split_ifs with hk
  · unfold weightedKernelTerm
    simp only [he _ (hk _)]
  · push Not at hk
    obtain ⟨i, hi⟩ := hk
    unfold weightedKernelTerm
    have hz : Wiener.coeff (Wiener.weight (labelExponent τ n+s)) (Wiener.clip N (f i)) (k i)=0 := by
      rw [Wiener.coeff,Wiener.clip_apply,if_neg (not_le.mpr hi),zero_div]
    have hp : (∏ j : Fin n, Wiener.coeff (Wiener.weight (labelExponent τ n+s))
        (Wiener.clip N (f j)) (k j))=0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    rw [hp]
    simp only [mul_zero,lp.single_zero]

theorem outputClip_term {n : ℕ} {τ s ω : ℝ}
    (hr : ∀ q : ℤ, q ≠ 0 → (↑((rotationUnit ω)^q) : ℂ) ≠ 1)
    (N : ℕ) (f : Fin n → Wiener.L1) (k : Fin n → ℤ) :
    Wiener.clip N (weightedKernelTerm τ s ω hr f k) =
      if ((Mask.all n).momentum k).natAbs ≤ N then weightedKernelTerm τ s ω hr f k else 0 :=
  clip_single _ _ _

theorem cutoff_output_large {n : ℕ} (N : ℕ) (k : Fin n → ℤ)
    (h : N < ((Mask.all n).momentum k).natAbs) :
    ((N : ℝ)+1)/((n : ℝ)+1) ≤ largestMode k := by
  let m := (Mask.all n).momentum k
  have hm : ((N : ℝ)+1) ≤ |(m : ℝ)| := by
    rw [abs_natAbs_cast]
    have hh := (Nat.succ_le_of_lt h : N+1 ≤ m.natAbs)
    exact_mod_cast hh
  have hP := (Mask.all n).abs_momentum_bound k (largestMode k) (label_le_largestMode k)
  rw [Mask.weight_all] at hP
  exact (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr (hm.trans (hP.trans
    (by nlinarith [Nat.cast_nonneg (α := ℝ) (Finset.univ.sup fun i => (k i).natAbs)])))

theorem cutoff_sum_le {n : ℕ} (f : Fin n → Wiener.L1) (g : (Fin n → ℤ) → Wiener.L1)
    (B : ℝ) (hb : ∀ k, ‖g k‖ ≤ B*∏ i : Fin n, ‖f i (k i)‖) :
    ‖∑' k, g k‖ ≤ B*∏ i, ‖f i‖ := by
  obtain ⟨hprod,hprod'⟩ := independent_abs_sum (fun i q => ‖f i q‖)
    (fun i => Wiener.summable (f i)) (fun _ _ => norm_nonneg _)
  have hg := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hprod.mul_left B)
  have h := hg.tsum_le_tsum hb (hprod.mul_left B)
  rw [hprod.tsum_mul_left,hprod'] at h
  exact (norm_tsum_le_tsum_norm hg).trans (by simpa only [Wiener.norm_eq] using h)

end KAM.I.Coeff.Laurent
