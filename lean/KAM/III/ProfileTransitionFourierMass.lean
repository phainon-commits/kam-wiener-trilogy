import KAM.III.ProfileTransitionFourierPhase
import KAM.III.ProfileCertificateNormalize
import Mathlib.Analysis.PSeries

/-! Retained Fourier tails have inverse-cutoff mass. -/
noncomputable section
namespace KAM.III.Profile

theorem quadratic_fourier_tail (f : ℤ → ℝ) (hf : ∀ j, 0 ≤ f j) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ j : ℤ, j ≠ 0 → f j ≤ A/(j:ℝ)^2) {H : ℕ} (hH : 0 < H) :
    (∑' j : ℤ, if H < j.natAbs then f j else 0) ≤ 2*A/H := by
  let g := fun j : ℤ => if H < j.natAbs then f j else 0
  let u := fun n : ℕ => g n
  let v := fun n : ℕ => g (-((n:ℤ)+1))
  have hs : Summable g := by
    apply (weight_summable.mul_left (4*A)).of_nonneg_of_le
      (fun j => by unfold g; split <;> first | exact hf j | exact le_rfl)
    intro j
    unfold g
    split_ifs with hj
    · have hj₀ : j ≠ 0 := by
        intro he
        simp [he] at hj
      have hj₁ : (1:ℝ) ≤ |(j:ℝ)| := by
        have ht := abs_pos.mpr hj₀
        have ht' : (1:ℤ) ≤ |j| := by omega
        exact_mod_cast ht'
      have he : |(j:ℝ)-golden| ≤ 2*|(j:ℝ)| := by
        have hp := abs_sub (j:ℝ) golden
        rw [abs_of_nonneg (by linarith [golden_bounds.1] : 0 ≤ golden)] at hp
        linarith [golden_bounds.2]
      have hd : 0 < |(j:ℝ)-golden| := by
        have ht := Profile.Certificate.phase_weight_pos j
        unfold w at ht
        by_contra! hc
        have hz := le_antisymm hc (abs_nonneg _)
        simp [abs_eq_zero.mp hz] at ht
      have hu := inv_anti₀ (sq_pos_of_pos hd) (pow_le_pow_left₀ (abs_nonneg _) he 2)
      rw [sq_abs,mul_pow,sq_abs] at hu
      have hz : (j:ℝ) ≠ 0 := by exact_mod_cast hj₀
      have hb : A/(j:ℝ)^2 = (4*A)*((2:ℝ)^2*(j:ℝ)^2)⁻¹ := by field_simp [hz]; ring
      unfold w
      exact (h j hj₀).trans (hb ▸ mul_le_mul_of_nonneg_left hu (by positivity))
    · exact mul_nonneg (by positivity) (weight_nonneg _)
  have hu : Summable u := hs.comp_injective Nat.cast_injective
  have hv : Summable v := hs.comp_injective (fun _ _ h' => by omega)
  have hp (n : ℕ) : u (n+(H+1)) ≤ A*((((H:ℝ)+1)+(n:ℝ))^2)⁻¹ := by
    have hn' : ((n+(H+1):ℕ):ℤ) ≠ 0 := by omega
    have hn : H < ((n+(H+1):ℕ):ℤ).natAbs := by omega
    have he := h _ hn'
    unfold u g
    rw [if_pos hn]
    push_cast at he ⊢
    convert he using 1; ring
  have hm (n : ℕ) : v (n+H) ≤ A*((((H:ℝ)+1)+(n:ℝ))^2)⁻¹ := by
    have hn' : -(((n+H:ℕ):ℤ)+1) ≠ 0 := by omega
    have hn : H < (-(((n+H:ℕ):ℤ)+1)).natAbs := by omega
    have he := h _ hn'
    unfold v g
    rw [if_pos hn]
    push_cast at he ⊢
    convert he using 1; ring
  have hbase : Summable (fun n : ℕ => ((((H:ℝ)+1)+(n:ℝ))^2)⁻¹) := by
    have ht := (summable_nat_add_iff (H+1)).2
      ((Real.summable_nat_pow_inv (p:=2)).2 (by norm_num))
    refine ht.congr fun n => ?_
    push_cast
    congr 2
    ring
  have hM : (∑' n : ℕ, A*((((H:ℝ)+1)+(n:ℝ))^2)⁻¹) ≤ A/(H:ℝ) := by
    rw [tsum_mul_left,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hA
    have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
    refine (harmonic_quadratic (a:=(H:ℝ)+1) (by positivity)).trans ?_
    have hp : 0 < (H:ℝ)+1 := by positivity
    field_simp [hH'.ne',hp.ne']
    nlinarith
  have hu' := ((summable_nat_add_iff (H+1)).2 hu).tsum_le_tsum hp (hbase.mul_left A)
  have hv' := ((summable_nat_add_iff H).2 hv).tsum_le_tsum hm (hbase.mul_left A)
  have hu₀ : ∑ n ∈ Finset.range (H+1), u n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    unfold u g
    rw [if_neg (by have ht := Finset.mem_range.mp hn; omega)]
  have hv₀ : ∑ n ∈ Finset.range H, v n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    unfold v g
    rw [if_neg (by have ht := Finset.mem_range.mp hn; omega)]
  change (∑' j, g j) ≤ _
  rw [tsum_of_nat_of_neg_add_one hu hv,← hu.sum_add_tsum_nat_add (H+1),
    ← hv.sum_add_tsum_nat_add H,hu₀,hv₀,zero_add,zero_add]
  have he := (add_le_add hu' hv').trans (add_le_add hM hM)
  unfold u v at he ⊢
  exact he.trans_eq (by ring)

end KAM.III.Profile

