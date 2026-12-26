import KAM.I.FormalTailGeometry

open scoped BigOperators
namespace KAM.I.Coeff

theorem Mask.exists_select_of_mem {n : ℕ} (S : Mask n) (q : Fin n) (hq : q ∈ S.labelset) :
    ∃ i : Fin S.weight, S.select i=q := by
  classical
  induction S with
  | empty => exact Fin.elim0 q
  | @snoc n S b ih =>
    cases b with
    | false =>
      change q ∈ S.labelset.map Fin.castSuccEmb at hq
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hq
      obtain ⟨l,hl⟩ := ih i hi
      refine ⟨l,?_⟩
      change (S.select l).castSucc=i.castSucc
      rw [hl]
    | true =>
      change q ∈ insert (Fin.last n) (S.labelset.map Fin.castSuccEmb) at hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨Fin.last S.weight, Fin.lastCases_last⟩
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hq
        obtain ⟨l,hl⟩ := ih i hi
        have hh : (S.snoc true).select l.castSucc = (S.select l).castSucc := Fin.lastCases_castSucc _
        exact ⟨l.castSucc,hh.trans (congrArg Fin.castSucc hl)⟩

theorem Mask.productWeight_one_rescale {n : ℕ} (S : Mask n) (w : Fin n → ℝ)
    (q : Fin n) (c : ℝ) :
    S.productWeight (fun i => (if i=q then c else 1)*w i) =
      (if q ∈ S.labelset then c else 1)*S.productWeight w := by
  classical
  rw [S.productWeight_labelset,S.productWeight_labelset,Finset.prod_mul_distrib]
  congr 1
  by_cases h : q ∈ S.labelset
  · rw [if_pos h,← Finset.prod_erase_mul _ _ h,if_pos rfl]
    have he : (∏ i ∈ S.labelset.erase q, if i=q then c else 1)=1 := by
      apply Finset.prod_eq_one
      exact fun i hi => if_neg (Finset.mem_erase.mp hi).1
    rw [he,one_mul]
  · rw [if_neg h]
    apply Finset.prod_eq_one
    intro i hi
    have hne : i ≠ q := fun e => h (e ▸ hi)
    rw [if_neg hne]

namespace Laurent

noncomputable def plainLabelWeight (τ : ℝ) {n : ℕ} (k : Fin n → ℤ) (d : ℕ) (i : Fin n) : ℝ :=
  |(k i : ℝ)|^(labelExponent τ d)

theorem plainLabelWeight_nonneg (τ : ℝ) {n : ℕ} (k : Fin n → ℤ) (d : ℕ) (i : Fin n) :
    0 ≤ plainLabelWeight τ k d i := Real.rpow_nonneg (abs_nonneg _) _

theorem plainLabelWeight_mask_raise (τ : ℝ) {n : ℕ} (k : Fin n → ℤ) (hk : ∀ i, k i ≠ 0)
    {p d : ℕ} (hpd : p<d) (S : Mask n) :
    S.productWeight (plainLabelWeight τ k p) * (S.inputProduct k : ℝ) ≤
      S.productWeight (plainLabelWeight τ k d) := by
  have he (d : ℕ) : kernelLabelWeight τ 1 k d = plainLabelWeight τ k d := by
    funext i
    simp only [kernelLabelWeight,inv_one,one_pow,one_mul,plainLabelWeight]
  simpa only [he] using kernelLabelWeight_mask_raise τ 1 k hk hpd S
theorem FormalSolution.old_rows_mask_payment {z : ℂˣ} {a : ℂ} {n : ℕ} {k : Fin n → ℤ}
    (hrot : ∀ j : ℤ, j ≠ 0 → (↑(z^j) : ℂ) ≠ 1) (u : FormalSolution z a n k)
    (hk : ∀ i, k i ≠ 0) (B : ℝ)
    (w : Fin n → ℝ)
    (hsmall : ∀ S : Mask n, ∀ j,
       ‖S.coefficient (u.u.coeff j)‖ * (S.inputProduct k : ℝ) ≤ B*S.productWeight w) :
    WeightedRows w B u.u ∧ WeightedRows w (‖a‖*n*B) (derivative (embedScalar n a) u.u) := by
  have hi (S : Mask n) : (1 : ℝ) ≤ (S.inputProduct k : ℝ) := by
    exact_mod_cast (show 1 ≤ S.inputProduct k by have := S.inputProduct_pos k hk; omega)
  constructor
  · intro S j
    exact (le_mul_of_one_le_right (norm_nonneg _) (hi S)).trans (hsmall S j)
  · intro S j
    have hh := (u.hasMomentum hrot).derivative_row_norm hk a S j
    have hqty : (S.weight : ℝ) ≤ n := by exact_mod_cast S.weight_le
    calc
      _ ≤ (‖a‖*(S.weight : ℝ))*(‖S.coefficient (u.u.coeff j)‖ * (S.inputProduct k : ℝ)) :=
        hh.trans_eq (by ring)
      _ ≤ (‖a‖*(n : ℝ))*(B*S.productWeight w) := by
        apply mul_le_mul _ (hsmall S j) _ (by positivity)
        · exact mul_le_mul_of_nonneg_left hqty (norm_nonneg _)
        · exact mul_nonneg (norm_nonneg _) (zero_le_one.trans (hi S))
      _ = _ := by ring

end Laurent
end KAM.I.Coeff
