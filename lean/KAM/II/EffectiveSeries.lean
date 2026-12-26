import KAM.II.EffectiveTaylor

/-! Arithmetic exponential truncation with a quantitative Wiener error. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Strip

variable {ρ : ℝ} {v : Strip.Seq}

theorem finite_sum {ι : Type*} (S : Finset ι) (f : ι → Strip.Seq)
    (hm : ∀ i, Mem ρ (f i)) :
    Mem ρ (∑ i ∈ S, f i) ∧ size ρ (∑ i ∈ S, f i) ≤ ∑ i ∈ S, size ρ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mem_zero,size_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    have he := (hm a).add ih.1
    exact ⟨he.1,he.2.trans (add_le_add le_rfl ih.2)⟩

def short (v : Strip.Seq) (n : ℕ) := ∑ j ∈ Finset.range n, expTerm v j

theorem short_mem (hp : 0 ≤ ρ) (hv : Mem ρ v) (n : ℕ) :
    Mem ρ (short v n) :=
  (finite_sum _ _ (hv.exp_majorant hp).1).1

theorem short_error (hp : 0 ≤ ρ) (hv : Mem ρ v) (n : ℕ) :
    size ρ (short v n - expSeq v) ≤ (1/2:ℝ)^n * Real.exp (2*size ρ v) := by
  obtain ⟨hm,hs,_⟩ := hv.exp_majorant hp
  let f := fun j : ℕ => expTerm v (j+n)
  have h₁ : Summable (fun j => size ρ (f j)) := (summable_nat_add_iff n).mpr hs
  have he : expSeq v = short v n + series f := by
    funext k
    rw [Pi.add_apply,short,Finset.sum_apply,expSeq,series,series]
    exact ((series_columns hm hs k).of_norm.sum_add_tsum_nat_add n).symm
  rw [he,sub_add_cancel_left,size_neg]
  let a := fun k : ℕ => (2*size ρ v)^k / (k.factorial:ℝ)
  have ha : HasSum a (Real.exp (2*size ρ v)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hb : Summable (fun j => a (j+n)) := (summable_nat_add_iff n).mpr ha.summable
  have hv₀ := size_nonneg ρ v
  have ht : (∑' j, a (j+n)) ≤ Real.exp (2*size ρ v) := by
    rw [← ha.tsum_eq,← ha.summable.sum_add_tsum_nat_add n]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => by unfold a; positivity))
  have hu (j : ℕ) : size ρ (f j) ≤ (1/2:ℝ)^n * a (j+n) := by
    have h := ((hv.power_bound hp (j+n)).1.scale ((↑(j+n).factorial:ℂ)⁻¹)).2
    rw [norm_inv,Complex.norm_natCast,inv_mul_eq_div] at h
    unfold f expTerm a
    rw [h,mul_pow,← mul_div_assoc,← mul_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (hv.power_bound hp _).2.trans
    apply le_mul_of_one_le_left (by positivity)
    rw [one_div,inv_pow,inv_mul_eq_div,one_le_div (by positivity : (0:ℝ) < 2^n)]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hh := h₁.tsum_le_tsum hu (hb.mul_left ((1/2:ℝ)^n))
  rw [tsum_mul_left] at hh
  exact (series_bound (fun j => hm (j+n)) h₁).2.trans
    (hh.trans (mul_le_mul_of_nonneg_left ht (by positivity)))

end KAM.II.Effective
