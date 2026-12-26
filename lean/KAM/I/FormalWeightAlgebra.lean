import KAM.I.FormalOffset
import KAM.I.FormalFourierDegree

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

theorem WeightedRows.sum {ι : Type*} (I : Finset ι) (w : Fin n → ℝ)
    (C : ι → ℝ) (f : ι → Modes (Jet ℂ n)) (h : ∀ i ∈ I, WeightedRows w (C i) (f i)) :
    WeightedRows w (∑ i ∈ I, C i) (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro S j
    simp only [Finset.sum_empty,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,
      Mask.coefficient_zero,norm_zero,zero_mul,le_refl]
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem WeightedRows.mono {w : Fin n → ℝ} {C D : ℝ} {f : Modes (Jet ℂ n)}
    (hf : WeightedRows w C f) (hw : ∀ i, 0 ≤ w i) (h : C ≤ D) :
    WeightedRows w D f := by
  intro S j
  exact (hf S j).trans (mul_le_mul_of_nonneg_right h (S.productWeight_nonneg w hw))


theorem _root_.KAM.I.Coeff.Mask.productWeight_none (n : ℕ) (w : Fin n → ℝ) :
    (Mask.none n).productWeight w=1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [Mask.none,Mask.productWeight] using ih (fun i => w i.castSucc)

theorem weightedRows_scalar (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (a : ℂ) :
    WeightedRows w ‖a‖ (algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) (embedScalar n a)) := by
  intro S j
  rw [scalar_single,AddMonoidAlgebra.coeff_single]
  by_cases hj : j=0
  · subst j
    rw [Finsupp.single_eq_same,S.coefficient_embed]
    by_cases hb : S.weight=0
    · rw [if_pos hb,Mask.weight_eq_zero S hb,Mask.productWeight_none,mul_one]
    · rw [if_neg hb,norm_zero]
      exact mul_nonneg (norm_nonneg _) (S.productWeight_nonneg w hw)
  · rw [Finsupp.single_eq_of_ne hj,S.coefficient_zero,norm_zero]
    exact mul_nonneg (norm_nonneg _) (S.productWeight_nonneg w hw)

theorem weightedRows_one (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    WeightedRows w 1 1 := by
  simpa only [map_one,norm_one] using weightedRows_scalar w hw 1

theorem WeightedRows.pow {k : Fin n → ℤ} {w : Fin n → ℝ} {B : ℝ}
    {f : Modes (Jet ℂ n)} (hg : HasMomentum k f) (hw : ∀ i, 0 ≤ w i)
    (hB : 0 ≤ B) (hf : WeightedRows w B f) (p : ℕ) :
    WeightedRows w ((2^(2*n)*B)^p) (f^p) := by
  let L : ℝ := 2^(2*n)
  have hp : 0 ≤ L*B := mul_nonneg (by dsimp [L]; positivity) hB
  induction p with
  | zero => simpa only [pow_zero] using weightedRows_one w hw
  | succ p ih =>
    rw [pow_succ]
    have ht := ih.mul (hg.pow p) hw (pow_nonneg hp _) hB hf
    have he : L*(L*B)^p*B = (L*B)^p*(L*B) := by ring
    rw [he] at ht
    exact ht

end KAM.I.Coeff.Laurent

