import KAM.III.SignedAbel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Exact finite translation and correlation identities for averaging
cell sums over the near-return shifts. -/
noncomputable section
namespace KAM.III
open Finset
open scoped ComplexConjugate

def shiftEmbedding (d : ℤ) : ℤ ↪ ℤ :=
  ⟨fun i => i-d, fun i j h => by change i-d=j-d at h; omega⟩

def cellCorrelation (a : ℤ → ℂ) (S : Finset ℤ) (d : ℤ) : ℂ :=
  ∑ j ∈ S, a (j+d)*conj (a j)

private theorem shift_mem (S : Finset ℤ) (i d : ℤ) :
    i ∈ S.map (shiftEmbedding d) ↔ i+d ∈ S := by
  constructor
  · rintro hi
    obtain ⟨j,hj,hij⟩ := mem_map.mp hi
    change j-d=i at hij
    rwa [← hij,sub_add_cancel]
  · intro hi
    exact mem_map.mpr ⟨i+d,hi,by change i+d-d=i; exact add_sub_cancel_right _ _⟩

theorem sum_shifted_cells {a : ℤ → ℂ} {S T : Finset ℤ} (d : ℤ)
    (ha : ∀ i ∉ S, a i = 0) (hT : S.map (shiftEmbedding d) ⊆ T) :
    ∑ i ∈ T, a (i+d) = ∑ i ∈ S, a i := by
  rw [← sum_subset hT (fun i _ hi => ha _ ((not_congr (shift_mem S i d)).mp hi))]
  rw [sum_map]
  apply sum_congr rfl
  intro i _
  change a (i-d+d)=a i
  rw [sub_add_cancel]

theorem sum_shifted_correlation {a : ℤ → ℂ} {S T : Finset ℤ} (d d' : ℤ)
    (ha : ∀ i ∉ S, a i = 0) (hT : S.map (shiftEmbedding d') ⊆ T) :
    ∑ i ∈ T, a (i+d)*conj (a (i+d')) = cellCorrelation a S (d-d') := by
  rw [← sum_subset hT (fun i _ hi => by
    rw [ha _ ((not_congr (shift_mem S i d')).mp hi),map_zero,mul_zero])]
  unfold cellCorrelation
  rw [sum_map]
  apply sum_congr rfl
  intro i _
  change a (i-d'+d)*conj (a (i-d'+d')) = _
  rw [sub_add_cancel,show i-d'+d=i+(d-d') by omega]

private theorem norm_sum_sq_le_card_mul_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖∑ i ∈ s, a i‖^2 ≤ (s.card:ℝ)*(∑ i ∈ s, ‖a i‖^2) := by
  have hn := norm_sum_le s a
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖a i‖)
  simpa using h

theorem shifted_cells_cauchy {ι : Type*} {a : ℤ → ℂ} {S T : Finset ℤ}
    (J : ι → ℤ) (I : Finset ι) (ha : ∀ i ∉ S, a i = 0)
    (hT : ∀ k ∈ I, S.map (shiftEmbedding (J k)) ⊆ T) :
    (I.card:ℝ)^2*‖∑ j ∈ S, a j‖^2 ≤
      (T.card:ℝ)*(∑ k ∈ I, ∑ l ∈ I, ‖cellCorrelation a S (J k-J l)‖) := by
  let b := fun i => ∑ k ∈ I, a (i+J k)
  have hsum : ∑ i ∈ T, b i = (I.card:ℂ)*(∑ j ∈ S, a j) := by
    unfold b
    rw [sum_comm]
    rw [show (∑ k ∈ I, ∑ i ∈ T, a (i+J k)) = ∑ _ ∈ I, ∑ j ∈ S, a j from
      sum_congr rfl (fun k hk => sum_shifted_cells (J k) ha (hT k hk))]
    simp [nsmul_eq_mul]
  have hsq : ‖∑ i ∈ T, b i‖^2 = (I.card:ℝ)^2*‖∑ j ∈ S, a j‖^2 := by
    rw [hsum,norm_mul,norm_natCast,mul_pow]
  have hdiag (i : ℤ) : ‖b i‖^2 =
      ∑ k ∈ I, ∑ l ∈ I, (a (i+J k)*conj (a (i+J l))).re := by
    have h : (b i*conj (b i)).re = ‖b i‖^2 := by rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    rw [← h]
    unfold b
    rw [map_sum]
    simp only [sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm]
  rw [← hsq]
  refine (norm_sum_sq_le_card_mul_sum T b).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  simp_rw [hdiag]
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  rw [sum_comm]
  refine sum_le_sum fun l hl => ?_
  rw [← Complex.re_sum,sum_shifted_correlation (J k) (J l) ha (hT l hl)]
  exact Complex.re_le_norm _

end KAM.III

