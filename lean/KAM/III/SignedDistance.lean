import KAM.III.SignedAverage
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Distribution by distance for the second near-return average. The
dyadic estimate in the paper can be summed directly as a harmonic sum. -/
noncomputable section
namespace KAM.III
open Finset

def cellDistance (i j : ℕ) : ℕ := i-j+(j-i)

theorem cellDistance_sub_left {i j : ℕ} (h : j ≤ i) : cellDistance i j = i-j := by
  unfold cellDistance
  omega

theorem cellDistance_sub_right {i j : ℕ} (h : i ≤ j) : cellDistance i j = j-i := by
  unfold cellDistance
  omega

def cellHarmonic (n : ℕ) : ℝ := ∑ d ∈ range n, (d:ℝ)⁻¹

theorem cellHarmonic_nonneg (n : ℕ) : 0 ≤ cellHarmonic n :=
  sum_nonneg (fun _ _ => by positivity)

theorem cellHarmonic_le (n : ℕ) : cellHarmonic n ≤ 2*Real.log n := by
  induction n with
  | zero => simp [cellHarmonic]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n; simp [cellHarmonic]
    have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn₁ : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    have hq := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/((n:ℝ)+1) by positivity)
    rw [Real.log_div hn₀.ne' (by positivity)] at hq
    have hq' : ((n:ℝ)+1)⁻¹ ≤ Real.log ((n:ℝ)+1)-Real.log n := by
      have he : (n:ℝ)/((n:ℝ)+1)-1 = -((n:ℝ)+1)⁻¹ := by field_simp; ring
      linarith [he ▸ hq]
    have hinv : (n:ℝ)⁻¹ ≤ 2*((n:ℝ)+1)⁻¹ := by
      rw [inv_eq_one_div,inv_eq_one_div]
      apply (div_le_iff₀ hn₀).2
      rw [show 2*(1/((n:ℝ)+1))*(n:ℝ)=2*(n:ℝ)/((n:ℝ)+1) by ring]
      apply (le_div_iff₀ (show 0 < (n:ℝ)+1 by positivity)).2
      nlinarith
    rw [cellHarmonic,sum_range_succ,Nat.cast_succ]
    change cellHarmonic n+(n:ℝ)⁻¹ ≤ _
    linarith

theorem inverse_distance_row (N k : ℕ) (hk : k < N) :
    (∑ l ∈ range N, (cellDistance k l:ℝ)⁻¹) ≤ 2*cellHarmonic N := by
  classical
  rw [← sum_filter_add_sum_filter_not (range N) (fun l => l < k)]
  have hleft : ∑ l ∈ (range N).filter (· < k), (cellDistance k l:ℝ)⁻¹ ≤ cellHarmonic N := by
    let s := (range N).filter (· < k)
    have hi : ∀ x ∈ s, ∀ y ∈ s, cellDistance k x = cellDistance k y → x = y := by
      intro x hx y hy he
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      rw [cellDistance_sub_left hx'.le,cellDistance_sub_left hy'.le] at he
      omega
    have hs : s.image (cellDistance k) ⊆ range N := by
      intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      rw [mem_range,cellDistance_sub_left (mem_filter.mp hx).2.le]
      omega
    have he : (∑ d ∈ s.image (cellDistance k), (d:ℝ)⁻¹) =
        ∑ d ∈ s, (cellDistance k d:ℝ)⁻¹ := sum_image hi
    change (∑ d ∈ s, (cellDistance k d:ℝ)⁻¹) ≤ _
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  have hright : ∑ l ∈ (range N).filter (fun l => ¬ l < k), (cellDistance k l:ℝ)⁻¹ ≤ cellHarmonic N := by
    let s := (range N).filter (fun l => ¬ l < k)
    have hi : ∀ x ∈ s, ∀ y ∈ s, cellDistance k x = cellDistance k y → x = y := by
      intro x hx y hy he
      have hx' := le_of_not_gt (mem_filter.mp hx).2
      have hy' := le_of_not_gt (mem_filter.mp hy).2
      rw [cellDistance_sub_right hx',cellDistance_sub_right hy'] at he
      omega
    have hs : s.image (cellDistance k) ⊆ range N := by
      intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      rw [mem_range,cellDistance_sub_right (le_of_not_gt (mem_filter.mp hx).2)]
      exact (Nat.sub_le x k).trans_lt (mem_range.mp (mem_filter.mp hx).1)
    have he : (∑ d ∈ s.image (cellDistance k), (d:ℝ)⁻¹) =
        ∑ d ∈ s, (cellDistance k d:ℝ)⁻¹ := sum_image hi
    change (∑ d ∈ s, (cellDistance k d:ℝ)⁻¹) ≤ _
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  exact (add_le_add hleft hright).trans_eq (by ring)

theorem shifted_cells_by_distance {a : ℤ → ℂ} {S T : Finset ℤ}
    {N : ℕ} (J : ℕ → ℤ) (ha : ∀ i ∉ S, a i = 0)
    (hT : ∀ k < N, S.map (shiftEmbedding (J k)) ⊆ T)
    {D E : ℝ} (hE : 0 ≤ E) (hdiag : ‖cellCorrelation a S 0‖ ≤ D)
    (hCorr : ∀ k < N, ∀ l < N, k ≠ l →
      ‖cellCorrelation a S (J k-J l)‖ ≤ E*(cellDistance k l:ℝ)⁻¹) :
    (N:ℝ)^2*‖∑ j ∈ S, a j‖^2 ≤ (T.card:ℝ)*N*(D+2*E*cellHarmonic N) := by
  have hrow (k : ℕ) (hk : k ∈ range N) :
      ∑ l ∈ range N, ‖cellCorrelation a S (J k-J l)‖ ≤ D+2*E*cellHarmonic N := by
    have hterm (l : ℕ) (hl : l ∈ range N) :
        ‖cellCorrelation a S (J k-J l)‖ ≤ (if l=k then D else 0)+E*(cellDistance k l:ℝ)⁻¹ := by
      by_cases hkl : l=k
      · subst l
        simpa [cellDistance] using hdiag
      · simpa [hkl] using hCorr k (mem_range.mp hk) l (mem_range.mp hl) (Ne.symm hkl)
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib,← mul_sum,Finset.sum_ite_eq',if_pos hk]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left
      (inverse_distance_row N k (mem_range.mp hk)) hE) D).trans_eq (by ring)
  have ht := shifted_cells_cauchy J (range N) ha (fun k hk => hT k (mem_range.mp hk))
  rw [card_range] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left (sum_le_sum hrow) (Nat.cast_nonneg _)) |>.trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end KAM.III


