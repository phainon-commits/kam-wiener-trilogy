import KAM.III.SignedGridCount
import KAM.III.SignedSparseReturn

noncomputable section
namespace KAM.III
open Finset
open scoped ComplexConjugate

theorem signed_second_average {a : ℤ → ℂ} {s : Finset ℤ} {N : ℕ} {U X₀ l r width C : ℝ}
    (hU : 0 < U) (hN : 0 < N) (hlr : l ≤ r) (hw : 0 ≤ width) (hC : 0 ≤ C)
    (J : ℕ → ℤ)
    (ha : ∀ i ∉ s, a i=0) (ha₁ : ∀ i ∈ s, ‖a i‖ ≤ 1)
    (hs : ∀ i ∈ s, (i:ℝ)/U+X₀ ∈ Set.Icc l r)
    (hJ : ∀ i < N, |(J i:ℝ)|/U ≤ width)
    (hc : ∀ i < N, ∀ j < N, i ≠ j →
      ‖cellCorrelation a s (J i-J j)‖/U ≤ C*(cellDistance i j:ℝ)⁻¹) :
    (‖∑ i ∈ s, a i‖/U)^2 ≤
      (r-l+2*width+1/U)*((r-l+1/U)+2*C*cellHarmonic N)/(N:ℝ) := by
  classical
  let T := (range N).biUnion fun n => s.map (shiftEmbedding (J n))
  have hsub (i : ℕ) (hi : i < N) : s.map (shiftEmbedding (J i)) ⊆ T :=
    fun x hx => mem_biUnion.mpr ⟨i,mem_range.mpr hi,hx⟩
  have hloc {i j : ℤ} (hi : i ∈ s) (hj : j ∈ s) : |(i:ℝ)-j| ≤ U*(r-l) := by
    have hi' := hs i hi
    have hj' := hs j hj
    have H : |(i:ℝ)/U-(j:ℝ)/U| ≤ r-l := abs_le.mpr (by
      constructor <;> linarith [hi'.1,hi'.2,hj'.1,hj'.2])
    rwa [← sub_div,abs_div,abs_of_pos hU,div_le_iff₀ hU,mul_comm] at H
  have hsnum := integer_grid_card (s := s) (show 0 ≤ U*(r-l) by positivity) (fun i hi j hj => hloc hi hj)
  have hT : (T.card:ℝ) ≤ U*(r-l+2*width)+1 := by
    apply integer_grid_card (by positivity)
    intro i hi j hj
    obtain ⟨k,hk,hik⟩ := mem_biUnion.mp hi
    obtain ⟨p,hp,hip⟩ := mem_map.mp hik
    obtain ⟨d,hd,hjd⟩ := mem_biUnion.mp hj
    obtain ⟨q,hq,hjq⟩ := mem_map.mp hjd
    change p-J k=i at hip
    change q-J d=j at hjq
    rw [← hip,← hjq,Int.cast_sub,Int.cast_sub]
    have he : (p:ℝ)-(J k:ℝ)-((q:ℝ)-(J d:ℝ)) = (p-q:ℝ)+((J d:ℝ)-(J k:ℝ)) := by ring
    rw [he]
    have H := abs_add_le ((p:ℝ)-q) ((J d:ℝ)-(J k:ℝ))
    have H' := abs_sub (J d:ℝ) (J k:ℝ)
    have h₁ := (div_le_iff₀ hU).mp (hJ k (mem_range.mp hk))
    have h₂ := (div_le_iff₀ hU).mp (hJ d (mem_range.mp hd))
    linarith [hloc hp hq]
  have hd : ‖cellCorrelation a s 0‖ ≤ U*(r-l)+1 := by
    refine (norm_sum_le _ _).trans (le_trans ?_ hsnum)
    have H (i : ℤ) (hi : i ∈ s) : ‖a (i+0)*conj (a i)‖ ≤ 1 := by
      rw [add_zero,norm_mul,Complex.norm_conj]
      exact (mul_le_mul (ha₁ i hi) (ha₁ i hi) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    simpa only [sum_const,nsmul_eq_mul,mul_one] using (sum_le_sum H)
  have hcorr (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N) (hij : i ≠ j) :
      ‖cellCorrelation a s (J i-J j)‖ ≤ (U*C)*(cellDistance i j:ℝ)⁻¹ := by
    exact ((div_le_iff₀ hU).mp (hc i hi j hj hij)).trans_eq (by ring)
  have H := shifted_cells_by_distance J ha hsub (mul_nonneg hU.le hC) hd hcorr
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hYet : 0 ≤ U*(r-l)+1+2*(U*C)*cellHarmonic N :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (cellHarmonic_nonneg _))
  have H' := H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT hN'.le) hYet)
  have H'' := div_le_div_of_nonneg_right H' (show 0 ≤ (N:ℝ)^2*U^2 by positivity)
  refine (le_of_eq ?_).trans (H''.trans_eq ?_)
  · rw [div_pow]
    field_simp [hN'.ne',hU.ne']
  · field_simp [hN'.ne',hU.ne']
end KAM.III
