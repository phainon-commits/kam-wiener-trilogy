import KAM.II.TransferResidue

/-! Products of translated residue costs. The mixed term loses only
one power of the exceptional residue weight. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip
variable {ω M C : ℝ} {P Q L : ℕ} {F : Strip.Seq} {d : ℤ → ℝ}


theorem product_sum {Y Z : ℝ} (hy : 0 < Y) (hz : 0 < Z)
    (s : Finset ℤ) (f g t : ℤ → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hf : ∑ i ∈ s, (f i)^2 * t i ≤ Y^2 * M)
    (hg : ∑ i ∈ s, (g i)^2 * t i ≤ Z^2 * M) :
    ∑ i ∈ s, f i * g i * t i ≤ Y * Z * M := by
  have hc := Finset.sum_le_sum (s := s) (fun i _ =>
    show 2*Y*Z*(f i*g i*t i) ≤ Z^2*(f i^2*t i) + Y^2*(g i^2*t i) by
      linarith [mul_nonneg (sq_nonneg (Z*f i - Y*g i)) (ht i)])
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at hc
  apply le_of_mul_le_mul_left _ (show 0 < 2*Y*Z by positivity)
  linarith only [hc,mul_le_mul_of_nonneg_left hf (sq_nonneg Z),
    mul_le_mul_of_nonneg_left hg (sq_nonneg Y)]

def centralScale (P Q L : ℕ) := (P:ℝ)*Q/L

theorem centralScale_pos (hp : 0 < P) (hq : 0 < Q) (hl : 0 < L) :
    0 < centralScale P Q L := by unfold centralScale; positivity
theorem total_square (hp : 0 < P) (h : ResidueCost ω P Q L C d)
    (hf : Mem 0 F) (hm : ResidueBound P F M) (s : Finset ℤ) (j : ℤ) :
    ∑ i ∈ s, d (i+j)^2 * ‖F i‖ ≤ (centralScale P Q L)^2 * (C*M) := by
  have hv := mul_le_mul_of_nonneg_right h.total (residue_positive hf hm)
  exact ((residue_weight hp hf hm h.period s j).trans hv).trans_eq
    (by unfold centralScale; ring)

theorem small_square (hp : 0 < P) (h : ResidueCost ω P Q L C d)
    (hf : Mem 0 F) (hm : ResidueBound P F M) (s : Finset ℤ) (j : ℤ) :
    ∑ i ∈ s, otherResidue P d (i+j)^2 * ‖F i‖ ≤ (P:ℝ)^2 * (C*M) := by
  have hv := mul_le_mul_of_nonneg_right (other_sum h) (residue_positive hf hm)
  exact ((residue_weight hp hf hm (other_period h) s j).trans hv).trans_eq (by ring)

theorem pair_cost (hp : 0 < P) (hq : 0 < Q) (hl : 0 < L) (h : ResidueCost ω P Q L C d)
    (hf : Mem 0 F) (hm : ResidueBound P F M) (s : Finset ℤ) (j : ℤ) :
    ∑ i ∈ s, d i*d (i+j)*‖F i‖ ≤ (centralScale P Q L)^2 * (C*M) := by
  rw [sq]
  have hc := centralScale_pos hp hq hl
  apply product_sum hc hc s d (fun i => d (i+j)) (fun i => ‖F i‖) (fun i => norm_nonneg _)
  · simpa only [add_zero] using total_square hp h hf hm s 0
  exact total_square hp h hf hm s j

theorem row_cost (hp : 0 < P) (h : ResidueCost ω P Q L C d) (i : ℤ) :
    d i ^ 2 ≤ C * (centralScale P Q L)^2 := by
  let j := i % (P:ℤ)
  have hn : 0 ≤ j := Int.emod_nonneg _ (by positivity)
  have hj : j < P := Int.emod_lt_of_pos _ (by positivity)
  have he : (j.toNat:ℤ) = j := Int.toNat_of_nonneg hn
  have hh : j.toNat ∈ Finset.range P := Finset.mem_range.mpr (by omega)
  apply le_trans _ h.total
  refine le_trans ?_ (Finset.single_le_sum (f := fun n : ℕ => d n ^ 2)
    (fun _ _ => sq_nonneg _) hh)
  rw [he,show d j = d i from h.period _]

theorem row_product (hp : 0 < P) (h : ResidueCost ω P Q L C d) (i j : ℤ) :
    d i * d j ≤ C * (centralScale P Q L)^2 := by
  linarith [row_cost hp h i,row_cost hp h j,sq_nonneg (d i-d j)]

theorem nonzero_cost (hp : 0 < P) (hq : 0 < Q) (hl : 0 < L)
    (h : ResidueCost ω P Q L C d) (hf : Mem 0 F) (hm : ResidueBound P F M)
    (s : Finset ℤ) (j : ℤ) :
    ∑ i ∈ s, otherResidue P d i*d (i+j)*‖F i‖ ≤
      (P:ℝ)*centralScale P Q L * (C*M) := by
  apply product_sum (by positivity) (centralScale_pos hp hq hl)
    s (otherResidue P d) (fun i => d (i+j)) (fun i => ‖F i‖) (fun i => norm_nonneg _)
  · simpa only [add_zero] using small_square hp h hf hm s 0
  exact total_square hp h hf hm s j

end KAM.II.Transfer
