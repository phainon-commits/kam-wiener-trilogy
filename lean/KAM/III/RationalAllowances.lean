import KAM.III.RationalSelectionBounds
import KAM.III.SignedSeparated

noncomputable section
namespace KAM.III
open Finset

theorem rational_ordered_length {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    {l r : ℝ} (hlr : l ≤ r) (ha : ∀ i ∈ S, l ≤ a i) (hb : ∀ i ∈ S, a i ≤ b i)
    (hr : ∀ i ∈ S, b i ≤ r)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    ∑ i ∈ S, (b i-a i) ≤ r-l := by
  classical
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    by_cases he : S.Nonempty
    · let e := (S.image a).max' (he.image _)
      obtain ⟨i,hi,hiE⟩ := mem_image.mp ((S.image a).max'_mem (he.image _))
      change a i=e at hiE
      let T := S.erase i
      have hT : T ⊆ S := erase_subset i S
      by_cases hz : a i=b i
      · have H := ih T (erase_ssubset hi) hlr (fun j hj => ha j (hT hj))
          (fun j hj => hb j (hT hj)) (fun j hj => hr j (hT hj))
          (fun j hj k hk hne => hs j (hT hj) k (hT hk) hne)
        rw [← sum_erase_add S _ hi,hz,sub_self,add_zero]
        exact H
      · have hright (j : ι) (hj : j ∈ T) : b j ≤ a i := by
          rcases hs j (hT hj) i hi (mem_erase.mp hj).1 with H|H
          · exact H
          · have hE : a j ≤ e := (S.image a).le_max' _ (mem_image.mpr ⟨j,hT hj,rfl⟩)
            rw [← hiE] at hE
            exact (hz (le_antisymm (hb i hi) (H.trans hE))).elim
        have h := ih T (erase_ssubset hi) (ha i hi) (fun j hj => ha j (hT hj))
          (fun j hj => hb j (hT hj)) hright (fun j hj k hk hne => hs j (hT hj) k (hT hk) hne)
        rw [← sum_erase_add S _ hi]
        linarith only [h,hr i hi]
    · rw [Finset.not_nonempty_iff_eq_empty.mp he,sum_empty]
      exact sub_nonneg.mpr hlr

def rationalAllowance {ι : Type*} (S : Finset ι) (label : ι → ℚ)
    (a b : ι → ℝ) (P v : ℝ) (q : ℚ) : ℝ :=
  ∑ i ∈ S.filter (fun i => label i=q), (b i-a i+P^(-v))

theorem rational_allowances_sum {ι : Type*} (S : Finset ι) (label : ι → ℚ) (a b : ι → ℝ)
    {P v C : ℝ} (hP : 1 ≤ P) (_hC : 0 ≤ C)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, a i ≤ b i) (hr : ∀ i ∈ S, b i ≤ 1)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (hN : (S.card:ℝ) ≤ C*P^v) :
    (∑ q ∈ S.image label, rationalAllowance S label a b P v q) ≤ 1+C := by
  have hlen := rational_ordered_length S a b (l := 0) (r := 1) zero_le_one ha hb hr hs
  have hpsum : P^v*P^(-v)=1 := by rw [← Real.rpow_add (zero_lt_one.trans_le hP),add_neg_cancel,Real.rpow_zero]
  have H := sum_fiberwise_of_maps_to (g := label) (t := S.image label)
    (fun i hi => mem_image_of_mem _ hi) (fun i => b i-a i+P^(-v))
  change (∑ q ∈ S.image label, rationalAllowance S label a b P v q) =
    ∑ i ∈ S, (b i-a i+P^(-v)) at H
  rw [H,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hA : (S.card:ℝ)*P^(-v) ≤ C := by
    refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans_eq ?_
    rw [mul_assoc,hpsum,mul_one]
  linarith

theorem rational_allowance_nonneg {ι : Type*} {S : Finset ι} {label : ι → ℚ} {a b : ι → ℝ}
    {P v : ℝ} (hP : 1 ≤ P) (hb : ∀ i ∈ S, a i ≤ b i) (q : ℚ) :
    0 ≤ rationalAllowance S label a b P v q := by
  unfold rationalAllowance
  exact sum_nonneg fun i hi => add_nonneg (sub_nonneg.mpr (hb i (mem_filter.mp hi).1))
    (Real.rpow_nonneg (zero_le_one.trans hP) _)

end KAM.III