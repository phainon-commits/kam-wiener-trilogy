import KAM.II.TransferMiddle

/-! Centering and the outer slope produce an error of relative order
of the slope. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω J M C ρ : ℝ} {P Q L : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ}

def fullCost (C J : ℝ) := 6*remainderFactor C J + 5*front C

theorem remainderFactor_pos (hc : 0 < C) (hj : 0 < J) : 0 < remainderFactor C J := by
  have hf := front_pos hc
  have hb := back_pos hj
  unfold remainderFactor
  positivity

theorem fullCost_pos (hc : 0 < C) (hj : 0 < J) : 0 < fullCost C J := by
  have hf := front_pos hc
  have hb := remainderFactor_pos hc hj
  unfold fullCost
  positivity

theorem combine_full {T V S R : ℝ} (ht' : T ≤ 1) (hs : T*S ≤ V) (hv : 0 ≤ V)
    (hc : 0 < C) (hj : 0 < J) :
    5*T*(remainderFactor C J * V * R^2 + front C * R^2 * S) +
      remainderFactor C J * V * R^2 ≤ fullCost C J * V * R^2 := by
  have he := mul_le_mul_of_nonneg_right ht'
    (mul_nonneg (mul_nonneg (remainderFactor_pos hc hj).le hv) (sq_nonneg R))
  have hf := mul_le_mul_of_nonneg_left hs (mul_nonneg (front_pos hc).le (sq_nonneg R))
  unfold fullCost
  linarith only [he,hf]

namespace Frame
variable (h : Frame ω P Q L J M C F B d)
include h

theorem centered_error {T : ℝ} (ht : 0 ≤ T) (ht' : T ≤ 1)
    (hb : Total (thin L) P 4 b) (hn : 1/2 ≤ ‖b 0‖)
    (he : Total (thin L) P (16*T) (b-unit)) (hg : Mem (thin L) B) (fine : Bool)
    (hu : Mem (tiny L) (D u)) (hd : size (tiny L) (D u) ≤ 1/16)
    (hv : size (tiny L) (D u) ≤ T) :
    let x := centeredProduct (Newton.slope u) (middle ω b B) - diagonal ω P L B fine
    Mem (tiny L) x ∧ size (tiny L) x ≤
      fullCost C J * remainder T fine P Q L F M * (centralScale P Q L)^2 := by
  obtain ⟨ha,ha'⟩ := h.middle_error ht ht' hb hn he hg fine
  obtain ⟨hk,hk'⟩ := h.diagonal_bound fine
  obtain ⟨hm,hm'⟩ := ha.add hk
  rw [sub_add_cancel] at hm hm'
  have hz : middle ω b B 0 = 0 := inverse_zero _ _ _
  obtain ⟨hx,hx'⟩ := center_error (tiny_pos h.l).le hu hd hm hz
  obtain ⟨hy,hy'⟩ := hx.add ha
  rw [sub_add_sub_cancel] at hy hy'
  have hs := (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 5))
  have ht₁ := hx'.trans (mul_le_mul hs (hm'.trans (add_le_add ha' hk')) (size_nonneg _ _)
    (by positivity))
  have hc := residue_positive h.realmem h.res
  have ht₂ : T*focus fine P L F M ≤ remainder T fine P Q L F M := by
    unfold remainder
    linarith [spill_nn hc fine Q L]
  refine ⟨hy,(hy'.trans (add_le_add ht₁ ha')).trans ?_⟩
  exact combine_full ht' ht₂ (zero_le_one.trans (remainder_ge hc ht fine P Q L F)) h.hc h.hj

end Frame
end KAM.II.Transfer
