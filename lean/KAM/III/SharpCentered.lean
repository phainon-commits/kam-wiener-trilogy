import KAM.III.SharpMiddle
import KAM.II.TransferResponse

/-! Sharp error including both normalizations and the outer multiplier. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable (h : Frame ω P Q L J M C F B d)
include h

theorem centered_sharp (htail : SmallTail P L B T) (ht : 0 ≤ T) (ht' : T ≤ 1)
    (hb : Total (thin L) P 4 b) (hn : 1/2 ≤ ‖b 0‖)
    (he : Total (thin L) P (16*T) (b-unit)) (hg : Mem (thin L) B) (fine : Bool)
    (hu : Mem (tiny L) (D u)) (hd : size (tiny L) (D u) ≤ 1/16)
    (hv : size (tiny L) (D u) ≤ T) :
    let x := centeredProduct (Newton.slope u) (middle ω b B) - diagonal ω P L B fine
    Mem (tiny L) x ∧ size (tiny L) x ≤
      fullCost C (2*J) * (T+T*focus fine P L F M+spill fine Q L M) * (centralScale P Q L)^2 := by
  obtain ⟨ha,ha'⟩ := middle_sharp h htail ht ht' hb hn he hg fine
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
  have ht₂ : T*focus fine P L F M ≤ (T+T*focus fine P L F M+spill fine Q L M) := by
    linarith [spill_nn hc fine Q L]
  refine ⟨hy,(hy'.trans (add_le_add ht₁ ha')).trans ?_⟩
  exact combine_full ht' ht₂ (add_nonneg (add_nonneg ht
    (mul_nonneg ht (focus_nn hc _ _ _ _))) (spill_nn hc _ _ _)) h.hc
    (mul_pos (by norm_num) h.hj)


end KAM.III.Sharp
