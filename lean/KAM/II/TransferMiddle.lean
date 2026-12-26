import KAM.II.TransferDelta

/-! Variation of the full middle factor, including its scalar correction. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω J M C ρ : ℝ} {P Q L : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ}

def remainderFactor (C J : ℝ) := 17*front C + 50*back J

def remainder (T : ℝ) (fine : Bool) (P Q L : ℕ) (F : Strip.Seq) (M : ℝ) :=
  1 + T*focus fine P L F M + spill fine Q L M

theorem focus_nn (h : 0 ≤ M) (fine : Bool) (P L : ℕ) (F : Strip.Seq) :
    0 ≤ focus fine P L F M := by
  cases fine
  · exact h
  exact proj_nn _ _ _

theorem spill_nn (h : 0 ≤ M) (fine : Bool) (Q L : ℕ) : 0 ≤ spill fine Q L M := by
  unfold spill
  split <;> positivity

theorem remainder_ge {T : ℝ} (h : 0 ≤ M) (ht : 0 ≤ T) (fine : Bool) (P Q L : ℕ) (F : Strip.Seq) :
    1 ≤ remainder T fine P Q L F M := by
  unfold remainder
  linarith [mul_nonneg ht (focus_nn h fine P L F),spill_nn h fine Q L]

theorem combine_middle {T V S R : ℝ} (ht : 0 ≤ T) (ht' : T ≤ 1)
    (hv : 0 ≤ V) (hs : 0 ≤ S) (hc : 0 < C) (hj : 0 < J) :
    (front C*S + 2*back J)*R^2 + shiftBudget C J R (V+S) * (16*T) +
      32*back J*R^2 ≤ remainderFactor C J*(1+T*V+S)*R^2 := by
  have hf := front_pos hc
  have hb := back_pos hj
  have h₀ : S + 16*(V+S)*T ≤ 17*(1+T*V+S) := by
    linarith [mul_le_mul_of_nonneg_left ht' hs,mul_nonneg ht hv]
  have h₁ : 2 + 16*T + 32 ≤ 50*(1+T*V+S) := by linarith [mul_nonneg ht hv]
  have he := add_le_add (mul_le_mul_of_nonneg_left h₀ hf.le)
    (mul_le_mul_of_nonneg_left h₁ hb.le)
  unfold shiftBudget remainderFactor
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg R)]

namespace Frame
variable (h : Frame ω P Q L J M C F B d)
include h

theorem middle_error {T : ℝ} (ht : 0 ≤ T) (ht' : T ≤ 1)
    (hb : Total (thin L) P 4 b) (hn : 1/2 ≤ ‖b 0‖)
    (he : Total (thin L) P (16*T) (b-unit)) (hg : Mem (thin L) B) (fine : Bool) :
    let x := middle ω b B - diagonal ω P L B fine
    Mem (tiny L) x ∧ size (tiny L) x ≤
      remainderFactor C J * remainder T fine P Q L F M * (centralScale P Q L)^2 := by
  have hs := tiny_pos h.l
  have hz := (h.damped.size_bound (mul_pos h.hj (Nat.cast_pos.mpr h.q)) hg true).1
  have h₀ : 0 ≤ thin L-tiny L := by rw [thin_eq]; linarith
  have h₁ : 0 ≤ thin L := by rw [thin_eq]; positivity
  have hm := middle_split (hb.strip.1.restrict h₁).1 (hz.restrict h₀).1
  obtain ⟨h₂,h₂'⟩ := h.diagonal_error fine
  obtain ⟨h₃,h₃'⟩ := h.shift_total fine he
  obtain ⟨h₄,h₄'⟩ := h.scalar_cost hb hn
  obtain ⟨h₅,h₅'⟩ := h₂.add h₃
  obtain ⟨h₆,h₆'⟩ := h₅.add h₄
  dsimp only
  rw [hm,add_sub_right_comm,add_sub_right_comm]
  refine ⟨h₆,h₆'.trans ((add_le_add (h₅'.trans (add_le_add h₂' h₃')) h₄').trans ?_)⟩
  rw [allowance_eq]
  have hv := residue_positive h.realmem h.res
  exact combine_middle ht ht' (focus_nn hv _ _ _ _) (spill_nn hv _ _ _) h.hc h.hj

end Frame
end KAM.II.Transfer
