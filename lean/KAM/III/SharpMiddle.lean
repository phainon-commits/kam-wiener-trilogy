import KAM.III.SharpScalar
import KAM.III.SharpRemote
import KAM.II.TransferMiddle

/-! A middle inverse estimate which has no constant additive loss. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

theorem join_middle {T V S R : ℝ} (ht : 0 ≤ T) (ht' : T ≤ 1)
    (hv : 0 ≤ V) (hs : 0 ≤ S) (hc : 0 < C) (hj : 0 < J) :
    (front C*S + sourceCost*J^2*T)*R^2 + shiftBudget C J R (V+S) * (16*T) +
      128*back J*T*R^2 ≤ remainderFactor C (2*J)*(T+T*V+S)*R^2 := by
  have hf := front_pos hc
  have hb := mul_pos sourceCost_pos (pow_pos hj 2)
  have h₀ : S + 16*(V+S)*T ≤ 17*(T+T*V+S) := by
    linarith [ht,mul_le_mul_of_nonneg_left ht' hs,mul_nonneg ht hv]
  have h₁ : T + 1600*T + 12800*T ≤ 20000*(T+T*V+S) := by linarith [mul_nonneg ht hv]
  have he := add_le_add (mul_le_mul_of_nonneg_left h₀ hf.le)
    (mul_le_mul_of_nonneg_left h₁ hb.le)
  unfold shiftBudget remainderFactor back
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg R)]

variable (h : Frame ω P Q L J M C F B d)
include h

theorem middle_sharp (htail : SmallTail P L B T) (ht : 0 ≤ T) (ht' : T ≤ 1)
    (hb : Total (thin L) P 4 b) (hn : 1/2 ≤ ‖b 0‖)
    (he : Total (thin L) P (16*T) (b-unit)) (hg : Mem (thin L) B) (fine : Bool) :
    let x := middle ω b B - diagonal ω P L B fine
    Mem (tiny L) x ∧ size (tiny L) x ≤
      remainderFactor C (2*J) * (T + T*focus fine P L F M + spill fine Q L M) * (centralScale P Q L)^2 := by
  have hs := tiny_pos h.l
  have hz := (h.damped.size_bound (mul_pos h.hj (Nat.cast_pos.mpr h.q)) hg true).1
  have h₀ : 0 ≤ thin L-tiny L := by rw [thin_eq]; linarith
  have h₁ : 0 ≤ thin L := by rw [thin_eq]; positivity
  have hm := middle_split (hb.strip.1.restrict h₁).1 (hz.restrict h₀).1
  obtain ⟨h₂,h₂'⟩ := diagonal_sharp h fine ht htail
  obtain ⟨h₃,h₃'⟩ := h.shift_total fine he
  obtain ⟨h₄,h₄'⟩ := scalar_sharp h he hb hn
  obtain ⟨h₅,h₅'⟩ := h₂.add h₃
  obtain ⟨h₆,h₆'⟩ := h₅.add h₄
  dsimp only
  rw [hm,add_sub_right_comm,add_sub_right_comm]
  refine ⟨h₆,h₆'.trans ((add_le_add (h₅'.trans (add_le_add h₂' h₃')) h₄').trans ?_)⟩
  rw [allowance_eq]
  have hv := residue_positive h.realmem h.res
  exact join_middle ht ht' (focus_nn hv _ _ _ _) (spill_nn hv _ _ _) h.hc h.hj


end KAM.III.Sharp
