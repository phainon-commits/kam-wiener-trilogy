import KAM.III.SharpFarSum
import KAM.II.TransferFar

/-! Only one high row may consume the full linear tail. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {δ : ℝ} {i a : ℤ}

theorem ticket_le (h : ‖F i‖ ≤ 1) :
    ticket ω L F i ≤ 4*Real.pi^2*(L:ℝ)^(-r)*(chord ω i)⁻¹^2 := by
  rw [ticket,flat_norm]
  gcongr
  exact mul_le_of_le_one_right (sq_nonneg _) h

theorem sharp_one (hl : 0 < L) (hd : 0 < δ) (he : δ ≤ 1/16)
    (hi : InBand L δ i) (hF : ‖F i‖ ≤ 1)
    (hb : 4*Real.pi^2*Strip.K ω r i.natAbs ≤ A) :
    ticket ω L F i ≤ A*(1+64*δ) := by
  have hp := hi.pos hl he
  have ha : (i.natAbs:ℝ) = (i:ℝ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,abs_of_pos hp]
  rw [Strip.K,chord_abs,ha,div_eq_mul_inv,← inv_pow] at hb
  have hl' : (0:ℝ) < L := by positivity
  have hx := Real.rpow_le_rpow hp.le hi.bounds.2 (by norm_num [r] : 0 ≤ r)
  rw [Real.mul_rpow (by positivity) hl'.le] at hx
  have hh : (L:ℝ)^(-r) ≤ (i:ℝ)^(-r)*(1+64*δ) := by
    rw [Real.rpow_neg hl'.le,Real.rpow_neg hp.le,← div_eq_inv_mul,← one_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hx.trans (mul_le_mul_of_nonneg_right (stretch hd.le (by linarith)) (by positivity))
  apply (ticket_le hF).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ 4*Real.pi^2)) (sq_nonneg _)).trans_eq (by ring)

def farCost := 4*Real.pi^2*4*spacingConstant*8

theorem farCost_pos : 0 < farCost := by
  have := spacingConstant_pos
  unfold farCost
  positivity

theorem far_sum (h : SparsePairs hw) (j : ℕ) (hl : 0 < L)
    (hd : 0 < δ) (he : δ ≤ 1/16) (hs : (h.Q j:ℝ) ≤ δ*L)
    (s : Finset ℤ) (hb : ∀ i ∈ s, InBand L δ i) (ha : a ∈ s)
    (hc : ∀ i ∈ s, chord ω a ≤ chord ω i) (hF : ∀ i, ‖F i‖ ≤ 1) :
    ∑ i ∈ s.erase a, ticket ω L F i ≤ farCost*(h.Q j:ℝ)^(2-r)*δ := by
  have ht := centered h j hl hd he hs s hb ha hc
  have hu := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*Real.pi^2*(L:ℝ)^(-r))
  rw [Finset.mul_sum] at hu
  apply (Finset.sum_le_sum (fun i _ => ticket_le (hF i))).trans
  refine hu.trans_eq ?_
  rw [← volume_cancel (Q:=h.Q j) hl,farCost]
  ring

end KAM.III.Sharp
