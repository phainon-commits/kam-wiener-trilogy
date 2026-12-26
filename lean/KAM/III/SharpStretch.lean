import KAM.III.SharpRetain
import KAM.II.CentralShift

/-! Small relative displacements of a real power and of an inverse divisor. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {δ : ℝ} {i a : ℤ}

theorem stretch_nat (hd : 0 ≤ δ) (he : δ ≤ 1) (n : ℕ) :
    (1+δ)^n ≤ 1+((2:ℝ)^n-1)*δ := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+δ)).trans
    have hn : 0 ≤ (2:ℝ)^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have hm := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd he) hn
    linarith

theorem stretch (hd : 0 ≤ δ) (he : δ ≤ 1) : (1+δ)^r ≤ 1+64*δ := by
  apply (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+δ)
    (by norm_num [r] : r ≤ (↑(6:ℕ):ℝ))).trans
  rw [Real.rpow_natCast]
  exact (stretch_nat hd he 6).trans (by linarith)

theorem InBand.bounds (hi : InBand L δ i) :
    (1-δ)*L ≤ (i:ℝ) ∧ (i:ℝ) ≤ (1+δ)*L := by
  obtain ⟨hu,hv⟩ := abs_le.mp hi
  constructor <;> linarith

theorem InBand.pos (hi : InBand L δ i) (hl : 0 < L) (he : δ ≤ 1/16) :
    0 < (i:ℝ) :=
  (mul_pos (by linarith : 0 < 1-δ) (Nat.cast_pos.mpr hl)).trans_le hi.bounds.1

theorem InBand.close (hi : InBand L δ i) (ha : InBand L δ a) :
    |((i-a:ℤ):ℝ)| ≤ (2*δ)*(L:ℝ) := by
  rw [Int.cast_sub]
  exact abs_le.mpr (by constructor <;> linarith [hi.bounds.1,hi.bounds.2,ha.bounds.1,ha.bounds.2])

theorem cheap_shift (hw : Irrational ω) (hi : i ≠ 0) (hia : i ≠ a)
    (h : chord ω a ≤ chord ω i) :
    (chord ω i)⁻¹^2 ≤ 4*(chord ω (i-a))⁻¹^2 := by
  have ht : chord ω (i-a) ≤ 2*chord ω i := (chord_diff ω i a).trans (by linarith)
  have hp := chord_pos hw hi
  have hq := chord_pos hw (sub_ne_zero.mpr hia)
  have hb : (chord ω i)⁻¹ ≤ 2*(chord ω (i-a))⁻¹ := by
    field_simp
    linarith
  exact (pow_le_pow_left₀ (by positivity) hb 2).trans_eq (by ring)

end KAM.III.Sharp
