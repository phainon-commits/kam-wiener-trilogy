import KAM.III.RationalReverse
import KAM.III.PairQuietArith

noncomputable section
namespace KAM.III.History
open KAM.I KAM.II

theorem ordinary_reverse_residual (v : DenState) (hv : Valid v) (n : ℕ) :
    |reverseGolden*((ordinary v n).curr:ℝ)-((ordinary v n).prev:ℝ)| ≤ v.curr := by
  have ha := reverseGolden_properties.1
  have ha2 := reverseGolden_properties.2
  induction n with
  | zero =>
    change |reverseGolden*(v.curr:ℝ)-(v.prev:ℝ)| ≤ v.curr
    have h₀ : (0:ℝ) ≤ v.prev := Nat.cast_nonneg _
    have h₁ : (v.prev:ℝ) ≤ v.curr := Nat.cast_le.mpr hv.2
    have h₂ := mul_nonneg ha.1.le (Nat.cast_nonneg (α:=ℝ) v.curr)
    have h₃ := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) v.curr) ha.2.le
    exact abs_le.mpr ⟨by linarith only [h₁,h₂],by linarith only [h₀,h₃]⟩
  | succ n ih =>
    let w := ordinary v n
    change |reverseGolden*((1*w.curr+w.prev:ℕ):ℝ)-(w.curr:ℝ)| ≤ v.curr
    push_cast
    simp only [one_mul]
    have he : reverseGolden*((w.curr:ℝ)+(w.prev:ℝ))-(w.curr:ℝ) =
        -reverseGolden*(reverseGolden*(w.curr:ℝ)-(w.prev:ℝ)) := by
      linear_combination (w.curr:ℝ)*ha2
    rw [he,abs_mul,abs_neg,abs_of_pos ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2.le).trans ih

theorem Block.quiet_reverse_error (b : Block) (hq : b.loud=false) :
    |(b.U.prev:ℝ)/b.U.curr-reverseGolden| ≤ (b.before.curr:ℝ)/b.U.curr := by
  have hU : 0 < (b.U.curr:ℝ) := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have hh := ordinary_reverse_residual b.before b.before_valid b.wait
  have he : b.U=ordinary b.before b.wait := by simp [Block.U,hq,Block.B]
  have h : |reverseGolden*(b.U.curr:ℝ)-(b.U.prev:ℝ)| ≤ b.before.curr := he ▸ hh
  rw [show (b.U.prev:ℝ)/b.U.curr-reverseGolden =
      ((b.U.prev:ℝ)-reverseGolden*b.U.curr)/b.U.curr by field_simp [hU.ne'],
    abs_div,abs_of_pos hU,abs_sub_comm]
  exact div_le_div_of_nonneg_right h hU.le

theorem Block.quiet_small_label (b : Block) (hq' : b.loud=false) {q : ℕ} (hq : 1 ≤ q) (p : ℤ)
    (hsize : 8*(q:ℝ)^2*(b.before.curr:ℝ) ≤ b.U.curr) :
    1/(8*(q:ℝ)^2) ≤ |(p:ℝ)/(q:ℝ)-(b.P.curr:ℝ)/b.U.curr| := by
  let U := (b.U.curr:ℝ)
  let V := (b.U.prev:ℝ)
  let Q := (b.before.curr:ℝ)
  let p' := p-(q:ℤ)*b.U.curr
  have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hU : 0 < U := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have he : (p:ℝ)/(q:ℝ)-(b.P.curr:ℝ)/U = (p':ℝ)/(q:ℝ)-V/U := by
    change ((p:ℝ)/(q:ℝ)-(b.U.curr*b.U.curr+b.U.prev:ℕ)/U)=_ ; push_cast
    dsimp [p',V,U]
    push_cast
    have hU' : (b.U.curr:ℝ) ≠ 0 := hU.ne'
    field_simp [hU',hq₀.ne']; ring
  have hR : 1/(4*(q:ℝ)^2) ≤ |(p':ℝ)/(q:ℝ)-reverseGolden| := by
    have H := reverseGolden_bad_approx q hq p'
    rw [show (p':ℝ)/(q:ℝ)-reverseGolden =
      ((p':ℝ)-(q:ℝ)*reverseGolden)/(q:ℝ) by field_simp [hq₀.ne'],
      abs_div,abs_sub_comm,abs_of_pos hq₀]
    exact (show 1/(4*(q:ℝ)^2)=1/(4*(q:ℝ))/(q:ℝ) by field_simp [hq₀.ne']).trans_le
      (div_le_div_of_nonneg_right H hq₀.le)
  have hQ : Q/U ≤ 1/(8*(q:ℝ)^2) := by
    apply (div_le_div_iff₀ hU (by positivity)).2
    have H : 8*(q:ℝ)^2*Q ≤ U := hsize
    linarith only [H]
  have hT := abs_sub ((p':ℝ)/(q:ℝ)-V/U) (reverseGolden-V/U)
  rw [show (p':ℝ)/(q:ℝ)-V/U-(reverseGolden-V/U)=(p':ℝ)/(q:ℝ)-reverseGolden by ring,
    abs_sub_comm reverseGolden] at hT
  rw [he]
  have hE : |V/U-reverseGolden| ≤ Q/U := b.quiet_reverse_error hq'
  have two : 1/(4*(q:ℝ)^2)=2*(1/(8*(q:ℝ)^2)) := by ring
  linarith only [hR,hT,hE,hQ,two]


end KAM.III.History
