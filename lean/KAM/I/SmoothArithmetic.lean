import KAM.I.Chord

/-! From rational approximation with exponent two to the strip divisor. -/
namespace KAM.I.Smooth
open Strip

def Diophantine (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a b : ℤ, b ≠ 0 →
    C / (b:ℝ)^2 ≤ |α - (a:ℝ) / (b:ℝ)|

theorem Diophantine.strip {α : ℝ} (h : Diophantine α) :
    Irrational α ∧ ∃ γ : ℝ, 0 < γ ∧ dioph α 1 γ := by
  obtain ⟨C,hC,h⟩ := h
  constructor
  · rw [irrational_iff_ne_rational]
    intro a b hb
    have hn : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    exact sub_ne_zero.mp (abs_pos.mp ((div_pos hC (sq_pos_of_ne_zero hn)).trans_le (h a b hb)))
  refine ⟨4*C,by positivity,?_⟩
  intro b hb
  have hn : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have hh := h (round (b * α)) b hb
  have hr : α - (round (b * α):ℝ) / b = residue α b / b := by
    unfold residue
    field_simp
  rw [hr,abs_div,← sq_abs] at hh
  have hp := abs_pos.mpr hn
  have h' : C ≤ err α b * |(b:ℝ)| := by
    unfold err
    rw [div_le_div_iff₀ (sq_pos_of_pos hp) hp, sq, ← mul_assoc] at hh
    exact le_of_mul_le_mul_right hh hp
  rw [Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 4)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (chord_lower _ _) hp.le)

end KAM.I.Smooth
