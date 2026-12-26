import KAM.III.RationalFineUnique

noncomputable section
namespace KAM.III

def rationalLabelIndex (ν : ℕ) (q : ℚ) : ℤ := q.num*((ν/q.den:ℕ):ℤ)

theorem rationalLabelIndex_cast (ν : ℕ) (q : ℚ) (h : q.den ∣ ν) :
    (rationalLabelIndex ν q:ℝ)=(q:ℝ)*(ν:ℝ) := by
  have hq : (q.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have H : ((ν/q.den:ℕ):ℝ)*(q.den:ℝ)=ν := by exact_mod_cast Nat.div_mul_cancel h
  have hRat : (q:ℝ)=(q.num:ℝ)/(q.den:ℝ) := by
    nth_rw 1 [← Rat.num_div_den q]
    push_cast
    rfl
  simp only [rationalLabelIndex, Int.cast_mul, Int.cast_natCast]
  rw [hRat,← H]
  field_simp [hq]

theorem rationalLabel_rationalLabelIndex {ν : ℕ} (hν : 0 < ν) (q : ℚ) (h : q.den ∣ ν) :
    rationalLabel ν (rationalLabelIndex ν q)=q := by
  have H := rationalLabelIndex_cast ν q h
  have hν' : (ν:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hν.ne'
  have hR : (rationalLabel ν (rationalLabelIndex ν q):ℝ)=(q:ℝ) := by
    rw [rationalLabel,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,H,mul_div_cancel_right₀ _ hν']
  exact_mod_cast hR

theorem rationalLabelIndex_rationalLabel {ν : ℕ} (hν : 0 < ν) (j : ℤ) :
    rationalLabelIndex ν (rationalLabel ν j)=j :=
  rationalLabel_inj_of_pos ν hν
    (rationalLabel_rationalLabelIndex hν (rationalLabel ν j) (rationalLabel_den ν j))

end KAM.III
