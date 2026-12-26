import KAM.III.RationalLabels
import KAM.III.SignedSecant

noncomputable section
namespace KAM.III
open Set Finset

def rationalCenter (P U k b : ℝ) : ℝ := P/U-(P/U)*(b/k)

def rationalTarget (P U k r : ℝ) : ℝ := -k*(U/P)*(r-P/U)

theorem rational_target_near {P U k b r E : ℝ} (hP : 0 < P) (hU : 0 < U)
    (hk : k ≠ 0) (h : |rationalTarget P U k r-b| ≤ E) :
    |r-rationalCenter P U k b| ≤ P/U/|k| *E := by
  have H : r-rationalCenter P U k b=(-(P/U)/k)*(rationalTarget P U k r-b) := by
    unfold rationalCenter rationalTarget
    field_simp [hP.ne',hU.ne',hk]
    ring
  rw [H,abs_mul,abs_div,abs_neg,abs_div,abs_of_pos hP,abs_of_pos hU]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem rational_target_grid {P U k s ν : ℝ} {j : ℤ} (hP : P ≠ 0) (hU : U ≠ 0)
    (hν : ν ≠ 0) (hj : (j:ℝ)=P*(s+ν/U)) :
    rationalTarget P U k ((j:ℝ)/ν) = -k*s/(ν/U) := by
  unfold rationalTarget
  rw [hj]
  field_simp
  ring

theorem rational_target_log_error {p : ℝ → ℝ} {u s k δ τ L ε : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ)
    (hlin : |p (u+s)-p u-k*s| ≤ L*s^2)
    (hε : |δ-τ| /τ ≤ ε) :
    |-(p (u+s)-p u)/δ-(-k*s/τ)| ≤ (L*s^2+|k*s| *ε)/δ := by
  have hEq : -(p (u+s)-p u)/δ-(-k*s/τ)=
      (-(p (u+s)-p u-k*s)+(k*s)*((δ-τ)/τ))/δ := by
    field_simp [hδ.ne',hτ.ne']
    ring
  rw [hEq,abs_div,abs_of_pos hδ]
  apply div_le_div_of_nonneg_right _ hδ.le
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul,abs_div,abs_of_pos hτ]
  exact add_le_add hlin (mul_le_mul_of_nonneg_left hε (abs_nonneg _))

theorem rational_center_from_chord {P U k r B bc c E₀ E₁ E₂ : ℝ}
    (hP : 0 < P) (hU : 0 < U) (hk : k ≠ 0)
    (hchord : |bc-B| ≤ E₀) (hB : |B-rationalTarget P U k r| ≤ E₁)
    (hc : |bc-c| ≤ E₂) :
    |r-rationalCenter P U k c| ≤ (P/U/|k|)*(E₀+E₁+E₂) := by
  apply rational_target_near hP hU hk
  have H := abs_sub_le (rationalTarget P U k r) B c
  rw [abs_sub_comm (rationalTarget P U k r) B] at H
  have H' := abs_sub_le B bc c
  rw [abs_sub_comm B bc] at H'
  linarith

theorem rational_target_separation {P U k Q : ℝ} {r t : ℚ}
    (hP : 0 < P) (hU : 0 < U) (hk : k ≠ 0) (hQ : 0 < Q)
    (hr : (r.den:ℝ) ≤ Q) (ht : (t.den:ℝ) ≤ Q) (hne : r ≠ t) :
    |k| *(U/P)/(Q^2) ≤
      |rationalTarget P U k (r:ℝ)-rationalTarget P U k (t:ℝ)| := by
  have hEq : rationalTarget P U k (r:ℝ)-rationalTarget P U k (t:ℝ)=
      (-k*(U/P))*((r:ℝ)-(t:ℝ)) := by unfold rationalTarget; ring
  rw [hEq,abs_mul,abs_mul,abs_neg,abs_div,abs_of_pos hU,abs_of_pos hP]
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have H : 0 < (r.den:ℝ)*(t.den:ℝ) :=
    mul_pos (Nat.cast_pos.mpr r.den_pos) (Nat.cast_pos.mpr t.den_pos)
  refine (inv_anti₀ H ?_).trans (by simpa only [one_div] using rational_separation hne)
  simpa only [pow_two] using (mul_le_mul hr ht (Nat.cast_nonneg _) hQ.le)

end KAM.III
