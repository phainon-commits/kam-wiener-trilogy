import KAM.II.EnvelopeOld

/-! The only regime where the old-frequency estimate can fail the
power comparison is a short interval of regularities. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A : ℝ} {N i j n : ℕ}

namespace Fixed
variable (hw : Irrational ω)

def Safe (A r d : ℝ) : Prop := d*(3*A+4) ≤ (6-r)*A+4

def improved (r : ℝ) : ℝ := (2*(7/8))/(r-2+7/8)

theorem thin (a : Assumptions ω τ γ r s) (ht : τ ≤ 2) (hr : r < 2*τ+2)
    (h : ¬ Safe (r-s) r (oldExponent τ r)) :
    9/2 < r ∧ r < 41/8 ∧ s < 1 := by
  have hp := zero_lt_one.trans_le a.tau
  have hg : 0 < 2-(r-2)/τ := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  rw [Safe,oldExponent,max_eq_right hg.le,not_le] at h
  have hu := mul_lt_mul_of_pos_left h hp
  rw [← mul_assoc τ (2-_),mul_sub τ 2,mul_div_cancel₀ _ hp.ne'] at hu
  have hx (b : ℝ) (hb : τ ≤ b) : 4*(r-b-2) < (r-s)*((b-3)*r+6) := by
    have h₀ := mul_nonneg (sub_nonneg.mpr hb)
      (mul_nonneg (show 0 ≤ r-s by linarith [a.weight]) a.reg)
    linarith only [hu,h₀,hb]
  have hA : 0 < r-s := by linarith [a.weight]
  have h₃ : 3 ≤ r := by linarith [a.tau,a.regular]
  rcases le_total r 5 with h₁|h₁
  · have hy := hx ((r-1)/2) (by linarith [a.regular])
    have hz : 4 < (r-s)*(r-4) := by
      by_contra! hh
      linarith only [hy,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h₃)]
    have hx' := mul_le_mul_of_nonneg_left (show r-4 ≤ 1 by linarith) hA.le
    refine ⟨?_,by linarith,by linarith⟩
    by_contra! h₂
    linarith [mul_le_mul_of_nonneg_left (show r-4 ≤ 1/2 by linarith) hA.le,a.out]
  have hy : 4*(r-4) < (r-s)*(6-r) := by linarith only [hx 2 ht]
  have h₆ : 0 ≤ 6-r := by linarith
  have hz : 4*(r-4) < r*(6-r) :=
    hy.trans_le (mul_le_mul_of_nonneg_right (sub_le_self r a.out) h₆)
  refine ⟨by linarith,?_,?_⟩
  · by_contra! h₂
    nlinarith [sq_nonneg (r-41/8)]
  by_contra! h₂
  linarith [mul_le_mul_of_nonneg_right (by linarith : r-s ≤ r-1) h₆,
    mul_nonneg (by linarith : 0 ≤ r-5) (by linarith : 0 ≤ r+2)]

theorem shape (h₁ : 9/2 < r) (hs' : s < 1) :
    6+(r/2-3)*s ≤ 7/8*(r-s+3-s/2) := by
  have h := mul_nonneg (by linarith : 0 ≤ 1-s) (by linarith : 0 ≤ 4*r-27/2)
  linarith

theorem safe_improved (h₁ : 9/2 < r) (h₂ : r < 41/8) (hs : 0 ≤ s) :
    Safe (r-s) r (improved r) := by
  have hp : 0 < r-2+7/8 := by linarith
  rw [Safe,improved,div_mul_eq_mul_div,div_le_iff₀ hp]
  have hz : 0 ≤ 8*r^2-57*r+96 := by nlinarith [sq_nonneg (r-9/2)]
  have hv : 0 ≤ 8*r^2-16*r-18 := by nlinarith [sq_nonneg (r-9/2)]
  have hc : 0 ≤ -8*r^3+57*r^2-64*r-92 := by
    linarith only [mul_nonneg (by linarith : 0 ≤ 41/8-r) hv,h₂]
  linarith only [hc,mul_nonneg hs hz]

end Fixed
end KAM.II
