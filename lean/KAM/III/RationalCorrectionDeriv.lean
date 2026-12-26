import KAM.III.LedgerRationalTransmission

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip

def physicalFastCorrection (B : Strip.Seq) (L U X t z : ℝ) : ℝ :=
  L*(value B (X+z/U+t)-value B (X+z/U))

theorem physicalFastCorrection_hasDeriv {B : Strip.Seq} {L U X t z : ℝ} {d : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt (value B) (d y) y) :
    HasDerivAt (physicalFastCorrection B L U X t)
      ((L/U)*(d (X+z/U+t)-d (X+z/U))) z := by
  have H₀ := ((hasDerivAt_id z).div_const U).const_add X
  have H₁ := (hf (X+z/U+t)).comp z (H₀.add_const t)
  have H₂ := (hf (X+z/U)).comp z H₀
  have H := (H₁.sub H₂).const_mul L
  have he : (L/U)*(d (X+z/U+t)-d (X+z/U)) =
      L*(d (X+z/U+t)*(1/U)-d (X+z/U)*(1/U)) := by ring
  rw [he]
  exact H

theorem physicalFastCorrection_deriv_bound {B : Strip.Seq} {L U X t z S : ℝ} {d : ℝ → ℝ}
    (hL : 0 ≤ L) (hU : 0 < U) (hf : ∀ y, HasDerivAt (value B) (d y) y)
    (hS : ∀ x, |d x| ≤ S) :
    |deriv (physicalFastCorrection B L U X t) z| ≤ (L/U)*(2*S) := by
  rw [(physicalFastCorrection_hasDeriv (X := X) (t := t) hf).deriv,
    abs_mul,abs_of_nonneg (div_nonneg hL hU.le),two_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hS _) (hS _)))
    (div_nonneg hL hU.le)

theorem fast_trans_phase_deriv_budget {P U L : ℝ} (hP : 1 ≤ P) (hU : 0 < U)
    (hU' : P^(0.5:ℝ) ≤ 2*U) (_hL : 0 ≤ L) (hL' : L ≤ lStar P) :
    (L/U)*(2*P^(-(0.8:ℝ))) ≤ 4*P^(0.216:ℝ) := by
  have hp := zero_lt_one.trans_le hP
  have hL₀ : L ≤ P^(1.51538:ℝ) := by
    refine hL'.trans ?_
    unfold lStar kStar
    rw [← Real.rpow_add hp]
    exact pow_order hP (by norm_num [alpha])
  have hU₀ : 1/U ≤ 2*P^(-(0.5:ℝ)) := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
    exact (div_le_div_iff₀ hU (pow_pos_of_large hP _)).2 (by simpa only [one_mul] using hU')
  calc
    _ = L*(1/U)*(2*P^(-(0.8:ℝ))) := by ring
    _ ≤ P^(1.51538:ℝ)*(2*P^(-(0.5:ℝ)))*(2*P^(-(0.8:ℝ))) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul hL₀ hU₀ (by positivity) (by positivity)) (by positivity)
    _ = 4*P^(1.51538-0.5-0.8:ℝ) := by
      rw [show P^(1.51538:ℝ)*(2*P^(-(0.5:ℝ)))*(2*P^(-(0.8:ℝ))) =
        4*(P^(1.51538:ℝ)*P^(-(0.5:ℝ))*P^(-(0.8:ℝ))) by ring,
        ← Real.rpow_add hp,← Real.rpow_add hp]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP (by norm_num)) (by norm_num)

end KAM.III
