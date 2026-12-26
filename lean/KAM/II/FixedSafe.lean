import KAM.II.FixedGrowth
import KAM.II.FixedCross
import KAM.II.FixedThin

/-! Turning a sharp curvature exponent into a bound for the crossing. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A : ℝ} {N i j n : ℕ}

namespace Fixed
variable (hw : Irrational ω)

variable {B d C : ℝ}

def moment (A : ℝ) := A/2+(A+2)

theorem moment_pos (ha : 0 ≤ A) : 0 < moment A := by unfold moment; linarith

theorem cross_power (hb : BddAbove (Set.range (K ω A))) (ha : 0 ≤ A)
    (h : D hw r n ≤ C) :
    (cross hw A n * C)^(A+2) ≤
      C^(moment A) * P hw n ^ (2+(r-2)*(A/2)) := by
  have hp := Ppos hw n
  have hq := Qpos hw n
  have hc := (Dpos hw r n).trans_le h
  have h₁ : Q hw n ^ 2 ≤ C * P hw n ^ (r-2) :=
    (D_successor hw r n).symm.trans_le (mul_le_mul_of_nonneg_right h (by positivity))
  have h₂ := Real.rpow_le_rpow (sq_nonneg _) h₁ (by positivity : 0 ≤ A/2)
  rw [← Real.rpow_two (Q hw n),← Real.rpow_mul hq.le,show 2*(A/2)=A by ring] at h₂
  rw [Real.mul_rpow (cross_pos hw hb n).le hc.le]
  apply (mul_le_mul_of_nonneg_right ((cross_bill hw hb ha n).trans
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))) (by positivity)).trans_eq
  rw [Real.mul_rpow hc.le (by positivity),moment,Real.rpow_add hc (A/2) (A+2),
    Real.rpow_add hp (2:ℝ),Real.rpow_two,Real.rpow_mul hp.le]
  ring

def crossingCost (A B : ℝ) := B^(moment A/(A+2))

theorem crossingCost_pos (A : ℝ) (hB : 0 < B) : 0 < crossingCost A B :=
  Real.rpow_pos_of_pos hB _

theorem safe_cross (a : Assumptions ω τ γ r s) (hB : 0 < B)
    (hs : Safe (r-s) r d) (h : D hw r n ≤ C) (he : C ≤ B * P hw n ^ d) :
    cross hw (r-s) n * C ≤ crossingCost (r-s) B * P hw n ^ 2 := by
  let A := r-s
  have ha : 0 ≤ A := by unfold A; linarith [a.weight]
  have hp := Ppos hw n
  have hx := cross_pos hw a.bdd n
  have hc := (Dpos hw r n).trans_le h
  have hb := crossingCost_pos A hB
  have hA : 0 < A+2 := by linarith
  have hm := moment_pos ha
  have hd : d*moment A + (2+(r-2)*(A/2)) ≤ 2*(A+2) := by
    change Safe A r d at hs
    unfold Safe at hs
    unfold moment
    linarith
  change cross hw A n * C ≤ crossingCost A B * P hw n ^ 2
  rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hA]
  refine ((cross_power hw a.bdd ha h).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hc.le he hm.le) (by positivity))).trans ?_
  rw [Real.mul_rpow hB.le (by positivity),← Real.rpow_mul hp.le,mul_assoc,
    ← Real.rpow_add hp,Real.mul_rpow hb.le (by positivity),crossingCost,
    ← Real.rpow_mul hB.le,div_mul_cancel₀ _ hA.ne',← Real.rpow_two,← Real.rpow_mul hp.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Pge hw n) hd)
    (by positivity)

end Fixed
end KAM.II
