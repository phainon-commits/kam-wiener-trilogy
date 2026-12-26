import KAM.II.EnvelopeMass

/-! The error from all nondistinguished residues is absorbed by
the payoff of the modes 1 and P. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip

variable {ω τ γ r s t F : ℝ} {N L : ℕ} (w : Window ω N)

def mixedCost (_τ γ r s F : ℝ) :=
  (1+F*(1+Real.sqrt (maxDivisor γ)))*crossFactor (r-s)

theorem mixedCost_pos (τ γ r s : ℝ) (hf : 0 ≤ F) : 0 < mixedCost τ γ r s F := by
  unfold mixedCost
  have := crossFactor_pos (r-s)
  positivity

theorem mixed (h : Assumptions ω τ γ r s) (ht : 0 < t) (ht1 : t ≤ 1)
    (hr : w.InRange (r-s) L) (hf : 0 ≤ F) :
    gain (r-s) w.P w.Q L *
      (1+((L:ℝ)/w.Q)*(F*(1+Real.sqrt (t*L*w.curvature r)/w.P))) ≤
      mixedCost τ γ r s F * w.envelope (r-s) t (w.baseWeight r) := by
  have hl : (w.P:ℝ) ≤ L := Nat.cast_le.mpr hr.lo
  have hu : (L:ℝ) ≤ w.Q := Nat.cast_le.mpr (by have := hr.hi; omega)
  have hx := w.Ppos.trans_le hl
  have he := w.cross_mass h ht ht1 hl hu
  have hz := w.cross_one (r-s) t L (w.baseWeight r)
  have hh : (L:ℝ)/w.Q ≤ 1 := (div_le_one w.Qpos).mpr hu
  have hp := w.cross_pay h ht.le (w.baseWeight_pos r).le
    (show (N:ℝ)+1 ≤ L by exact_mod_cast hr.high)
  rw [mixedCost,mul_assoc (1+_)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (by positivity))
  rw [mul_left_comm (1+_) (gain _ _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (gain_pos w.Ppos w.Qpos hx _).le
  linarith only [hz,mul_le_mul_of_nonneg_left (hh.trans hz) hf,
    mul_le_mul_of_nonneg_left he hf]

end KAM.II.Window
