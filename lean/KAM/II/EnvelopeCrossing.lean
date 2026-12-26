import KAM.II.EnvelopeCurvature
import KAM.II.EnvelopeInterpolate

/-! A comparison score at each carrier. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip

variable {ω τ γ r s A t C x : ℝ} {N : ℕ} (w : Window ω N)

def crossScore (A t x C : ℝ) :=
  max 1 (max (Real.sqrt (t*x*C)/w.P) ((x/w.P)^2*(x/w.Q)^A))

def crossFactor (A : ℝ) := 1+gainCost A+(2*Real.pi)^2

theorem crossFactor_pos (A : ℝ) : 0 < crossFactor A := by
  have := gainCost_pos A
  unfold crossFactor
  positivity

theorem cross_one (A t x C : ℝ) : 1 ≤ w.crossScore A t x C := le_max_left _ _

theorem cross_root (A t x C : ℝ) : Real.sqrt (t*x*C)/w.P ≤ w.crossScore A t x C :=
  le_max_of_le_right (le_max_left _ _)

theorem cross_linear (A t x C : ℝ) : (x/w.P)^2*(x/w.Q)^A ≤ w.crossScore A t x C :=
  le_max_of_le_right (le_max_right _ _)

theorem cross_identity (A : ℝ) (hx : 0 < x) :
    gain A w.P w.Q x * ((x/w.P)^2*(x/w.Q)^A) = (w.Q:ℝ)^(2-A) := by
  have hq := w.Qpos
  have hp := w.Ppos
  rw [gain_bill hx,Real.rpow_neg hx.le,Real.div_rpow hx.le hq.le,
    Real.rpow_sub hq,Real.rpow_two]
  field_simp

theorem cross_pay (h : Assumptions ω τ γ r s) (ht : 0 ≤ t) (hc : 0 ≤ C)
    (hx : (N:ℝ)+1 ≤ x) :
    gain (r-s) w.P w.Q x * w.crossScore (r-s) t x C ≤
      crossFactor (r-s)*w.envelope (r-s) t C := by
  have he := w.envelope_pos h t C
  have hg := gainCost_pos (r-s)
  have hp := gain_pos w.Ppos w.Qpos ((first_pos N).trans_le hx) (r-s)
  unfold crossScore crossFactor
  rw [mul_max_of_nonneg _ _ hp.le,mul_one,mul_max_of_nonneg _ _ hp.le,← mul_div_assoc,
    w.cross_identity _ ((first_pos N).trans_le hx)]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (w.gain_any h hx).trans (mul_le_mul
      (by linarith [sq_nonneg (2*Real.pi)]) (w.rho_envelope ..) (h.rho_pos N).le (by positivity))
  · exact (w.envelope_any h hx ht hc).trans
      (le_mul_of_one_le_left he.le (by linarith [sq_nonneg (2*Real.pi)]))
  exact (w.Q_rho h).trans
    (mul_le_mul (by linarith) (w.rho_envelope ..) (h.rho_pos N).le (by positivity))

end KAM.II.Window
