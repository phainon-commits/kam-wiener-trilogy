import KAM.II.PacketRange

/-! Arithmetic functionals used in the projection and singleton laws. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

def singletonWeight (ω r : ℝ) (P q : ℕ) :=
  ((Nat.gcd q P:ℕ):ℝ)^2*K ω r q

def singleMaximum (ω r : ℝ) (P N : ℕ) :=
  ⨆ i : Fin (N+1), singletonWeight ω r P i.val

namespace Window
variable {ω τ γ r s A t C : ℝ} {N : ℕ} (w : Window ω N)

def envelope (A t C : ℝ) :=
  max (rho ω A N) (gain A w.P w.Q ((N:ℝ)+1) * Real.sqrt (t*((N:ℝ)+1)*C)/w.P)

def jumpWeight (r : ℝ) := (w.P:ℝ)^(2-r)*(w.Q:ℝ)^2
def baseWeight (r : ℝ) := max 1 (w.jumpWeight r)

theorem jumpWeight_pos (r : ℝ) : 0 < w.jumpWeight r := by
  have := w.Ppos
  have := w.Qpos
  unfold jumpWeight
  positivity

theorem baseWeight_ge (r : ℝ) : 1 ≤ w.baseWeight r := le_max_left _ _
theorem baseWeight_pos (r : ℝ) : 0 < w.baseWeight r :=
  zero_lt_one.trans_le (w.baseWeight_ge r)

theorem rho_envelope (A t C : ℝ) : rho ω A N ≤ w.envelope A t C := le_max_left _ _

theorem gain_envelope (A t C : ℝ) :
    gain A w.P w.Q ((N:ℝ)+1) * Real.sqrt (t*((N:ℝ)+1)*C)/w.P ≤ w.envelope A t C :=
  le_max_right _ _

theorem envelope_pos (h : Assumptions ω τ γ r s) (t C : ℝ) :
    0 < w.envelope (r-s) t C := (h.rho_pos N).trans_le (w.rho_envelope ..)

theorem envelope_mono (A : ℝ) (ht : 0 ≤ t) : Monotone (w.envelope A t) := by
  intro x y hxy
  exact max_le_max le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hxy (by positivity)))
      (gain_pos w.Ppos w.Qpos (first_pos N) _).le) w.Ppos.le)

end Window
end KAM.II
