import KAM.I.Diophantine

/-! Paper II. The input ball uses forcing coefficients with weight r.
Frequency N is the last observation, so N+1 is the first hidden mode. -/
noncomputable section
namespace KAM.II
open KAM.I

structure Assumptions (ω τ γ r s : ℝ) : Prop where
  irr : Irrational ω
  tau : 1 ≤ τ
  pos : 0 < γ
  divisor : Strip.dioph ω τ γ
  regular : 2*τ+1 ≤ r
  out : 0 ≤ s
  gap : 2*τ ≤ r-s

def rho (ω A : ℝ) (N : ℕ) := Strip.phi ω A ((N:ℝ)+1)

def gain (A P Q L : ℝ) := (P*Q)^2*L^(-A-2)

namespace Assumptions
variable {ω τ γ r s : ℝ} (h : Assumptions ω τ γ r s)

include h

theorem reg : 0 ≤ r := by linarith [h.tau,h.regular]
theorem weight : 2 ≤ r-s := by linarith [h.tau,h.gap]
theorem out_le : s ≤ r := by linarith [h.weight]

theorem kernel_le (q : ℕ) : Strip.K ω (r-s) q ≤ (γ⁻¹)^2 := by
  apply le_trans _ (h.divisor.K_bound h.pos q)
  rcases Nat.eq_zero_or_pos q with e|hq
  · simp [e,Strip.K_zero]
  rw [Strip.K,Strip.K]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (neg_le_neg h.gap)) (sq_nonneg _)

theorem bdd : BddAbove (Set.range (Strip.K ω (r-s))) := by
  refine ⟨(γ⁻¹)^2,?_⟩
  rintro _ ⟨q,rfl⟩
  exact h.kernel_le q

theorem rho_pos (N : ℕ) : 0 < rho ω (r-s) N := Strip.phi_pos h.irr h.bdd _

theorem le_rho {N q : ℕ} (hq : N < q) : Strip.K ω (r-s) q ≤ rho ω (r-s) N :=
  Strip.le_phi h.bdd (by exact_mod_cast hq)

end Assumptions
end KAM.II
