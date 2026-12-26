import KAM.II.Window

/-! Uniform arithmetic controls for all prefixes and all hidden frequencies. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A L : ℝ} {N : ℕ}

theorem rho_le {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ q : ℕ, N < q → K ω A q ≤ B) : rho ω A N ≤ B := by
  unfold rho phi
  apply ciSup_le
  intro q
  split
  · rename_i hq
    exact h q (by exact_mod_cast hq)
  · exact hB

namespace Assumptions
variable (h : Assumptions ω τ γ r s)
include h

theorem rho_upper (N : ℕ) : rho ω (r-s) N ≤ (γ⁻¹)^2*((N:ℝ)+1)^(2*τ-(r-s)) := by
  apply rho_le (by positivity)
  intro q hq
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have he : K ω (r-s) q = K ω (2*τ) q * (q:ℝ)^(2*τ-(r-s)) := by
    rw [K,K,div_mul_eq_mul_div,← Real.rpow_add hp]
    ring_nf
  rw [he]
  exact mul_le_mul (h.divisor.K_bound h.pos q)
    (Real.rpow_le_rpow_of_nonpos (first_pos N) (by exact_mod_cast hq) (sub_nonpos.mpr h.gap))
    (by positivity) (sq_nonneg _)

theorem inv_sq {q : ℕ} (hq : 0 < q) :
    ((chord ω q)⁻¹)^2 ≤ (γ⁻¹)^2*(q:ℝ)^(2*τ) := by
  have hh := h.divisor.K_bound h.pos q
  rw [K_ratio] at hh
  exact (div_le_iff₀ (by positivity)).mp hh

theorem inv_tail {q : ℕ} (hq : N < q) :
    ((chord ω q)⁻¹)^2 ≤ rho ω (r-s) N*(q:ℝ)^(r-s) := by
  have hp : 0 < q := by omega
  have hh := h.le_rho hq
  rw [K_ratio] at hh
  exact (div_le_iff₀ (by positivity)).mp hh

end Assumptions

namespace Window
variable (w : Window ω N)

def budget (τ A L : ℝ) := min (L^(2*τ)) ((w.Q:ℝ)^2 + rho ω A N*L^A)
def eps (r s : ℝ) := (w.Q:ℝ)^2*((N:ℝ)+1)^(-r)+rho ω (r-s) N*((N:ℝ)+1)^(-s)
def cutoff (A : ℝ) := max ((N:ℝ)+1) (((w.Q:ℝ)^2/rho ω A N)^(1/A))

theorem cutoff_ge (A : ℝ) : (N:ℝ)+1 ≤ w.cutoff A := le_max_left _ _
theorem cutoff_pos (A : ℝ) : 0 < w.cutoff A := (first_pos N).trans_le (w.cutoff_ge A)

theorem budget_pos (h : Assumptions ω τ γ r s) (hL : 0 < L) :
    0 < w.budget τ (r-s) L := by
  have hr := h.rho_pos N
  exact lt_min (by positivity) (by positivity)

theorem eps_pos (h : Assumptions ω τ γ r s) : 0 < w.eps r s := by
  have hr := h.rho_pos N
  unfold eps
  positivity

theorem inv_sq (h : Assumptions ω τ γ r s) {q : ℕ} (hq : 0 < q) :
    ((chord ω q)⁻¹)^2 ≤ (w.Q:ℝ)^2 + rho ω (r-s) N*(q:ℝ)^(r-s) := by
  rcases lt_or_ge N q with hl|hl
  · exact (h.inv_tail hl).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hh : q < w.Q := lt_of_le_of_lt (by omega : q ≤ 8*(N+1)) w.hi
  have hd := w.inv_below hq hh
  have hr := h.rho_pos N
  exact (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hd 2).trans
    (le_add_of_nonneg_right (by positivity))

end Window
end KAM.II
