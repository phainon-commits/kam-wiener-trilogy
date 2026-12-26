import KAM.II.CentralGeometry
import KAM.II.PrefixSum

/-! Arithmetic at large carrier frequencies. The ratio ξ is
Q²/(ρ L^A), which is bounded above by (X/L)^A. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip
variable {ω τ γ r s A t : ℝ} {N L i : ℕ}

def height (ω A : ℝ) (N L : ℕ) := rho ω A N*(L:ℝ)^A

namespace Window
variable (w : Window ω N)

def Far (A : ℝ) (L : ℕ) := 2*w.cutoff A ≤ (L:ℝ)
def xi (A : ℝ) (L : ℕ) := (w.Q:ℝ)^2/height ω A N L

variable {w}

theorem Far.high (hl : w.Far A L) : 2*(N+1:ℝ) ≤ L :=
  (mul_le_mul_of_nonneg_left (w.cutoff_ge A) zero_le_two).trans hl

theorem Far.pos (hl : w.Far A L) : 0 < (L:ℝ) :=
  (mul_pos zero_lt_two (first_pos N)).trans_le hl.high

theorem Far.nat (hl : w.Far A L) : 0 < L := Nat.cast_pos.mp hl.pos

theorem Far.height_pos (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s) :
    0 < height ω (r-s) N L :=
  mul_pos (h.rho_pos N) (Real.rpow_pos_of_pos hl.pos _)

theorem Far.Q_le (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s) :
    (w.Q:ℝ)^2 ≤ height ω (r-s) N L := by
  have hh : w.cutoff (r-s) ≤ L := by unfold Far at hl; linarith [w.cutoff_pos (r-s)]
  exact (w.cutoff_power h).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (w.cutoff_pos _).le hh (by linarith [h.weight])) (h.rho_pos N).le)

theorem Far.budget (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s) :
    (L:ℝ)^(-(r-s))*w.budget τ (r-s) L ≤ 2*rho ω (r-s) N := by
  have hu := hl.Q_le h
  have hp := hl.pos
  rw [Real.rpow_neg hp.le,inv_mul_le_iff₀ (by positivity)]
  apply (min_le_right _ _).trans
  unfold height at hu
  linarith

theorem Far.xi_pos (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s) :
    0 < w.xi (r-s) L := div_pos (pow_pos w.Qpos _) (hl.height_pos h)

theorem Far.xi_le (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s) :
    w.xi (r-s) L ≤ 1 := (div_le_one (hl.height_pos h)).mpr (hl.Q_le h)

theorem Far.xi_dist (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s) :
    w.xi (r-s) L * ((L:ℝ)*w.eps r s) ≤ lowFactor τ γ r s := by
  have hh : (N:ℝ)+1 ≤ L := by linarith [hl.high,first_pos N]
  have hp := hl.pos
  have hr := h.rho_pos N
  have hu := w.compare_eps h hh
  rw [Real.rpow_sub hp,Real.rpow_one] at hu
  rw [xi,height,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  field_simp at hu
  linarith only [hu]

theorem Far.beyond (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s)
    (ht : 0 < t) (hlarge : w.cutoff (r-s)*t^(-1/(2*(r-s))) ≤ L) :
    (w.xi (r-s) L)^2 ≤ t := by
  have hp := hl.pos
  have hX := w.cutoff_pos (r-s)
  have hu : 0 < r-s := by linarith [h.weight]
  have he : 0 < 2*(r-s) := by positivity
  have ht' := Real.rpow_le_rpow (by positivity) hlarge he.le
  rw [Real.mul_rpow hX.le (by positivity),← Real.rpow_mul ht.le,
    div_mul_cancel₀ _ he.ne',Real.rpow_neg_one] at ht'
  have h2 (x : ℝ) (hx : 0 ≤ x) : x^(2*(r-s)) = (x^(r-s))^2 := by
    rw [mul_comm (2:ℝ),Real.rpow_mul hx,Real.rpow_two]
  rw [h2 _ hX.le,h2 _ hp.le,← div_eq_mul_inv,div_le_iff₀ ht] at ht'
  rw [xi,height,div_pow,div_le_iff₀ (by have := h.rho_pos N; positivity)]
  refine (pow_le_pow_left₀ (sq_nonneg _) (w.cutoff_power h) 2).trans ?_
  rw [mul_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_left ht' (sq_nonneg _)).trans_eq (by ring)

end Window
end KAM.II
