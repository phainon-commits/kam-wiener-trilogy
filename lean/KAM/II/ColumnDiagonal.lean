import KAM.II.ColumnWeighted

/-! Absolute error of the normalized central-band formula. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {N : ℕ} {g : X} {z : ℂ}

namespace Window
variable (w : Window ω N)

def diagonalCost (τ γ C r s : ℝ) :=
  1962 * Shell.conversion s * (4:ℝ)^s * (colFactor (r-s) γ (1/128))^2 *
    Real.exp (4*Real.pi) * Shell.K τ C r

theorem diagonalCost_nonneg (h : Shell.Regime ω τ γ C r) (hs : 0 ≤ s) :
    0 ≤ diagonalCost τ γ C r s := by
  have hc := Shell.conversion_pos hs
  have hk := Shell.K_pos τ h.positive r
  unfold diagonalCost
  positivity

theorem diagonal (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hL : 0 < L) {t : ℝ} (hf : ‖f‖ ≤ t) (ht : t ≤ Shell.small τ C r)
    (hp : proj L f = f) (hz : ‖z‖ = 1) :
    |‖column ω r s f (cosine L z hz)‖ -
      rho ω (r-s) N * centralValue ω r s N L (carrier (L:ℤ) (axis ω r s f))| ≤
      diagonalCost τ γ C r s * t * (L:ℝ)^(-(r-s)) * w.budget τ (r-s) L := by
  have hc := Shell.conversion_pos a.out
  have hk := Shell.K_pos τ h.positive r
  have hi : SingleCost ω _ _ := w.step_inverse a hL (by norm_num : (0:ℝ) < 1/128)
  have hd := (finite_prefix h a.irr a.out hL (hf.trans ht) hp).2.trans
    (mul_le_mul_of_nonneg_left hf hk.le)
  have hb := w.budget_pos a (show (0:ℝ) < L by positivity)
  refine ((column_diagonal (N := N) a h hL (hf.trans ht) hp hi hz).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),show -(r-s) = s + -r by ring,
    Real.rpow_add (by positivity),mul_pow,Real.sq_sqrt hb.le,diagonalCost]
  ring

theorem parts (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hL : 0 < L) {t : ℝ} (hf : ‖f‖ ≤ t) (ht : t ≤ Shell.small τ C r)
    (hp : proj L f = f) (i : ℤ) :
    |(i:ℝ)-L| * ‖carrier (L:ℤ) (axis ω r s f) i‖ ≤ Shell.K τ C r * t * L := by
  obtain ⟨hu,hd⟩ := finite_prefix h a.irr a.out hL (hf.trans ht) hp
  have he := hd.trans (mul_le_mul_of_nonneg_left hf (Shell.K_pos τ h.positive r).le)
  rw [mul_comm _ (L:ℝ)]
  exact (transport_bound (by positivity) hu.mem hu.deriv (Jet.unpack_real _ _).2 L i).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

end Window
end KAM.II
