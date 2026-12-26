import KAM.II.ColumnTrajectory

/-! Two ways to pay for column variation. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {N : ℕ} {g : X} {z : ℂ}

namespace Window
variable (w : Window ω N)

variable {t y : ℝ}
theorem gapFactor_pos (a : Assumptions ω τ γ r s) : 0 < gapFactor r s γ := by
  have hp := prefixCost_pos γ
  have hc := prefixSingleFactor_pos (show 0 ≤ r-s by linarith [a.weight])
    (by norm_num : (0:ℝ) < 1/512)
  have he := Shell.conversion_pos a.out
  unfold gapFactor colFactor
  positivity

def comparisonCost (r s γ K : ℝ) := gapFactor r s γ * stripFactor r s γ * K

theorem compare_of_control (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hL : 0 < L) (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f)
    (hg : ‖g‖ ≤ Shell.small τ C r) (hq : proj L g = g) (hz : ‖z‖ = 1)
    {b K : ℝ} (ht : 0 ≤ t)
    (hd : size ((1/64:ℝ)/L) (axis ω r s f - axis ω r s g) ≤ stripFactor r s γ * b * t)
    (hb : (L:ℝ)^(-(r-s))*w.budget τ (r-s) L*(L*b) ≤ K*rho ω (r-s) N) :
    ‖column ω r s f (cosine L z hz) - column ω r s g (cosine L z hz)‖ ≤
      comparisonCost r s γ K * t * rho ω (r-s) N := by
  have hu := w.budget_pos a (show (0:ℝ) < L by positivity)
  have hv := gapFactor_pos a
  have hj := stripFactor_pos a
  apply (w.weighted_gap a h hL hf hp hg hq hz).trans
  apply (mul_le_mul_of_nonneg_left hd (by positivity)).trans
  have hr := mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ gapFactor r s γ * stripFactor r s γ * t)
  unfold comparisonCost
  convert hr using 1 <;> ring

include w in
theorem single_column (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hL : N < L) (hp : proj L f = f) (hz : ‖z‖ = 1)
    (ht : t ≤ Shell.small τ C r) (hy : |y| ≤ t-‖f‖) :
    ‖column ω r s (f + y • cosine L z hz) (cosine L z hz) -
      column ω r s f (cosine L z hz)‖ ≤
      comparisonCost r s γ (lowFactor τ γ r s+1) * t * rho ω (r-s) N := by
  have hl : 0 < L := by omega
  have hu := w.budget_pos a (show (0:ℝ) < L by positivity)
  have hk : (N:ℝ)+1 ≤ L := by exact_mod_cast hL
  have hh : ‖f‖+|y| ≤ Shell.small τ C r := by linarith
  have hq : proj L (f+y • cosine L z hz) = f+y • cosine L z hz := by
    rw [map_add,map_smul,hp,cosine_proj hl]
  have hj := stripFactor_pos a
  have hd := (w.segment a h hl hp hz hh).2
  rw [mul_assoc (stripFactor _ _ _) _ (w.budget _ _ _)] at hd
  have hb : |y| ≤ t := by linarith [norm_nonneg f]
  refine w.compare_of_control a h hl ?_ hq (by linarith [abs_nonneg y]) hp hz
    ((abs_nonneg _).trans hb) (hd.trans (mul_le_mul_of_nonneg_left hb (by positivity))) ?_
  · apply (norm_add_le _ _).trans
    rwa [norm_smul,cosine_norm hl,Real.norm_eq_abs,mul_one]
  exact w.change a hk (by positivity) (w.displacement a hk)
    (w.derivative a (Nat.one_le_cast.mpr hl))

theorem near_column (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hL : N < L) (hp : proj L f = f) (hz : ‖z‖ = 1)
    (ht : t ≤ Shell.small τ C r) (hf : ‖f‖ ≤ t)
    {B : ℝ} (hB : 0 ≤ B) (hu : L ≤ B*w.cutoff (r-s)) :
    ‖column ω r s f (cosine L z hz) - column ω r s (proj N f) (cosine L z hz)‖ ≤
      comparisonCost r s γ (lowFactor τ γ r s + B*lowFactor τ γ r s) * t * rho ω (r-s) N :=
  w.compare_of_control a h (by omega) (hf.trans ht) hp
    ((Wiener.proj_norm _ _).trans (hf.trans ht)) (proj_embed hL.le _) hz
    ((norm_nonneg _).trans hf) (w.distance a h hL.le hf ht hp)
    (w.near a (by exact_mod_cast hL) hB hu)

end Window
end KAM.II
