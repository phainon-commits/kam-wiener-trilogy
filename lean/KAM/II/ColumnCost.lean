import KAM.II.ColumnGap
import KAM.II.WindowCost
import KAM.II.WindowProfile

/-! Prefix costs expressed in a way that separates the constant from
the frequency-dependent budget. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {N : ℕ} {g : X} {z : ℂ}

namespace Window
variable (w : Window ω N)


def colFactor (A γ c : ℝ) := prefixSingleFactor A c * prefixCost γ

theorem step_inverse (a : Assumptions ω τ γ r s) (hL : 0 < L)
    {c : ℝ} (hc : 0 < c) :
    SingleCost ω (c/L) (colFactor (r-s) γ c * Real.sqrt (w.budget τ (r-s) L)) := by
  rw [colFactor,mul_assoc]
  exact (w.majorant a (by positivity : (0:ℝ) < L)).singleCost a.irr
    (Nat.one_le_cast.mpr hL)
    (mul_pos (prefixCost_pos γ) (Real.sqrt_pos_of_pos (w.budget_pos a (by positivity))))
    (by linarith [a.weight]) hc

def stripFactor (r s γ : ℝ) := 120 * (colFactor (r-s) γ (1/128))^2 * Real.exp (4*Real.pi)
def eachFactor (r s γ : ℝ) := Shell.conversion s * (4:ℝ)^s * stripFactor r s γ
def gapFactor (r s γ : ℝ) :=
  Shell.conversion s * (16:ℝ)^s *
    (635000 * (colFactor (r-s) γ (1/512))^2 * Real.exp (4*Real.pi))

def columnFactor (r s γ : ℝ) :=
  max 1 (max (stripFactor r s γ) (max (eachFactor r s γ) (gapFactor r s γ)))

theorem columnFactor_pos (r s γ : ℝ) : 0 < columnFactor r s γ :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem strip_each (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hL : 0 < L) (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f) (hz : ‖z‖ = 1) :
    let v := Jet.unpack s (column ω r s f (cosine L z hz))
    Mem ((1/64:ℝ)/L) v ∧ size ((1/64:ℝ)/L) v ≤
      stripFactor r s γ * (L:ℝ)^(-r) * w.budget τ (r-s) L := by
  have hb := w.budget_pos a (show (0:ℝ) < L by positivity)
  have hi : SingleCost ω _ _ := w.step_inverse a hL (by norm_num : (0:ℝ) < 1/128)
  obtain ⟨hv,hv'⟩ := column_each h a.irr a.out hL hf hp (cosine_proj hL z hz) hi
  refine ⟨hv,(hv'.trans (mul_le_mul_of_nonneg_left (cosine_source r hL z hz)
    (by positivity))).trans_eq ?_⟩
  rw [mul_pow,Real.sq_sqrt hb.le,stripFactor]
  ring

theorem weighted_each (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hL : 0 < L) (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f) (hz : ‖z‖ = 1) :
    ‖column ω r s f (cosine L z hz)‖ ≤
      eachFactor r s γ * (L:ℝ)^(-(r-s)) * w.budget τ (r-s) L := by
  obtain ⟨hv,hv'⟩ := w.strip_each a h hL hf hp hz
  have hc := Shell.conversion_pos a.out
  refine ((axis_weight a.out hL hv).trans (mul_le_mul_of_nonneg_left hv'
    (by positivity))).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),show -(r-s) = s + -r by ring,
    Real.rpow_add (by positivity),eachFactor]
  ring

theorem weighted_gap (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hL : 0 < L) (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f)
    (hg : ‖g‖ ≤ Shell.small τ C r) (hq : proj L g = g) (hz : ‖z‖ = 1) :
    ‖column ω r s f (cosine L z hz) - column ω r s g (cosine L z hz)‖ ≤
      gapFactor r s γ * (L:ℝ)^(-(r-s)) * w.budget τ (r-s) L * L *
        size ((1/64:ℝ)/L) (axis ω r s f - axis ω r s g) := by
  have hc := Shell.conversion_pos a.out
  have hb := w.budget_pos a (show (0:ℝ) < L by positivity)
  have hi : SingleCost ω _ _ := w.step_inverse a hL (by norm_num : (0:ℝ) < 1/512)
  obtain ⟨hv,hv'⟩ := column_gap h a.irr a.out hL hf hp hg hq (cosine_proj hL z hz) hi
  rw [show (1/256:ℝ)/L = Shell.radius (16*L) by unfold Shell.radius; ring] at hv hv'
  rw [Jet.unpack_norm s]
  refine (Shell.poly_weight a.out (by positivity) hv (Jet.unpack_real _ _).1).2.trans ?_
  have ht := size_nonneg ((1/64:ℝ)/L) (axis ω r s f - axis ω r s g)
  refine (mul_le_mul_of_nonneg_left (hv'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cosine_source r hL z hz)
      (by positivity)) (by positivity)) ht)) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),show -(r-s) = s + -r by ring,
    Real.rpow_add (by positivity),mul_pow,Real.sq_sqrt hb.le,gapFactor]
  ring

end Window
end KAM.II
