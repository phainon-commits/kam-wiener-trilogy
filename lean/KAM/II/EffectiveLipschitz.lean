import KAM.II.ContinuityFinite
import KAM.II.EffectiveTerminal

/-! Polynomial Lipschitz constant on a fixed finite band. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Shell Strip Newton
open Wiener (X proj)
variable {ω τ γ C r s t : ℝ} {W : ℕ}

def factor (τ C s : ℝ) := conversion s * (4:ℝ)^s *
  (120*(scale τ C (1/128))^2 * (Real.exp (4*Real.pi)*1))

theorem factor_pos (τ C : ℝ) (hc : 0 < C) (hs : 0 ≤ s) : 0 < factor τ C s := by
  have hj := scale_pos (τ := τ) hc (by norm_num : (0:ℝ) < 1/128)
  have hk := conversion_pos hs
  unfold factor
  positivity

theorem stable (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (hs : t ≤ small τ C r) (hw : 0 < W) :
    Stable (actual ω r s) W t (factor τ C s * (W:ℝ)^(s+τ+τ)) := by
  have hp : 0 < (W:ℝ) := by positivity
  let σ := (1/128:ℝ)/W
  have hσ : 0 < σ := by unfold σ; positivity
  have hb (f H : X) (hf : ‖f‖ ≤ small τ C r) (hf' : proj W f = f)
      (hH : proj W H = H) :
      ‖column ω r s f H‖ ≤ factor τ C s * (W:ℝ)^(s+τ+τ) * ‖H‖ := by
    obtain ⟨hv,hv'⟩ := column_each h a.irr a.out hw hf hf' hH (h.bounds σ hσ)
    have he := finite_source (r := r) (D := 1) hw hH
      (fun i _ => by rw [one_mul]; exact Wiener.weight_ge_one a.reg i)
    have hx := conversion_pos a.out
    have hy := (axis_weight a.out hw hv).trans (mul_le_mul_of_nonneg_left
      (hv'.trans (mul_le_mul_of_nonneg_left he (by positivity))) (by positivity))
    have hh : scale τ C σ = scale τ C (1/128) * (W:ℝ)^τ := by
      unfold scale σ
      rw [Real.div_rpow (by norm_num) hp.le,Real.rpow_neg hp.le,div_inv_eq_mul,mul_assoc]
    apply hy.trans_eq
    rw [hh,Real.mul_rpow (by norm_num) hp.le,Real.rpow_add hp,Real.rpow_add hp,factor]
    ring
  intro f g hf hf' hg hg'
  have hh := finite_lip_of a h hw hb f g (hf.trans hs) (hg.trans hs)
  rwa [hf',hg'] at hh

end KAM.II.Effective
