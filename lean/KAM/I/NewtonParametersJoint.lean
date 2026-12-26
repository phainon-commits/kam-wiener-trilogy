import KAM.I.NewtonParametersMap

/-! A bounded function holomorphic on complex lines is jointly holomorphic. -/
open Filter Topology Metric Asymptotics
noncomputable section
namespace KAM.I.Newton.Parameters
open Fit
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
variable {f : E → Y} {x : E} {R B : ℝ}

theorem Local.estimate (h : Local f x R B) (v : E) (hv : ‖v‖ ≤ R/2) :
    ‖f (x+v) - f x - h.linear v‖ ≤ (‖v‖/R*(2*B)/R)*‖v‖ := by
  by_cases hz : v = 0
  · simp [hz]
  let t := ‖v‖/R
  let w := ((t:ℂ)⁻¹) • v
  have hR := h.pos
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hz
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := (div_le_iff₀ hR).mpr (by linarith)
  have hw : ‖w‖ ≤ R := by
    rw [show w = (t:ℂ)⁻¹ • v by rfl,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    unfold t
    exact le_of_eq (by field_simp)
  have he : (t:ℂ) • w = v := smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht.ne') v
  have hd : DiffContOnCl ℂ (ray f x w) (ball 0 1) := by
    simpa using h.disk (u := 0) (z := 0) (by simpa using h.pos.le) hw (by simp)
  have hb (z : ℂ) (hz' : ‖z‖ = 1) : ‖ray f x w z‖ ≤ B := by
    apply h.bound
    rw [add_sub_cancel_left,norm_smul,hz',one_mul]; linarith
  have h₀ := disk_error hd hb ht ht'
  rw [dist_comm,dist_eq_norm,← dir,← h.linear_apply] at h₀
  have h₁ := mul_le_mul_of_nonneg_left h₀ ht.le
  rw [← Real.norm_of_nonneg ht.le,← norm_smul,Real.norm_of_nonneg ht.le,smul_sub,smul_inv_smul₀ ht.ne',
    ← Complex.coe_smul,← map_smul,he] at h₁
  simp only [ray,he,zero_smul,add_zero] at h₁
  exact h₁.trans_eq (by unfold t;ring)

end KAM.I.Newton.Parameters
