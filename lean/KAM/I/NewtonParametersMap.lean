import KAM.I.NewtonParametersLine

/-! Continuous complex linearity of the directional derivative. -/
open Filter Topology Metric
noncomputable section
namespace KAM.I.Newton.Parameters.Local
open Fit
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
variable {f : E → Y} {x : E} {R B : ℝ} (h : Local f x R B)
include h

theorem add (u v : E) : dir f x (u+v) = dir f x u + dir f x v := by
  let a := R/(1+‖u‖+‖v‖)
  have hR := h.pos
  have ha : 0 < a := by unfold a; positivity
  have he : a*(1+‖u‖+‖v‖) = R := by unfold a; field_simp
  have hu : ‖(a:ℂ) • u‖ ≤ R := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le,← he]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v]) ha.le
  have hv : ‖(a:ℂ) • v‖ ≤ R := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le,← he]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg u]) ha.le
  have hh := h.add_small hu hv
  rw [← smul_add,h.homogeneous,h.homogeneous,h.homogeneous,← smul_add] at hh
  exact (smul_right_injective _ (Complex.ofReal_ne_zero.mpr ha.ne')) hh

theorem bound_small {v : E} (hv : ‖v‖ ≤ R) : ‖dir f x v‖ ≤ B := by
  have hd : DiffContOnCl ℂ (ray f x v) (ball 0 1) := by
    simpa using h.disk (u := 0) (z := 0) (by simpa using h.pos.le) hv (by simp)
  rw [dir,(disk_deriv hd).deriv]
  apply disk_bound
  intro z hz
  apply h.bound
  rw [add_sub_cancel_left,norm_smul,hz,one_mul]
  linarith [h.pos]

theorem bound_all (v : E) : ‖dir f x v‖ ≤ B/R*‖v‖ := by
  by_cases hv : v = 0
  · have e := h.homogeneous v 0
    simp only [zero_smul] at e
    simp [hv,e]
  have hR := h.pos
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hh : ‖((R/‖v‖:ℝ):ℂ) • v‖ ≤ R := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by field_simp)
  have he := h.bound_small hh
  rw [h.homogeneous,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at he
  field_simp at he ⊢
  nlinarith

def linear : E →L[ℂ] Y :=
  LinearMap.mkContinuous
    { toFun := dir f x
      map_add' := h.add
      map_smul' := fun c v => h.homogeneous v c }
    (B/R) h.bound_all

theorem linear_apply (v : E) : h.linear v = dir f x v := rfl

end KAM.I.Newton.Parameters.Local
