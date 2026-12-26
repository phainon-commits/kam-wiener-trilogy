import KAM.I.NewtonParametersDisk

/-! Additivity of the directional derivative by varying the base point. -/
open Filter Topology Metric
noncomputable section
namespace KAM.I.Newton.Parameters
open Fit
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {f : E → Y} {x : E} {R B : ℝ}

def ray (f : E → Y) (x v : E) : ℂ → Y := fun z => f (x + z • v)
def dir (f : E → Y) (x v : E) := deriv (ray f x v) 0

structure Local (f : E → Y) (x : E) (R B : ℝ) : Prop where
  pos : 0 < R
  bound : ∀ y, ‖y-x‖ ≤ 2*R → ‖f y‖ ≤ B
  line : ∀ y v z, ‖y + z • v - x‖ ≤ 2*R → DifferentiableAt ℂ (ray f y v) z

namespace Local
variable (h : Local f x R B) {u v : E}

include h in
theorem base (v : E) : HasDerivAt (ray f x v) (dir f x v) 0 :=
  (h.line x v 0 (by simp [h.pos.le])).hasDerivAt

include h in
theorem homogeneous (v : E) (c : ℂ) : dir f x (c • v) = c • dir f x v := by
  have hh := (h.base v).scomp_of_eq 0 ((hasDerivAt_id' (0:ℂ)).mul_const c) (by simp)
  unfold dir
  rw [show ray f x (c • v) = ray f x v ∘ (fun z : ℂ => z * c) by
    funext z; simp [ray,smul_smul]]
  simpa only [one_mul,dir] using hh.deriv

theorem near {x : E} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) {z w : ℂ} (hz : ‖z‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) : ‖x + z • u + w • v - x‖ ≤ 2*R := by
  rw [add_assoc,add_sub_cancel_left]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  linarith [mul_le_of_le_one_left (norm_nonneg u) hz,mul_le_of_le_one_left (norm_nonneg v) hw]

include h in
theorem disk (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    DiffContOnCl ℂ (ray f (x+z • u) v) (ball 0 1) := by
  have hd (w : ℂ) (hw : w ∈ closedBall (0:ℂ) 1) :=
    h.line (x+z • u) v w (near hu hv hz (by simpa using hw))
  exact ⟨fun w hw => (hd w (ball_subset_closedBall hw)).differentiableWithinAt,
    fun w hw => (hd w (closure_ball_subset_closedBall hw)).continuousAt.continuousWithinAt⟩

variable [CompleteSpace Y]

include h in
theorem shifted (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    Tendsto (fun t : ℝ => t⁻¹ • (f (x + (t:ℂ) • u + (t:ℂ) • v) - f (x + (t:ℂ) • u)))
      (𝓝[>] 0) (𝓝 (dir f x v)) := by
  let g (z : ℂ) := ray f (x + z • u) v
  have hd (z) (hz : z ∈ ball (0:ℂ) 1) := h.disk hu hv (z := z) (by simpa using (mem_ball.mp hz).le)
  have hb (z) (hz : z ∈ ball (0:ℂ) 1) (w : ℂ) (hw : ‖w‖ = 1) : ‖g z w‖ ≤ B :=
    h.bound _ (near hu hv (by simpa using (mem_ball.mp hz).le) hw.le)
  have hg (t : ℝ) (ht : 0 < t) (ht' : t < 1/2) :
      DifferentiableOn ℂ (fun z => g z t) (ball 0 1) := by
    rw [show (fun z => g z t) = ray f (x+(t:ℂ) • v) u by
      funext z; simp only [g,ray,add_right_comm]]
    intro z hz
    exact (h.line _ _ _ (near hv hu (by simp [abs_of_pos ht];linarith)
      (by simpa using (mem_ball.mp hz).le))).differentiableWithinAt
  simpa only [g,ray,dir,Complex.ofReal_zero,zero_smul,add_zero] using
    disk_tendsto (g := g) hd hb hg

include h in
theorem add_small (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    dir f x (u+v) = dir f x u + dir f x v := by
  have hl (a : E) := h.shifted (u := 0) (v := a) (by simpa using h.pos.le)
  have hu' := hl u hu
  simp only [smul_zero,add_zero] at hu'
  have ha := hu'.add (h.shifted hu hv)
  simp only [← smul_add,sub_add_sub_cancel',add_assoc,← smul_add] at ha
  have hreal : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne')
  have hb := (hasDerivAt_iff_tendsto_slope_zero.mp (h.base (u+v))).comp hreal
  refine tendsto_nhds_unique ?_ ha
  simpa only [ray,zero_add,zero_smul,add_zero,Function.comp_def,← Complex.ofReal_inv,Complex.coe_smul] using hb

end Local
end KAM.I.Newton.Parameters
