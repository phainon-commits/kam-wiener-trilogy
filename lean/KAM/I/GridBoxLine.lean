import KAM.I.GridBoxDisk

/-! Holomorphic diagonal slices of the independent bidisk. -/
noncomputable section
namespace KAM.I.Shell.Box
open Newton Strip Metric
open Wiener (X L1)
variable {ω τ γ C r q ν A s : ℝ} {a b : X} (h : Box ω τ γ C r q ν A a b)

def slice (h : Box ω τ γ C r q ν A a b) (s η : ℝ) (z : ℂ) :=
  h.output s z (η*z)

theorem slice_zero (hω : Irrational ω) (hs : 0 ≤ s) (η : ℝ) :
    h.slice s η 0 = 0 := by rw [slice,mul_zero,h.output_zero hω hs]

theorem load_scale (η : ℝ) (z : ℂ) : h.load z (η*z) = z • h.load 1 η := by
  simp only [load,baseForce,shift,smul_add,smul_smul,mul_one]
  rw [mul_comm z (((A*q:ℝ):ℂ)⁻¹),
    show ((A*ν:ℝ):ℂ)⁻¹*((η:ℂ)*z) = z*(((A*ν:ℝ):ℂ)⁻¹*η) by ring]

theorem solution (hω : Irrational ω) (hs : 0 ≤ s)
    {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) :
    Jet.SolutionDisk ω s (h.load 1 η) (h.slice s η) := by
  have he (z : ℂ) (hz : ‖z‖ ≤ 2) : ‖η*z‖ ≤ 4 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hη]
    exact (mul_le_of_le_one_left (norm_nonneg _) hη').trans (hz.trans (by norm_num))
  have ht (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) : ‖(x:ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg hx.le];linarith
  have hr (z : ℂ) (hz : ‖z‖ ≤ 2) :
      Jet.read s (h.slice s η z) = h.liftSeq z (η*z) :=
    chart_read (h.poly hs hz (he z hz)).1
  constructor
  · apply Fit.disk_of_open (closedBall_subset_ball (by norm_num : (1:ℝ) < 2))
    have hz : ∀ x ∈ ball (0:ℂ) 2, ‖x‖ ≤ 2 := fun x hx => by simpa using (mem_ball.mp hx).le
    exact h.output_hol hs isOpen_ball differentiableOn_id
      (differentiableOn_id.const_mul (η:ℂ)) hz (fun x hx => he x (hz x hx))
  · exact ⟨_,fun z hz => (h.poly hs (hz.trans (by norm_num))
      (he z (hz.trans (by norm_num)))).2⟩
  · exact h.slice_zero hω hs η
  · intro t hp hp'
    have hh := ht t hp hp'
    rw [hr t hh]
    exact (h.ready hh (he t hh)).sol.normalized
  intro t hp hp' k _
  have hh := ht t hp hp'
  rw [hr t hh]
  have ha := (h.ready hh (he t hh)).sol
  rw [h.load_scale] at ha
  exact congrFun (coefficient_eq (radius_pos h.qpos).le ha (h.total_force 1 η)) k

end KAM.I.Shell.Box
