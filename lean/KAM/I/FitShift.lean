import KAM.I.FitRectangle

/-! Removing a factor of the radius by shifting the Cauchy coefficients. -/
open Filter Topology Metric
noncomputable section
namespace KAM.I.Fit
open Grid
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
variable {f : ℂ → Y}

theorem disk_zero (hd : DiffContOnCl ℂ f (ball 0 1)) : diskCoeff f 0 = f 0 := by
  have h := (disk_row hd (x := 0) (by simp)).comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun _ : ℕ => diskCoeff f 0) atTop (𝓝 (f 0)) := by
    simpa only [Function.comp_def,row_step,zero_smul,add_zero,Complex.ofReal_zero] using h
  exact tendsto_nhds_unique tendsto_const_nhds h1

theorem disk_shift (hd : DiffContOnCl ℂ f (ball 0 1)) (hz : f 0 = 0)
    {x : ℝ} (hp : 0 < x) (hx : x < 1) :
    Tendsto (fun n => row n (fun i => diskCoeff f (i+1)) x) atTop (𝓝 (x⁻¹ • f x)) := by
  have h := (disk_row hd (x := x) (by rwa [abs_of_pos hp])).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,row_step,disk_zero hd,hz,zero_add,inv_smul_smul₀ hp.ne'] using
    h.const_smul x⁻¹

omit [CompleteSpace Y] in
theorem disk_of_open {S : Set ℂ} (hs : closedBall (0 : ℂ) 1 ⊆ S) (hd : DifferentiableOn ℂ f S) :
    DiffContOnCl ℂ f (ball 0 1) := by
  exact ⟨hd.mono (ball_subset_closedBall.trans hs),
    hd.continuousOn.mono (closure_ball_subset_closedBall.trans hs)⟩

end KAM.I.Fit
