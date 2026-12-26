import KAM.I.FitShift

/-! Directional derivatives on bounded complex disks. -/
open Filter Topology Metric
open scoped NNReal
noncomputable section
namespace KAM.I.Newton.Parameters
open Fit Grid
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
variable {f : ℂ → Y} {B : ℝ}

theorem disk_deriv (hd : DiffContOnCl ℂ f (ball 0 1)) :
    HasDerivAt f (diskCoeff f 1) 0 := by
  have h : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 1) 0 1 := by
    simpa using (show DiffContOnCl ℂ f (ball 0 (↑(1:ℝ≥0))) by simpa using hd).hasFPowerSeriesOnBall
      (show (0:ℝ≥0) < 1 by simp)
  exact h.hasFPowerSeriesAt.hasDerivAt

theorem disk_error (hd : DiffContOnCl ℂ f (ball 0 1))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ B) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    dist (deriv f 0) (x⁻¹ • (f x - f 0)) ≤ x*(2*B) := by
  rw [(disk_deriv hd).deriv]
  simpa only [extract,pow_one,row,Finset.range_one,Finset.sum_singleton,pow_zero,one_smul,
    disk_zero hd] using extract_error hd hb 1 hx hx'

theorem disk_tendsto {g : ℂ → ℂ → Y}
    (hd : ∀ z ∈ ball (0:ℂ) 1, DiffContOnCl ℂ (g z) (ball 0 1))
    (hb : ∀ z ∈ ball (0:ℂ) 1, ∀ w : ℂ, ‖w‖ = 1 → ‖g z w‖ ≤ B)
    (hg : ∀ x : ℝ, 0 < x → x < 1/2 →
      DifferentiableOn ℂ (fun z => g z x) (ball 0 1)) :
    Tendsto (fun x : ℝ => x⁻¹ • (g x x - g x 0)) (𝓝[>] 0) (𝓝 (deriv (g 0) 0)) := by
  have h0 : (0:ℂ) ∈ ball (0:ℂ) 1 := by simp
  have ht := ((diskCoeff_hol isOpen_ball hd hb hg 1).continuousOn.continuousAt
    (isOpen_ball.mem_nhds h0)).tendsto.comp
    ((Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  simp only [Function.comp_def] at ht
  rw [(disk_deriv (hd 0 h0)).deriv]
  apply ht.congr_dist
  have hl : Tendsto (fun x : ℝ => x*(2*B)) (𝓝[>] 0) (𝓝 (0*(2*B))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
  rw [zero_mul] at hl
  refine squeeze_zero' (Eventually.of_forall fun x => dist_nonneg) ?_ hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with x hx hx'
  have hx0 : 0 < x := hx
  have hx1 : x < 1/2 := hx'
  have hx2 : (x:ℂ) ∈ ball (0:ℂ) 1 := by
    simp [abs_of_pos hx0]; linarith
  rw [← (disk_deriv (hd _ hx2)).deriv]
  exact disk_error (hd _ hx2) (hb _ hx2) hx0 hx1.le

end KAM.I.Newton.Parameters
