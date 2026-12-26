import KAM.I.FitHol
import KAM.I.FitTail

/-! Normalized Cauchy coefficients on the unit disk. -/
open Filter Topology Metric
open scoped NNReal
noncomputable section
namespace KAM.I.Fit
open Grid
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
variable {f : ℂ → Y} {B : ℝ}

def diskCoeff (f : ℂ → Y) (i : ℕ) := cauchyPowerSeries f 0 1 i (fun _ => 1)

omit [CompleteSpace Y] in
theorem disk_bound (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ B) (i : ℕ) :
    ‖diskCoeff f i‖ ≤ B := by
  unfold diskCoeff
  rw [cauchyPowerSeries_apply]
  apply le_trans _ (one_mul B).le
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const zero_le_one
  intro z hz
  have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  simpa [norm_smul,hn] using hb z hn

theorem disk_sum (hd : DiffContOnCl ℂ f (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun i => z^i • diskCoeff f i) (f z) := by
  have h : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 1) 0 1 := by
    simpa using (show DiffContOnCl ℂ f (ball 0 (↑(1:ℝ≥0))) by simpa using hd).hasFPowerSeriesOnBall
      (show (0:ℝ≥0) < 1 by simp)
  have he : z ∈ Metric.eball (0 : ℂ) 1 := by
    simpa using (show z ∈ Metric.eball (0:ℂ) ((1:ℝ≥0) : ENNReal) by
      rw [Metric.eball_coe]
      simpa [Metric.mem_ball] using hz)
  refine (h.hasSum_sub he).congr_fun ?_
  intro i
  simp [diskCoeff,cauchyPowerSeries,ContinuousMultilinearMap.mkPiRing_apply]

theorem disk_row (hd : DiffContOnCl ℂ f (ball 0 1)) {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun n => row n (diskCoeff f) x) atTop (𝓝 (f x)) := by
  have h := (disk_sum hd (z := x) (by simpa using hx)).tendsto_sum_nat
  simpa only [row,← Complex.ofReal_pow,Complex.coe_smul] using h

end KAM.I.Fit
