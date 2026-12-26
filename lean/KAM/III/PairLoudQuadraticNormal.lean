import KAM.III.PairLoudCoordinateDeriv
import KAM.III.PairLoudStationaryLower

noncomputable section
namespace KAM.III.History.LoudPhase

theorem expSecondQuotient_zero : expSecondQuotient 0=1 := by
  have H (t : ℝ) : HasDerivAt (fun t : ℝ => t-t^2/2) (1-t) t := by
    have hh : HasDerivAt (fun t : ℝ => t-t^2/2) (1-2*t/2) t := by
      simpa only [Pi.sub_apply,Pi.pow_apply,id_eq,show (2:ℕ)-1=1 by decide,pow_one,mul_one,Nat.cast_ofNat] using!
        (hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)
    rwa [show 1-2*t/2=1-t by ring] at hh
  unfold expSecondQuotient
  simp only [zero_mul,Real.exp_zero,mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t)
    ((by fun_prop : Continuous (fun t : ℝ => 1-t)).intervalIntegrable _ _)]
  ring

theorem stationaryCoordinate_at_zero (y₀ y : ℝ) : stationaryCoordinate 0 y₀ y=y-y₀ := by
  simp [stationaryCoordinate,expSecondQuotient_zero]

theorem stationaryCoordinate_smooth {n : ℕ∞} : ContDiff ℝ n (fun z : ℝ × ℝ =>
    stationaryCoordinate z.1 0 z.2) := by
  have hH : ContDiff ℝ n expSecondQuotient := by
    rw [← funext expMoment_zero]
    exact (expMoment_smooth 0).of_le (WithTop.coe_le_coe.mpr le_top)
  have hh : ContDiff ℝ n (fun z : ℝ × ℝ => expSecondQuotient (z.1*(z.2-0))) :=
    hH.comp (contDiff_fst.mul (contDiff_snd.sub contDiff_const))
  have hp (z : ℝ×ℝ) : 0 < expSecondQuotient (z.1*(z.2-0)) :=
    (Real.exp_pos _).trans_le (expSecondQuotient_bounds _).1
  exact (contDiff_snd.sub contDiff_const).mul (hh.sqrt (fun z => (hp z).ne'))

theorem phase_stationary_normal {U L η P : ℝ} (hη : η ≠ 0)
    (l : ℤ) {y₀ : ℝ} (h₀ : L*Real.exp (η*y₀)=(l:ℝ)*P) (y : ℝ) :
    phase U L η P l y =
      phase U L η P l y₀+(L*η/U*Real.exp (η*y₀))*stationaryCoordinate η y₀ y^2/2 := by
  have he : η*y=η*y₀+η*(y-y₀) := by ring
  rw [stationaryCoordinate_sq hη]
  unfold phase
  rw [he,Real.exp_add,← h₀]
  field_simp
  ring

end KAM.III.History.LoudPhase
