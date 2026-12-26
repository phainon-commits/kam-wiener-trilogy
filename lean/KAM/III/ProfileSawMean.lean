import KAM.III.ProfileShiftMeasure
import KAM.III.PairLoudGenuine

/-! Normalization of the preliminary periodic displacement. -/
noncomputable section
namespace KAM.III.Profile
open KAM.III.History.LoudPhase KAM.III.History.Loud Set

theorem smoothSaw_reflect {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    smoothSaw ε (1-x) = -smoothSaw ε x := by
  have hzero : smoothSaw ε 0 = 0 := by
    unfold smoothSaw extendChart periodize
    dsimp only
    rw [show Int.fract (0:ℝ)=0 by simp [Int.fract],
      interior_zero (by linarith) (by linarith) (Or.inl (by linarith)),zero_mul]
  have hone : smoothSaw ε 1 = 0 := by simpa only [zero_add,hzero] using smoothSaw_periodic ε 0
  rcases hx.1.eq_or_lt with hx0|hx0
  · rw [← hx0,sub_zero,hone,hzero,neg_zero]
  rcases hx.2.eq_or_lt with hx1|hx1
  · rw [hx1,sub_self,hzero,hone,neg_zero]
  have hxx : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0.le,hx1⟩
  have hy : Int.fract (1-x) = 1-x := Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
  unfold smoothSaw extendChart periodize
  dsimp only
  rw [hxx,hy]
  have hs : History.LoudPhase.interior (ε/2) ε (1-ε) (1-ε/2) (1-x) =
      History.LoudPhase.interior (ε/2) ε (1-ε) (1-ε/2) x := by
    unfold History.LoudPhase.interior
    rw [show (1-x-ε/2)/(ε-ε/2)=(1-ε/2-x)/(1-ε/2-(1-ε)) by congr 1 <;> ring,
      show (1-ε/2-(1-x))/(1-ε/2-(1-ε))=(x-ε/2)/(ε-ε/2) by congr 1 <;> ring,mul_comm]
  rw [hs]
  ring

theorem smoothSaw_zero_mean {ε : ℝ} (hε : 0 < ε) :
    (∫ x in (0:ℝ)..1, smoothSaw ε x) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (smoothSaw ε) 1
  simp only [sub_self,sub_zero] at h
  have h' : (∫ x in (0:ℝ)..1, smoothSaw ε (1-x)) =
      ∫ x in (0:ℝ)..1, -smoothSaw ε x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact smoothSaw_reflect hε hx
  rw [h',intervalIntegral.integral_neg] at h
  linarith

theorem smoothSaw_scaled_zero_mean {ε : ℝ} (hε : 0 < ε) {D : ℕ} (hD : 0 < D) :
    (∫ x in (0:ℝ)..1, smoothSaw ε ((D:ℝ)*x)) = 0 := by
  let F (x : ℝ) : ℂ := smoothSaw ε x
  have hF : KAM.III.Cells.Field F :=
    ⟨Complex.continuous_ofReal.measurable.comp ((smoothSaw_smooth hε 0).continuous.measurable),
      ⟨1/2,fun x => by simpa [F,Real.norm_eq_abs] using smoothSaw_bound ε x⟩⟩
  have hper : Function.Periodic F 1 := fun x => congrArg Complex.ofReal (smoothSaw_periodic ε x)
  have h := integral_periodic_nat_scale F hF hper hD
  apply Complex.ofReal_injective
  dsimp [F] at h
  rw [intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal] at h
  simpa only [smoothSaw_zero_mean hε,Complex.ofReal_zero] using h

end KAM.III.Profile
