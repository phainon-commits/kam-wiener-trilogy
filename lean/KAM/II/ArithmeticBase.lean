import KAM.II.GcdReduceBase
import KAM.II.FixedGrowth

/-! The common contribution of the first and last convergent.
If the last denominator is not observable, the baseline suffices. -/
noncomputable section
namespace KAM.II
open I I.Strip

variable {ω τ γ r s t B V W : ℝ} {N : ℕ}

def baseCost (γ A : ℝ) :=
  max (1+Real.sqrt ((2*Real.pi)^2)) (gainCost A*Real.sqrt (Fixed.growth γ))

theorem baseCost_ge (γ A : ℝ) : 1 ≤ baseCost γ A :=
  le_max_of_le_left (le_add_of_nonneg_right (Real.sqrt_nonneg _))

namespace Window
variable (w : Window ω N)

theorem envelope_factor (a : Assumptions ω τ γ r s)
    (ht : 0 ≤ t) (hb : 0 ≤ B) (hc : W ≤ B*V) :
    w.envelope (r-s) t W ≤ (1+Real.sqrt B)*w.envelope (r-s) t V := by
  have he := (w.envelope_pos a t V).le
  have hs := Real.sqrt_nonneg B
  apply (w.envelope_mono _ ht hc).trans
  rw [one_add_mul]
  apply max_le ((w.rho_envelope ..).trans (le_add_of_nonneg_right (mul_nonneg hs he)))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (w.gain_envelope _ t V) hs).trans
    (le_add_of_nonneg_left he))
  rw [mul_left_comm (t*((N:ℝ)+1)) B,Real.sqrt_mul hb]
  exact le_of_eq (by ring)

theorem base_growth (a : Assumptions ω τ γ r s) :
    w.baseWeight r ≤ Fixed.growth γ*w.P := by
  obtain ⟨hw,n,he⟩ := w.genuine
  unfold baseWeight jumpWeight P Q
  rw [he]
  exact Fixed.T_growth hw a n

theorem base_available (hw : Irrational ω) (r : ℝ) (hn : w.P ≤ N) :
    w.baseWeight r ≤ (2*Real.pi)^2*singleMaximum ω r w.P N := by
  apply max_le ((GcdReduce.ge_one hw r w.P (w.u.hq.trans hn)).trans
    (GcdReduce.upper hw r w.P N))
  apply (w.jump_last r).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [singletonWeight,Nat.gcd_self] using GcdReduce.single_le ω r w.P hn

theorem cost_limit (a : Assumptions ω τ γ r s) (hu : t ≤ 1)
    (hb : 0 < B) (hc : 0 ≤ W) (h : ((N:ℝ)+1)*W ≤ B*(w.P:ℝ)^2) :
    w.envelope (r-s) t W ≤ max 1 (gainCost (r-s)*Real.sqrt B)*rho ω (r-s) N := by
  have hh := (mul_le_of_le_one_left (mul_nonneg (first_pos N).le hc) hu).trans h
  rw [← mul_assoc] at hh
  have hp := w.Ppos
  have he : Real.sqrt (t*((N:ℝ)+1)*W)/w.P ≤ Real.sqrt B := by
    rw [div_le_iff₀ hp]
    simpa only [Real.sqrt_mul hb.le,Real.sqrt_sq hp.le] using Real.sqrt_le_sqrt hh
  apply max_le (le_mul_of_one_le_left (a.rho_pos N).le (le_max_left _ _))
  rw [mul_div_assoc]
  refine (mul_le_mul (w.gain_rho a) he (by positivity)
    (mul_nonneg (gainCost_pos _).le (a.rho_pos N).le)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (a.rho_pos N).le

theorem base_sparse (a : Assumptions ω τ γ r s) (ht : 0 < t) (hu : t ≤ 1) :
    w.envelope (r-s) t (w.baseWeight r) ≤
      baseCost γ (r-s)*w.envelope (r-s) t (singleMaximum ω r w.P N) := by
  rcases le_or_gt w.P N with hn|hn
  · exact (w.envelope_factor a ht.le (sq_nonneg _) (w.base_available a.irr r hn)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (w.envelope_pos a t _).le)
  have hk : (N:ℝ)+1 ≤ w.P := by exact_mod_cast hn
  have h₁ := mul_le_mul hk (w.base_growth a) (w.baseWeight_pos r).le w.Ppos.le
  rw [mul_left_comm,← sq] at h₁
  exact (w.cost_limit a hu (Fixed.growth_pos γ) (w.baseWeight_pos r).le h₁).trans
    (mul_le_mul (max_le (baseCost_ge ..) (le_max_right _ _)) (w.rho_envelope ..)
      (a.rho_pos N).le (zero_le_one.trans (baseCost_ge ..)))

theorem smooth_one (a : Assumptions ω τ γ r s) (ht : 0 ≤ t)
    (hr : 2*τ+2 ≤ r) :
    w.envelope (r-s) t (w.curvature r) ≤ (1+Real.sqrt ((γ⁻¹)^2))*w.envelope (r-s) t 1 := by
  apply w.envelope_factor a ht (sq_nonneg _)
  simpa only [max_eq_left (by linarith : 2+2*τ-r ≤ 0),Real.rpow_zero] using w.regular_curvature a

end Window
end KAM.II
