import KAM.III.ProfileSmall

/-! The certified constant gives the sharp amplitude range through budget forty. -/
noncomputable section
namespace KAM.III.Profile

theorem small_budget_sharp_amplitude {T : ℝ} (hT : 0 < T) (hT' : T ≤ 40)
    (hK : K ≤ 7.241) (b : ℤ) (p : Phase) (hmax : C T = objective T b p) :
    b = 1 ∧ p.cost < 0.35 ∧ ∀ n : ℤ, 2 ≤ n.natAbs → p.seq n = 0 := by
  obtain ⟨hb,_,hv⟩ := small_budget_harmonics hT hT' b p hmax
  refine ⟨hb,?_,hv⟩
  by_contra! hz
  have hπ : 3.14 ≤ Real.pi := Real.pi_gt_d2.le
  have hq : (0.05495:ℝ)*T ≤ 2*Real.pi*p.cost := by
    have ht := mul_le_mul_of_nonneg_left hT' (by norm_num : 0 ≤ (0.05495:ℝ))
    have hp := mul_le_mul hπ hz (by norm_num : (0:ℝ) ≤ 0.35) Real.pi_pos.le
    linarith only [ht,hp]
  have hpen : penalty T p.cost ≤ 1-0.05495 := by
    have h := (le_div_iff₀ hT).2 hq
    unfold penalty
    exact max_le (by linarith) (by norm_num)
  have hobj : W ≤ objective T b p := hmax ▸ W_le_C hT.le
  have h := hobj.trans ((mul_le_mul hpen ((B_le_K b p).trans hK)
    (B_nonneg b p) (by norm_num : (0:ℝ) ≤ 1-0.05495)) :
    objective T b p ≤ (1-0.05495)*7.241)
  linarith only [h,peak_lower]

end KAM.III.Profile

