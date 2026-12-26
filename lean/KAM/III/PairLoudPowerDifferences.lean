import KAM.III.PairLoudPowerShift

noncomputable section
namespace KAM.III.History.Loud
open Filter

universe u
variable {ι : Type*} {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem ProfilePower.fixed_step {l : Filter ι} {U : ι → ℝ} {f : ι → E → F} {v : ι → E}
    {a b : ℝ} (hU : Tendsto U l atTop) (hf : ProfilePower l U f a)
    (hv : ScalarPower l U (fun i => ‖v i‖) b) (hb : b < 0) :
    ProfilePower l U (fun i => profileStep (v i) (f i)) (a+b) := by
  intro n
  obtain ⟨A,hA,ha⟩ := hf (n+1)
  obtain ⟨B,hB,hv⟩ := hv
  refine ⟨shiftCost n 1*A*B,mul_nonneg (mul_nonneg (shiftCost_nonneg n zero_le_one) hA) hB,?_⟩
  filter_upwards [ha,hv,pow_eventual_le_one hU (B:=B) hb,hU.eventually (eventually_gt_atTop 0)]
    with i ha hv hi hUi
  rw [abs_of_nonneg (norm_nonneg _)] at hv
  refine (ha.fixed_first (hv.trans hi)).mono ?_
  rw [Real.rpow_add hUi]
  exact (mul_le_mul_of_nonneg_left hv (mul_nonneg (shiftCost_nonneg n zero_le_one) ha.nonneg)).trans_eq (by ring)

theorem ProfilePower.fixed_even {l : Filter ι} {U : ι → ℝ} {f : ι → E → F} {v : ι → E}
    {a b : ℝ} (hU : Tendsto U l atTop) (hf : ProfilePower l U f a)
    (hv : ScalarPower l U (fun i => ‖v i‖) b) (hb : b < 0) :
    ProfilePower l U (fun i => profileSecond (v i) (f i)) (a+2*b) := by
  intro n
  obtain ⟨A,hA,ha⟩ := hf (n+2)
  obtain ⟨B,hB,hv⟩ := hv
  refine ⟨2*binomBudget n*shiftCost n 1*A*B^2,by positivity [binomBudget_nonneg n,shiftCost_nonneg n zero_le_one],?_⟩
  filter_upwards [ha,hv,pow_eventual_le_one hU (B:=B) hb,hU.eventually (eventually_gt_atTop 0)]
    with i ha hv hi hUi
  rw [abs_of_nonneg (norm_nonneg _)] at hv
  refine (ha.fixed_second (hv.trans hi)).mono ?_
  rw [Real.rpow_add hUi,show (2:ℝ)*b=b*2 by ring,Real.rpow_mul hUi.le,Real.rpow_two]
  have H := pow_le_pow_left₀ (norm_nonneg _) hv 2
  exact (mul_le_mul_of_nonneg_left H (by positivity [binomBudget_nonneg n,shiftCost_nonneg n zero_le_one,
    ha.nonneg])).trans_eq (by ring)

theorem ProfilePower.fixed_odd {l : Filter ι} {U : ι → ℝ} {f : ι → E → F} {v : ι → E}
    {a b : ℝ} (hU : Tendsto U l atTop) (hf : ProfilePower l U f a)
    (hv : ScalarPower l U (fun i => ‖v i‖) b) (hb : b < 0) :
    ProfilePower l U (fun i x => f i (x+v i)-f i (x-v i)-2 • fderiv ℝ (f i) x (v i)) (a+2*b) := by
  intro n
  obtain ⟨A,hA,ha⟩ := hf (n+2)
  obtain ⟨B,hB,hv⟩ := hv
  refine ⟨2*binomBudget n*shiftCost n 1*A*B^2,by positivity [binomBudget_nonneg n,shiftCost_nonneg n zero_le_one],?_⟩
  filter_upwards [ha,hv,pow_eventual_le_one hU (B:=B) hb,hU.eventually (eventually_gt_atTop 0)]
    with i ha hv hi hUi
  rw [abs_of_nonneg (norm_nonneg _)] at hv
  refine (ha.centered_first (hv.trans hi)).mono ?_
  rw [Real.rpow_add hUi,show (2:ℝ)*b=b*2 by ring,Real.rpow_mul hUi.le,Real.rpow_two]
  have H := pow_le_pow_left₀ (norm_nonneg _) hv 2
  exact (mul_le_mul_of_nonneg_left H (by positivity [binomBudget_nonneg n,shiftCost_nonneg n zero_le_one,
    ha.nonneg])).trans_eq (by ring)

end KAM.III.History.Loud
