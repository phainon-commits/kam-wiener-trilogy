import KAM.III.PairLoudDividedL1
import KAM.III.PairLoudStationaryLower

noncomputable section
namespace KAM.III.History.LoudPhase
open MeasureTheory KAM.II.Packet

def gaussianBump (x : ℝ) : ℂ := Real.exp (-x^2)
def gaussianBumpD (x : ℝ) : ℂ := -2*(x:ℂ)*gaussianBump x
def gaussianBumpDD (x : ℝ) : ℂ := (4*(x:ℂ)^2-2)*gaussianBump x

theorem gaussianBump_deriv (x : ℝ) : HasDerivAt gaussianBump (gaussianBumpD x) x := by
  have h := ofReal_deriv (((hasDerivAt_id x).pow 2).neg.exp)
  have he : gaussianBump = (fun y : ℝ => (Real.exp ((-id ^ 2) y):ℂ)) := rfl
  rw [he]
  convert h using 1
  all_goals first
    | rfl
    | (unfold gaussianBumpD gaussianBump; simp; ring)

theorem gaussianBump_second (x : ℝ) : HasDerivAt gaussianBumpD (gaussianBumpDD x) x := by
  have h := ((ofReal_deriv (hasDerivAt_id x)).const_mul (-2)).mul (gaussianBump_deriv x)
  convert h using 1
  all_goals first
    | rfl
    | (simp [gaussianBumpDD,gaussianBumpD]; ring)

theorem gaussianBump_integrable : Integrable gaussianBump := by
  have h := integrable_cexp_neg_mul_sq (b:=1) (by norm_num)
  convert h using 1
  funext x
  unfold gaussianBump
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

theorem gaussianBumpD_integrable : Integrable gaussianBumpD := by
  have h := (integrable_mul_cexp_neg_mul_sq (b:=1) (by norm_num)).const_mul (-2)
  convert h using 1
  funext x
  unfold gaussianBumpD gaussianBump
  rw [Complex.ofReal_exp]
  push_cast
  rw [neg_one_mul]
  ring

theorem gaussianBump_bounds (x : ℝ) :
    ‖gaussianBump x‖ ≤ 1 ∧ ‖gaussianBumpD x‖ ≤ 2 ∧ ‖gaussianBumpDD x‖ ≤ 6 := by
  have he : Real.exp (-x^2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_monotone (neg_nonpos.mpr (sq_nonneg _))
  have hxe : x^2*Real.exp (-x^2) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (x^2)]
  have hxa : |x| *Real.exp (-x^2) ≤ 1 := by
    by_cases h : |x| ≤ 1
    · exact (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans (by simpa using he)
    · have hsq : |x| ≤ x^2 := by
        rw [← sq_abs x]
        simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right (le_of_not_ge h) (abs_nonneg x)
      exact (mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)).trans hxe
  have hnorm : ‖gaussianBump x‖=Real.exp (-x^2) := by
    rw [gaussianBump,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine ⟨hnorm.trans_le he,?_,?_⟩
  · rw [gaussianBumpD,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    norm_num only [Complex.norm_ofNat,hnorm]
    linarith only [hxa]
  · rw [gaussianBumpDD,norm_mul,hnorm]
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_nonneg _)).trans ?_
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    norm_num only [Complex.norm_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hxe (by norm_num : (0:ℝ)≤4),
      mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2)]

end KAM.III.History.LoudPhase
