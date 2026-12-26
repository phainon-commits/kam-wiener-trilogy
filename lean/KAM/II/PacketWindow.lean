import Mathlib.Analysis.Calculus.Deriv.Pow
import KAM.II.LagRows
import KAM.II.PacketWeight
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

noncomputable section
namespace KAM.II.Packet
open I.Strip MeasureTheory

def window (l y : ℝ) : ℝ := (1-(y/l)^2)^2

def windowD (l y : ℝ) : ℝ := -4*(y/l)*(1-(y/l)^2)/l

def windowDD (l y : ℝ) : ℝ := (-4+12*(y/l)^2)/l^2

theorem window_deriv (l y : ℝ) : HasDerivAt (window l) (windowD l y) y := by
  have h := (hasDerivAt_id y).div_const l
  unfold window windowD
  convert ((hasDerivAt_const y (1:ℝ)).sub (h.pow 2)).pow 2 using 1
  all_goals try rfl
  all_goals simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
  all_goals ring

theorem windowD_deriv (l y : ℝ) : HasDerivAt (windowD l) (windowDD l y) y := by
  have h := (hasDerivAt_id y).div_const l
  unfold windowD windowDD
  convert ((((hasDerivAt_const y (-4:ℝ)).mul h).mul
    ((hasDerivAt_const y (1:ℝ)).sub (h.pow 2))).div_const l) using 1
  all_goals try rfl
  all_goals simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
  all_goals ring

theorem window_endpoints (l : ℝ) (hl : 0 < l) :
    window l l = 0 ∧ window l (-l) = 0 ∧ windowD l l = 0 ∧ windowD l (-l) = 0 := by
  simp [window, windowD, hl.ne']

theorem window_bounds (l y : ℝ) (hl : 0 < l) (hy : |y| ≤ l) :
    |window l y| ≤ 1 ∧ |windowD l y| ≤ 4/l ∧ |windowDD l y| ≤ 16/l^2 := by
  have h : |y/l| ≤ 1 := by rw [abs_div, abs_of_pos hl]; exact (div_le_one₀ hl).2 hy
  have ht : (y/l)^2 ≤ 1 := by
    rw [← sq_abs (y/l)]
    nlinarith [mul_nonneg (abs_nonneg (y/l)) (sub_nonneg.mpr h)]
  have hs : 0 ≤ (y/l)^2 := sq_nonneg _
  have hu : 0 ≤ 1-(y/l)^2 := by linarith
  have hu₁ : 1-(y/l)^2 ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [window, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hu₁)]
  · unfold windowD
    rw [abs_div, abs_of_pos hl, div_le_div_iff_of_pos_right hl,
      abs_mul, abs_mul, abs_of_nonneg hu]

    norm_num
    calc
      4 * |y/l| * (1-(y/l)^2) ≤ 4*1*(1-(y/l)^2) :=
        mul_le_mul_of_nonneg_right (by linarith) hu
      _ ≤ 4 := by linarith
  · rw [windowDD, abs_div, abs_of_pos (sq_pos_of_pos hl), div_le_div_iff_of_pos_right (sq_pos_of_pos hl)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem window_integral (l : ℝ) (hl : 0 < l) :
    (∫ y in -l..l, window l y) = 16*l/15 := by
  let F : ℝ → ℝ := fun y => y - 2*y^3/(3*l^2) + y^5/(5*l^4)
  have hF (y : ℝ) : HasDerivAt F (window l y) y := by
    have h := hasDerivAt_id y
    unfold F window
    convert (h.sub (((hasDerivAt_const y (2:ℝ)).mul (h.pow 3)).div_const (3*l^2))).add
      ((h.pow 5).div_const (5*l^4)) using 1
    all_goals try rfl
    all_goals simp only [id_eq]
    all_goals field_simp [hl.ne']
    ring
  have hc : Continuous (window l) := by unfold window; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)
    (hc.intervalIntegrable _ _)]
  unfold F
  field_simp [hl.ne']
  ring

theorem parts_zero (a b : ℝ) (f df g dg : ℝ → ℂ)
    (hf : ∀ y, HasDerivAt f (df y) y) (hg : ∀ y, HasDerivAt g (dg y) y)
    (hdf : Continuous df) (hdg : Continuous dg) (hfa : f a = 0) (hfb : f b = 0) :
    (∫ y in a..b, f y * dg y) = -(∫ y in a..b, df y * g y) := by
  have hfc := continuous_iff_continuousAt.mpr (fun y => (hf y).continuousAt)
  have hgc := continuous_iff_continuousAt.mpr (fun y => (hg y).continuousAt)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hfc.continuousOn
    hgc.continuousOn (fun y _ => hf y) (fun y _ => hg y) (hdf.intervalIntegrable a b)
    (hdg.intervalIntegrable a b), hfa, hfb, zero_mul, zero_mul, sub_self, zero_sub]

end KAM.II.Packet




