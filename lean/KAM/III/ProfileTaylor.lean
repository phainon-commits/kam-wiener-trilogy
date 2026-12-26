import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import KAM.III.ProfileWitness

/-! Taylor bounds with constants for the small-amplitude onset argument. -/
noncomputable section
namespace KAM.III.Profile
open MeasureTheory Set
open scoped ComplexConjugate

theorem monomial_integral_zero (n : ℕ) (t : ℝ) :
    (∫ v in (0:ℝ)..t, v^n) = t^(n+1)/((n+1:ℕ):ℝ) := by
  let F := fun v : ℝ => v^(n+1)/((n+1:ℕ):ℝ)
  have h (v : ℝ) : HasDerivAt F (v^n) v := by
    have hh := ((hasDerivAt_id v).pow (n+1)).div_const ((n+1:ℕ):ℝ)
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    convert hh using 1 <;> first | rfl |
      (simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,id_eq,mul_one]; field_simp [hn])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((continuous_id.pow n).intervalIntegrable _ _)]
  simp [F]

theorem linear_integral_zero (t : ℝ) : (∫ v in (0:ℝ)..t, v) = t^2/2 := by
  rw [show (fun v : ℝ => v) = (fun v : ℝ => v^1) from by funext; rw [pow_one], monomial_integral_zero]; norm_num

theorem cos_quadratic (t : ℝ) : 1-t^2/2 ≤ Real.cos t := by
  simpa [Complex.exp_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_im] using re_exp_quadratic t

theorem sin_cubic_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t-Real.sin t ∧ t-Real.sin t ≤ t^3/6 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun v : ℝ => v-Real.sin v) (f':=fun v => 1-Real.cos v)
    (fun v _ => (hasDerivAt_id v).sub (Real.hasDerivAt_sin v))
    ((continuous_const.sub Real.continuous_cos).intervalIntegrable (0:ℝ) t)
  simp only [Real.sin_zero,sub_zero] at h
  rw [← h]
  constructor
  · exact intervalIntegral.integral_nonneg ht (fun v _ => sub_nonneg.mpr (Real.cos_le_one v))
  · calc
      _ ≤ ∫ v in (0:ℝ)..t, v^2/2 := intervalIntegral.integral_mono_on ht
        ((continuous_const.sub Real.continuous_cos).intervalIntegrable _ _)
        ((continuous_id.pow 2 |>.div_const _).intervalIntegrable _ _)
        (fun v _ => by change 1-Real.cos v ≤ v^2/2; linarith [cos_quadratic v])
      _ = _ := by rw [intervalIntegral.integral_div,monomial_integral_zero]; norm_num; ring

theorem sin_cubic (t : ℝ) : |Real.sin t-t| ≤ |t|^3/6 := by
  rcases le_total 0 t with h|h
  · obtain ⟨h₁,h₂⟩ := sin_cubic_nonneg h
    rw [abs_of_nonpos (by linarith : Real.sin t-t ≤ 0),abs_of_nonneg h]
    linarith
  · have ht := sin_cubic_nonneg (neg_nonneg.mpr h)
    rw [Real.sin_neg,abs_of_nonpos h,show -t - -Real.sin t = Real.sin t-t by ring] at *
    rw [abs_of_nonneg ht.1]
    exact ht.2

theorem cos_quartic (t : ℝ) : Real.cos t ≤ 1-t^2/2+t^4/24 := by
  have hnon (x : ℝ) (hx : 0 ≤ x) : Real.cos x ≤ 1-x^2/2+x^4/24 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun v : ℝ => 1-Real.cos v) (f':=Real.sin)
      (fun v _ => by convert
        (hasDerivAt_const v (1:ℝ)).sub (Real.hasDerivAt_cos v) using 1 <;>
        first | rfl | simp only [zero_sub,neg_neg])
      (Real.continuous_sin.intervalIntegrable (0:ℝ) x)
    simp only [Real.cos_zero,sub_self,sub_zero] at h
    have he : (∫ v in (0:ℝ)..x, v-v^3/6) ≤ 1-Real.cos x := by
      rw [← h]
      exact intervalIntegral.integral_mono_on hx
        ((continuous_id.sub (continuous_id.pow 3 |>.div_const _)).intervalIntegrable _ _)
        (Real.continuous_sin.intervalIntegrable _ _) (fun v hv => by
          linarith only [(sin_cubic_nonneg hv.1).2])
    rw [intervalIntegral.integral_sub (f:=fun v : ℝ => v) (g:=fun v => v^3/6)
      (continuous_id.intervalIntegrable _ _) ((continuous_id.pow 3 |>.div_const _).intervalIntegrable _ _),
      intervalIntegral.integral_div, linear_integral_zero,monomial_integral_zero] at he
    norm_num at he
    linarith only [he]
  rcases le_total 0 t with h|h
  · exact hnon t h
  · simpa only [Real.cos_neg,even_two.neg_pow,show Even 4 by decide |>.neg_pow] using
      hnon (-t) (neg_nonneg.mpr h)

theorem exp_linear_half (t : ℝ) :
    ‖Complex.exp ((t:ℂ)*Complex.I)-1-(t:ℂ)*Complex.I‖ ≤ t^2/2 := by
  let F := fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)-1-(t:ℂ)*Complex.I
  let D := fun t : ℝ => (Complex.exp ((t:ℂ)*Complex.I)-1)*Complex.I
  have hD (v : ℝ) : HasDerivAt F (D v) v := by
    convert ((((hasDerivAt_id v).ofReal_comp).mul_const Complex.I).cexp.sub_const 1).sub
      (((hasDerivAt_id v).ofReal_comp).mul_const Complex.I) using 1 <;>
        first | rfl | (simp only [D,id_eq,Complex.ofReal_one,one_mul]; ring)
  have hDc : Continuous D := by unfold D; fun_prop
  have h0 : F 0 = 0 := by simp [F]
  have hDb (v : ℝ) : ‖D v‖ ≤ |v| := by
    have h := radians_lipschitz v 0
    simpa [D] using h
  have hp {t : ℝ} (ht : 0 ≤ t) : ‖F t‖ ≤ t^2/2 := by
    rw [show F t = ∫ v in (0:ℝ)..t, D v by simpa only [h0,sub_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hD v) (hDc.intervalIntegrable (0:ℝ) t)).symm]
    calc
      _ ≤ ∫ v in (0:ℝ)..t, ‖D v‖ := intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ v in (0:ℝ)..t, v := intervalIntegral.integral_mono_on ht
        (hDc.norm.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _) (fun v hv =>
          (hDb v).trans_eq (abs_of_nonneg hv.1))
      _ = _ := by exact linear_integral_zero t
  rcases le_total 0 t with ht|ht
  · exact hp ht
  · have hnega : F t = conj (F (-t)) := by
      unfold F
      simp only [Complex.ofReal_neg,neg_mul,map_sub,map_one,← Complex.exp_conj,map_neg,
        map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]
      ring
    change ‖F t‖ ≤ _
    rw [hnega,Complex.norm_conj,← neg_sq]
    exact hp (neg_nonneg.mpr ht)

end KAM.III.Profile

