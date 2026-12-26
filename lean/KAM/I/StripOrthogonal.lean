import KAM.I.StripDerivative
import KAM.I.StripRotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv

/-! Orthogonality and finite Parseval identities. -/
noncomputable section
namespace KAM.I.Strip

open scoped ComplexConjugate
open MeasureTheory

@[simp] theorem wave_zero_mode (z : ℂ) : wave 0 z = 1 := by simp [wave, mode]
@[simp] theorem wave_zero (k : ℤ) : wave k 0 = 1 := by simp [wave]
@[simp] theorem wave_one (k : ℤ) : wave k 1 = 1 := by
  rw [wave, mul_one, show mode k = (k:ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
    simp only [mode, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem wave_continuous (k : ℤ) : Continuous (fun x : ℝ => wave k x) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

theorem integral_wave (k : ℤ) :
    (∫ x in (0:ℝ)..1, wave k x) = if k = 0 then 1 else 0 := by
  split
  · subst k
    simp
  rename_i hk
  have hn : mode k ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_mode]
    exact mul_pos (by positivity) (abs_pos.mpr (by exact_mod_cast hk))
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => wave k y / mode k) (wave k x) x := by
    have h : HasDerivAt (wave k) (wave k x * mode k) (x:ℂ) := by
      have ht := ((hasDerivAt_id' (x:ℂ)).const_mul (mode k)).cexp
      rw [mul_one] at ht
      exact ht
    simpa only [mul_div_cancel_right₀ _ hn] using (h.div_const (mode k)).comp_ofReal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) ((wave_continuous k).intervalIntegrable _ _)]
  simp

theorem wave_ortho (i j : ℤ) :
    (∫ x in (0:ℝ)..1, wave i x * conj (wave j x)) = if i = j then 1 else 0 := by
  have hc (x : ℝ) : conj (wave j x) = wave (-j) x := by
    simp only [wave, ← Complex.exp_conj, map_mul, mode, Complex.conj_ofReal,
      Complex.conj_I, Int.cast_neg, mul_neg, Complex.ofReal_neg, neg_mul]
  simp_rw [hc, ← wave_add]
  simp only [integral_wave, ← sub_eq_add_neg, sub_eq_zero]

def poly (s : Finset ℤ) (a : Seq) (x : ℝ) : ℂ := ∑ k ∈ s, a k * wave k x

theorem poly_continuous (s : Finset ℤ) (a : Seq) : Continuous (poly s a) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (wave_continuous i)

theorem poly_inner (s : Finset ℤ) (a : Seq) {j : ℤ} (hj : j ∈ s) :
    (∫ x in (0:ℝ)..1, poly s a x * conj (wave j x)) = a j := by
  let G := fun (i : ℤ) (x : ℝ) => a i * (wave i x * conj (wave j x))
  have hc (i) : Continuous (G i) :=
    continuous_const.mul ((wave_continuous i).mul (wave_continuous j).star)
  have he (x : ℝ) : poly s a x * conj (wave j x) = ∑ i ∈ s, G i x := by
    simp only [poly, Finset.sum_mul, G, mul_assoc]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (f := G)
    (fun i _ => (hc i).intervalIntegrable _ _)]
  unfold G
  simp_rw [intervalIntegral.integral_const_mul, wave_ortho]
  simp [hj]

theorem poly_parseval (s : Finset ℤ) (a : Seq) :
    (∫ x in (0:ℝ)..1, poly s a x * conj (poly s a x)) =
      ((∑ i ∈ s, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
  let G := fun (i : ℤ) (x : ℝ) => conj (a i) * (poly s a x * conj (wave i x))
  have hc (i) : Continuous (G i) :=
    continuous_const.mul ((poly_continuous s a).mul (wave_continuous i).star)
  have he (x : ℝ) : poly s a x * conj (poly s a x) = ∑ i ∈ s, G i x := by
    rw [show conj (poly s a x) = ∑ i ∈ s, conj (a i) * conj (wave i x) by
      simp only [poly, map_sum, map_mul], Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (f := G)
    (fun i _ => (hc i).intervalIntegrable _ _), Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  unfold G
  rw [intervalIntegral.integral_const_mul, poly_inner s a hi, mul_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem poly_energy_bound (s : Finset ℤ) (a : Seq) {M : ℝ}
    (h : ∀ x, ‖poly s a x‖ ≤ M) : ∑ i ∈ s, ‖a i‖^2 ≤ M^2 := by
  have ht := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := M^2) (f := fun x => poly s a x * conj (poly s a x))
    (fun x _ => by
      rw [norm_mul, Complex.norm_conj, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (h x) _)
  rw [poly_parseval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at ht
  simpa using ht

end KAM.I.Strip
