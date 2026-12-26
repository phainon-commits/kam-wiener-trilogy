import KAM.I.StripOrthogonal
import KAM.I.NewtonReal

/-! Bessel's inequality on a finite set, using only a continuous
function on the integration interval. -/
noncomputable section
namespace KAM.II.Packet
open I.Strip
open scoped ComplexConjugate

variable {v : ℝ → ℂ} {a : Seq} {M : ℝ}

theorem partial_inner (hv : Continuous v) (S : Finset ℤ)
    (ha : ∀ i, (∫ x in (0:ℝ)..1, v x * wave (-i) x) = a i) :
    (∫ x in (0:ℝ)..1, v x * conj (poly S a x)) =
      ((∑ i ∈ S, ‖a i‖^2 : ℝ) : ℂ) := by
  let G := fun (i : ℤ) (x : ℝ) => conj (a i) * (v x * wave (-i) x)
  have hc (i) : Continuous (G i) := continuous_const.mul (hv.mul (wave_continuous _))
  have he (x : ℝ) : v x * conj (poly S a x) = ∑ i ∈ S, G i x := by
    simp only [poly,map_sum,map_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold G
    rw [← wave_flip i (Complex.conj_ofReal x)]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (f := G)
    (fun i _ => (hc i).intervalIntegrable _ _),Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold G
  rw [intervalIntegral.integral_const_mul,ha,mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem partial_bessel (hv : Continuous v) (hb : ∀ x, ‖v x‖ ≤ M) (S : Finset ℤ)
    (ha : ∀ i, (∫ x in (0:ℝ)..1, v x * wave (-i) x) = a i) :
    (∑ i ∈ S, ‖a i‖^2) ≤ M^2 := by
  let p := poly S a
  have hp := poly_continuous S a
  have he : (∫ x in (0:ℝ)..1, ‖p x‖^2) = ∑ i ∈ S, ‖a i‖^2 := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal,← poly_parseval S a]
    simp only [p,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hx := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
    (f := fun x => v x*conj (p x))
    (by norm_num : (0:ℝ) ≤ 1)
  rw [show p = poly S a by rfl,partial_inner hv S ha,Complex.norm_real,Real.norm_of_nonneg
    (by positivity : 0 ≤ ∑ i ∈ S, ‖a i‖^2)] at hx
  have hc : Continuous (fun x => ‖v x * conj (p x)‖) := (hv.mul hp.star).norm
  have hf : Continuous (fun x => ‖p x‖^2) := hp.norm.pow 2
  have hi : (∫ x in (0:ℝ)..1, ‖v x * conj (p x)‖) ≤
      ∫ x in (0:ℝ)..1, (M^2+‖p x‖^2)/2 := by
    apply intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
      (((continuous_const.add hf).div_const _).intervalIntegrable _ _)
    intro x _
    simp only [norm_mul,Complex.norm_conj,Pi.add_apply]
    nlinarith only [sq_nonneg (M-‖p x‖),mul_le_mul_of_nonneg_right (hb x) (norm_nonneg (p x))]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add
    (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const,he] at hi
  simp only [sub_zero,one_smul] at hi
  linarith only [hx.trans hi]

end KAM.II.Packet
