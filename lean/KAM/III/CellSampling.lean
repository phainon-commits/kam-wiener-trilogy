import KAM.III.CellFolding

/-! Reachable rows from a finite periodization energy, with the normalization 1/P. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}


def power (P : ℕ) (F : ℝ → ℂ) : ℝ := ∫ x in (0:ℝ)..step P, ‖F x‖^2

theorem moment_row (hp : 0 < P) (h : Field F) (i : ℤ) :
    fourierCoeffOn (step_pos hp) (pack P F) i =
      (P:ℝ) • moment F ((P:ℤ)*i) := by
  have hP : (P:ℝ) ≠ 0 := by positivity
  rw [fourierCoeffOn_eq_integral,sub_zero,one_div,
    show (step P)⁻¹ = (P:ℝ) by simp [step],
    moment_fold hp h (dvd_mul_right (P:ℤ) i)]
  congr 1
  have he (x : ℝ) : fourier (-i) (x : AddCircle (step P)) =
      wave (-((P:ℤ)*i)) x := by
    rw [fourier_coe_apply,wave,mode]
    congr 1
    unfold step
    push_cast
    have hc : (P:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  simp_rw [he,smul_eq_mul,mul_comm _ (pack P F _)]

theorem sampling (hp : 0 < P) (h : Field F) (S : Finset ℤ) :
    (P:ℝ)*(∑ i ∈ S, ‖moment F ((P:ℤ)*i)‖^2) ≤ power P (pack P F) := by
  have he := hasSum_sq_fourierCoeffOn (step_pos hp) ((h.fold P).lp 0 (step P))
  have hfin := he.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)
  simp_rw [he.tsum_eq,moment_row hp h,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg P : 0 ≤ (P:ℝ)),mul_pow,← Finset.mul_sum,smul_eq_mul,sub_zero] at hfin
  have hv : 0 < (P:ℝ) := Nat.cast_pos.mpr hp
  apply (mul_le_mul_iff_right₀ hv).mp
  rw [← mul_assoc,← sq]
  simpa [step,power] using hfin

theorem reachable (hp : 0 < P) (h : Field F) (S : Finset ℤ) :
    (P:ℝ)*(∑ i ∈ S, ‖moment F ((P:ℤ)*i)‖)^2 ≤ S.card * power P (pack P F) := by
  have he := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ))
    (fun i => ‖moment F ((P:ℤ)*i)‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg P)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sampling hp h S) (Nat.cast_nonneg _)

end KAM.III.Cells
