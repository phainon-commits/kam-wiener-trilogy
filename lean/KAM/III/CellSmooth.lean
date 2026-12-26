import KAM.III.CellField

/-! Weights for an arc, with pointwise bounds on the unrestricted extension. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}


structure Weight (A : ℝ → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  bound : ∀ x, |A x| ≤ 1
  smooth : ∀ x, DifferentiableAt ℝ A x
  regular : Continuous (deriv A)
  rate : ∀ x, |deriv A x| ≤ M

variable {A : ℝ → ℝ} {M : ℝ}

theorem Weight.cont (h : Weight A M) : Continuous A :=
  continuous_iff_continuousAt.mpr fun x => (h.smooth x).continuousAt

theorem Weight.twice (h : Weight A M) (s : ℝ) :
    Weight (fun x => A (x+s)*A x) (2*M) := by
  let B := fun x => A (x+s)*A x
  have hd (x : ℝ) :
      HasDerivAt B (deriv A (x+s)*A x+A (x+s)*deriv A x) x := by
    exact ((h.smooth (x+s)).hasDerivAt.comp_add_const x s).mul (h.smooth x).hasDerivAt
  have he : deriv B = fun x => deriv A (x+s)*A x+A (x+s)*deriv A x :=
    funext fun x => (hd x).deriv
  change Weight B _
  refine ⟨mul_nonneg (by norm_num) h.nonneg,fun x => ?_,fun x => (hd x).differentiableAt,?_,?_⟩
  · rw [show B x = A (x+s)*A x from rfl,abs_mul]
    exact (mul_le_mul (h.bound _) (h.bound _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [he]
    have hc : Continuous (fun x : ℝ => x+s) := continuous_id.add continuous_const
    exact ((h.regular.comp hc).mul h.cont).add ((h.cont.comp hc).mul h.regular)
  intro x
  rw [he,two_mul]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_mul (h.rate _) (h.bound _) (abs_nonneg _) h.nonneg).trans_eq (mul_one _)
  rw [abs_mul]
  exact (mul_le_mul (h.bound _) (h.rate _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem quotient_estimate {A E t R m Z : ℝ} (hm : 0 < m)
    (ha : |A| ≤ 1) (he : |E| ≤ M) (ht : m ≤ |t|) (hr : |R| ≤ Z) :
    |(E*t-A*R)/t^2| ≤ M/m+Z/m^2 := by
  have hT := hm.trans_le ht
  have hZ := (abs_nonneg _).trans hr
  have hM := (abs_nonneg _).trans he
  rw [abs_div,abs_pow]
  refine (div_le_div_of_nonneg_right (abs_sub ..) (by positivity : 0 ≤ |t|^2)).trans ?_
  rw [add_div,abs_mul,abs_mul,show |E| * |t|/|t|^2 = |E|/|t| by field_simp]
  exact add_le_add (div_le_div₀ hM he hm ht)
    (div_le_div₀ hZ ((mul_le_mul ha hr (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      (sq_pos_of_pos hm) (pow_le_pow_left₀ hm.le ht 2))

end KAM.III.Cells
