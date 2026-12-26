import KAM.III.SharpTest

/-! A finite phase test passes bounds for true weighted derivatives to increments. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem test_path {a : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) {u v : ℝ → Strip.Seq} {B t : ℝ}
    (h : ∀ z ∈ Set.Icc (-|t|) |t|, ∀ i, HasDerivAt (fun y => u y i) (v z i) z)
    (hh : ∀ z ∈ Set.Icc (-|t|) |t|, Bound a (v z) B) :
    Bound a (u t - u 0) (B * |t|) := by
  have hb (s : Finset ℤ) : ∑ i ∈ s, a i * ‖(u t - u 0) i‖ ≤ B * |t| := by
    let c := fun i => (a i : ℂ) * Shell.phaseTest ((u t-u 0) i)
    let F := fun z => ∑ i ∈ s, c i * u z i
    let D' := fun z => ∑ i ∈ s, c i * v z i
    have hd (z) (hz : z ∈ Set.Icc (-|t|) |t|) : HasDerivAt F (D' z) z := by
      exact HasDerivAt.fun_sum fun i _ => (h z hz i).const_mul (c i)
    have hn (z) (hz : z ∈ Set.Icc (-|t|) |t|) : ‖D' z‖ ≤ B := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (hh z hz s))
      intro i _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp only [c]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (ha i)]
      exact mul_le_of_le_one_right (ha i) (Shell.phaseTest_le _)
    have hx := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hd z hz).hasDerivWithinAt) hn
      (x := (0:ℝ)) ⟨by simp,by simp⟩ (y := t) ⟨neg_abs_le t,le_abs_self t⟩
    have he : F t - F 0 = ((∑ i ∈ s, a i * ‖(u t-u 0) i‖ : ℝ):ℂ) := by
      rw [Complex.ofReal_sum]
      unfold F
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_sub,Complex.ofReal_mul]
      dsimp only [c]
      rw [mul_assoc,← Pi.sub_apply,Shell.phaseTest_mul]
    rw [he,Complex.norm_real,Real.norm_eq_abs,sub_zero,Real.norm_eq_abs] at hx
    exact (le_abs_self _).trans hx
  exact hb

end KAM.III.Sharp
