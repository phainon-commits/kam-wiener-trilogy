import KAM.II.ArithmeticFixed

/-! A possible repeated denominator 1 is irrelevant to either boundedness
test. Every tail in the definition of star begins at a strict pair. -/
noncomputable section
namespace KAM.II.Fixed
open I

variable {ω : ℝ} (hw : Irrational ω)

theorem bounded_strict (f : ℕ → ℝ) :
    (∃ B : ℝ, 0 < B ∧ ∀ n, f n ≤ B) ↔
    (∃ B : ℝ, 0 < B ∧ ∀ n, CF.den hw n < CF.den hw (n+1) → f n ≤ B) := by
  constructor
  · rintro ⟨B,hB,h⟩
    exact ⟨B,hB,fun n _ => h n⟩
  rintro ⟨B,hB,h⟩
  refine ⟨max B (f 0),hB.trans_le (le_max_left ..),?_⟩
  rintro (_|n)
  · exact le_max_right _ _
  exact le_max_of_le_left (h _ (strict hw (Nat.succ_pos n)))

theorem test_strict (A r : ℝ) :
    test hw A r ↔ ∃ B : ℝ, 0 < B ∧ ∀ n, CF.den hw n < CF.den hw (n+1) →
      cross hw A n * T hw r n / (P hw n)^2 ≤ B := by
  rw [← bounded_strict hw (fun n => cross hw A n * T hw r n / (P hw n)^2)]
  unfold test
  exact exists_congr fun B => and_congr_right fun _ => forall_congr' fun n =>
    (div_le_iff₀ (pow_pos (Ppos hw n) 2)).symm

theorem smooth_strict (A : ℝ) :
    smoothTest hw A ↔ ∃ B : ℝ, 0 < B ∧ ∀ n, CF.den hw n < CF.den hw (n+1) →
      Q hw n ^ 2 / (P hw n ^ (2*A+2) * star hw A n) ≤ B :=
  bounded_strict hw _

end KAM.II.Fixed
